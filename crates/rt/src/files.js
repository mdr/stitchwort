  // The disk's host operations for Node (`file.read`, `file.write`,
  // `file.list`, `file.info`): `files.rs` call for call, so that each
  // answers as the machine does. `__fs` is the runner's `node:fs`. A text
  // is a string, a number a bigint, and an argument of the wrong shape
  // gets null (`Absent`).
  const __files = (() => {
    const NOT_FOUND = 1n, NOT_PERMITTED = 2n, NOT_A_FILE = 3n, NOT_A_FOLDER = 4n, NOT_TEXT = 5n, OTHER = 6n;
    // `text::MAX_LEN` and `text::TOO_LONG`.
    const MAX_TEXT = 4294967295n;
    const TOO_LONG = "more than 2^32 - 1 bytes, more than a text can hold";
    const NOT_REGULAR = "not a regular file, so it isn't read";
    // What Rust's standard library says of such a path, before it asks the
    // system; Node's own refusal is worded otherwise.
    const NUL = "file name contained an unexpected NUL byte";
    const C = __fs.constants;

    // `host_path` of one part.
    const place = (text) => {
      const joined = text.split("/").filter((part) => part !== "" && part !== ".").join("/");
      if (text.startsWith("/")) return "/" + joined;
      return joined === "" ? "." : joined;
    };

    // `failure`: the system's error as a `FileError` kind. One of no kind
    // carries Node's words for it, which aren't the machine's (Rust's).
    const failure = (e) => {
      switch (e === null || e === undefined ? undefined : e.code) {
        case "ENOENT": return [NOT_FOUND];
        case "EACCES": case "EPERM": case "EROFS": return [NOT_PERMITTED];
        case "EISDIR": return [NOT_A_FILE];
        case "ENOTDIR": return [NOT_A_FOLDER];
        default: return [OTHER, e instanceof Error ? e.message : String(e)];
      }
    };

    const stat = (path) => {
      try {
        return __fs.statSync(path, { bigint: true });
      } catch (e) {
        return null;
      }
    };

    // `FileKind` as a number.
    const kind = (stats) => (stats === null ? 2n : stats.isFile() ? 0n : stats.isDirectory() ? 1n : 2n);

    // All of a file that says it is empty, as one of `/proc` does, or null
    // if it holds more than a text can. `readFileSync` stops at the size of
    // a file that has one, but would read this one for as long as it gives
    // bytes.
    const readUnsized = (fd) => {
      const chunks = [];
      let total = 0;
      for (;;) {
        const chunk = Buffer.allocUnsafe(65536);
        const count = __fs.readSync(fd, chunk, 0, chunk.length, null);
        if (count === 0) return Buffer.concat(chunks, total);
        chunks.push(chunk.subarray(0, count));
        total += count;
        if (total > MAX_TEXT) return null;
      }
    };

    const read = (argument) => {
      if (typeof argument !== "string") return null;
      if (argument.includes("\0")) return [OTHER, NUL];
      let bytes;
      let fd = null;
      try {
        // Not blocking: opening a pipe would wait for somebody to write.
        // And a terminal opened never becomes this process's own.
        fd = __fs.openSync(place(argument), C.O_RDONLY | (C.O_NONBLOCK ?? 0) | (C.O_NOCTTY ?? 0));
        // Asked of what was opened, not of the path.
        const stats = __fs.fstatSync(fd, { bigint: true });
        if (stats.isDirectory()) return [NOT_A_FILE];
        if (!stats.isFile()) return [OTHER, NOT_REGULAR];
        if (stats.size > MAX_TEXT) return [OTHER, TOO_LONG];
        bytes = stats.size === 0n ? readUnsized(fd) : __fs.readFileSync(fd);
        if (bytes === null) return [OTHER, TOO_LONG];
      } catch (e) {
        return failure(e);
      } finally {
        if (fd !== null) {
          try { __fs.closeSync(fd); } catch (e) {}
        }
      }
      let text;
      try {
        // `ignoreBOM` keeps a leading U+FEFF in the text, as Rust does.
        text = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(bytes);
      } catch (e) {
        if (e instanceof TypeError) return [NOT_TEXT];
        return failure(e);
      }
      return [0n, text];
    };

    // `resolve_link`: where a write to `path` goes.
    const resolveLink = (path) => {
      let link = false;
      try {
        link = __fs.lstatSync(path).isSymbolicLink();
      } catch (e) {}
      if (!link) return path;
      try {
        return __fs.realpathSync(path);
      } catch (e) {}
      try {
        const to = __fs.readlinkSync(path);
        if (to.startsWith("/")) return to;
        const slash = path.lastIndexOf("/");
        return slash < 0 ? to : path.slice(0, slash + 1) + to;
      } catch (e) {
        return path;
      }
    };

    const writeAll = (fd, bytes) => {
      let offset = 0;
      while (offset < bytes.length) offset += __fs.writeSync(fd, bytes, offset, bytes.length - offset);
    };

    // A number for each temporary file, so two writes never share one.
    let temporaries = 0;

    const write = (argument) => {
      if (!Array.isArray(argument) || argument.length !== 2) return null;
      const [where, text] = argument;
      if (typeof where !== "string" || typeof text !== "string") return null;
      if (where.includes("\0")) return [OTHER, NUL];
      const target = resolveLink(place(where));
      const bytes = Buffer.from(text, "utf8");
      let existing = null;
      try {
        existing = __fs.statSync(target);
      } catch (e) {
        if (e.code !== "ENOENT") return failure(e);
      }
      if (existing !== null && existing.isDirectory()) return [NOT_A_FILE];
      if (existing !== null && !existing.isFile()) {
        // A device or a pipe is written in place.
        let fd;
        try {
          fd = __fs.openSync(target, C.O_WRONLY | C.O_TRUNC);
        } catch (e) {
          return failure(e);
        }
        try {
          writeAll(fd, bytes);
        } catch (e) {
          return failure(e);
        } finally {
          try { __fs.closeSync(fd); } catch (e) {}
        }
        return [0n];
      }
      if (existing !== null) {
        // Renaming needs only the folder's permission: ask the system
        // whether the file itself may be written.
        try {
          __fs.closeSync(__fs.openSync(target, C.O_WRONLY));
        } catch (e) {
          return failure(e);
        }
      }
      const slash = target.lastIndexOf("/");
      const name = target.slice(slash + 1);
      // `..`, `.` or the root: a folder.
      if (name === "" || name === "." || name === "..") return [NOT_A_FILE];
      const number = temporaries++;
      // A long name would make the temporary one too long for the system.
      const temporary = target.slice(0, slash + 1) + (Buffer.byteLength(name, "utf8") > 200
        ? `.sw-${process.pid}-${number}.tmp`
        : `.${name}.${process.pid}-${number}.tmp`);
      let fd;
      try {
        // Never readable more widely than the file will be.
        fd = __fs.openSync(temporary, C.O_WRONLY | C.O_CREAT | C.O_EXCL, existing !== null ? 0o600 : 0o666);
      } catch (e) {
        return failure(e);
      }
      try {
        try {
          if (existing !== null) __fs.fchmodSync(fd, existing.mode & 0o7777);
          writeAll(fd, bytes);
          __fs.fsyncSync(fd);
        } finally {
          try { __fs.closeSync(fd); } catch (e) {}
        }
        __fs.renameSync(temporary, target);
      } catch (e) {
        try { __fs.unlinkSync(temporary); } catch (e2) {}
        return failure(e);
      }
      return [0n];
    };

    const list = (argument) => {
      if (typeof argument !== "string") return null;
      if (argument.includes("\0")) return [OTHER, NUL];
      const path = place(argument);
      let names;
      try {
        // As bytes: a name that isn't UTF-8 is still looked at by its own
        // name, and given with U+FFFD for each bad sequence.
        names = __fs.readdirSync(path, { encoding: "buffer" });
      } catch (e) {
        return failure(e);
      }
      const folder = Buffer.from(path + "/", "utf8");
      const entries = names.map((raw) => {
        const name = raw.toString("utf8");
        // The order is `Text.compare`'s, by scalar value, which is the
        // order of the UTF-8 bytes and not of a string's UTF-16 units.
        return { name, key: Buffer.from(name, "utf8"), kind: kind(stat(Buffer.concat([folder, raw]))) };
      });
      entries.sort((a, b) => Buffer.compare(a.key, b.key));
      return [0n, entries.map((entry) => [entry.name, entry.kind])];
    };

    const info = (argument) => {
      if (typeof argument !== "string") return null;
      if (argument.includes("\0")) return [OTHER, NUL];
      let stats;
      try {
        stats = __fs.statSync(place(argument), { bigint: true });
      } catch (e) {
        return failure(e);
      }
      const what = kind(stats);
      // A folder's size on the host means nothing portable.
      return [0n, what, what === 1n ? 0n : stats.size];
    };

    return { read, write, list, info };
  })();
