//! Every solved Advent of Code day, run on the real puzzle input (committed,
//! in `aoc/inputs/YYYY/`), must print the known answers. A new day adds one
//! test here, and its answers to [`ANSWERS`].

use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::Mutex;

/// Held while creating pipes and spawning children. On macOS, std makes a
/// pipe with `pipe` and then sets close-on-exec on each end in a second step
/// (no `pipe2`; std/src/sys/pipe/unix.rs), so a child spawned by another test
/// thread in between inherits the pipe's ends. That broke
/// `a_write_error_is_an_error`, which needs a pipe with no reader: a child
/// that inherited the read end kept it open, and the write succeeded.
static SPAWN: Mutex<()> = Mutex::new(());

/// Each day's answers: the year, the day, part 1 and part 2.
const ANSWERS: &[(&str, &str, &str, &str)] = &[
    ("2018", "01", "582", "488"),
    ("2018", "02", "7350", "wmlnjevbfodamyiqpucrhsukg"),
    ("2018", "03", "103806", "625"),
    ("2018", "04", "36898", "80711"),
    ("2018", "05", "10878", "6874"),
    ("2018", "06", "4171", "39545"),
    ("2020", "01", "1016619", "218767230"),
    ("2020", "02", "603", "404"),
    ("2020", "03", "276", "7812180000"),
    ("2020", "04", "200", "116"),
    ("2020", "05", "813", "612"),
    ("2020", "06", "6630", "3437"),
    ("2020", "07", "126", "220149"),
    ("2020", "08", "1832", "662"),
    ("2020", "09", "373803594", "51152360"),
    ("2020", "10", "2376", "129586085429248"),
    ("2020", "11", "2354", "2072"),
    ("2020", "12", "415", "29401"),
    ("2020", "13", "2165", "534035653563227"),
    ("2020", "14", "13496669152158", "3278997609887"),
    ("2020", "15", "249", "41687"),
    ("2020", "16", "21071", "3429967441937"),
    ("2020", "17", "289", "2084"),
    ("2020", "18", "15285807527593", "461295257566346"),
    ("2020", "19", "182", "334"),
    ("2020", "20", "66020135789767", "1537"),
    (
        "2020",
        "21",
        "2380",
        "ktpbgdn,pnpfjb,ndfb,rdhljms,xzfj,bfgcms,fkcmf,hdqkqhh",
    ),
    ("2021", "01", "1616", "1645"),
    ("2021", "02", "1635930", "1781819478"),
    ("2021", "03", "4191876", "3414905"),
    ("2021", "04", "49860", "24628"),
    ("2021", "05", "8060", "21577"),
    ("2021", "06", "380243", "1708791884591"),
    ("2021", "07", "340052", "92948968"),
    ("2021", "08", "445", "1043101"),
    ("2021", "09", "494", "1048128"),
    ("2021", "10", "364389", "2870201088"),
    ("2021", "11", "1773", "494"),
    ("2021", "12", "3510", "122880"),
    (
        "2021",
        "13",
        "666",
        // The picture, which spells CJHAZHKU.
        ".##....##.#..#..##..####.#..#.#..#.#..#\n\
         #..#....#.#..#.#..#....#.#..#.#.#..#..#\n\
         #.......#.####.#..#...#..####.##...#..#\n\
         #.......#.#..#.####..#...#..#.#.#..#..#\n\
         #..#.#..#.#..#.#..#.#....#..#.#.#..#..#\n\
         .##...##..#..#.#..#.####.#..#.#..#..##.",
    ),
    ("2021", "14", "2712", "8336623059567"),
    ("2021", "15", "656", "2979"),
    ("2021", "16", "901", "110434737925"),
    ("2021", "17", "6786", "2313"),
    ("2021", "18", "4391", "4626"),
    ("2024", "01", "2066446", "24931009"),
    ("2024", "02", "534", "577"),
    ("2024", "03", "174960292", "56275602"),
    ("2024", "04", "2524", "1873"),
    ("2024", "05", "4569", "6456"),
    ("2024", "06", "4967", "1789"),
    ("2024", "07", "66343330034722", "637696070419031"),
    ("2024", "08", "344", "1182"),
    ("2024", "09", "6242766523059", "6272188244509"),
    ("2024", "10", "461", "875"),
    ("2025", "01", "1076", "6379"),
    ("2025", "02", "16793817782", "27469417404"),
    ("2025", "03", "17263", "170731717900423"),
    ("2025", "04", "1397", "8758"),
    ("2025", "05", "525", "333892124923577"),
    ("2025", "06", "4722948564882", "9581313737063"),
    ("2025", "07", "1594", "15650261281478"),
    ("2025", "08", "42315", "8079278220"),
    ("2025", "09", "4756718172", "1665679194"),
    ("2026", "01", "39288496", "102181716"),
    ("2026", "02", "3341", "5497"),
];

/// Days whose `main` takes minutes, left out of the runs over every day: each
/// has its own test, ignored unless asked for.
const SLOW: &[(&str, &str)] = &[("2020", "15")];

/// Spawns `command` while holding [`SPAWN`].
fn spawn(command: &mut Command) -> Child {
    let _guard = SPAWN.lock().unwrap_or_else(|e| e.into_inner());
    command.spawn().expect("start stitchwort")
}

fn aoc_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../aoc")
}

/// Runs day `day` of `year` on its real input, with the cache arguments
/// `cache`: it must print exactly the known answers.
fn check_with(year: &str, day: &str, cache: &[&str]) {
    let (_, _, part1, part2) = ANSWERS
        .iter()
        .find(|(y, d, _, _)| *y == year && *d == day)
        .expect("the day's answers");
    let dir = aoc_dir();
    let input = std::fs::File::open(dir.join(format!("inputs/{year}/day{day}.txt")))
        .expect("open the puzzle input");
    let output = spawn(
        crate::common::cli("run")
            .args(cache)
            .arg(format!("Aoc.Year{year}.Day{day}.main"))
            .current_dir(&dir)
            .stdin(Stdio::from(input))
            .stdout(Stdio::piped())
            .stderr(Stdio::piped()),
    )
    .wait_with_output()
    .expect("run stitchwort");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "{year} day {day} failed:\n{stderr}"
    );
    let stdout = String::from_utf8(output.stdout).expect("output is UTF-8");
    // An answer of several lines (2021 day 13's picture) starts on the line
    // after its label.
    let part2 = if part2.contains('\n') {
        format!("\n{part2}")
    } else {
        format!(" {part2}")
    };
    assert_eq!(
        stdout,
        format!("Part 1: {part1}\nPart 2:{part2}\n"),
        "{year} day {day}:\n{stderr}"
    );
}

fn check(year: &str, day: &str) {
    check_with(year, day, &["--no-cache"]);
}

#[test]
fn year2018_day01() {
    check("2018", "01");
}

#[test]
fn year2018_day02() {
    check("2018", "02");
}

#[test]
fn year2018_day03() {
    check("2018", "03");
}

#[test]
fn year2018_day04() {
    check("2018", "04");
}

#[test]
fn year2018_day05() {
    check("2018", "05");
}

#[test]
fn year2018_day06() {
    check("2018", "06");
}

#[test]
fn year2020_day01() {
    check("2020", "01");
}

#[test]
fn year2020_day02() {
    check("2020", "02");
}

#[test]
fn year2020_day03() {
    check("2020", "03");
}

#[test]
fn year2020_day04() {
    check("2020", "04");
}

#[test]
fn year2020_day05() {
    check("2020", "05");
}

#[test]
fn year2020_day06() {
    check("2020", "06");
}

#[test]
fn year2020_day07() {
    check("2020", "07");
}

#[test]
fn year2020_day08() {
    check("2020", "08");
}

#[test]
fn year2020_day09() {
    check("2020", "09");
}

#[test]
fn year2020_day10() {
    check("2020", "10");
}

#[test]
fn year2020_day11() {
    check("2020", "11");
}

#[test]
fn year2020_day12() {
    check("2020", "12");
}

#[test]
fn year2020_day13() {
    check("2020", "13");
}

#[test]
fn year2020_day14() {
    check("2020", "14");
}

/// Part 2 is 30,000,000 turns of an array read and write: about half a
/// minute on `stitchwort run`, with a 30,000,000-element array. Part 1 is
/// checked on the real input by the day's own tests.
#[test]
#[ignore = "about half a minute: part 2 plays 30,000,000 turns"]
fn year2020_day15() {
    check("2020", "15");
}

#[test]
fn year2020_day16() {
    check("2020", "16");
}

#[test]
fn year2020_day17() {
    check("2020", "17");
}

#[test]
fn year2020_day18() {
    check("2020", "18");
}

#[test]
fn year2020_day19() {
    check("2020", "19");
}

#[test]
fn year2020_day20() {
    check("2020", "20");
}

#[test]
fn year2020_day21() {
    check("2020", "21");
}

#[test]
fn year2021_day01() {
    check("2021", "01");
}

#[test]
fn year2021_day02() {
    check("2021", "02");
}

#[test]
fn year2021_day03() {
    check("2021", "03");
}

#[test]
fn year2021_day04() {
    check("2021", "04");
}

#[test]
fn year2021_day05() {
    check("2021", "05");
}

#[test]
fn year2021_day06() {
    check("2021", "06");
}

#[test]
fn year2021_day07() {
    check("2021", "07");
}

#[test]
fn year2021_day08() {
    check("2021", "08");
}

#[test]
fn year2021_day09() {
    check("2021", "09");
}

#[test]
fn year2021_day10() {
    check("2021", "10");
}

#[test]
fn year2021_day11() {
    check("2021", "11");
}

#[test]
fn year2021_day12() {
    check("2021", "12");
}

#[test]
fn year2021_day13() {
    check("2021", "13");
}

#[test]
fn year2021_day14() {
    check("2021", "14");
}

/// About 20 s interpreted with `--no-cache` (part 2: Dijkstra over 250,000
/// positions with std's tree-based `Set` and `Map`), the slowest day here;
/// 4.5 s with `run --native`, 3 s with `--js` (aoc/NOTES-2021.md, day 15).
#[test]
fn year2021_day15() {
    check("2021", "15");
}

#[test]
fn year2021_day16() {
    check("2021", "16");
}

#[test]
fn year2021_day17() {
    check("2021", "17");
}

#[test]
fn year2021_day18() {
    check("2021", "18");
}

#[test]
fn year2024_day01() {
    check("2024", "01");
}

#[test]
fn year2024_day02() {
    check("2024", "02");
}

#[test]
fn year2024_day03() {
    check("2024", "03");
}

#[test]
fn year2024_day04() {
    check("2024", "04");
}

#[test]
fn year2024_day05() {
    check("2024", "05");
}

#[test]
fn year2024_day06() {
    check("2024", "06");
}

#[test]
fn year2024_day07() {
    check("2024", "07");
}

#[test]
fn year2024_day08() {
    check("2024", "08");
}

#[test]
fn year2024_day09() {
    check("2024", "09");
}

#[test]
fn year2024_day10() {
    check("2024", "10");
}

#[test]
fn year2025_day01() {
    check("2025", "01");
}

#[test]
fn year2025_day02() {
    check("2025", "02");
}

#[test]
fn year2025_day03() {
    check("2025", "03");
}

#[test]
fn year2025_day04() {
    check("2025", "04");
}

#[test]
fn year2025_day05() {
    check("2025", "05");
}

#[test]
fn year2025_day06() {
    check("2025", "06");
}

#[test]
fn year2025_day07() {
    check("2025", "07");
}

#[test]
fn year2025_day08() {
    check("2025", "08");
}

#[test]
fn year2025_day09() {
    check("2025", "09");
}

#[test]
fn year2026_day01() {
    check("2026", "01");
}

#[test]
fn year2026_day02() {
    check("2026", "02");
}

/// Each day run from the check cache a whole project `check` wrote, as
/// after checking in the editor (SW-255: `run` found every name of some
/// days defined twice).
#[test]
fn every_day_from_the_whole_projects_cache() {
    let cache = std::env::temp_dir().join(format!(
        "stitchwort-aoc-answers-cache-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&cache);
    let cache_dir = cache.to_str().unwrap();
    let output = spawn(
        Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .args(["check", "--cache-dir", cache_dir])
            .current_dir(aoc_dir())
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped()),
    )
    .wait_with_output()
    .expect("run stitchwort");
    assert!(
        output.status.success(),
        "check failed:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    // The days are independent and only read the cache; each run is a child
    // process, so the pool's threads need no stack of their own.
    let days: Vec<_> = ANSWERS
        .iter()
        .filter(|(year, day, _, _)| !SLOW.contains(&(*year, *day)))
        .collect();
    stitchwort_driver::driver::par_map(1 << 20, &days, |(year, day, _, _)| {
        check_with(year, day, &["--cache-dir", cache_dir]);
    });
    let _ = std::fs::remove_dir_all(&cache);
}
