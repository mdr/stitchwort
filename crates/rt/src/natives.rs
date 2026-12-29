//! Which prelude declarations a backend may replace with native code, shared
//! by the JS backend (`crates/js`) and the runtime's lowering (D389).
//!
//! A native representation or operation is bound to a prelude declaration
//! by that declaration's content hash (DESIGN.md §11), which covers
//! everything it depends on: if the prelude changes, the declaration is
//! compiled as written instead (slower, but still right), and a test fails
//! until each native has been checked against the changed declaration and
//! its hash updated here. The natives' meaning is fixed here; each backend
//! has its own code for them (the JS backend's strings, the runtime's Rust).

use stitchwort_core::collections::HashMap;

use stitchwort_core::hash::{data_hash, def_hash};
use stitchwort_core::native;
use stitchwort_core::registry::Builtin;
use stitchwort_core::{DataId, DefId, Ev, Limits, ResourceError};

/// A prelude text operation with a native implementation, where a `Text` is
/// a native string (in JS, with the backend's `Options::native_text`). Like the
/// number natives, these are trusted, and tested against the definitions
/// they replace (`crates/cli/tests/extraction/extract.rs`). Each works on Unicode scalar
/// values, never on UTF-16 code units, and none uses JS stack space
/// proportional to the length of a text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TextNative {
    TextToList,
    TextFromList,
    TextAppend,
    TextLength,
    TextIsEmpty,
    DecEqText,
    TextCompare,
    TextUncons,
    TextFold,
    TextTrim,
    TextTake,
    TextDrop,
    TextContains,
    TextSplit,
    TextJoin,
    NatToText,
    TextToNat,
    TextRepeat,
    TextGet,
    TextGetOr,
    TextGetLt,
    TextSlice,
    TextJoinWith,
}

impl TextNative {
    /// Whether it makes one text of several, so that the length of its
    /// result is asked for before it is built (`prims::text_build_cost`).
    pub fn joins(self) -> bool {
        matches!(
            self,
            TextNative::TextAppend | TextNative::TextJoin | TextNative::TextJoinWith
        )
    }

    /// Whether the JS backend has it. Those it hasn't run their
    /// definitions there (stage T3 of docs/proposals/file-io-and-text.md
    /// adds them).
    pub fn in_js(self) -> bool {
        !matches!(
            self,
            TextNative::TextGet
                | TextNative::TextGetOr
                | TextNative::TextGetLt
                | TextNative::TextSlice
        )
    }
}

/// Each text native, the prelude definition it replaces, and that
/// definition's content hash (DESIGN.md §11), which covers everything it
/// depends on. A native is only used for a definition with exactly that hash,
/// so if the prelude changes, the definition is compiled as written instead:
/// slower, but still right. A test fails until each native has been checked
/// against the changed definition and its hash updated here.
const TEXT_NATIVES: &[(Builtin, TextNative, &str)] = &[
    (
        Builtin::TextToList,
        TextNative::TextToList,
        "5abb3da49e0fc62dcfa21f87af3b215730957c07d9549ca3dc2842d6c23d7a27",
    ),
    (
        Builtin::TextFromList,
        TextNative::TextFromList,
        "8104e7afa0a8a50d79e4669b0b3a8b65667ce412f2f0e09a84c94c35356384bf",
    ),
    (
        Builtin::TextAppend,
        TextNative::TextAppend,
        "1f34a024df4b7c9cfc3a3fc147e931f14b035c3224988493b469e3a8bfaf0467",
    ),
    (
        Builtin::TextLength,
        TextNative::TextLength,
        "2647eb8b8cbfb640c41d3b803d33a89765e51750f748e1f97f7b28db5259bb32",
    ),
    (
        Builtin::TextIsEmpty,
        TextNative::TextIsEmpty,
        "1889f230286963cff75856361014388b31f5036d649d9ac0f3f188b5b4af4661",
    ),
    (
        Builtin::DecEqText,
        TextNative::DecEqText,
        "10601589084265cd93ef2c585caa5c129c2bf6b4c12d6d89c3d5eb0b781d8f88",
    ),
    (
        Builtin::TextCompare,
        TextNative::TextCompare,
        "3a98f1aac6fcb288efa78b2f848214ce19e9146665b0397fb0392aae3f90d37d",
    ),
    (
        Builtin::TextUncons,
        TextNative::TextUncons,
        "dc12eccdfb2e03e842ead8377f4a9ab1fd8cce57d740cdc8922e3c002b133d58",
    ),
    (
        Builtin::TextFold,
        TextNative::TextFold,
        "77694b50ab45fa909aa27f9cd6f8f9cf34d4047d38e2795f873963058f31dcd8",
    ),
    (
        Builtin::TextTrim,
        TextNative::TextTrim,
        "579048d18336dd30785965eb0c89f7804d796003518cefd73a5b808c47718574",
    ),
    (
        Builtin::TextTake,
        TextNative::TextTake,
        "8e0c767509cf080610e5ee09a9adb58a495aa51c7c523b24816ec820cd6c6c5f",
    ),
    (
        Builtin::TextDrop,
        TextNative::TextDrop,
        "c8270e372e015913632a3d7dcd1c2d58fe8976a771df1b9f4e7fdeb65804ff3b",
    ),
    (
        Builtin::TextContains,
        TextNative::TextContains,
        "707c59552f24471e93dc9d7534715a1e8cc783e3b435bab15264525cc9d2506d",
    ),
    (
        Builtin::TextSplit,
        TextNative::TextSplit,
        "4b2f9275656d2d2bea0135e6813c18160b4b5b7b53defe9c7070c9b711758bcb",
    ),
    (
        Builtin::TextJoin,
        TextNative::TextJoin,
        "4df47c8c59ae01257971b9a5579540a13c11820e5d9cf2e4f5bec2593c597da1",
    ),
    (
        Builtin::NatToText,
        TextNative::NatToText,
        "158940e00fe15b728004ba2320151434757b5f5ae3173511855cf86106b2645c",
    ),
    (
        Builtin::TextToNat,
        TextNative::TextToNat,
        "4a58422c99a9538f9ab15b4256fe5784a7e1bb099413cb74f48f481c9342daa4",
    ),
    (
        Builtin::TextRepeat,
        TextNative::TextRepeat,
        "70adc422f4e33296a562a08dff9922791b5914f923d204ed22f0218e734f6d67",
    ),
    (
        Builtin::TextGet,
        TextNative::TextGet,
        "1494d56b166b3df3fd78f01a337239ce692639a25116404935359f773a498ed2",
    ),
    (
        Builtin::TextGetOr,
        TextNative::TextGetOr,
        "26752dd8c4323ce8a26106f320eed8fb110173944f08c1117acda07ed8085af2",
    ),
    (
        Builtin::TextGetLt,
        TextNative::TextGetLt,
        "1b0786f4fb2875de22b831e9f7efdfeec19532df681abfb3adb634bb90b7e4e8",
    ),
    (
        Builtin::TextSlice,
        TextNative::TextSlice,
        "aa8bda6b263615bf8eea69d3d7bc3b964e382e4185c004316db169438fa87540",
    ),
    (
        Builtin::TextJoinWith,
        TextNative::TextJoinWith,
        "6681d64f315b56364c3a90f78824c2f97fe462574b7d8e8144ebfd6be3a4e097",
    ),
];

/// Whether a native applies to the program's definition of that name.
pub struct NativeBinding<N> {
    pub name: &'static str,
    pub native: N,
    /// The definition, if there is one.
    pub id: Option<DefId>,
    /// Its content hash, in hex.
    pub hash: Option<String>,
    /// Whether it's the definition the native was written for.
    pub bound: bool,
}

pub type TextBinding = NativeBinding<TextNative>;

/// Matches each native in `table` with the definition it replaces, by
/// content hash.
fn bind_natives<N: Copy>(
    g: &Ev,
    table: &[(Builtin, N, &str)],
) -> Result<Vec<NativeBinding<N>>, ResourceError> {
    let _op = g
        .machine
        .budget
        .operation(Limits::stack_only(Limits::default().stack));
    table
        .iter()
        .map(|&(builtin, native, expected)| {
            // Natives are mostly library built-ins, whose file may not have
            // loaded: then the program has no such definition to replace.
            let id = g.env.registry().loaded_def(builtin);
            let hash = match id {
                Some(id) => def_hash(g, id)?.map(|h| h.hex()),
                None => None,
            };
            Ok(NativeBinding {
                name: builtin.name(),
                native,
                id,
                bound: hash.as_deref() == Some(expected),
                hash,
            })
        })
        .collect()
}

/// Matches each text native with the definition it replaces, by content hash.
pub fn bind_text_natives(g: &Ev) -> Result<Vec<TextBinding>, ResourceError> {
    bind_natives(g, TEXT_NATIVES)
}

/// The content hash (DESIGN.md §11) of the prelude's `Int`, which the
/// `bigint` representation was written for. It covers the constructors,
/// their order, names and fields, and `Nat`. The representation is one
/// contract with its constructors' and matching's JS, the boundary codec,
/// the `.d.ts` type and every integer native, so all of those apply exactly
/// when this matches; otherwise `Int` is compiled as the ordinary data type
/// it is, with the ordinary codec (docs/proposals/integers.md, "Two separate
/// fallbacks"). A test fails until the representation has been checked
/// against a changed `Int` and this updated.
const INT_DATA_HASH: &str = "428aec701d06adbd62795fdbc01b7976c1beac83cdcb385d8d4eaebd14ce4b30";

/// The content hash (DESIGN.md §11) of the prelude's `Nat`, which the
/// `bigint` representation was written for. It covers the constructors,
/// their order, names and fields. The representation is one contract with
/// its constructors' and matching's JS, the boundary codec and the native
/// number operations, so all of those apply exactly when this matches;
/// otherwise `Nat` is compiled as the ordinary data type it is, with the
/// ordinary codec and its operations from their definitions. A test fails
/// until the representation has been checked against a changed `Nat` and
/// this updated.
pub const NAT_DATA_HASH: &str = "281ae0d5e9e49941a6eddd8b4d6b3f3f38a80ea3f95f9692e66096aae10040f5";

/// The content hash (DESIGN.md §11) of the prelude's `Text`, which the JS
/// string representation was written for. It covers its constructor, its
/// name and field, and `List` and `Char`. The representation is one contract
/// with its constructors' and matching's JS, the boundary codec, the `.d.ts`
/// type and every text native, so all of those apply exactly when this
/// matches; otherwise `Text` is compiled as the ordinary data type it is,
/// with the ordinary codec (docs/proposals/compact-text.md, option A), and
/// `run --js`, which requires it, refuses. A test fails until the
/// representation has been checked against a changed `Text` and this
/// updated.
pub const TEXT_DATA_HASH: &str = "6ef35ae8fd60047c2bd97ae3fb36e41fabbd60db16bedb2b8c88067372cc65e5";

/// Whether the `bigint` representation applies to the program's `Int`, and
/// which integer natives apply to its definitions.
pub struct IntBinding {
    /// The prelude's `Int`, if there is one.
    pub data: Option<DataId>,
    /// Its content hash, in hex.
    pub hash: Option<String>,
    /// Whether it's the data type the representation was written for.
    pub bound: bool,
    /// Each native, whether or not the representation applies: a native is
    /// used only if both its definition and the representation are bound.
    pub natives: Vec<NativeBinding<IntNative>>,
}

/// Matches the `bigint` representation with the prelude's `Int`, and each
/// integer native with the definition it replaces, by content hash.
pub fn bind_int(g: &Ev) -> Result<IntBinding, ResourceError> {
    let _op = g
        .machine
        .budget
        .operation(Limits::stack_only(Limits::default().stack));
    let data = g.env.registry().data(Builtin::Int);
    let hash = match data {
        Some(d) => data_hash(g, d)?.map(|h| h.hex()),
        None => None,
    };
    Ok(IntBinding {
        data,
        bound: hash.as_deref() == Some(INT_DATA_HASH),
        hash,
        natives: bind_natives(g, INT_NATIVES)?,
    })
}

/// The prelude's `Int`, if the `bigint` representation applies to it
/// ([`bind_int`]). Hashing a checked data type with two constructors of one
/// field each takes a few stack frames, and the hash is remembered.
pub fn int_data(g: &Ev) -> Option<DataId> {
    let d = g.env.registry().data(Builtin::Int)?;
    let _op = g
        .machine
        .budget
        .operation(Limits::stack_only(Limits::default().stack));
    let hash = data_hash(g, d).expect("internal error: hashing `Int` ran out of resources")?;
    (hash.hex() == INT_DATA_HASH).then_some(d)
}

/// The prelude's `Nat`, if the `bigint` representation applies to it
/// ([`NAT_DATA_HASH`]). Hashing a checked data type takes a few stack frames,
/// and the hash is remembered.
pub fn nat_data(g: &Ev) -> Option<DataId> {
    let d = g.env.registry().data(Builtin::Nat)?;
    let _op = g
        .machine
        .budget
        .operation(Limits::stack_only(Limits::default().stack));
    let hash = data_hash(g, d).expect("internal error: hashing `Nat` ran out of resources")?;
    (hash.hex() == NAT_DATA_HASH).then_some(d)
}

/// The prelude's `Text`, if the JS string representation applies to it
/// ([`TEXT_DATA_HASH`]). Hashing a checked data type takes a few stack
/// frames, and the hash is remembered.
pub fn text_data(g: &Ev) -> Option<DataId> {
    let d = g.env.registry().data(Builtin::Text)?;
    let _op = g
        .machine
        .budget
        .operation(Limits::stack_only(Limits::default().stack));
    let hash = data_hash(g, d).expect("internal error: hashing `Text` ran out of resources")?;
    (hash.hex() == TEXT_DATA_HASH).then_some(d)
}

/// The content hash of the library's `SafeNat` (std/Int/Safe.sw), which the
/// JS `number` codec was written for. It covers the field names and types
/// and the bound in the proof field, so the codec's range check and the type
/// agree exactly when this matches; otherwise `SafeNat` is an ordinary record
/// at the boundary (with a `bigint` field). A test fails until the codec has
/// been checked against a changed `SafeNat` and this updated.
pub const SAFE_NAT_HASH: &str = "85a218ab4335f853f23a5970eef0042ad79b979333b57c13b1400ef39bd29bd5";

/// The content hash of the library's `SafeInt`, as [`SAFE_NAT_HASH`].
pub const SAFE_INT_HASH: &str = "f83abb645b0b44d517077c186e28726771d9394db53853820765ca4f4962708a";

/// The library's `SafeNat`, if its file is loaded and the `number` codec
/// applies to it ([`SAFE_NAT_HASH`]).
pub fn safe_nat_data(g: &Ev) -> Option<DataId> {
    let d = g.env.registry().loaded_data(Builtin::SafeNat)?;
    let _op = g
        .machine
        .budget
        .operation(Limits::stack_only(Limits::default().stack));
    let hash = data_hash(g, d).expect("internal error: hashing `SafeNat` ran out of resources")?;
    (hash.hex() == SAFE_NAT_HASH).then_some(d)
}

/// The library's `SafeInt`, if its file is loaded and the `number` codec
/// applies to it ([`SAFE_INT_HASH`]).
pub fn safe_int_data(g: &Ev) -> Option<DataId> {
    let d = g.env.registry().loaded_data(Builtin::SafeInt)?;
    let _op = g
        .machine
        .budget
        .operation(Limits::stack_only(Limits::default().stack));
    let hash = data_hash(g, d).expect("internal error: hashing `SafeInt` ran out of resources")?;
    (hash.hex() == SAFE_INT_HASH).then_some(d)
}

/// A prelude integer operation with a native implementation, where an `Int`
/// is a native number (in JS a `bigint`, with the backend's
/// `Options::native_int`). Like the
/// number and text natives, these are trusted, and tested against the
/// definitions they replace (`crates/cli/tests/extraction/extract.rs`). A division's
/// proof that the divisor isn't zero is erased, but it exists (or an
/// export's precondition check has just established it), so none of these
/// divides by zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IntNative {
    NatToInt,
    IntNeg,
    IntAdd,
    IntSub,
    IntMul,
    IntDiv,
    IntMod,
    IntTDiv,
    IntTMod,
    IntFDiv,
    IntFMod,
    IntModNat,
    DecEqInt,
    IntLeq,
    IntLess,
    IntCompare,
    IntNatAbs,
    IntAbs,
    IntToNat,
    IntToNatChecked,
    IntSign,
    IntToText,
    TextToInt,
}

impl IntNative {
    /// Whether it also assumes that a `Text` is a native string.
    pub fn uses_text(self) -> bool {
        matches!(self, IntNative::IntToText | IntNative::TextToInt)
    }
}

/// Each integer native, the prelude definition it replaces, and that
/// definition's content hash, as for [`TEXT_NATIVES`].
const INT_NATIVES: &[(Builtin, IntNative, &str)] = &[
    (
        Builtin::NatToInt,
        IntNative::NatToInt,
        "6e9973e4558cd61d9f97a8a168d3c7c644ee38be27a43c1eb32cc4b60338cb98",
    ),
    (
        Builtin::IntNeg,
        IntNative::IntNeg,
        "347cfafd037525c1413df9f8db0642268050cebc4d5f9b45bb402e53f4c828cd",
    ),
    (
        Builtin::IntAdd,
        IntNative::IntAdd,
        "8e3611484f01b9db8555c2ad9d374082dabdda2863f293adbf109a7dc248eb7f",
    ),
    (
        Builtin::IntSub,
        IntNative::IntSub,
        "5f86c2911011a929b23204a693c68c066b16c39839417876e6e53f96ee9b66f9",
    ),
    (
        Builtin::IntMul,
        IntNative::IntMul,
        "62c9c6f96f3e064a133a3d3c51deface622fde015c6eef3a4a9cff45a5d71e71",
    ),
    (
        Builtin::IntDiv,
        IntNative::IntDiv,
        "4ca08f568e7446cbd914942d9506f0ce13201e32eae270f0a65abfae040e2f97",
    ),
    (
        Builtin::IntMod,
        IntNative::IntMod,
        "a7c50c3c72bd16a6a4b4e69b2da0699b4d5bdfc2407c84dbf238c541d6c69b18",
    ),
    (
        Builtin::IntTDiv,
        IntNative::IntTDiv,
        "52db60c4f09b0da44a2f328f587e3895e5784e9d0786aa577342803e61fd0101",
    ),
    (
        Builtin::IntTMod,
        IntNative::IntTMod,
        "d4a4b79f52653e3658ea39c93da6e368d8bacea46b841873615f94afc3827758",
    ),
    (
        Builtin::IntFDiv,
        IntNative::IntFDiv,
        "85659c0fb0e8d5fa549d4e61eae05ce32564cd2d3258cbf0018397d3d8792e65",
    ),
    (
        Builtin::IntFMod,
        IntNative::IntFMod,
        "ae8240304ae2a2199043fb241344a698988f8ab2d4965d0aa2527aec0b7e62a5",
    ),
    (
        Builtin::IntModNat,
        IntNative::IntModNat,
        "020c47367b21ab954fe1b4d21089307f262248fefa0ec67ce37d39a24262dc16",
    ),
    (
        Builtin::DecEqInt,
        IntNative::DecEqInt,
        "929955cde3b3947459166f2d0c71d8c7a01ec8bb820e21ffc64e297babee3e2b",
    ),
    (
        Builtin::IntLeq,
        IntNative::IntLeq,
        "1076606963454e39dc191da34bbe1321ba54284d5597a50451af3b9c10ebcac6",
    ),
    (
        Builtin::IntLess,
        IntNative::IntLess,
        "206176cbbaa05dc2f9486d7e52c86aedf381cbd28945f337f26e73928221763b",
    ),
    (
        Builtin::IntCompare,
        IntNative::IntCompare,
        "ef69f80765a9b9cca880a9c260b0c82b3521fde01f4cacdcea76eeca685f7212",
    ),
    (
        Builtin::IntNatAbs,
        IntNative::IntNatAbs,
        "ba7abe1722616144bdd8c853b8857234cde73e16cb804dfaa9a0338bbdd6c50a",
    ),
    (
        Builtin::IntAbs,
        IntNative::IntAbs,
        "9c9c66ca4fbfca3668de18a91351c4cea27ae57b6ebaa13c4111d33ec857efb0",
    ),
    (
        Builtin::IntToNat,
        IntNative::IntToNat,
        "d0f20cf7ee0670bdf8d81e3d82f871e7c3ea860c70494bc39158cd5ca213dfe7",
    ),
    (
        Builtin::IntToNatChecked,
        IntNative::IntToNatChecked,
        "c547e9888ac69af472db81dd6d5d8ad4c37eb090e69144d1c0c72eff07e8634c",
    ),
    (
        Builtin::IntSign,
        IntNative::IntSign,
        "a4532fc4f0fcf19b83dea6cda7a6a42c58e90621c6da5f646036d1224ccaf65e",
    ),
    (
        Builtin::IntToText,
        IntNative::IntToText,
        "502e9eee9f2cadbdc3ad81bc1d948cbe300f1a706f69670ae51d09192d7ede9b",
    ),
    (
        Builtin::TextToInt,
        IntNative::TextToInt,
        "594cbb6e0498e4d98266a52924ddbf7f36e05565e14f4d2fa5ca835d1e7bb109",
    ),
];

/// A `Float` operation with a native implementation, where a `Float` is a
/// native double (a Rust `f64`, a JS `number`; docs/proposals/float.md
/// §3.5). The primitives (`add`, `round`, `ofInt`, …) have no definition,
/// and the kernel computes them the same way (`stitchwort_core::float`),
/// except `toText`, which only the runtimes compute; `neg`, `abs`, `isNaN`,
/// `isFinite`, `decEq`, `ieeeLt`, `ieeeLe` and `toInt` are the definitions
/// the kernel has natives for, bound there by content hash; `ieeeEq` and
/// `compare` are bound here ([`FLOAT_NATIVES`]). `FromBits` and `Bits` are the record's constructor
/// and its `bits` field, through the canonical bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FloatPrim {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Floor,
    Ceil,
    Trunc,
    Round,
    Sqrt,
    OfInt,
    OfNat,
    /// JS's `String(x)`: the runtimes' own `Float.toText`, which the kernel
    /// doesn't compute.
    ToText,
    Neg,
    Abs,
    IsNaN,
    IsFinite,
    DecEq,
    IeeeEq,
    IeeeLt,
    IeeeLe,
    ToInt,
    /// The total order (`Float.compare`).
    Compare,
    /// The total order's `<=` and `<` (`Float.leq`, `Float.less`).
    Leq,
    Less,
    /// `{ bits = b, valid = _ }`: the double with bits `b`, which the
    /// record's proof says is a valid pattern.
    FromBits,
    /// `x.bits`: the double's bits, the NaN canonical.
    Bits,
}

impl FloatPrim {
    pub fn arity(self) -> u32 {
        match self {
            FloatPrim::Add
            | FloatPrim::Sub
            | FloatPrim::Mul
            | FloatPrim::Div
            | FloatPrim::Rem
            | FloatPrim::DecEq
            | FloatPrim::IeeeEq
            | FloatPrim::IeeeLt
            | FloatPrim::IeeeLe
            | FloatPrim::Compare
            | FloatPrim::Leq
            | FloatPrim::Less => 2,
            _ => 1,
        }
    }
}

/// The `Float` definitions with natives in the runtimes only, as for
/// [`TEXT_NATIVES`].
const FLOAT_NATIVES: &[(Builtin, FloatPrim, &str)] = &[
    (
        Builtin::FloatIeeeEq,
        FloatPrim::IeeeEq,
        "6a3570208df3d0e9f57218bc99e683ccfffc3fc1e6912d063b9073a0d980c8d1",
    ),
    (
        Builtin::FloatCompare,
        FloatPrim::Compare,
        "c740d4004978dba3b37fe8fd6ff190347137680809519e8d993301e4b5c18d27",
    ),
    (
        Builtin::FloatLeq,
        FloatPrim::Leq,
        "7687187777e2ed58f2858a7cd6770ced92ef87b9eb877ae6c3104a55af558fd0",
    ),
    (
        Builtin::FloatLess,
        FloatPrim::Less,
        "767cca38241182c31b60695919b8e178f29cf63f1e421f2c000e7d084f8da5dc",
    ),
];

/// Matches each runtime-only float native with the definition it replaces,
/// by content hash.
pub fn bind_float_natives(g: &Ev) -> Result<Vec<NativeBinding<FloatPrim>>, ResourceError> {
    bind_natives(g, FLOAT_NATIVES)
}

/// A `Fin` conversion that is the identity in the fast runtimes, where a
/// `Fin` is stored as the `Nat` it counts up to
/// ([`crate::erasure::nat_shape`]; docs/proposals/nat-shaped-types.md,
/// stage 2). Each runs as a function returning its number argument, which
/// the simplifier inlines at a direct call, so it costs no steps there and
/// one frame when called as a closure, instead of one frame per `FSucc`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FinNative {
    /// `Fin.toNat i` is `i`.
    ToNat,
    /// `Fin.ofNatLt n i lt` is `i`: the bound is the erased proof's job.
    OfNatLt,
}

impl FinNative {
    /// Which of the definition's parameters (counting erased ones) is the
    /// number it returns: `i` in both `Fin.toNat [n] i` and
    /// `Fin.ofNatLt n i lt`.
    pub fn number_param(self) -> usize {
        match self {
            FinNative::ToNat | FinNative::OfNatLt => 1,
        }
    }
}

/// The `Fin` conversions with identity natives, as for [`TEXT_NATIVES`].
/// A definition's content hash covers `Fin` too, so a changed `Fin` unbinds
/// them as well as a changed definition.
const FIN_NATIVES: &[(Builtin, FinNative, &str)] = &[
    (
        Builtin::FinToNat,
        FinNative::ToNat,
        "106c7ba8a8ebfe6ef8cdd02c2b90caf68efb1c3e47ae2a0c0df35f8b11d0350c",
    ),
    (
        Builtin::FinOfNatLt,
        FinNative::OfNatLt,
        "af90caf3f6c80d2809bc5d84a2522cb3d3fd269930cc163da5ad9117490e84d6",
    ),
];

/// Matches each `Fin` native with the definition it replaces, by content
/// hash.
pub fn bind_fin_natives(g: &Ev) -> Result<Vec<NativeBinding<FinNative>>, ResourceError> {
    bind_natives(g, FIN_NATIVES)
}

/// The `Fin` natives that apply: those bound by hash, and only while `Fin`
/// is stored as a number. It isn't while rebuilds are checked
/// ([`crate::erasure::check_rebuilds`]), and an identity native given a
/// cell would return the cell.
pub fn fin_natives(g: &Ev) -> Result<HashMap<DefId, FinNative>, ResourceError> {
    let numbers = g
        .env
        .registry()
        .loaded_data(Builtin::Fin)
        .is_some_and(|d| crate::erasure::nat_shape(g, d).is_some());
    if !numbers {
        return Ok(HashMap::default());
    }
    Ok(bind_fin_natives(g)?
        .into_iter()
        .filter(|b| b.bound)
        .filter_map(|b| Some((b.id?, b.native)))
        .collect())
}

/// The library's `Float`, if its file is loaded and it is the declaration
/// the native double was written for: the kernel binds it only then, by
/// content hash (its pin in `stitchwort_core::pins`).
pub fn float_data(g: &Ev) -> Option<DataId> {
    g.env.builtins().float.data
}

/// Which native representations and operations apply to a program: the
/// prelude's `Nat`, `Int` and `Text` (each only if it's the declaration its
/// representation was written for), and the operations bound to their
/// definitions. The switches say whether a backend wants native text and
/// integers at all (the JS backend turns them off for differential tests).
/// Besides these, the fast runtime stores a type shaped like `Nat` (`Fin`,
/// say) as a `Nat` by its shape alone ([`crate::erasure::nat_shape`]), and a
/// record with one stored field as that field (D866).
pub struct Representation {
    /// The prelude's `Nat`, if a number is native.
    pub nat: Option<DataId>,
    /// The prelude's `Text`, if a text is a native string.
    pub text: Option<DataId>,
    /// The prelude's text operations with native implementations, and which.
    pub text_natives: HashMap<DefId, TextNative>,
    /// The prelude's `Int`, if an integer is a native number.
    pub int: Option<DataId>,
    /// The prelude's integer operations with native implementations, and
    /// which.
    pub int_natives: HashMap<DefId, IntNative>,
    /// The library's `Float`, if it is loaded: a `Float` is then a native
    /// double. (It has no fallback representation: the kernel accepts only
    /// the declaration it was written for.)
    pub float: Option<DataId>,
    /// The `Float` operations with native implementations, and which.
    pub float_natives: HashMap<DefId, FloatPrim>,
}

impl Representation {
    /// What applies, with native text and integers wanted or not.
    pub fn new(
        g: &Ev,
        native_text: bool,
        native_int: bool,
    ) -> Result<Representation, ResourceError> {
        let text = text_data(g).filter(|_| native_text);
        let text_natives = if text.is_some() {
            bind_text_natives(g)?
                .into_iter()
                .filter(|b| b.bound)
                .filter_map(|b| Some((b.id?, b.native)))
                .collect()
        } else {
            HashMap::default()
        };
        // The natives assume the native representation, so they're used
        // only with it, and it only for the `Int` it was written for.
        let int = int_data(g).filter(|_| native_int);
        let int_natives = if int.is_some() {
            bind_int(g)?
                .natives
                .into_iter()
                .filter(|b| b.bound && (text.is_some() || !b.native.uses_text()))
                .filter_map(|b| Some((b.id?, b.native)))
                .collect()
        } else {
            HashMap::default()
        };
        let float = float_data(g);
        let mut float_natives = HashMap::default();
        if float.is_some() {
            use stitchwort_core::float::{FloatNative, FloatOp};
            for id in (0..g.env.defs().len()).map(DefId) {
                let prim = match (
                    g.env.builtins().float_primitive(id),
                    g.env.builtins().float_native(id),
                ) {
                    (_, Some(FloatNative::Add)) => FloatPrim::Add,
                    (_, Some(FloatNative::Sub)) => FloatPrim::Sub,
                    (_, Some(FloatNative::Mul)) => FloatPrim::Mul,
                    (_, Some(FloatNative::Div)) => FloatPrim::Div,
                    (_, Some(FloatNative::Rem)) => FloatPrim::Rem,
                    (_, Some(FloatNative::Floor)) => FloatPrim::Floor,
                    (_, Some(FloatNative::Ceil)) => FloatPrim::Ceil,
                    (_, Some(FloatNative::Trunc)) => FloatPrim::Trunc,
                    (_, Some(FloatNative::Round)) => FloatPrim::Round,
                    (_, Some(FloatNative::Sqrt)) => FloatPrim::Sqrt,
                    (_, Some(FloatNative::OfInt)) => FloatPrim::OfInt,
                    (_, Some(FloatNative::OfNat)) => FloatPrim::OfNat,
                    (Some(FloatOp::ToText), _) => FloatPrim::ToText,
                    (_, Some(FloatNative::Neg)) => FloatPrim::Neg,
                    (_, Some(FloatNative::Abs)) => FloatPrim::Abs,
                    (_, Some(FloatNative::IsNaN)) => FloatPrim::IsNaN,
                    (_, Some(FloatNative::DecEq)) => FloatPrim::DecEq,
                    (_, Some(FloatNative::IsFinite)) => FloatPrim::IsFinite,
                    (_, Some(FloatNative::IeeeLt)) => FloatPrim::IeeeLt,
                    (_, Some(FloatNative::IeeeLe)) => FloatPrim::IeeeLe,
                    (_, Some(FloatNative::ToInt)) => FloatPrim::ToInt,
                    _ => continue,
                };
                float_natives.insert(id, prim);
            }
            for b in bind_float_natives(g)? {
                if let (true, Some(id)) = (b.bound, b.id) {
                    float_natives.insert(id, b.native);
                }
            }
        }
        Ok(Representation {
            nat: nat_data(g),
            text,
            text_natives,
            int,
            int_natives,
            float,
            float_natives,
        })
    }

    /// Which kernel-native implementation applies to `id`, if any: the
    /// number natives assume the native representation, so they apply only
    /// with it ([`nat_data`]).
    pub fn kernel_native(&self, g: &Ev, id: DefId) -> Option<native::Native> {
        self.nat.and(g.env.builtins().native(id))
    }

    /// Whether `id` has a native implementation of any kind.
    pub fn is_native(&self, g: &Ev, id: DefId) -> bool {
        self.kernel_native(g, id).is_some()
            || self.text_natives.contains_key(&id)
            || self.int_natives.contains_key(&id)
            || self.float_natives.contains_key(&id)
    }
}

/// An `Array` operation with a native implementation, where an array is one
/// buffer of values (`Value::Array`; docs/proposals/arrays.md §4.2). Like the
/// other natives these are trusted, and each computes what the definition it
/// replaces computes on the array's list: out of range, `get` is `None`,
/// `getOr` the fallback, and `set` leaves the array as it was. `FromList`
/// and `ToList` are the record's constructor and its `toList` field.
///
/// `Set`, `Push` and `Pop` take the array they change by value
/// ([`ArrayNative::consumes`]): when that was its last reference they change
/// the buffer in place, and otherwise copy it first, which the copy counter
/// counts (`crate::prims::array_copies`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArrayNative {
    FromList,
    ToList,
    Size,
    Get,
    GetOr,
    GetLt,
    Set,
    Push,
    Pop,
    Replicate,
    /// `%ArrayInside(array, i)`: whether `i` is an index of `array`, as a
    /// `Bool`. No definition is bound to it: `crate::array_matches` makes it.
    Inside,
    /// `%ArrayCopy(array)`: a new buffer with the same elements, for
    /// `FromList` of `ToList` (`crate::opt`).
    Copy,
}

impl ArrayNative {
    pub const ALL: [ArrayNative; 12] = [
        ArrayNative::FromList,
        ArrayNative::ToList,
        ArrayNative::Size,
        ArrayNative::Get,
        ArrayNative::GetOr,
        ArrayNative::GetLt,
        ArrayNative::Set,
        ArrayNative::Push,
        ArrayNative::Pop,
        ArrayNative::Replicate,
        ArrayNative::Inside,
        ArrayNative::Copy,
    ];

    /// How many runtime arguments it takes (`getLt`'s proof is erased).
    pub fn arity(self) -> u32 {
        match self {
            ArrayNative::FromList
            | ArrayNative::ToList
            | ArrayNative::Size
            | ArrayNative::Pop
            | ArrayNative::Copy => 1,
            ArrayNative::Get
            | ArrayNative::GetLt
            | ArrayNative::Push
            | ArrayNative::Replicate
            | ArrayNative::Inside => 2,
            ArrayNative::GetOr | ArrayNative::Set => 3,
        }
    }

    /// Whether it takes its first argument, the array, by value: the
    /// operations that change it.
    pub fn consumes(self) -> bool {
        matches!(
            self,
            ArrayNative::Set | ArrayNative::Push | ArrayNative::Pop
        )
    }
}

/// Each array native with a definition, the definition it replaces, and that
/// definition's content hash, as for [`TEXT_NATIVES`]. Unlike the text
/// natives they bind all or nothing ([`ArrayBinding::refusal`]): a lost
/// array native would turn an O(1) operation into an O(n) one through the
/// list, which is a hang rather than a slowdown (SW-1582).
const ARRAY_NATIVES: &[(Builtin, ArrayNative, &str)] = &[
    (
        Builtin::ArraySize,
        ArrayNative::Size,
        "3c39c99c9c13625e7958636ac8f2846c7d3602b3dbd12e6e8e5d7e52e103fb94",
    ),
    (
        Builtin::ArrayGet,
        ArrayNative::Get,
        "6b41677bb704884e48b9153595a88244908327ac613cf35208a76e34763fa144",
    ),
    (
        Builtin::ArrayGetOr,
        ArrayNative::GetOr,
        "a1655db7071885d0fb8053272beab0809f178440ee96eff1c45e81611a39e630",
    ),
    (
        Builtin::ArrayGetLt,
        ArrayNative::GetLt,
        "9c1d4163b10e7c3e42e929607226362dd62e220b2cab7ff77fbf32eaaed71fef",
    ),
    (
        Builtin::ArraySet,
        ArrayNative::Set,
        "e3dc7603de1f7138400aa975330e9199a9ad73bd4c89499e5006d9b4b3ad821f",
    ),
    (
        Builtin::ArrayPush,
        ArrayNative::Push,
        "349967d17cfeca33d41dcafa57656c7721c395193224de9b71c5df74ac3455de",
    ),
    (
        Builtin::ArrayPop,
        ArrayNative::Pop,
        "f276faee627c6281c0a8eb3075a2cab912fb6a6f830da35f828a2d1c2bfbf74d",
    ),
    (
        Builtin::ArrayReplicate,
        ArrayNative::Replicate,
        "0be1b473fe95e3410fe7cb0cdf238c8e79f12107cb42d968ba308fde2c7163f5",
    ),
];

/// A `Bytes` operation with a native implementation, where a `Bytes` is a
/// piece of a shared buffer (`Value::Bytes`; docs/proposals/http.md §1).
/// Like the other natives these are trusted, and each computes what the
/// definition it replaces computes on the list of bytes
/// (`crates/cli/tests/running/bytes.rs` runs both on every runner).
/// `FromList` and `ToList` are the record's constructor and its `toList`
/// field; a `Byte` is stored as its number (a record of one run-time
/// field).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BytesNative {
    FromList,
    ToList,
    Length,
    Get,
    Take,
    Drop,
    Slice,
    Uncons,
    Append,
    Concat,
    StartsWith,
    Find,
    DecEq,
    /// `Text.utf8`.
    Utf8,
    /// `Bytes.toText`: strict UTF-8.
    ToText,
    /// `Bytes.toTextLossy`: U+FFFD for each maximal ill-formed part.
    ToTextLossy,
    /// `Crypto.sha256` (FIPS 180-4), by the `sha2` crate
    /// ([`crate::crypto`], where the trusted code is listed).
    Sha256,
    /// `Crypto.hmacSha256` (RFC 2104), by the `hmac` crate.
    HmacSha256,
    /// `Crypto.pbkdf2HmacSha256` (RFC 8018 §5.2, one block), a loop over
    /// the `hmac` crate.
    Pbkdf2HmacSha256,
    /// `Crypto.sameBytes`: `==`, in time that depends only on the lengths,
    /// by the `subtle` crate.
    SameBytes,
    /// `Crypto.xor`: byte by byte, as long as the shorter, with no branch
    /// on a byte.
    Xor,
}

impl BytesNative {
    pub const ALL: [BytesNative; 21] = [
        BytesNative::FromList,
        BytesNative::ToList,
        BytesNative::Length,
        BytesNative::Get,
        BytesNative::Take,
        BytesNative::Drop,
        BytesNative::Slice,
        BytesNative::Uncons,
        BytesNative::Append,
        BytesNative::Concat,
        BytesNative::StartsWith,
        BytesNative::Find,
        BytesNative::DecEq,
        BytesNative::Utf8,
        BytesNative::ToText,
        BytesNative::ToTextLossy,
        BytesNative::Sha256,
        BytesNative::HmacSha256,
        BytesNative::Pbkdf2HmacSha256,
        BytesNative::SameBytes,
        BytesNative::Xor,
    ];

    /// How many runtime arguments it takes.
    pub fn arity(self) -> u32 {
        match self {
            BytesNative::FromList
            | BytesNative::ToList
            | BytesNative::Length
            | BytesNative::Uncons
            | BytesNative::Concat
            | BytesNative::Utf8
            | BytesNative::ToText
            | BytesNative::ToTextLossy
            | BytesNative::Sha256 => 1,
            BytesNative::Get
            | BytesNative::Take
            | BytesNative::Drop
            | BytesNative::Append
            | BytesNative::StartsWith
            | BytesNative::DecEq
            | BytesNative::HmacSha256
            | BytesNative::SameBytes
            | BytesNative::Xor => 2,
            BytesNative::Slice | BytesNative::Find | BytesNative::Pbkdf2HmacSha256 => 3,
        }
    }
}

/// Each bytes native with a definition, the definition it replaces, and
/// that definition's content hash, as for [`TEXT_NATIVES`]: one whose
/// definition has changed runs as written, through the list.
const BYTES_NATIVES: &[(Builtin, BytesNative, &str)] = &[
    (
        Builtin::BytesLength,
        BytesNative::Length,
        "f03d63f3bcc2e33db32ea6a8748d79effd168f7a734364382c0c1f83d53471ce",
    ),
    (
        Builtin::BytesGet,
        BytesNative::Get,
        "ade0136f906f8dde3e9543197452435194bc42eac793f96cdd4f5d68cd7ef7ef",
    ),
    (
        Builtin::BytesTake,
        BytesNative::Take,
        "88e805c1c1f33839f27872f7517f0b40354f1ea887ec10c1996d4b01de532c48",
    ),
    (
        Builtin::BytesDrop,
        BytesNative::Drop,
        "ea451b9531bd5f8929ae3503f6c27ba040cbe56a4901a7eace241481d6bea023",
    ),
    (
        Builtin::BytesSlice,
        BytesNative::Slice,
        "ef4a63c8b4eaff6d458236a717b1396c7e8c18d6cabea2fc67a43bd7a63fec39",
    ),
    (
        Builtin::BytesUncons,
        BytesNative::Uncons,
        "54f7de10257ce41e6eab2b7c036700dfa6d92e91e8502c68b2bf2d0b506a7e1f",
    ),
    (
        Builtin::BytesAppend,
        BytesNative::Append,
        "a94ccd45aa32bc535a4346dc36e9b8fc4780e7cd12fc8222bc8e45a8eb12dd9d",
    ),
    (
        Builtin::BytesConcat,
        BytesNative::Concat,
        "8741a8a99f5b89045ee74fcb100c7dd46bea690c880a6c7de9cb9cd6302b051c",
    ),
    (
        Builtin::BytesStartsWith,
        BytesNative::StartsWith,
        "a7e32ac2a67a66fa5f0acc005bd3962d3445e409a71d83b0cb6e56c2a0056428",
    ),
    (
        Builtin::BytesFind,
        BytesNative::Find,
        "6c60f43b329da00e1e1f437c233ef5f49c5e39d9f6d461b255edfad46e4d7da5",
    ),
    (
        Builtin::BytesDecEq,
        BytesNative::DecEq,
        "3b56c5cb5d620376c657cce35b5a0a02f1ab96c8aaeb4295cc1099eb9266b624",
    ),
    (
        Builtin::TextUtf8,
        BytesNative::Utf8,
        "2b4eeb6b1a6f5126281509d22449b2c97cbc6fc4a7f1b73628e8b381dff58ee3",
    ),
    (
        Builtin::BytesToText,
        BytesNative::ToText,
        "50469b6b9156e9fd1afcab39a632804e7d1a0f74d2a3e5b70cdceeb4b330d22a",
    ),
    (
        Builtin::BytesToTextLossy,
        BytesNative::ToTextLossy,
        "8fa501632345a0faed659f359b0835a851a6393ed209f17a8690dc43fef64228",
    ),
    (
        Builtin::CryptoSha256,
        BytesNative::Sha256,
        "cd91014f05aefc3c3fac719be6a49587e24d19449f10b3f880e680cea743184e",
    ),
    (
        Builtin::CryptoHmacSha256,
        BytesNative::HmacSha256,
        "8a0b83fbb24288ebc450c404395b82ab7ee49c3596f16037de759021e262175d",
    ),
    (
        Builtin::CryptoPbkdf2HmacSha256,
        BytesNative::Pbkdf2HmacSha256,
        "a315d49dc4f2b7c90bd938c7105ef0fbc0cf12e458e988fc6a0ee4bd8b674546",
    ),
    (
        Builtin::CryptoSameBytes,
        BytesNative::SameBytes,
        "4727f62be1333265b4cd6c2e865f8446e3b79458439b091cc95e3fc3dc9c914a",
    ),
    (
        Builtin::CryptoXor,
        BytesNative::Xor,
        "0f335776fae6cd104e31bf00484099f8f48999a0f7f12147825de8d578b4fef0",
    ),
];

/// The content hash of the library's `Bytes` (std/Bytes/Bytes.sw), which
/// the buffer representation was written for: a record of one field, a
/// `List Byte`, a `Byte` being a record of a `Nat` and a proof that it is
/// under 256 (so the hash covers `Byte` too, and a byte is stored as its
/// number). The representation applies exactly when this matches; otherwise
/// a `Bytes` is the list, and no native applies.
pub const BYTES_DATA_HASH: &str =
    "6e0490071addcf6d7dbe2ba0a21aba9413a7ae5cf3fe15e4e90d859ddcf4c04d";

/// Whether the buffer representation applies to the library's `Bytes`, and
/// to which of its definitions the natives apply.
pub struct BytesBinding {
    /// The library's `Bytes`, if its file is loaded.
    pub data: Option<DataId>,
    /// Its content hash, in hex.
    pub hash: Option<String>,
    /// Whether it's the data type the representation was written for.
    pub bound: bool,
    /// Each native, whether or not the representation applies: a native is
    /// used only if both its definition and the representation are bound.
    pub natives: Vec<NativeBinding<BytesNative>>,
}

impl BytesBinding {
    /// The representation and the natives that apply with it, if the file
    /// is loaded and `Bytes` is the declaration the buffer was written for.
    pub fn applies(&self) -> Option<(DataId, HashMap<DefId, BytesNative>)> {
        let data = self.data.filter(|_| self.bound)?;
        let natives = self
            .natives
            .iter()
            .filter(|b| b.bound)
            .filter_map(|b| Some((b.id?, b.native)))
            .collect();
        Some((data, natives))
    }
}

/// Matches the buffer representation with the library's `Bytes`, and each
/// bytes native with the definition it replaces, by content hash.
pub fn bind_bytes(g: &Ev) -> Result<BytesBinding, ResourceError> {
    let _op = g
        .machine
        .budget
        .operation(Limits::stack_only(Limits::default().stack));
    let data = g.env.registry().loaded_data(Builtin::Bytes);
    let hash = match data {
        Some(d) => data_hash(g, d)?.map(|h| h.hex()),
        None => None,
    };
    Ok(BytesBinding {
        data,
        bound: hash.as_deref() == Some(BYTES_DATA_HASH),
        hash,
        natives: bind_natives(g, BYTES_NATIVES)?,
    })
}

/// The content hash of the library's `Array` (std/Array/Array.sw), which the
/// buffer representation was written for: a record of one field, a `List`.
/// It and every entry of [`ARRAY_NATIVES`] apply together or not at all.
pub const ARRAY_DATA_HASH: &str =
    "d17cac33bd251d71f7d539b50a71d9b4577439afca590cb92b487577f91908c9";

/// Whether the buffer representation applies to the library's `Array`, and
/// to which of its definitions the natives apply.
pub struct ArrayBinding {
    /// The library's `Array`, if its file is loaded.
    pub data: Option<DataId>,
    /// Its content hash, in hex.
    pub hash: Option<String>,
    /// Whether it's the data type the representation was written for.
    pub bound: bool,
    pub natives: Vec<NativeBinding<ArrayNative>>,
}

impl ArrayBinding {
    /// The representation and natives, if the file is loaded and every one
    /// of them is bound.
    pub fn applies(&self) -> Option<(DataId, HashMap<DefId, ArrayNative>)> {
        let data = self.data?;
        if self.refusal().is_some() {
            return None;
        }
        let natives = self
            .natives
            .iter()
            .filter_map(|b| Some((b.id?, b.native)))
            .collect();
        Some((data, natives))
    }

    /// Why a program that loads `Array` can't run, if it can't: the data type
    /// or one of the natives isn't the declaration it was written for. A
    /// program that doesn't load the file is never refused.
    pub fn refusal(&self) -> Option<String> {
        self.data?;
        let mut stale: Vec<String> = Vec::new();
        if !self.bound {
            stale.push(format!(
                "`Array` ({})",
                self.hash.as_deref().unwrap_or("none")
            ));
        }
        for b in &self.natives {
            if !b.bound {
                stale.push(format!(
                    "`{}` ({})",
                    b.name,
                    b.hash.as_deref().unwrap_or("missing")
                ));
            }
        }
        (!stale.is_empty()).then(|| {
            format!(
                "the library's arrays aren't the declarations the runtime's array natives were \
                 written for: {}; check each native against the changed definition, then update \
                 its hash in crates/rt/src/natives.rs",
                stale.join(", ")
            )
        })
    }
}

/// Matches the buffer representation with the library's `Array`, and each
/// array native with the definition it replaces, by content hash.
pub fn bind_array(g: &Ev) -> Result<ArrayBinding, ResourceError> {
    let _op = g
        .machine
        .budget
        .operation(Limits::stack_only(Limits::default().stack));
    let data = g.env.registry().loaded_data(Builtin::Array);
    let hash = match data {
        Some(d) => data_hash(g, d)?.map(|h| h.hex()),
        None => None,
    };
    Ok(ArrayBinding {
        data,
        bound: hash.as_deref() == Some(ARRAY_DATA_HASH),
        hash,
        natives: bind_natives(g, ARRAY_NATIVES)?,
    })
}

/// A library declaration that has a native, or a native representation, and
/// isn't the one it was written for: the native is off.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unbound {
    pub name: &'static str,
    /// Its content hash now, in hex.
    pub hash: String,
}

/// The types with a native representation, each with its pinned hash.
const NATIVE_TYPES: &[(Builtin, &str)] = &[
    (Builtin::Nat, NAT_DATA_HASH),
    (Builtin::Int, INT_DATA_HASH),
    (Builtin::Text, TEXT_DATA_HASH),
    (Builtin::SafeNat, SAFE_NAT_HASH),
    (Builtin::SafeInt, SAFE_INT_HASH),
    (Builtin::Bytes, BYTES_DATA_HASH),
    (Builtin::Array, ARRAY_DATA_HASH),
];

/// Every declaration [`unbound`] looks at, loaded or not, by its library
/// name.
pub fn names() -> Vec<&'static str> {
    fn of<N>(table: &[(Builtin, N, &str)]) -> impl Iterator<Item = &'static str> {
        table.iter().map(|(builtin, ..)| builtin.name())
    }
    (NATIVE_TYPES.iter().map(|(builtin, _)| builtin.name()))
        .chain(of(TEXT_NATIVES))
        .chain(of(INT_NATIVES))
        .chain(of(FLOAT_NATIVES))
        .chain(of(FIN_NATIVES))
        .chain(of(ARRAY_NATIVES))
        .chain(of(BYTES_NATIVES))
        .collect()
}

/// Every loaded library declaration whose native or representation is off
/// because its content hash isn't the pinned one. Empty for the library this
/// was built with (`pinned_hashes` checks it), so a run says nothing.
pub fn unbound(g: &Ev) -> Result<Vec<Unbound>, ResourceError> {
    fn add<N>(out: &mut Vec<Unbound>, bindings: Vec<NativeBinding<N>>) {
        out.extend(bindings.into_iter().filter(|b| !b.bound).filter_map(|b| {
            Some(Unbound {
                name: b.name,
                hash: b.hash?,
            })
        }));
    }
    let mut out = Vec::new();
    {
        let _op = g
            .machine
            .budget
            .operation(Limits::stack_only(Limits::default().stack));
        for &(builtin, pinned) in NATIVE_TYPES {
            let Some(data) = g.env.registry().loaded_data(builtin) else {
                continue;
            };
            if let Some(hash) = data_hash(g, data)?.map(|h| h.hex())
                && hash != pinned
            {
                out.push(Unbound {
                    name: builtin.name(),
                    hash,
                });
            }
        }
    }
    add(&mut out, bind_natives(g, TEXT_NATIVES)?);
    add(&mut out, bind_natives(g, INT_NATIVES)?);
    add(&mut out, bind_natives(g, FLOAT_NATIVES)?);
    add(&mut out, bind_natives(g, FIN_NATIVES)?);
    add(&mut out, bind_natives(g, ARRAY_NATIVES)?);
    add(&mut out, bind_natives(g, BYTES_NATIVES)?);
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn binding(data: bool, bound: bool, native_bound: bool) -> ArrayBinding {
        ArrayBinding {
            data: data.then_some(DataId(0)),
            hash: Some("cafe".into()),
            bound,
            natives: vec![NativeBinding {
                name: "Array.set",
                native: ArrayNative::Set,
                id: Some(DefId(0)),
                hash: Some("beef".into()),
                bound: native_bound,
            }],
        }
    }

    /// All or nothing: one stale native refuses the program, naming it, and
    /// nothing applies; a program that doesn't load `Array` is never refused.
    #[test]
    fn arrays_bind_all_or_nothing() {
        let stale = binding(true, true, false);
        let why = stale.refusal().expect("refused");
        assert!(why.contains("`Array.set` (beef)"), "{why}");
        assert!(stale.applies().is_none());
        assert!(
            binding(true, false, true)
                .refusal()
                .expect("refused")
                .contains("`Array` (cafe)")
        );
        assert!(binding(false, false, false).refusal().is_none());
        let (_, natives) = binding(true, true, true).applies().expect("applies");
        assert_eq!(natives.get(&DefId(0)), Some(&ArrayNative::Set));
    }
}
