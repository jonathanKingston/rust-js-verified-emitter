//! Typed subset of Charon 0.1.336's untagged LLBC JSON.
//! The full AST is version-specific. Only bodies selected for emission are decoded.

use serde::{Deserialize, de::IgnoredAny};
use serde_json::Value;
use std::collections::BTreeMap;

pub type Id = usize;
pub type Generics = BTreeMap<String, Vec<Value>>;

#[derive(Deserialize)]
pub struct Source {
    pub charon_version: String,
    pub translated: Translated,
}

#[derive(Deserialize)]
pub struct Translated {
    #[serde(default)]
    #[allow(dead_code)] // Shared record admission distinguishes absent from empty.
    pub trait_impls: Option<Vec<Value>>,
    pub preset: String,
    pub fun_decls: Vec<Option<Declaration>>,
    pub type_decls: Vec<Option<TypeDeclaration>>,
    pub global_decls: Vec<Option<GlobalDeclaration>>,
    #[serde(default)]
    pub trait_decls: Vec<Option<TraitDeclaration>>,
}

#[derive(Deserialize)]
pub struct TraitDeclaration {
    pub def_id: Id,
    pub item_meta: ItemMeta,
}

#[derive(Deserialize)]
pub struct TraitMethodSource {
    pub trait_ref: TraitReference,
    pub reuses_default: bool,
}

#[derive(Deserialize)]
pub struct TraitReference {
    pub id: Id,
    pub generics: Generics,
}

#[derive(Deserialize)]
pub struct Declaration {
    pub def_id: Id,
    pub item_meta: ItemMeta,
    pub generics: Generics,
    pub signature: Value,
    pub src: Value,
    pub body: Value,
}

#[derive(Deserialize)]
pub struct ItemMeta {
    pub name: Vec<PathPart>,
    pub is_local: bool,
    pub is_extern: bool,
    pub lang_item: Option<String>,
    pub attr_info: Attributes,
}

#[derive(Deserialize)]
#[serde(untagged)]
pub enum PathPart {
    Ident {
        #[serde(rename = "Ident")]
        ident: (String, IgnoredAny),
    },
    Builtin {
        #[serde(rename = "Builtin")]
        builtin: (String, IgnoredAny),
    },
    Other(IgnoredAny),
}

impl PathPart {
    pub fn ident(&self) -> Option<&str> {
        match self {
            Self::Ident { ident: (name, _) } => Some(name),
            Self::Builtin { .. } | Self::Other(_) => None,
        }
    }

    pub fn drop_glue(&self) -> bool {
        matches!(self, Self::Builtin { builtin: (name, _) } if name == "DropGlue")
    }
}

#[derive(Deserialize)]
pub struct Attributes {
    pub public: bool,
}

#[derive(Deserialize)]
pub struct Signature {
    pub is_variadic: bool,
    pub inputs: Vec<Untagged<Type>>,
    pub output: Untagged<Type>,
}

#[derive(Deserialize)]
pub struct TypeDeclaration {
    #[serde(default)]
    pub generics: Generics,
    pub def_id: Id,
    pub item_meta: ItemMeta,
    pub kind: Value,
    #[serde(default)]
    pub layout: Value,
}

#[derive(Deserialize)]
pub struct EnumVariant {
    pub id: Id,
    pub fields: Vec<IgnoredAny>,
    pub discriminant: IntegerConstant,
}

#[derive(Deserialize)]
pub struct TargetLayout {
    pub value: TypeLayout,
}

#[derive(Deserialize)]
pub struct TypeLayout {
    pub repr: TypeRepr,
}

#[derive(Deserialize)]
pub struct TypeRepr {
    pub repr_algo: String,
    pub align_modif: Option<IgnoredAny>,
    pub transparent: bool,
    pub explicit_discr_type: Option<IntegerType>,
}

#[derive(Deserialize)]
pub enum RecordKind {
    Struct(Vec<Field>),
}

#[derive(Deserialize)]
pub struct Field {
    pub name: String,
    pub ty: Untagged<Type>,
}

#[derive(Deserialize)]
pub struct GlobalDeclaration {
    pub def_id: Id,
    pub global_kind: Value,
    pub ty: Value,
    pub value: Value,
}

#[derive(Deserialize)]
pub enum Untagged<T> {
    Untagged(T),
}

impl<T> Untagged<T> {
    pub fn get(&self) -> &T {
        let Self::Untagged(value) = self;
        value
    }
}

#[derive(Deserialize)]
pub enum Type {
    /// Metadata only: normal source values still refuse type variables.
    #[allow(clippy::enum_variant_names)] // Exact Charon wire tag.
    TypeVar(#[allow(dead_code)] Value),
    Scalar(Scalar),
    Adt(Adt),
    Ref(IgnoredAny, Box<Untagged<Type>>, Mutability),
    Array(Box<Untagged<Type>>, IgnoredAny, IgnoredAny),
    Slice(Box<Untagged<Type>>, Option<IgnoredAny>),
    #[serde(other)]
    Unsupported,
}

#[derive(Deserialize)]
pub enum Scalar {
    Integer(IntegerType),
    Bool,
    #[serde(other)]
    Unsupported,
}

#[derive(Deserialize)]
pub enum IntegerType {
    Unsigned(String),
    Signed(IgnoredAny),
    #[serde(other)]
    Unsupported,
}

#[derive(Deserialize, PartialEq)]
pub struct Adt {
    pub id: Id,
    pub generics: Generics,
    pub builtin: Option<String>,
}

#[derive(Deserialize, PartialEq)]
pub enum Mutability {
    Shared,
    Mut,
}

#[derive(Deserialize)]
pub enum Body {
    Structured(StructuredBody),
    Extern(External),
}

#[derive(Deserialize)]
pub struct External {
    pub symbol: String,
    pub definition: String,
}

#[derive(Deserialize)]
pub struct StructuredBody {
    pub body: Block,
    pub locals: Locals,
}

#[derive(Deserialize)]
pub struct Locals {
    pub arg_count: usize,
    pub locals: Vec<Local>,
}

#[derive(Deserialize)]
pub struct Local {
    pub index: Id,
    pub name: Option<String>,
    pub ty: Untagged<Type>,
}

#[derive(Deserialize)]
pub struct Block {
    pub statements: Vec<Statement>,
}

#[derive(Deserialize)]
pub struct Statement {
    pub kind: StatementKind,
}

#[derive(Deserialize)]
pub enum StatementKind {
    StorageLive(Id),
    StorageDead(Id),
    PlaceMention(IgnoredAny),
    Borrowck(Borrowck),
    Assign(Place, Rvalue),
    Drop { place: Place },
    Call(CallStatement),
    Switch(Switch),
    Loop(Block),
    Break(usize),
    Continue(usize),
    Return,
    Panic(Panic),
    UnwindResume,
    UnwindTerminate(IgnoredAny),
    UndefinedBehavior,
}

#[derive(Deserialize)]
pub enum Borrowck {
    FakeRead(Place),
}

#[derive(Deserialize)]
pub struct Place {
    pub kind: PlaceKind,
    pub ty: Untagged<Type>,
}

#[derive(Deserialize)]
pub enum PlaceKind {
    Local(Id),
    Global(GlobalRef),
    Projection(Box<Place>, Projection),
}

#[derive(Deserialize)]
pub struct GlobalRef {
    pub id: Id,
}

#[derive(Deserialize)]
pub enum Projection {
    Deref,
    PtrMetadata,
    Field(Option<Id>, usize),
}

#[derive(Deserialize)]
pub enum Operand {
    Const(Untagged<Constant>),
    Copy(Place, IgnoredAny),
    Move(Place),
}

#[derive(Deserialize)]
pub struct Constant {
    pub kind: ConstantKind,
    pub ty: Untagged<Type>,
}

#[derive(Deserialize)]
pub enum ConstantKind {
    Integer(IntegerConstant),
    Bool(bool),
    Str(String),
    Discriminant(Adt, Id),
}

#[derive(Deserialize)]
pub enum IntegerConstant {
    Unsigned(String, String),
}

#[derive(Deserialize)]
pub enum Rvalue {
    Use(Operand, IgnoredAny),
    BinaryOp(BinaryOp, Operand, Operand),
    UnaryOp(UnaryOp, Operand),
    Ref(Borrow),
    Discriminant(Place),
    Aggregate(Aggregate, Vec<Operand>),
}

#[derive(Deserialize)]
pub enum BinaryOp {
    Eq,
    Ne,
    Lt,
    Gt,
    Add(Overflow),
    Sub(Overflow),
    Rem(IgnoredAny),
}

#[derive(Deserialize)]
pub enum Overflow {
    Panic,
    #[serde(other)]
    Unsupported,
}

#[derive(Deserialize)]
pub enum UnaryOp {
    Cast(Type),
    Not,
}

#[derive(Deserialize)]
pub struct Borrow {
    pub place: Place,
    pub kind: BorrowKind,
}

#[derive(Deserialize)]
pub enum BorrowKind {
    Shared,
    Mut,
    TwoPhaseMut,
    #[serde(other)]
    Unsupported,
}

#[derive(Deserialize)]
pub enum Aggregate {
    Array(Untagged<Type>, IgnoredAny, IgnoredAny),
    Adt(Adt, Option<Id>, Option<IgnoredAny>),
}

#[derive(Deserialize)]
pub struct CallStatement {
    pub call: Call,
    pub dest: Place,
    pub on_unwind: Block,
}

#[derive(Deserialize)]
pub struct Panic {
    pub call: Call,
}

#[derive(Deserialize)]
pub struct Call {
    pub func: Function,
    pub args: Vec<Operand>,
}

#[derive(Deserialize)]
pub enum Function {
    Regular(FunctionRef),
}

#[derive(Deserialize)]
pub struct FunctionRef {
    pub kind: FunctionKind,
    pub generics: Generics,
}

#[derive(Deserialize)]
pub enum FunctionKind {
    Fun(Id),
}

#[derive(Deserialize)]
pub struct Switch {
    pub data: SwitchData,
    pub branches: Vec<Block>,
}

#[derive(Deserialize)]
pub struct SwitchData {
    pub scrutinee: Scrutinee,
    pub branches: Vec<(Untagged<Constant>, usize)>,
    pub fallback: Option<usize>,
}

#[derive(Deserialize)]
pub enum Scrutinee {
    Value(Operand),
    Discriminant(Place),
}

#[derive(Deserialize)]
pub struct Bindings {
    #[serde(default)]
    pub scalar_core_root: Option<String>,
    #[serde(default)]
    pub owned_collections: bool,
    #[serde(default)]
    pub checked_add_only: bool,
    #[serde(default)]
    pub readable_locals: bool,
    #[serde(default)]
    pub compact_locals: bool,
    #[serde(default)]
    pub exports: BTreeMap<String, String>,
    #[serde(default)]
    pub imports: BTreeMap<String, (String, String)>,
    #[serde(default)]
    pub host_signatures: BTreeMap<String, (Vec<String>, String)>,
    #[serde(default)]
    pub export_only: Option<Vec<String>>,
}
