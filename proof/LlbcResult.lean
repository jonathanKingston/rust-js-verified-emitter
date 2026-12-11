/-!
The JavaScript layout of `Result<T, E>` and the lowering of `?`.

`Ok(t)` lowers to `{ ok: t }` and `Err(e)` to `{ err: e }`, the layout host
results already use. Rust desugars `r?` in a function returning
`Result<U, F>` to

```
match Try::branch(r) {
  ControlFlow::Continue(t) => t,
  ControlFlow::Break(residual) => return FromResidual::from_residual(residual),
}
```

The emitter lowers `branch` to the identity: `ControlFlow<Result<!, E>, T>`
shares the Result layout, with `Continue(t)` as `{ ok: t }` and the residual
`Err(e)` of `Break` as the same `{ err: e }` object. It matches with
`Object.hasOwn(x, "ok")`, projects `Continue` to `x.ok` and `Break` to `x`, and
lowers `from_residual` to the identity (reflexive `From`) or to
`{ err: from(x.err) }` (a local `From` impl). The theorems show this agrees
with Rust on every value.
-/
namespace LlbcResult

def okKey : String := "ok"
def errKey : String := "err"

theorem keys_differ : okKey ≠ errKey := by decide

/-- A single-key JavaScript object, as the emitter builds it. -/
structure JsObject (α : Type) where
  key : String
  payload : α

def hasOwn (object : JsObject α) (key : String) : Bool := object.key == key

/-- `x.key` -/
def get (object : JsObject α) (key : String) : Option α :=
  if object.key == key then some object.payload else none

/-- Values are left abstract: payloads of either side share one carrier. -/
def lower : Except α α → JsObject α
  | .ok value => ⟨okKey, value⟩
  | .error value => ⟨errKey, value⟩

theorem lower_injective (left right : Except α α) (same : lower left = lower right) :
    left = right := by
  cases left <;> cases right <;> simp_all [lower, okKey, errKey]

/-- The emitted `if (Object.hasOwn(x, "ok")) { …x.ok… } else { …x.err… }`. -/
def select (object : JsObject α) (whenOk whenErr : α → β) : Option β :=
  if hasOwn object okKey then (get object okKey).map whenOk
  else (get object errKey).map whenErr

theorem lowering_preserves_match (value : Except α α) (whenOk whenErr : α → β) :
    select (lower value) whenOk whenErr =
      some (match value with
        | .ok payload => whenOk payload
        | .error payload => whenErr payload) := by
  cases value <;> simp [select, lower, hasOwn, get, okKey, errKey]

/-- Rust's `ControlFlow<B, C>`. -/
inductive ControlFlow (β γ : Type) where
  | continue (value : γ)
  | break (value : β)

/-- `Try::branch` on `Result<T, E>`. Its residual is `Err(e) : Result<!, E>`. -/
def branch : Except α α → ControlFlow (Except α α) α
  | .ok value => .continue value
  | .error value => .break (.error value)

/-- Rust's `r?` with the error converted by `convert`, then the rest of the
function `rest` on the success value. -/
def rustTry (value : Except α α) (convert : α → α) (rest : α → Except α α) : Except α α :=
  match branch value with
  | .continue payload => rest payload
  | .break residual =>
      match residual with
      | .error error => .error (convert error)
      | .ok _ => residual  -- unreachable: a residual is never `Ok`

/-- The emitted code. `branch` is the identity, `Continue` reads `x.ok`, the
residual is `x` itself, and `from_residual` builds `{ err: from(x.err) }`
(which is `x` again when `from` is the identity). -/
def jsTry (object : JsObject α) (convert : α → α) (rest : α → JsObject α) : Option (JsObject α) :=
  let flow := object
  if hasOwn flow okKey then (get flow okKey).map rest
  else
    let residual := flow
    (get residual errKey).map fun error => ⟨errKey, convert error⟩

/-- `?` lowering is correct: when the rest of the function is lowered
correctly, so is the whole function, for every input and conversion. -/
theorem try_lowering_correct (value : Except α α) (convert : α → α)
    (rest : α → Except α α) (restJs : α → JsObject α)
    (restLowered : ∀ payload, restJs payload = lower (rest payload)) :
    jsTry (lower value) convert restJs = some (lower (rustTry value convert rest)) := by
  cases value <;> simp [jsTry, lower, rustTry, branch, hasOwn, get, okKey, errKey, restLowered]

/-- With the reflexive `From`, the propagated error is the residual object. -/
theorem identity_residual_is_shared (error : α) :
    (get (lower (.error error : Except α α)) errKey).map (fun e => (⟨errKey, e⟩ : JsObject α)) =
      some (lower (.error error)) := by
  simp [lower, get]

end LlbcResult
