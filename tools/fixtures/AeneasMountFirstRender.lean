import ReplayPrograms

set_option Aeneas.customDoElab false

namespace AeneasCallsArtifact
open Aeneas Aeneas.Std AeneasScalar TodoMvcModel

def mountFirstRenderApply : Tree :=
  .call "TodoMvcModel.apply" [.record 0 [.local 2, .optionalU32None, .vectorEmpty (.record 3)],
    .boolean false]

private def mountFirstRenderTail : Tree :=
  match program0 with
  | .bind _ _ (.bind _ _ (.bind _ _ (.bind _ _ (.bind _ _ tail)))) => tail
  | other => other

/-- Tie the original mount caller to the owned rendering cut. The tail starts
    before the input focus and listener registration. -/
theorem frozen_mount_first_render_prefix :
    ∃ tail, program0 =
      .bind (.optionalRecord 4)
        (.call "TodoMvcModel.dom_read_json" [.strLiteral (String.ofList [Char.ofNat 116,Char.ofNat 111,Char.ofNat 100,Char.ofNat 111,Char.ofNat 115,Char.ofNat 45,Char.ofNat 114,Char.ofNat 117,Char.ofNat 115,Char.ofNat 116,Char.ofNat 45,Char.ofNat 108,Char.ofNat 108,Char.ofNat 98,Char.ofNat 99]) (by
          rw [Aeneas.Std.U32.max_eq]
          decide +kernel)])
      (.bind (.record 1)
        (.matchOptionalRecord 4 [.u32, .u32, .vector (.record 5) (.record 5 [.u32, .bool, .string])]
          (.local 0) (.call "TodoMvcModel.todo.restore" [.local 1])
          (.call "TodoMvcModel.todo.new_model" []))
      (.bind (.record 1) (.call "TodoMvcModel.route" [.local 1])
      (.bind .unit (.call "TodoMvcModel.view.install" [])
      (.bind .unit mountFirstRenderApply tail)))) := by
  exact ⟨mountFirstRenderTail, by rfl⟩

/-- After the original four preceding bindings, only the routed Model feeds
    the render call. The saved carrier and pre-route Model are independent
    values and do not supply the dense bound for a different capture. -/
theorem frozen_mount_first_render_arguments (resolve : CallResolver)
    (saved : Value) (before routed : todo.Model) :
    evalCalls resolve [] [saved, encodeRecord1 before, encodeRecord1 routed, .unit ()]
      mountFirstRenderApply =
      resolve "TodoMvcModel.apply"
        [encodeRecord0 ⟨routed, none, alloc.vec.Vec.new js_dom.Listener⟩, .boolean false] := by
  simp [mountFirstRenderApply, evalCalls, evalArguments, evalExpr, encodeRecord0, encodeVector,
    alloc.vec.Vec.new, alloc.vec.Vec.from_val, Option.bind]

#print axioms frozen_mount_first_render_prefix
#print axioms frozen_mount_first_render_arguments
end AeneasCallsArtifact
