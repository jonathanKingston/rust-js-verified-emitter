import TodoDom
import CoreOptionalRecord

set_option Aeneas.customDoElab false
open Aeneas.Std TodoMvcModel

namespace TodoOptionalElementEvidence

theorem optional_element_encoding (raw : U32) :
    Aeneas.Std.bind (js_dom.optional_element raw)
      (fun element => Result.ok (CoreOptionalRecord.encode element)) =
      .ok (if raw = 0#u32 then .inl () else .inr (⟨raw⟩ : js_dom.Element)) := by
  rw [js_dom.optional_element.eq_def]
  by_cases zero : raw = 0#u32 <;>
    simp only [zero, ite_true, ite_false, bind_ok, CoreOptionalRecord.encode]

theorem zero_is_absent :
    Aeneas.Std.bind (js_dom.optional_element 0#u32)
      (fun element => Result.ok (CoreOptionalRecord.encode element)) = Result.ok (.inl ()) := by
  rw [optional_element_encoding]
  rfl

theorem maximum_preserves_handle :
    Aeneas.Std.bind (js_dom.optional_element 4294967295#u32)
      (fun element => Result.ok (CoreOptionalRecord.encode element)) = Result.ok (.inr (⟨4294967295#u32⟩ : js_dom.Element)) := by
  rw [optional_element_encoding]
  rfl

#print axioms optional_element_encoding
#print axioms zero_is_absent
#print axioms maximum_preserves_handle

end TodoOptionalElementEvidence
