import Std

namespace LlbcFreshHostRecord

structure Record (Row : Type) where
  version : UInt32
  nextId : UInt32
  rows : List Row

-- A value encoder and a consumer receive a snapshot of the private fields.
-- This model assumes the source witness has proved that cleanup has no effect.
def send (encode : Row → Target) (consumer : Record Target → Except Failure Unit)
    (value : Record Row) : Record Row × Except Failure Unit :=
  (value, consumer ⟨value.version, value.nextId, value.rows.map encode⟩)

theorem preserves_original (encode : Row → Target)
    (consumer : Record Target → Except Failure Unit) (value : Record Row) :
    (send encode consumer value).1 = value :=
  rfl

theorem sends_ordered_fields (encode : Row → Target)
    (consumer : Record Target → Except Failure Unit) (value : Record Row) :
    (send encode consumer value).2 =
      consumer ⟨value.version, value.nextId, value.rows.map encode⟩ :=
  rfl

end LlbcFreshHostRecord

#print axioms LlbcFreshHostRecord.preserves_original
#print axioms LlbcFreshHostRecord.sends_ordered_fields
