import Std

/- Model of the full-width comparison followed by one value lookup. The
   source and target refinement of private arrays, integer representations,
   property access and traps is outside this model. -/
namespace CoreVectorIndex

def read (values : List α) (i : Nat) : Option α :=
  if h : i < values.length then some (values[i]'h) else none

theorem out_of_bounds_refuses (values : List α) (i : Nat) (outside : values.length ≤ i) :
    read values i = none := by
  simp [read, Nat.not_lt.mpr outside]

theorem in_bounds_reads_value (values : List α) (i : Nat) (inside : i < values.length) :
    read values i = some (values[i]'inside) := by
  simp [read, inside]

theorem successful_index_fits_dense_array (values : List α) (i : Nat) (value : α)
    (boundedLength : values.length ≤ 4294967295) (success : read values i = some value) :
    i < 4294967295 := by
  by_cases inside : i < values.length
  · exact Nat.lt_of_lt_of_le inside boundedLength
  · simp [read, inside] at success

end CoreVectorIndex

#print axioms CoreVectorIndex.out_of_bounds_refuses
#print axioms CoreVectorIndex.in_bounds_reads_value
#print axioms CoreVectorIndex.successful_index_fits_dense_array
