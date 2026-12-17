import Std

namespace Vetch.F32TargetModel
open Float.Model (Format UnpackedFloat)

/-- Model target conversion, not the opaque host runtime conversion
    Float.toFloat32: pin an explicit binary format and round finite values. -/
def convert (fmt : Format) : UnpackedFloat → UnpackedFloat
  | .finite s m e _ => UnpackedFloat.round fmt s m e
  | .zero s => .zero s
  | .infinity s => .infinity s
  | .notANumber => .notANumber

def targetAdd (x y : UnpackedFloat) : UnpackedFloat :=
  convert Format.binary32 (UnpackedFloat.add Format.binary64
    (convert Format.binary64 x) (convert Format.binary64 y))

def sourceAdd : UnpackedFloat → UnpackedFloat → UnpackedFloat :=
  UnpackedFloat.add Format.binary32

theorem signed_zero (s t : UnpackedFloat.Sign) :
    targetAdd (.zero s) (.zero t) = sourceAdd (.zero s) (.zero t) := by
  cases s <;> cases t <;> rfl

theorem signed_inf (s t : UnpackedFloat.Sign) :
    targetAdd (.infinity s) (.infinity t) = sourceAdd (.infinity s) (.infinity t) := by
  cases s <;> cases t <;> rfl

theorem nan_left (a : UnpackedFloat) :
    targetAdd .notANumber a = sourceAdd .notANumber a := by rfl

theorem nan_right (a : UnpackedFloat) :
    targetAdd a .notANumber = sourceAdd a .notANumber := by
  have h (b : UnpackedFloat) (f : Format) :
    UnpackedFloat.add f b .notANumber = .notANumber := by cases b <;> rfl
  unfold targetAdd sourceAdd
  rw [show convert Format.binary64 .notANumber = .notANumber from rfl, h, h]
  rfl

#print axioms signed_zero
#print axioms signed_inf
#print axioms nan_left
#print axioms nan_right
end Vetch.F32TargetModel
