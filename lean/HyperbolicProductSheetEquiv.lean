import HyperbolicProductScale

open Set Matrix KKM.MatrixPowerMean2 KKM.MatrixPowerMeanCurvature
open scoped UpperHalfPlane Matrix

namespace KKM.HyperbolicProduct
noncomputable section

def fromUpper (z : ℍ) : Sheet :=
  ⟨halfPlaneMatrix z.re z.im, halfPlaneMatrix_posDef _ _ z.im_pos,
    halfPlaneMatrix_det _ z.im_ne_zero⟩

theorem fromUpper_toUpper (P : Sheet) : fromUpper (toUpper P) = P :=
  Subtype.ext (matrix_toUpper P)

theorem toUpper_fromUpper (z : ℍ) : toUpper (fromUpper z) = z := by
  have h := halfPlaneCoordinates_matrix z.re z.im_ne_zero
  apply UpperHalfPlane.ext
  apply Complex.ext
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

theorem toUpper_surjective : Function.Surjective toUpper :=
  fun z => ⟨fromUpper z, toUpper_fromUpper z⟩

#print axioms toUpper_surjective
#print axioms isometry_toUpper

end
end KKM.HyperbolicProduct
