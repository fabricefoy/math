import ShearedProfileControl

open Set
open scoped Topology ContDiff
open KKM.ProfileChartPersistence KKM.SignedWindowApplication KKM.AngularNearApplication
open KKM.HomogeneousCircleProfiles KKM.ShearedProfileControl KKM.SprayContentSlopeBounds

namespace KKM.CircleShearNear
noncomputable section

theorem finite_smooth {P : ℝ × ℝ → ℝ}
    (hP : ∀ w ≠ 0, ContDiffAt ℝ ∞ P w) : ContDiff ℝ ∞ (fun s => P (1,s)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro s
  have hn : ((1,s) : ℝ × ℝ) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  exact (hP _ hn).comp s (contDiffAt_const.prodMk contDiffAt_id)

theorem reciprocal_smooth {P : ℝ × ℝ → ℝ}
    (hP : ∀ w ≠ 0, ContDiffAt ℝ ∞ P w) (a : ℝ) :
    ContDiff ℝ ∞ (fun s => P (s,1+a*s)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro s
  have hn : ((s,1+a*s) : ℝ × ℝ) ≠ 0 := by
    intro h
    have h₁ : s = 0 := congrArg Prod.fst h
    have h₂ : 1+a*s = 0 := congrArg Prod.snd h
    norm_num [h₁] at h₂
  exact (hP _ hn).comp s (contDiffAt_id.prodMk
    (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)))

/-- A fixed shear and fixed slope windows turn small C³ error on the
original unit circle into the two jet bounds used in the signed windows. -/
theorem circle_shear_near {P : ℝ × ℝ → ℝ}
    (hP : ∀ w (r : ℝ), P (r • w) = r^2*P w)
    (hs : ∀ w ≠ 0, ContDiffAt ℝ ∞ P w)
    {a M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∃ η > 0, ∀ {P' : ℝ × ℝ → ℝ},
      (∀ w (r : ℝ), P' (r • w) = r^2*P' w) →
      (∀ w ≠ 0, ContDiffAt ℝ ∞ P' w) → CircleC3Close η P P' →
      Near M δ (fun s => P (1,s+a)) (fun s => P (s,1+a*s))
        (fun s => P' (1,s+a)) (fun s => P' (s,1+a*s)) := by
  obtain ⟨L,e,hL,he,H⟩ := shear_near hP hM hδ (finite_smooth hs)
    (by simpa using (reciprocal_smooth hs 0)) (reciprocal_smooth hs a)
  obtain ⟨η,hη,H'⟩ := near_of_angular (circleProfile_smooth hs) hL he
  refine ⟨η,hη,?_⟩
  intro P' hP' hs' hclose
  have Hraw := H' (circleProfile_smooth hs') (angularNear_of_C3 hclose)
  have hp : slopeValue Real.arctan (circleProfile P) = (fun s => P (1,s)) :=
    funext (finite_slope hP)
  have hq : slopeValue (fun x => Real.pi/2-Real.arctan x) (circleProfile P) =
      (fun s => P (s,1)) := funext (reciprocal_slope hP)
  have hp' : slopeValue Real.arctan (circleProfile P') = (fun s => P' (1,s)) :=
    funext (finite_slope hP')
  have hq' : slopeValue (fun x => Real.pi/2-Real.arctan x) (circleProfile P') =
      (fun s => P' (s,1)) := funext (reciprocal_slope hP')
  rw [hp,hq,hp',hq'] at Hraw
  exact H hP' (finite_smooth hs') (by simpa using (reciprocal_smooth hs' 0))
    (reciprocal_smooth hs' a) Hraw

#print axioms finite_smooth
#print axioms reciprocal_smooth
#print axioms circle_shear_near
end
end KKM.CircleShearNear
