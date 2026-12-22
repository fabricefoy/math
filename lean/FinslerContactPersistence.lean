import QuadraticContactWindow
import CircleShearNear

open Set Filter
open scoped Topology ContDiff
open KKM.HomogeneousCircleProfiles KKM.CircleShearNear KKM.QuadraticContactWindow

namespace KKM.FinslerContactPersistence
noncomputable section

private theorem continuous_degree_two {P : ℝ × ℝ → ℝ}
    (hsm : ∀ w ≠ 0, ContDiffAt ℝ ∞ P w)
    (hP : ∀ w (r : ℝ), P (r • w) = r^2*P w) : Continuous P := by
  have h0 : P 0 = 0 := by simpa using hP (0,0) 0
  have hc : ContinuousOn (fun x => ‖P x‖) (Metric.sphere (0 : ℝ × ℝ) 1) := by
    intro x hx
    have hn : x ≠ 0 := by rintro rfl; simp at hx
    exact (hsm x hn).continuousAt.norm.continuousWithinAt
  obtain ⟨C,hC⟩ := ((isCompact_sphere _ _).image_of_continuousOn hc).bddAbove
  have hb (x : ℝ × ℝ) : ‖P x‖ ≤ max C 0 * ‖x‖^2 := by
    by_cases hx : x = 0
    · simp [hx,h0]
    · let u := ‖x‖⁻¹ • x
      have hu : u ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
        rw [Metric.mem_sphere,dist_zero_right]
        simp only [u,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg x)]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
      have hxu : ‖x‖ • u = x := by
        dsimp only [u]
        rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]
      have he := hP u ‖x‖
      rw [hxu] at he
      rw [he,norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_comm]
      exact mul_le_mul_of_nonneg_right ((hC ⟨u,hu,rfl⟩).trans (le_max_left _ _)) (sq_nonneg _)
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero,h0]
    have htop : Tendsto (fun y : ℝ × ℝ => max C 0 * ‖y‖^2) (𝓝 0) (𝓝 0) := by
      have H : ContinuousAt (fun y : ℝ × ℝ => max C 0 * ‖y‖^2) 0 :=
        (show Continuous (fun y : ℝ × ℝ => max C 0 * ‖y‖^2) by fun_prop).continuousAt
      simpa using H.tendsto
    exact squeeze_zero (fun _ => norm_nonneg _) (fun y => by simpa using hb y) htop
  · exact (hsm x hx).continuousAt

private theorem hom_shear {P : ℝ × ℝ → ℝ}
    (hP : ∀ w (r : ℝ), P (r • w) = r^2*P w) (a : ℝ) (w : ℝ × ℝ) (r : ℝ) :
    P ((r • w).1,(r • w).2+a*(r • w).1) = r^2*P (w.1,w.2+a*w.1) := by
  rw [← hP]
  congr 1
  apply Prod.ext
  · rfl
  · change r*w.2+a*(r*w.1) = r*(w.2+a*w.1)
    ring

/-- Smooth signed contact branches of a nonquadratic degree-two profile.
In the chosen slope charts each signed support is unique from either end
of its pair. The branches extend to the closed base interval with uniform
separation and second-order gaps under one bound on the original
unit-circle C³ perturbation. -/
theorem signed_contacts_persist_on_circle (P : ℝ × ℝ → ℝ)
    (hsm : ∀ w ≠ 0, ContDiffAt ℝ ∞ P w)
    (hP : ∀ w (r : ℝ), P (r • w) = r^2*P w)
    (hnq : ¬ ∃ a b c : ℝ, ∀ w : ℝ × ℝ, P w = a*w.1^2+b*w.1*w.2+c*w.2^2) :
    ∃ shift a b : ℝ, a < b ∧ ∃ τ ε η : ℝ, 0 < τ ∧ 0 < ε ∧ 0 < η ∧
      Nonempty (Branches (fun w => P (w.1,w.2+shift*w.1)) a b τ ε) ∧
      ∀ P' : ℝ × ℝ → ℝ, (∀ w ≠ 0, ContDiffAt ℝ ∞ P' w) →
        (∀ w (r : ℝ), P' (r • w) = r^2*P' w) → CircleC3Close η P P' →
        Nonempty (Branches (fun w => P' (w.1,w.2+shift*w.1)) a b τ ε) := by
  obtain ⟨shift,a,b,hab,M,δ,τ,ε,hM,hδ,hτ,hε,hB,H⟩ :=
    quadratic_contact_window P (continuous_degree_two hsm hP) hsm hP hnq
  obtain ⟨η,hη,Hη⟩ := circle_shear_near hP hsm (a := shift) hM hδ
  refine ⟨shift,a,b,hab,τ,ε,η,hτ,hε,hη,hB,?_⟩
  intro P' hsm' hP' hclose
  have hfp : ContDiff ℝ ∞ (fun t : ℝ => P' (1,t+shift)) :=
    (finite_smooth hsm').comp (contDiff_id.add contDiff_const)
  have hfq := reciprocal_smooth hsm' shift
  have hj := Hη hP' hsm' hclose
  apply H (fun w => P' (w.1,w.2+shift*w.1)) (hom_shear hP' shift)
  · simpa only [Prod.fst,Prod.snd,mul_one] using hfp
  · exact hfq
  · simpa only [Prod.fst,Prod.snd,mul_one] using hj

#print axioms signed_contacts_persist_on_circle

end
end KKM.FinslerContactPersistence
