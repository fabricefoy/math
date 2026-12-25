import VariationalFlow
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Smooth dependence on the initial point on a compact convex trap.
The proof differentiates the flow by adjoining its linearized equation. -/

open Filter Set Metric
open scoped Topology ContDiff NNReal

namespace KKM.VariationalFlow

universe u
variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem compact_variation [CompleteSpace F]
    {V : F → F} {path : F → ℝ → F} {S U W : Set F} {T : ℝ}
    (hT : 0 ≤ T) (hS : IsCompact S) (hc : Convex ℝ S) (hU : IsOpen U)
    (hSW : S ⊆ W) (hV : ∀ x ∈ W, ContDiffAt ℝ ∞ V x)
    (hin : ∀ z ∈ U, ∀ t ∈ Icc 0 T, path z t ∈ S)
    (hinit : ∀ z ∈ U, path z 0 = z)
    (hp : ∀ z ∈ U, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (path z) (V (path z t)) (Icc 0 T) t) :
    ∃ (C : ℝ) (J : F → ℝ → F →L[ℝ] F), 0 ≤ C ∧
      ∀ z ∈ U, J z 0 = ContinuousLinearMap.id ℝ F ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt (J z)
          ((fderiv ℝ V (path z t)).comp (J z t)) (Icc 0 T) t ∧
          HasFDerivAt (fun y => path y t) (J z t) z ∧ ‖J z t‖ ≤ C := by
  let D := fderiv ℝ V
  have hD (x : F) (hx : x ∈ S) : ContDiffAt ℝ ∞ D x :=
    (hV x (hSW hx)).fderiv_right (by simp)
  have hD₂ (x : F) (hx : x ∈ S) : ContDiffAt ℝ ∞ (fderiv ℝ D) x :=
    (hD x hx).fderiv_right (by simp)
  obtain ⟨K₀,hK₀⟩ := (hS.image_of_continuousOn
    (fun x hx => (hD x hx).continuousAt.continuousWithinAt)).isBounded.exists_norm_le
  obtain ⟨L₀,hL₀⟩ := (hS.image_of_continuousOn
    (fun x hx => (hD₂ x hx).continuousAt.continuousWithinAt)).isBounded.exists_norm_le
  let K : ℝ≥0 := ⟨max K₀ 1, le_trans zero_le_one (le_max_right _ _)⟩
  let L : ℝ≥0 := ⟨max L₀ 0, le_max_right _ _⟩
  have hK : 0 < (K : ℝ) := zero_lt_one.trans_le (le_max_right _ _)
  have hb (x : F) (hx : x ∈ S) : ‖D x‖ ≤ (K : ℝ) :=
    (hK₀ _ ⟨x,hx,rfl⟩).trans (le_max_left _ _)
  have hd (x : F) (hx : x ∈ S) : HasFDerivAt V (D x) x :=
    ((hV x (hSW hx)).differentiableAt (by simp)).hasFDerivAt
  have hLipD : LipschitzOnWith L D S :=
    hc.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x hx => (hD x hx).differentiableAt (by simp))
      (fun x hx => (hL₀ _ ⟨x,hx,rfl⟩).trans (le_max_left _ _))
  have hLipV : LipschitzOnWith K V S :=
    hc.lipschitzOnWith_of_nnnorm_fderiv_le (fun x hx => (hd x hx).differentiableAt) hb
  have hright (z : F) (hz : z ∈ U) (s : ℝ) (hs : s ∈ Ico 0 T) :
      HasDerivWithinAt (path z) (V (path z s)) (Ici s) s :=
    (hp z hz s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
  have hcont (z : F) (hz : z ∈ U) : ContinuousOn (path z) (Icc 0 T) :=
    fun s hs => (hp z hz s hs).continuousWithinAt
  have hstab (z : F) (hz : z ∈ U) (y : F) (hy : y ∈ U) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖path y t - path z t‖ ≤ Real.exp ((K : ℝ) * T) * ‖y - z‖ := by
    have hd := dist_le_of_trajectories_ODE_of_mem
      (v := fun _ => V) (s := fun _ => S) (fun _ _ => hLipV)
      (hcont y hy) (hright y hy) (fun s hs => hin y hy s (Ico_subset_Icc_self hs))
      (hcont z hz) (hright z hz) (fun s hs => hin z hz s (Ico_subset_Icc_self hs))
      (show dist (path y 0) (path z 0) ≤ dist y z by rw [hinit y hy, hinit z hz])
      t ht
    rw [dist_eq_norm, dist_eq_norm, sub_zero] at hd
    rw [mul_comm]
    exact hd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg)) (norm_nonneg _))
  obtain ⟨J,hJ,_⟩ := differentiable_flow hT hK (Real.exp_pos _) hc hU hd hLipD hb hin hinit hp hstab
  refine ⟨‖ContinuousLinearMap.id ℝ F‖ * Real.exp ((K : ℝ) * T), J, by positivity, ?_⟩
  intro z hz
  obtain ⟨h0,hj⟩ := hJ z hz
  refine ⟨h0, fun t ht => ⟨(hj t ht).1, (hj t ht).2, ?_⟩⟩
  have hh := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun s hs => (hj s hs).1.continuousWithinAt)
    (fun s hs => ((hj s (Ico_subset_Icc_self hs)).1).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs))
    (show ‖J z 0‖ ≤ ‖ContinuousLinearMap.id ℝ F‖ by rw [h0])
    (ε := 0)
    (fun s hs => by
      rw [add_zero]
      exact (D (path z s)).opNorm_comp_le (J z s) |>.trans
        (mul_le_mul_of_nonneg_right (hb _ (hin z hz s (Ico_subset_Icc_self hs))) (norm_nonneg _)))
    t ht
  rw [sub_zero, gronwallBound_ε0] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg)) (norm_nonneg _))

private theorem flow_contDiffOn_nat (n : ℕ) :
    ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      {V : F → F} {path : F → ℝ → F} {S U W : Set F} {T : ℝ},
      0 ≤ T → IsCompact S → Convex ℝ S → IsOpen U → S ⊆ W →
      (∀ x ∈ W, ContDiffAt ℝ ∞ V x) →
      (∀ z ∈ U, ∀ t ∈ Icc 0 T, path z t ∈ S) →
      (∀ z ∈ U, path z 0 = z) →
      (∀ z ∈ U, ∀ t ∈ Icc 0 T,
        HasDerivWithinAt (path z) (V (path z t)) (Icc 0 T) t) →
      ∀ t ∈ Icc 0 T, ContDiffOn ℝ n (fun z => path z t) U := by
  induction n with
  | zero =>
    intro F _ _ _ V path S U W T hT hS hc hU hSW hV hin hinit hp t ht
    letI : CompleteSpace F := FiniteDimensional.complete ℝ F
    obtain ⟨_,J,_,hJ⟩ := compact_variation hT hS hc hU hSW hV hin hinit hp
    exact contDiffOn_zero.mpr fun z hz => ((hJ z hz).2 t ht).2.1.continuousAt.continuousWithinAt
  | succ n ih =>
    intro F _ _ _ V path S U W T hT hS hc hU hSW hV hin hinit hp t ht
    letI : CompleteSpace F := FiniteDimensional.complete ℝ F
    obtain ⟨C,J,hC,hJ⟩ := compact_variation hT hS hc hU hSW hV hin hinit hp
    let A := F →L[ℝ] F
    letI : FiniteDimensional ℝ A := inferInstanceAs (FiniteDimensional ℝ (F →L[ℝ] F))
    letI : ProperSpace A := FiniteDimensional.proper ℝ A
    let I : A := ContinuousLinearMap.id ℝ F
    let b := ‖I‖ + 1
    let liftV (q : F × A) : F × A := (V q.1, (fderiv ℝ V q.1).comp q.2)
    let lift (q : F × A) (s : ℝ) : F × A := (path q.1 s, (J q.1 s).comp q.2)
    have hLiftV (q : F × A) (hq : q ∈ W ×ˢ (univ : Set A)) :
        ContDiffAt ℝ ∞ liftV q := by
      have h := hV q.1 hq.1
      exact (h.comp q contDiffAt_fst).prodMk
        (((h.fderiv_right (by simp)).comp q contDiffAt_fst).clm_comp contDiffAt_snd)
    have hLiftInit (q : F × A) (hq : q ∈ U ×ˢ ball 0 b) : lift q 0 = q := by
      change (path q.1 0, (J q.1 0).comp q.2) = q
      rw [hinit q.1 hq.1, (hJ q.1 hq.1).1, ContinuousLinearMap.id_comp]
    have hLiftDeriv (q : F × A) (hq : q ∈ U ×ˢ ball 0 b) (s : ℝ) (hs : s ∈ Icc 0 T) :
        HasDerivWithinAt (lift q) (liftV (lift q s)) (Icc 0 T) s := by
      have hj := ((hJ q.1 hq.1).2 s hs).1.hasFDerivWithinAt.clm_comp
        (hasFDerivWithinAt_const (c := q.2) (x := s) (s := Icc 0 T))
      exact (hp q.1 hq.1 s hs).prodMk (by
        simpa [liftV, lift, HasDerivWithinAt, ContinuousLinearMap.comp_assoc] using hj)
    have hLiftIn (q : F × A) (hq : q ∈ U ×ˢ ball 0 b) (s : ℝ) (hs : s ∈ Icc 0 T) :
        lift q s ∈ S ×ˢ closedBall 0 (C * b) := by
      refine ⟨hin q.1 hq.1 s hs, ?_⟩
      rw [mem_closedBall, dist_zero_right]
      have hq₂ : ‖q.2‖ ≤ b := (mem_ball_zero_iff.mp hq.2).le
      exact ((J q.1 s).opNorm_comp_le q.2).trans
        (mul_le_mul ((hJ q.1 hq.1).2 s hs).2.2 hq₂ (norm_nonneg _) hC)
    have hl := ih (F × A) hT (hS.prod (isCompact_closedBall _ _))
      (hc.prod (convex_closedBall _ _)) (hU.prod isOpen_ball)
      (prod_mono hSW (subset_univ _)) hLiftV hLiftIn hLiftInit hLiftDeriv t ht
    have hI : I ∈ ball (0 : A) b := mem_ball_zero_iff.mpr (by dsimp [b]; linarith)
    have hproj : ContDiffOn ℝ n (fun z => (lift (z,I) t).2) U :=
      contDiff_snd.comp_contDiffOn
        (hl.comp ((contDiff_id.prodMk contDiff_const).contDiffOn) (fun _ hz => ⟨hz,hI⟩))
    have hJdiff : ContDiffOn ℝ n (fun z => J z t) U := by
      simpa [lift,I] using hproj
    refine (contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (n := (n : WithTop ℕ∞)) hU).mpr ⟨?_, ?_, ?_⟩
    · exact fun z hz => ((hJ z hz).2 t ht).2.1.differentiableAt.differentiableWithinAt
    · simp
    · exact hJdiff.congr (fun z hz => ((hJ z hz).2 t ht).2.1.fderiv)

/-- A smooth finite-dimensional vector field has smooth initial-data dependence
for an existing solution family contained in a common compact convex set. -/
theorem smooth_flow [FiniteDimensional ℝ F]
    {V : F → F} {path : F → ℝ → F} {S U W : Set F} {T : ℝ}
    (hT : 0 ≤ T) (hS : IsCompact S) (hc : Convex ℝ S) (hU : IsOpen U)
    (hSW : S ⊆ W) (hV : ∀ x ∈ W, ContDiffAt ℝ ∞ V x)
    (hin : ∀ z ∈ U, ∀ t ∈ Icc 0 T, path z t ∈ S)
    (hinit : ∀ z ∈ U, path z 0 = z)
    (hp : ∀ z ∈ U, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (path z) (V (path z t)) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiffOn ℝ ∞ (fun z => path z t) U :=
  contDiffOn_infty.mpr fun n => flow_contDiffOn_nat n F hT hS hc hU hSW hV hin hinit hp t ht

end KKM.VariationalFlow
