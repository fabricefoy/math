import FoldedAnnulus
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Universality of a single folded annulus -/

open Set
open scoped BigOperators

namespace KKM.FoldedAnnulus

noncomputable section

/-- Subdivide the height interval finely enough to choose a continuous argument
for each successive phase ratio. The sum lifts the ratio of the two ends. -/
theorem circle_exp_phase_difference {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (r : Y × Set.Icc (0 : ℝ) 1 → Circle) (hr : Continuous r) :
    ∃ u : Y → ℝ, Continuous u ∧ ∀ z, Circle.exp (u z) = r (z, 1) / r (z, 0) := by
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hr) 1 zero_lt_one
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hnpos : 0 < (n : ℝ) := (div_pos one_pos hδ).trans hn
  have hsmall : 1 / (n : ℝ) < δ := by
    apply (div_lt_iff₀ hnpos).mpr
    simpa [mul_comm] using (div_lt_iff₀ hδ).mp hn
  let time (k : ℕ) : Set.Icc (0 : ℝ) 1 :=
    ⟨min ((k : ℝ) / n) 1, le_min (div_nonneg (Nat.cast_nonneg k) hnpos.le) zero_le_one,
      min_le_right _ _⟩
  have htime (k : ℕ) (hk : k ≤ n) : (time k : ℝ) = (k : ℝ) / n :=
    min_eq_left ((div_le_one hnpos).mpr (by exact_mod_cast hk))
  have ht0 : time 0 = 0 := Subtype.ext (by simp [time])
  have htn : time n = 1 := Subtype.ext (by rw [htime n le_rfl, div_self hnpos.ne']; rfl)
  let ratio (k : ℕ) (z : Y) := r (z, time (k + 1)) / r (z, time k)
  have hslit (k : ℕ) (hk : k < n) (z : Y) : (ratio k z : ℂ) ∈ Complex.slitPlane := by
    apply Complex.ball_one_subset_slitPlane
    rw [Metric.mem_ball, dist_eq_norm]
    have hdist : dist (z, time (k + 1)) (z, time k) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, Real.dist_eq,
        htime (k + 1) (by omega), htime k hk.le, Nat.cast_succ, add_div, add_sub_cancel_left,
        abs_of_pos (div_pos one_pos hnpos)]
      exact hsmall
    have hnorm := hclose hdist
    rw [Subtype.dist_eq, dist_eq_norm] at hnorm
    have heq : (ratio k z : ℂ) - 1 =
        ((r (z, time (k + 1)) : ℂ) - (r (z, time k) : ℂ)) / (r (z, time k) : ℂ) := by
      rw [sub_div, div_self (r (z, time k)).coe_ne_zero]
      rfl
    rwa [heq, norm_div, Circle.norm_coe, div_one]
  let u (z : Y) : ℝ := ∑ k ∈ Finset.range n, Complex.arg (ratio k z : ℂ)
  have hu : Continuous u := by
    apply continuous_finset_sum
    intro k hk
    have hratio : Continuous (ratio k) :=
      (hr.comp (continuous_id.prodMk continuous_const)).div'
        (hr.comp (continuous_id.prodMk continuous_const))
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have hval : ContinuousAt (fun w : Y => (ratio k w : ℂ)) z :=
      (continuous_subtype_val.comp hratio).continuousAt
    exact ContinuousAt.comp' (f := fun w : Y => (ratio k w : ℂ))
      (g := Complex.arg) (Complex.continuousAt_arg (hslit k (Finset.mem_range.mp hk) z)) hval
  have htel (z : Y) (k : ℕ) :
      Circle.exp (∑ j ∈ Finset.range k, Complex.arg (ratio j z : ℂ)) =
        r (z, time k) / r (z, time 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Circle.exp_add, ih, Circle.exp_arg]
      change (r (z, time k) / r (z, time 0)) *
        (r (z, time (k + 1)) / r (z, time k)) = _
      exact div_mul_div_cancel' _ _ _
  exact ⟨u, hu, fun z => by simpa only [u, ht0, htn] using htel z n⟩

private theorem dvd_of_circle_extension {a b : ℕ} (ha : 0 < a)
    (r : Space a b → Circle) (hr : Continuous r)
    (htop : ∀ z : Circle, r (project a b (z, 1)) = z ^ b) : a ∣ b := by
  let g : Annulus → Circle := r ∘ project a b
  obtain ⟨u, hu, hphase⟩ := circle_exp_phase_difference g (hr.comp (continuous_project a b))
  let ξ : Circle := Circle.exp ((2 * Real.pi) / a)
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hξ : ξ ^ a = 1 := by
    change Circle.exp ((2 * Real.pi) / a) ^ a = 1
    rw [← exp_nat_mul, mul_comm (a : ℝ), div_mul_cancel₀ _ haR.ne', Circle.exp_two_pi]
  have hbottom (z : Circle) : g (z * ξ, 0) = g (z, 0) := by
    apply congrArg r
    exact (project_eq_iff a b (z * ξ, 0) (z, 0)).mpr ⟨rfl, by simp [mul_pow, hξ]⟩
  let changePhase (z : Circle) := u (z * ξ) - u z
  have hchange (z : Circle) : Circle.exp (changePhase z) = ξ ^ b := by
    simp only [changePhase, Circle.exp_sub, hphase]
    rw [hbottom]
    change (r (project a b (z * ξ, 1)) / g (z, 0)) /
      (r (project a b (z, 1)) / g (z, 0)) = _
    rw [htop, htop, mul_pow, div_div_div_cancel_right, mul_div_cancel_left]
  have hexp : Function.Surjective Circle.exp := fun z => ⟨_, Circle.exp_arg z⟩
  haveI : PreconnectedSpace Circle := hexp.denseRange.preconnectedSpace Circle.exp.continuous
  let c := changePhase 1
  have hconst (z : Circle) : changePhase z = c :=
    (T2Space.isSeparatedMap Circle.exp).const_of_comp
      isLocalHomeomorph_circleExp.isLocallyInjective
      ((hu.comp (continuous_id.mul continuous_const)).sub hu)
      (fun z w => (hchange z).trans (hchange w).symm) z 1
  have hpow (k : ℕ) : u (ξ ^ k) = u 1 + (k : ℝ) * c := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he := hconst (ξ ^ k)
      change u (ξ ^ k * ξ) - u (ξ ^ k) = c at he
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      linarith
  have hc := hpow a
  rw [hξ] at hc
  have hz : c = 0 := by
    have hz' : (a : ℝ) * c = 0 := by linarith
    exact (mul_eq_zero.mp hz').resolve_left haR.ne'
  have hb := hchange 1
  change Circle.exp c = ξ ^ b at hb
  rw [hz, Circle.exp_zero] at hb
  change 1 = Circle.exp ((2 * Real.pi) / a) ^ b at hb
  rw [← exp_nat_mul] at hb
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.mp hb.symm
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have hmul : (b : ℝ) * (2 * Real.pi) = ((a : ℝ) * k) * (2 * Real.pi) := by
    field_simp [haR.ne'] at hk
    linear_combination hk
  have heq : (b : ℤ) = (a : ℤ) * k := by
    exact_mod_cast (mul_right_cancel₀ hπ hmul)
  exact_mod_cast (show (a : ℤ) ∣ (b : ℤ) from ⟨k, heq⟩)

/-- The circle winding obstruction certifies the disk map of a single folded annulus. -/
theorem toDisk_universal_of_not_dvd {a b : ℕ} (ha : 0 < a) (h : ¬ a ∣ b) :
    Ball.IsUniversal (@toDisk a b) := by
  apply (Ball.isUniversal_iff_no_boundaryExtension (continuous_toDisk a b)).2
  rintro ⟨r, hr, he⟩
  let asCircle (x : Space a b) : Circle :=
    ⟨r x, mem_sphere_zero_iff_norm.mpr (r x).property⟩
  have hcont : Continuous asCircle := (continuous_subtype_val.comp hr).subtype_mk _
  apply h (dvd_of_circle_extension ha asCircle hcont ?_)
  intro z
  apply Subtype.ext
  have he' := he (project a b (z, 1)) (by rw [norm_toDisk]; rfl)
  change (asCircle (project a b (z, 1)) : ℂ) = ((z ^ b : Circle) : ℂ)
  have hz : ((z ^ b : Circle) : ℂ) = (z : ℂ) ^ b := map_pow Circle.coeHom z b
  rw [hz]
  simpa [asCircle, toDisk, project, coordinates] using he'

#print axioms toDisk_universal_of_not_dvd

end

end KKM.FoldedAnnulus
