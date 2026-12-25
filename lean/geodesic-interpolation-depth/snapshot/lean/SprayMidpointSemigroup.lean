import AffineSignedJacobi
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The support semigroup produced by two endpoint-selected midpoints. -/

open Filter Set Asymptotics ContinuousLinearMap
open scoped Topology

namespace KKM.SprayMidpointSemigroup

open KKM.ParallelJacobi KKM.ShortGeodesicChart KKM.TangentChord
open KKM.AffineMidpointExpansion KKM.AffineSignedJacobi

noncomputable section

private theorem pow_error {A : Type*} [NormedRing A] [NormOneClass A]
    {a b : A} {M : ℝ} (hM : 1 ≤ M) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M)
    (n : ℕ) : ‖a^n-b^n‖ ≤ (↑n : ℝ) * M^n * ‖a-b‖ := by
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ a, pow_succ b, show a^n*a-b^n*b = (a^n-b^n)*a+b^n*(a-b) by noncomm_ring]
    have hp : ‖b^n‖ ≤ M^n := (norm_pow_le b n).trans (pow_le_pow_left₀ (norm_nonneg b) hb n)
    calc
      _ ≤ ‖(a^n-b^n)*a‖ + ‖b^n*(a-b)‖ := norm_add_le _ _
      _ ≤ ((↑n : ℝ) * M^n * ‖a-b‖) * M + M^n * ‖a-b‖ :=
        add_le_add ((norm_mul_le _ _).trans (mul_le_mul ih ha (norm_nonneg _) (by positivity)))
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _)))
      _ ≤ (↑(n+1) : ℝ)*M^(n+1)*‖a-b‖ := by
        rw [Nat.cast_add, Nat.cast_one, pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left hM (show 0 ≤ M^n * ‖a-b‖ by positivity)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]

/-- Euler products for the two-midpoint expansion. Time is fixed before the
limit, so the remainder is required only at the specific supported chord. -/
theorem euler_limit {D : ℝ → End E} {J : End E} {t : ℝ} (ht : 0 < t)
    (hD : (fun e => D e - 1 - e^2 • J) =o[𝓝 0] (fun e => e^2)) :
    Tendsto (fun n : ℕ => (D (Real.sqrt (t / (n+1 : ℝ))))^(n+1))
      atTop (𝓝 (NormedSpace.exp ℝ (t • J))) := by
  let h (n : ℕ) : ℝ := t/(n+1 : ℝ)
  let e (n : ℕ) : ℝ := Real.sqrt (h n)
  let U (n : ℕ) : End E := NormedSpace.exp ℝ (h n • J)
  have hhpos (n : ℕ) : 0 < h n := by dsimp [h]; positivity
  have he₂ (n : ℕ) : e n ^ 2 = h n := Real.sq_sqrt (hhpos n).le
  have hn : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hh : Tendsto h atTop (𝓝 0) := by
    simpa only [h, div_eq_mul_inv, mul_zero] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hn : Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹) atTop (𝓝 0))
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e, Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hh
  have hExp : (fun x : ℝ => NormedSpace.exp ℝ (x • J) - 1 - x • J) =o[𝓝 0] (fun x => x) := by
    have hd := (hasDerivAt_exp_smul_const J (0 : ℝ)).isLittleO
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one, sub_zero] using hd
  have hA : (fun n => D (e n) - 1 - h n • J) =o[atTop] h :=
    ((hD.comp_tendsto he).congr_left (fun n => by simp [he₂])).congr_right (fun n => he₂ n)
  have hB : (fun n => U n - 1 - h n • J) =o[atTop] h := hExp.comp_tendsto hh
  have hDiff : (fun n => D (e n) - U n) =o[atTop] h :=
    (hA.sub hB).congr_left (fun n => by abel)
  let C := ‖J‖+1
  have hC : 0 ≤ C := by positivity
  have bound {V : ℕ → End E} (hv : (fun n => V n - 1 - h n • J) =o[atTop] h) :
      ∀ᶠ n in atTop, ‖V n‖ ≤ 1 + h n * C := by
    filter_upwards [hv.bound (by norm_num : (0 : ℝ) < 1)] with n H
    have hform : V n = (1 + h n • J) + (V n - 1 - h n • J) := by abel
    calc
      ‖V n‖ ≤ ‖1 + h n • J‖ + ‖V n - 1 - h n • J‖ := by
        conv_lhs => rw [hform]
        exact norm_add_le _ _
      _ ≤ ‖(1 : End E)‖ + ‖h n • J‖ + (1 : ℝ) * ‖h n‖ := by
        exact add_le_add (norm_add_le _ _) H
      _ ≤ 1 + h n * C := by
        rw [norm_smul (h n) J, Real.norm_eq_abs, abs_of_pos (hhpos n), norm_one]
        dsimp [C]
        ring_nf
        rfl
  have hU (n : ℕ) : (U n)^(n+1) = NormedSpace.exp ℝ (t • J) := by
    have hns : (n+1) • (h n • J) = t • J := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1
      push_cast
      dsimp [h]
      field_simp
    exact (NormedSpace.exp_nsmul (n+1) (h n • J)).symm.trans (congrArg _ hns)
  apply Metric.tendsto_atTop.2
  intro η hη
  let δ := η/(2*t*Real.exp (t*C))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hev : ∀ᶠ n in atTop, ‖(D (e n))^(n+1) - NormedSpace.exp ℝ (t • J)‖ < η := by
    filter_upwards [bound hA, bound hB, hDiff.bound hδ] with n ha hb hd
    let M := 1+h n*C
    have hM : 1 ≤ M := le_add_of_nonneg_right (mul_nonneg (hhpos n).le hC)
    have hpow : M^(n+1) ≤ Real.exp (t*C) := by
      calc
        _ ≤ (Real.exp (h n*C))^(n+1) :=
          pow_le_pow_left₀ (zero_le_one.trans hM) (by simpa [M, add_comm] using Real.add_one_le_exp (h n*C)) _
        _ = _ := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          dsimp [h]
          field_simp
    have hh_mul : (↑(n+1) : ℝ) * h n = t := by push_cast; dsimp [h]; field_simp
    rw [← hU n]
    calc
      _ ≤ (↑(n+1) : ℝ) * M^(n+1) * ‖D (e n)-U n‖ := pow_error hM ha hb _
      _ ≤ (↑(n+1) : ℝ) * Real.exp (t*C) * (δ*h n) := by
        rw [Real.norm_eq_abs, abs_of_pos (hhpos n)] at hd
        gcongr
      _ = η/2 := by
        rw [show (↑(n+1) : ℝ)*Real.exp (t*C)*(δ*h n) =
          ((↑(n+1) : ℝ)*h n) * Real.exp (t*C)*δ by ring, hh_mul]
        dsimp [δ]
        field_simp
        ring
      _ < η := by linarith
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 hev
  exact ⟨n, fun m hm => by simpa only [dist_eq_norm, e, h] using hn m hm⟩

/-- An expansion by actual cone-preserving maps gives positivity of the
curvature exponential. The cone need only be closed. -/
theorem exp_mapsTo_of_expansion {K : Set E} (hK : IsClosed K) {D : ℝ → End E} {J : End E}
    (hmap : ∀ᶠ e in 𝓝 0, MapsTo (D e) K K)
    (hD : (fun e => D e - 1 - e^2 • J) =o[𝓝 0] (fun e => e^2))
    {t : ℝ} (ht : 0 ≤ t) : MapsTo (⇑(NormedSpace.exp ℝ (t • J) : End E)) K K := by
  rcases ht.eq_or_lt with rfl | hp
  · rw [zero_smul, NormedSpace.exp_zero]
    exact fun _ hx => hx
  intro w hw
  have hlim := euler_limit hp hD
  have hn : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun n : ℕ => t / (n+1 : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hn : Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹) atTop (𝓝 0))
  have he : Tendsto (fun n : ℕ => Real.sqrt (t/(n+1 : ℝ))) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hh
  have pow_mem {B : End E} (hB : MapsTo B K K) (n : ℕ) : (B^n) w ∈ K := by
    induction n with
    | zero => simpa using hw
    | succ n ih =>
      rw [pow_succ']
      exact hB ih
  exact hK.mem_of_tendsto ((ContinuousLinearMap.apply ℝ E w).continuous.tendsto _ |>.comp hlim)
    ((he.eventually hmap).mono fun n hn => by
      change (D (Real.sqrt (t/(n+1 : ℝ)))^(n+1)) w ∈ K
      exact pow_mem hn (n+1))

omit [CompleteSpace E] [Nontrivial E] in
/-- Removing the first derivative term in a nonlinear spray variation. The
input is the coordinate linear system along the particular chord. -/
theorem variation_in_parallel_frame {y v : ℝ → E} {B B' C : ℝ → End E}
    (P : ParallelFrame B)
    (hy : ∀ u ∈ Icc 0 (1 : ℝ), HasDerivWithinAt y (v u) (Icc 0 1) u)
    (hv : ∀ u ∈ Icc 0 (1 : ℝ),
      HasDerivWithinAt v (-(C u (y u)) - (2 : ℝ) • B u (v u)) (Icc 0 1) u)
    (hB : ∀ u ∈ Icc 0 (1 : ℝ), HasDerivWithinAt B (B' u) (Icc 0 1) u) :
    let Y := fun u => P.Q u (y u)
    let W := fun u => P.Q u (v u + B u (y u))
    ∀ u ∈ Icc 0 (1 : ℝ),
      HasDerivWithinAt Y (W u) (Icc 0 1) u ∧
      HasDerivWithinAt W
        (-(P.Q u ((C u - B' u - (B u)^2) (P.P u (Y u))))) (Icc 0 1) u := by
  dsimp only
  intro u hu
  constructor
  · simpa only [comp_apply, map_add, add_comm] using (P.Qderiv u hu).clm_apply (hy u hu)
  · have h := (P.Qderiv u hu).clm_apply ((hv u hu).add ((hB u hu).clm_apply (hy u hu)))
    convert h using 1
    simp only [P.PQ u hu, pow_two, mul_apply, comp_apply, sub_apply,
      map_add, map_sub, map_neg, map_smul, two_smul]
    abel

omit [CompleteSpace E] [Nontrivial E] in
/-- The actual logarithm support on a chord-closed set is the polar of its
closed arc cone. This formulation assumes only the chart identities at the
base point, and therefore also covers singular contacts. -/
theorem log_support_iff {Q : Set E} {q : E} {exp log : E → E}
    (he₀ : exp 0 = q) (hl₀ : log q = 0)
    (he : HasFDerivAt exp (ContinuousLinearMap.id ℝ E) 0)
    (hl : HasFDerivAt log (ContinuousLinearMap.id ℝ E) q)
    (hrad : ∀ x ∈ Q, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → exp (s • log x) ∈ Q)
    (m : E →L[ℝ] ℝ) :
    (∀ x ∈ Q, m (log x) ≤ 0) ↔ ∀ w ∈ tangentCone Q q, m w ≤ 0 := by
  rw [tangentCone_eq_positiveLogCone he₀ hl₀ he hl hrad]
  constructor
  · intro hm
    apply closure_minimal _ (isClosed_le m.continuous continuous_const)
    rintro w ⟨x, hx, s, hs, rfl⟩
    simpa only [mem_setOf_eq, map_smul, smul_eq_mul] using
      mul_nonpos_of_nonneg_of_nonpos hs (hm x hx)
  · intro hm x hx
    apply hm
    exact subset_closure ⟨x, hx, 1, zero_le_one, one_smul ℝ _⟩

/-- The adjoint curvature exponential preserves supports of the selected
chords once the two-midpoint derivative expansion is known. -/
theorem two_midpoint_support_semigroup {B : E × E → E} {p : E}
    (g : ShortExponential B p) {q : E} {Q : Set E} (hq : q ∈ Q)
    (hmid : ∀ ab ∈ g.segmentDomain, ab.1 ∈ Q → ab.2 ∈ Q → midpoint g ab.1 ab.2 ∈ Q)
    {left right : ℝ → E} {J : End E}
    (hloc : ∀ᶠ e in 𝓝 0, left e ∈ Q ∧ right e ∈ Q ∧
      (right e, q) ∈ g.segmentDomain ∧ (left e, midpoint g (right e) q) ∈ g.segmentDomain)
    (hfix : ∀ᶠ e in 𝓝 0, twoMidpoint g (left e) (right e) q = q ∧
      DifferentiableAt ℝ (twoMidpoint g (left e) (right e)) q)
    (hexp : (fun e => (4 : ℝ) • fderiv ℝ (twoMidpoint g (left e) (right e)) q -
      1 - e^2 • J) =o[𝓝 0] (fun e => e^2))
    {t : ℝ} (ht : 0 ≤ t) (m : E →L[ℝ] ℝ) (hm : ∀ w ∈ tangentCone Q q, m w ≤ 0) :
    ∀ w ∈ tangentCone Q q, (m.comp (NormedSpace.exp ℝ (t • J))) w ≤ 0 := by
  have hmap : ∀ᶠ e in 𝓝 (0 : ℝ),
      MapsTo (⇑((4 : ℝ) • fderiv ℝ (twoMidpoint g (left e) (right e)) q))
        (tangentCone Q q) (tangentCone Q q) := by
    filter_upwards [hloc, hfix] with e ⟨hl, hr, hi, ho⟩ ⟨he, hd⟩ w hw
    have h := derivative_preserves_cone he hd.hasFDerivAt (twoMidpoint_mem_near g hl hr hmid hi ho) hw
    exact smul_mem_tangentCone hq (by norm_num) h
  intro w hw
  exact hm _ (exp_mapsTo_of_expansion (tangentCone_closed Q q) hmap hexp ht hw)

/-- Transported position fields of the chart's two-endpoint variations. -/
def MidpointFields {B : E × E → E} {p : E} (g : ShortExponential B p)
    (γ : ℝ → E × E) (P Q A : ℝ → End E) : Prop :=
  ∀ s t : ℝ, s ∈ Icc 0 (1 : ℝ) → t ∈ Icc 0 (1 : ℝ) →
      DifferentiableAt ℝ (midpoint g (γ s).1) (γ t).1 ∧
      midpoint g (γ s).1 (γ t).1 = (γ ((s + t) / 2)).1 ∧
      ∀ w : E, ∃ y dy : ℝ → E, y 0 = 0 ∧ y 1 = w ∧
        y (1 / 2) = Q ((s + t) / 2) (fderiv ℝ (midpoint g (γ s).1) (γ t).1 (P t w)) ∧
        ∀ u ∈ Icc 0 (1 : ℝ),
          HasDerivWithinAt y (dy u) (Icc 0 1) u ∧
          HasDerivWithinAt dy (-((t - s) ^ 2) • A (s + (t - s) * u) (y u))
            (Icc 0 1) u

/-- From endpoint boundary fields to the semigroup on the actual closed
arc cone at an open chord. The boundary fields may have nonaffine velocity
dependence in their originating spray. -/
theorem support_semigroup_of_endpoint_fields {B : E × E → E} {p : E}
    (g : ShortExponential B p) (γ : ℝ → E × E)
    (P Q A : ℝ → End E) {a : ℝ} {J : End E} {K : Set E}
    (hnh : Icc 0 (1 : ℝ) ∈ 𝓝 a) (hc : ContinuousAt A a)
    (hA : A a = (Q a).comp (J.comp (P a)))
    (hPQ : ∀ u ∈ Icc 0 (1 : ℝ), ∀ w, P u (Q u w) = w)
    (hpair : MidpointFields g γ P Q A)
    (hdom : ∀ s ∈ Icc 0 (1 : ℝ), ∀ t ∈ Icc 0 (1 : ℝ), ((γ s).1, (γ t).1) ∈ g.segmentDomain)
    (hγ : ∀ᶠ s in 𝓝 a, (γ s).1 ∈ K) (hq : (γ a).1 ∈ K)
    (hmid : ∀ ab ∈ g.segmentDomain, ab.1 ∈ K → ab.2 ∈ K → midpoint g ab.1 ab.2 ∈ K)
    {t : ℝ} (ht : 0 ≤ t) (m : E →L[ℝ] ℝ)
    (hm : ∀ w ∈ tangentCone K (γ a).1, m w ≤ 0) :
    ∀ w ∈ tangentCone K (γ a).1, (m.comp (NormedSpace.exp ℝ (t • J))) w ≤ 0 := by
  let left (e : ℝ) := (γ (a-e)).1
  let right (e : ℝ) := (γ (a+2*e)).1
  have ha : a ∈ Icc 0 (1 : ℝ) := mem_of_mem_nhds hnh
  have hL : Tendsto (fun e : ℝ => a-e) (𝓝 0) (𝓝 a) := by
    have h : ContinuousAt (fun e : ℝ => a-e) 0 := by fun_prop
    simpa using h.tendsto
  have hR : Tendsto (fun e : ℝ => a+2*e) (𝓝 0) (𝓝 a) := by
    have h : ContinuousAt (fun e : ℝ => a+2*e) 0 := by fun_prop
    simpa using h.tendsto
  have hM : Tendsto (fun e : ℝ => a+e) (𝓝 0) (𝓝 a) := by
    have h : ContinuousAt (fun e : ℝ => a+e) 0 := by fun_prop
    simpa using h.tendsto
  have hloc : ∀ᶠ e in 𝓝 0, left e ∈ K ∧ right e ∈ K ∧
      (right e, (γ a).1) ∈ g.segmentDomain ∧
      (left e, midpoint g (right e) (γ a).1) ∈ g.segmentDomain := by
    filter_upwards [hL.eventually hγ, hR.eventually hγ, hL.eventually hnh,
      hR.eventually hnh, hM.eventually hnh] with e hle hre hls hrs hms
    refine ⟨hle, hre, hdom _ hrs _ ha, ?_⟩
    have hmidpoint := (hpair _ _ hrs ha).2.1
    rw [show (a+2*e+a)/2 = a+e by ring] at hmidpoint
    change ((γ (a-e)).1, midpoint g (γ (a+2*e)).1 (γ a).1) ∈ g.segmentDomain
    rw [hmidpoint]
    exact hdom _ hls _ hms
  obtain ⟨hfix, he⟩ := two_midpoint_expansion_of_fields g γ P Q A hnh hc hPQ hpair
  rw [hA] at he
  exact two_midpoint_support_semigroup g hq hmid hloc hfix (remove_frame (hPQ _ ha) he) ht m hm

omit [CompleteSpace E] [Nontrivial E] in
/-- A fixed positive spatial scale poses no uniformity condition on the
midpoint limit. Apply the scaled semigroup at time `t/r²`. -/
theorem unscaled_time {J : End E} {r t : ℝ} (hr : r ≠ 0) :
    NormedSpace.exp ℝ ((t/r^2) • (r^2 • J)) = NormedSpace.exp ℝ (t • J) := by
  rw [smul_smul, div_mul_cancel₀ _ (pow_ne_zero _ hr)]

end
end KKM.SprayMidpointSemigroup
