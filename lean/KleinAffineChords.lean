import RealSpaceFormChords
import SymmetricNegativeTrace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Metric Set
open scoped Topology InnerProductSpace

namespace KKM.KleinAffineChords

open GaussLemma NormalChartLength ManifoldLength RealSpaceFormChart

private theorem logistic_parameter (l r : ℝ) (hl : l < 0) (hr : 1 < r) :
    ∃ s : ℝ → ℝ, ∃ c : ℝ, s 0 = 0 ∧ s 1 = 1 ∧
      MapsTo s (Icc 0 1) (Icc 0 1) ∧
      ∀ t, HasDerivAt s (c * (s t-l) * (r-s t)) t := by
  let a := (-l)/r
  let b := (1-l)/(r-1)
  have ha : 0 < a := div_pos (by linarith) (by linarith)
  have hb : 0 < b := div_pos (by linarith) (by linarith)
  have hba : a < b := by
    apply (div_lt_div_iff₀ (by linarith : 0 < r) (by linarith : 0 < r-1)).mpr
    nlinarith
  let k := Real.log (b/a)
  let B (t : ℝ) := a * Real.exp (t*k)
  let s (t : ℝ) := (l+r*B t)/(1+B t)
  have hB (t : ℝ) : 0 < B t := mul_pos ha (Real.exp_pos _)
  have hden (t : ℝ) : 0 < 1+B t := by linarith [hB t]
  have hB0 : B 0 = a := by simp [B]
  have hB1 : B 1 = b := by
    rw [show B 1 = a * Real.exp k by simp [B],show k = Real.log (b/a) from rfl,
      Real.exp_log (div_pos hb ha)]
    field_simp
  have h0 : s 0 = 0 := by
    unfold s
    rw [hB0]
    apply div_eq_zero_iff.mpr
    left
    dsimp [a]
    field_simp
    ring
  have h1 : s 1 = 1 := by
    unfold s
    rw [hB1]
    apply (div_eq_iff (by rw [← hB1]; exact (hden 1).ne')).mpr
    dsimp [b]
    field_simp [show r-1 ≠ 0 by linarith]
    ring
  have hk : 0 < k := Real.log_pos ((one_lt_div ha).mpr hba)
  have hder (t : ℝ) : HasDerivAt s ((k/(r-l)) * (s t-l) * (r-s t)) t := by
    have hd₀ := (((hasDerivAt_id t).mul_const k).exp).const_mul a
    have hd : HasDerivAt B (k * B t) t := by
      convert hd₀ using 1 <;> simp [B] <;> ring
    have h := ((hd.const_mul r).const_add l).div (hd.const_add 1) (hden t).ne'
    convert h using 1
    change _ = (r * (k * B t) * (1+B t) - (l+r*B t) * (k * B t)) / (1+B t)^2
    dsimp only [s]
    field_simp [(hden t).ne',show r-l ≠ 0 by linarith]
    ring
  have hsub (t : ℝ) : 0 < s t-l ∧ 0 < r-s t := by
    have hr' : 0 < r-l := by linarith
    constructor
    · unfold s
      rw [sub_pos,lt_div_iff₀ (hden t)]
      nlinarith [mul_pos hr' (hB t)]
    · unfold s
      rw [sub_pos,div_lt_iff₀ (hden t)]
      linarith
  have hmono : StrictMono s := by
    apply strictMono_of_deriv_pos
    intro t
    rw [(hder t).deriv]
    exact mul_pos (mul_pos (div_pos hk (by linarith)) (hsub t).1) (hsub t).2
  exact ⟨s,k/(r-l),h0,h1,fun t ht => ⟨h0 ▸ hmono.monotone ht.1,h1 ▸ hmono.monotone ht.2⟩,hder⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every straight segment inside a negative Klein chart admits a smooth
affine parametrization of the actual model connection. -/
theorem exists_affine_chord (k : ℝ) (hk : k < 0)
    {a b : E} (ha : a ∈ domain k) (hb : b ∈ domain k) :
    ∃ γ : ChartCurve (domain k) a b, IsAffine (model k) γ := by
  classical
  by_cases heq : b = a
  · subst b
    let γ : ChartCurve (domain k) a a :=
      ⟨fun _ => a,fun _ => 0,rfl,rfl,fun _ _ => ha,
        fun t _ => hasDerivWithinAt_const t _ _,continuousOn_const⟩
    exact ⟨γ,fun t _ => by simpa [γ] using hasDerivWithinAt_const t times (0:E)⟩
  let u := b-a
  let p (s : ℝ) := a+s • u
  let A := density k a
  let B := 2*k*⟪a,u⟫_ℝ
  let C := k*⟪u,u⟫_ℝ
  have hA : 0 < A := ha
  have hC : C < 0 := mul_neg_of_neg_of_pos hk
    (real_inner_self_pos.mpr (sub_ne_zero.mpr heq))
  have hpoly (s : ℝ) : density k (p s) = A+B*s+C*s^2 := by
    dsimp [density,p,A,B,C]
    rw [inner_add_left,inner_add_right,inner_add_right,real_inner_smul_left,
      real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,real_inner_comm u a]
    ring
  let D := Real.sqrt (B^2-4*C*A)
  have hDs : 0 < B^2-4*C*A := by nlinarith [mul_neg_of_neg_of_pos hC hA,sq_nonneg B]
  have hD2 : D^2 = B^2-4*C*A := Real.sq_sqrt hDs.le
  have hD : 0 < D := Real.sqrt_pos.mpr hDs
  have hDabs : |B| < D := by
    have h := sq_abs B
    nlinarith [hD2,mul_neg_of_neg_of_pos hC hA,abs_nonneg B]
  let l := (-B+D)/(2*C)
  let r := (-B-D)/(2*C)
  have hl : l < 0 := div_neg_of_pos_of_neg (by linarith [le_abs_self B]) (by linarith)
  have hfactor (s : ℝ) : density k (p s) = (-C)*(s-l)*(r-s) := by
    rw [hpoly]
    dsimp only [l,r]
    field_simp [hC.ne]
    linear_combination C*hD2
  have hp1 : p 1 = b := by simp [p,u]
  have hr : 1 < r := by
    by_contra! hn
    have hle : r-1 ≤ 0 := sub_nonpos.mpr hn
    have h := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (neg_nonneg.mpr hC.le) (by linarith : 0 ≤ 1-l)) hle
    have hpos : 0 < density k (p 1) := hp1 ▸ hb
    rw [hfactor] at hpos
    exact (not_lt_of_ge h) hpos
  obtain ⟨s,c,h0,h1,hs,hder⟩ := logistic_parameter l r hl hr
  let K := c/(-C)
  have hder' (t : ℝ) : HasDerivAt s (K * density k (p (s t))) t := by
    convert hder t using 1
    rw [hfactor]
    dsimp only [K]
    field_simp [hC.ne]
    ring
  let pos := p ∘ s
  let vel (t : ℝ) := (K * density k (pos t)) • u
  have hpos (t : ℝ) : HasDerivAt pos (vel t) t := by
    simpa only [pos,p,vel,Function.comp_apply] using ((hder' t).smul_const u).const_add a
  have hpDom (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : pos t ∈ domain k := by
    change 0 < density k (p (s t))
    rw [hfactor]
    exact mul_pos (mul_pos (neg_pos.mpr hC) (by linarith [(hs ht).1])) (by linarith [(hs ht).2])
  have hvcont : Continuous vel :=
    (continuous_const.mul ((density_smooth k).continuous.comp
      (continuous_iff_continuousAt.mpr fun t => (hpos t).continuousAt))).smul continuous_const
  refine ⟨⟨pos,vel,by simp [pos,p,h0],by simpa [pos,h1] using hp1,
    hpDom,fun t _ => (hpos t).hasDerivWithinAt,hvcont.continuousOn⟩,?_⟩
  intro t ht
  have hd := ((density_deriv k (pos t)).comp_hasDerivAt t (hpos t)).const_mul K
  have hv := hd.smul_const u
  have hpos' : 0 < density k (pos t) := hpDom t ht
  apply hv.hasDerivWithinAt.congr_deriv
  change (K * (((2*k) • innerSL ℝ (pos t)) (vel t))) • u = -((model k).Γ (pos t) (vel t) (vel t))
  rw [Γ_apply]
  simp only [vel,ContinuousLinearMap.smul_apply,innerSL_apply,smul_eq_mul,real_inner_smul_right,
    ← add_smul,neg_smul,smul_smul,neg_neg]
  rw [← neg_smul]
  congr 1
  field_simp [hpos'.ne']
  ring

#print axioms exists_affine_chord

end KKM.KleinAffineChords
