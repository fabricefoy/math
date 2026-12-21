import EinsteinPolarChord
import ShortRadialTriangle
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The variational contact used for the repeated-Weyl hull criterion. -/

open Filter Set Metric
open scoped InnerProductSpace Topology

namespace KKM.MaximizingHullContact

open KKM.ProductHullContact KKM.TangentChord KKM.EinsteinPolarChord

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Projection to the two generator directions, when they are orthonormal. -/
noncomputable def plane (u v : E) : E →L[ℝ] E :=
  (innerSL ℝ u).smulRight u + (innerSL ℝ v).smulRight v

noncomputable def normal (u v : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - plane u v

@[simp] theorem plane_apply (u v x : E) :
    plane u v x = ⟪u,x⟫_ℝ • u + ⟪v,x⟫_ℝ • v := rfl

@[simp] theorem normal_apply (u v x : E) : normal u v x = x - plane u v x := rfl

theorem plane_selfAdjoint (u v x y : E) :
    ⟪plane u v x,y⟫_ℝ = ⟪x,plane u v y⟫_ℝ := by
  simp only [plane_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm x u, real_inner_comm x v]
  ring

theorem normal_selfAdjoint (u v x y : E) :
    ⟪normal u v x,y⟫_ℝ = ⟪x,normal u v y⟫_ℝ := by
  simp only [normal_apply, inner_sub_left, inner_sub_right, plane_selfAdjoint]

/-- The Euclidean bounds and exact orthogonality used in the contact argument. -/
structure OrthonormalPair (u v : E) : Prop where
  left_unit : ⟪u,u⟫_ℝ = 1
  right_unit : ⟪v,v⟫_ℝ = 1
  orthogonal : ⟪u,v⟫_ℝ = 0

namespace OrthonormalPair

variable {u v : E} (h : OrthonormalPair u v)
include h

theorem plane_left : plane u v u = u := by
  have hvu : ⟪v,u⟫_ℝ = 0 := (real_inner_comm u v).trans h.orthogonal
  simp [h.left_unit, hvu]

theorem plane_right : plane u v v = v := by
  simp [h.right_unit, h.orthogonal]

theorem plane_plane (x : E) : plane u v (plane u v x) = plane u v x := by
  conv_lhs => arg 2; rw [plane_apply]
  rw [map_add, map_smul, map_smul, h.plane_left, h.plane_right]
  rfl

theorem plane_normal (x : E) : plane u v (normal u v x) = 0 := by
  rw [normal_apply, map_sub, h.plane_plane, sub_self]

theorem normal_plane (x : E) : normal u v (plane u v x) = 0 := by
  rw [normal_apply, h.plane_plane, sub_self]

theorem normal_normal (x : E) : normal u v (normal u v x) = normal u v x := by
  rw [normal_apply u v (normal u v x), h.plane_normal, sub_zero]

theorem norm_left : ‖u‖ = 1 := by
  have hh := h.left_unit
  rw [real_inner_self_eq_norm_sq] at hh
  nlinarith [norm_nonneg u]

theorem norm_right : ‖v‖ = 1 := by
  have hh := h.right_unit
  rw [real_inner_self_eq_norm_sq] at hh
  nlinarith [norm_nonneg v]

theorem norm_plane_le (x : E) : ‖plane u v x‖ ≤ ‖x‖ := by
  have hh : ⟪plane u v x,plane u v x⟫_ℝ = ⟪plane u v x,x⟫_ℝ := by
    rw [← plane_selfAdjoint, h.plane_plane]
  have hl := real_inner_le_norm (plane u v x) x
  rw [← hh, real_inner_self_eq_norm_sq] at hl
  nlinarith [norm_nonneg (plane u v x), norm_nonneg x]

end OrthonormalPair

/-- The maximized quantity, with the factor one half absorbed into the
gradient convention. -/
noncomputable def objective (u v d y : E) (r A : ℝ) (q : E) : ℝ :=
  ‖normal u v q - r ^ 2 • d‖ ^ 2 - (A * r ^ 2) * ‖plane u v q - y‖ ^ 2

noncomputable def halfGradient (u v d y : E) (r A : ℝ) (q : E) : E :=
  (normal u v q - r ^ 2 • d) - (A * r ^ 2) • (plane u v q - y)

theorem objective_hasFDerivAt {u v d y : E} (h : OrthonormalPair u v)
    (hd : plane u v d = 0) (hy : plane u v y = y) (r A : ℝ) (q : E) :
    HasFDerivAt (objective u v d y r A) (innerSL ℝ ((2 : ℝ) • halfGradient u v d y r A q)) q := by
  have hn := ((normal u v).hasFDerivAt (x := q)).sub_const (r ^ 2 • d)
  have hp := ((plane u v).hasFDerivAt (x := q)).sub_const y
  have H := hn.norm_sq.sub (hp.norm_sq.const_mul (A * r ^ 2))
  convert H using 1
  ext z
  simp only [innerSL_apply, halfGradient, real_inner_smul_left, inner_sub_left,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply]
  rw [← normal_selfAdjoint, ← plane_selfAdjoint]
  simp only [map_sub, map_smul, h.normal_normal, h.plane_plane, hy]
  have hnd : normal u v d = d := by simp [hd]
  rw [← normal_selfAdjoint, hnd, ← plane_selfAdjoint, hy]
  ring

theorem outward_at_maximizer {u v d y q : E} (h : OrthonormalPair u v)
    (hd : plane u v d = 0) (hy : plane u v y = y) {r A : ℝ} {Q : Set E}
    (hm : IsMaxOn (objective u v d y r A) Q q) :
    halfGradient u v d y r A q ∈ outward (tangentCone Q q) := by
  have H := outward_of_isMaxOn (objective_hasFDerivAt h hd hy r A q) hm
  intro x hx
  have hh := H x hx
  rw [real_inner_smul_left] at hh
  linarith

/-- Maximizing on the compact hull gives a definite planar depth. The
comparison point can be any hull point with the chosen planar coordinate. -/
theorem maximizer_depth {u v d y z q : E} {r A C ε : ℝ} {Q : Set E}
    (hz : z ∈ Q) (hzY : plane u v z = y)
    (hslab : ∀ x ∈ Q, ‖normal u v x‖ ≤ C * r ^ 2)
    (hr : 0 < r) (hA : 0 < A) (hε : 0 < ε)
    (hd : C < ‖d‖) (hdepth : (C + ‖d‖) ^ 2 < A * ε ^ 2)
    (hq : q ∈ Q) (hmax : IsMaxOn (objective u v d y r A) Q q) :
    ‖plane u v q - y‖ < ε * r := by
  have hpos : 0 < objective u v d y r A z := by
    have hn : normal u v z - r ^ 2 • d ≠ 0 := by
      intro he
      have hh := hslab z hz
      rw [sub_eq_zero.mp he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)] at hh
      exact (not_le_of_gt hd) (le_of_mul_le_mul_left (by linarith only [hh]) (sq_pos_of_pos hr))
    simpa only [objective, hzY, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      mul_zero, sub_zero] using sq_pos_of_pos (norm_pos_iff.mpr hn)
  have hF : 0 < objective u v d y r A q := hpos.trans_le (hmax hz)
  have hn := (norm_sub_le (normal u v q) (r ^ 2 • d)).trans
    (add_le_add_right (hslab q hq) _)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)] at hn
  have hn' : ‖normal u v q - r ^ 2 • d‖ ≤ (C + ‖d‖) * r ^ 2 := by
    linarith only [hn]
  by_contra! hdist
  have hupper := pow_le_pow_left₀ (norm_nonneg _) hn' 2
  have hlower := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hε.le hr.le) hdist 2)
    (mul_nonneg hA.le (sq_nonneg r))
  have hgain := mul_lt_mul_of_pos_right hdepth (pow_pos hr 4)
  unfold objective at hF
  nlinarith only [hupper, hlower, hgain, hF]

theorem exists_maximizer {u v d y z : E} {r A C ε : ℝ} {Q : Set E}
    (hQ : IsCompact Q) (hz : z ∈ Q) (hzY : plane u v z = y)
    (hslab : ∀ x ∈ Q, ‖normal u v x‖ ≤ C * r ^ 2)
    (hr : 0 < r) (hA : 0 < A) (hε : 0 < ε)
    (hd : C < ‖d‖) (hdepth : (C + ‖d‖) ^ 2 < A * ε ^ 2) :
    ∃ q ∈ Q, IsMaxOn (objective u v d y r A) Q q ∧ ‖plane u v q - y‖ < ε * r := by
  have hcont : Continuous (objective u v d y r A) := by unfold objective; fun_prop
  obtain ⟨q,hq,hmax⟩ := hQ.exists_isMaxOn ⟨z,hz⟩ hcont.continuousOn
  exact ⟨q,hq,hmax,maximizer_depth hz hzY hslab hr hA hε hd hdepth hq hmax⟩

/-- Three generating arc directions and planar depth bound all support
vectors by the same constant, including at a singular contact. -/
theorem support_confinement {u v q m : E} (h : OrthonormalPair u v) {Q : Set E}
    {r D : ℝ} (hr : 0 < r)
    (hq : ‖plane u v q - (r / 3) • (u + v)‖ ≤ r / 12)
    (hlog : ∀ i ∈ ({0,u,v} : Set E), ∃ b ∈ tangentCone Q q,
      ‖b - (r • i - plane u v q)‖ ≤ D * r ^ 2)
    (hm : m ∈ outward (tangentCone Q q)) :
    ‖plane u v m‖ ≤ (12 * D * r) * ‖m‖ := by
  let P := plane u v
  let c := (r / 3) • (u + v)
  let B := D * r * ‖m‖ + ‖P m‖ / 12
  have hc : P c = c := by simp only [P,c,map_smul,map_add,h.plane_left,h.plane_right]
  have hpc : P (P q - c) = P q - c := by rw [map_sub,hc,h.plane_plane]
  have hp : ⟪m,P q - c⟫_ℝ ≤ ‖P m‖ * (r/12) := by
    calc
      ⟪m,P q - c⟫_ℝ = ⟪P m,P q - c⟫_ℝ := by rw [plane_selfAdjoint, hpc]
      _ ≤ ‖P m‖ * ‖P q - c‖ := real_inner_le_norm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hq (norm_nonneg _)
  have ht (i : E) (hi : i ∈ ({0,u,v} : Set E)) :
      ⟪m,i - (1/3 : ℝ) • (u + v)⟫_ℝ ≤ B := by
    obtain ⟨b,hb,herr⟩ := hlog i hi
    have hb' := hm b hb
    have he := (real_inner_le_norm m (r • i - P q - b)).trans
      (mul_le_mul_of_nonneg_left
        (show ‖r • i - P q - b‖ ≤ D * r ^ 2 by rwa [norm_sub_rev]) (norm_nonneg m))
    rw [inner_sub_right] at he
    have hq' := add_le_add he hp
    have hsum : r • (i - (1/3 : ℝ) • (u + v)) = (r • i - P q) + (P q - c) := by
      simp only [c,smul_sub,smul_smul]
      rw [show r * (1/3 : ℝ) = r / 3 by ring]
      abel
    apply le_of_mul_le_mul_left _ hr
    rw [← real_inner_smul_right, hsum, inner_add_right]
    dsimp only [B]
    nlinarith only [hq', hb']
  have h0 := ht 0 (by simp)
  have h1 := ht u (by simp)
  have h2 := ht v (by simp)
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right, inner_zero_right] at h0 h1 h2
  have twice (x : ℝ) (hh : x ≤ B) : 2 * x ≤ 2 * B :=
    mul_le_mul_of_nonneg_left hh (by norm_num)
  have habs₁ : |⟪u,m⟫_ℝ| ≤ 3 * B := by
    rw [real_inner_comm]
    apply abs_le.mpr
    constructor
    · have he := add_le_add (twice _ h0) h2
      have hh : -⟪m,u⟫_ℝ ≤ 3 * B := by convert he using 1 <;> ring
      exact neg_le.mp hh
    · have he := add_le_add (twice _ h1) h2
      convert he using 1 <;> ring
  have habs₂ : |⟪v,m⟫_ℝ| ≤ 3 * B := by
    rw [real_inner_comm]
    apply abs_le.mpr
    constructor
    · have he := add_le_add (twice _ h0) h1
      have hh : -⟪m,v⟫_ℝ ≤ 3 * B := by convert he using 1 <;> ring
      exact neg_le.mp hh
    · have he := add_le_add (twice _ h2) h1
      convert he using 1 <;> ring
  have hPm : ‖P m‖ ≤ 6 * B := by
    calc
      ‖P m‖ ≤ ‖⟪u,m⟫_ℝ • u‖ + ‖⟪v,m⟫_ℝ • v‖ := norm_add_le _ _
      _ ≤ 6 * B := by
        simp only [norm_smul, Real.norm_eq_abs, h.norm_left,h.norm_right,mul_one]
        linarith only [habs₁,habs₂]
  change ‖P m‖ ≤ _
  dsimp only [B] at hPm
  linarith only [hPm]

/-- Normalize the selected outward support with a bound depending only on
the relative error from its nonzero prescribed normal. -/
theorem normalized_near_axis {n w : E} {M B : ℝ}
    (hw : ‖w‖ = 1) (hM : 0 < M) (hB : B < M)
    (hn : ‖n - M • w‖ ≤ B) :
    n ≠ 0 ∧ ‖‖n‖⁻¹ • n‖ = 1 ∧ ‖‖n‖⁻¹ • n - w‖ ≤ (2 * B) / M := by
  have hn0 : n ≠ 0 := by
    intro he
    rw [he,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hM,hw,mul_one] at hn
    exact (not_le_of_gt hB) hn
  let z := ‖n‖⁻¹ • n
  have hz : ‖z‖ = 1 := by
    simp only [z,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn0)]
  refine ⟨hn0,hz,?_⟩
  have hzn : ‖n‖ • z = n := by
    rw [show z = ‖n‖⁻¹ • n from rfl,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn0),one_smul]
  have he : M • (z - w) = (M - ‖n‖) • z + (n - M • w) := by
    rw [sub_smul, hzn, smul_sub]
    abel
  have hnorm := abs_norm_sub_norm_le (M • w) n
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hM, hw, mul_one, norm_sub_rev] at hnorm
  have hb := (norm_add_le ((M - ‖n‖) • z) (n - M • w)).trans
    (add_le_add (show ‖(M - ‖n‖) • z‖ ≤ B by
      simpa only [norm_smul,Real.norm_eq_abs,hz,mul_one] using hnorm.trans hn) hn)
  rwa [← he, norm_smul, Real.norm_eq_abs, abs_of_pos hM, ← two_mul, mul_comm M,
    ← le_div_iff₀ hM] at hb

/-- A local maximum with a differentiable first derivative has
nonpositive second derivative. -/
theorem second_nonpos_of_max {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ᶠ t in 𝓝 a, HasDerivAt f (f' t) t)
    (hd : HasDerivAt f' b a) (hm : IsLocalMax f a) : b ≤ 0 := by
  by_contra! hb
  have ha : f' a = 0 := (hf.self_of_nhds.deriv.symm.trans hm.deriv_eq_zero)
  have hs := hd.tendsto_slope_zero_right
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < f' (a+t) := by
    filter_upwards [hs.eventually (Ioi_mem_nhds hb),self_mem_nhdsWithin] with t ht hpos
    rw [ha,sub_zero,smul_eq_mul] at ht
    exact pos_of_mul_pos_right ht (inv_nonneg.mpr hpos.le)
  let F := fun t : ℝ => f (a+t)
  have hshift : Tendsto (fun t : ℝ => a+t) (𝓝 0) (𝓝 a) := by
    simpa using (((continuous_const (y := a)).add continuous_id).continuousAt (x := (0 : ℝ))).tendsto
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (f' (a+t)) (a+t) ∧ F t ≤ F 0 := by
    have hmax : ∀ᶠ t in 𝓝 a, f t ≤ f a := hm
    simpa only [F,add_zero] using hshift.eventually (hf.and hmax)
  obtain ⟨ρ,hρ,hδ⟩ := Metric.mem_nhds_iff.mp
    (show {t : ℝ | HasDerivAt f (f' (a+t)) (a+t) ∧ F t ≤ F 0} ∈ 𝓝 0 from hn)
  obtain ⟨σ,hσ,hs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.mp hp)
  let c := min ρ σ / 2
  have hc : 0 < c := half_pos (lt_min hρ hσ)
  have hcρ : c < ρ := by dsimp [c]; linarith [min_le_left ρ σ]
  have hcσ : c < σ := (half_lt_self (lt_min hρ hσ)).trans_le (min_le_right ρ σ)
  have hdF (t : ℝ) (ht : t ∈ Icc 0 c) : HasDerivAt F (f' (a+t)) t := by
    have hball : t ∈ ball (0 : ℝ) ρ := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
      exact ht.2.trans_lt hcρ
    simpa [F] using (hδ hball).1.scomp t ((hasDerivAt_id t).const_add a)
  have hmono : StrictMonoOn F (Icc 0 c) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 c) (fun t ht => (hdF t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hdF t (Ioo_subset_Icc_self ht)).deriv]
        exact hs ⟨ht.1,ht.2.trans hcσ⟩)
  have hcc : c ∈ ball (0 : ℝ) ρ := by
    rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hc]
  exact (not_lt_of_ge (hδ hcc).2)
    (hmono (left_mem_Icc.mpr hc.le) (right_mem_Icc.mpr hc.le) hc)

/-- The second-variation estimate at an interior chord through the
maximizer. The acceleration is quadratic in its affine speed. -/
theorem normal_velocity_bound {u v d y : E} {r A B K : ℝ}
    (h : OrthonormalPair u v) (hd : plane u v d = 0) (hy : plane u v y = y)
    {q : ℝ → E} {q' : ℝ → E} {a : ℝ} {acc : E}
    (hq : ∀ᶠ t in 𝓝 a, HasDerivAt q (q' t) t)
    (ha : HasDerivAt q' acc a) (hm : IsLocalMax (objective u v d y r A ∘ q) a)
    (hG : ‖halfGradient u v d y r A (q a)‖ ≤ B * r ^ 2)
    (hacc : ‖acc‖ ≤ K * ‖q' a‖ ^ 2)
    (hA : 0 ≤ A) :
    ‖normal u v (q' a)‖ ^ 2 ≤ (A + B * K) * r ^ 2 * ‖q' a‖ ^ 2 := by
  let P := plane u v
  let N := normal u v
  let F' := fun t => 2 * ⟪halfGradient u v d y r A (q t),q' t⟫_ℝ
  have hf : ∀ᶠ t in 𝓝 a, HasDerivAt (objective u v d y r A ∘ q) (F' t) t := by
    filter_upwards [hq] with t ht
    have hh := (objective_hasFDerivAt h hd hy r A (q t)).comp_hasDerivAt t ht
    simpa only [innerSL_apply,real_inner_smul_left,F'] using hh
  have hn := (N.hasFDerivAt.comp_hasDerivAt a hq.self_of_nhds).sub_const (r ^ 2 • d)
  have hp := (P.hasFDerivAt.comp_hasDerivAt a hq.self_of_nhds).sub_const y
  have hg := hn.sub (hp.const_smul (A * r ^ 2))
  have hder := (hg.inner ℝ ha).const_mul 2
  have hnon := second_nonpos_of_max hf (show HasDerivAt F' _ a from hder) hm
  change 2 * (⟪halfGradient u v d y r A (q a), acc⟫_ℝ +
    ⟪N (q' a) - (A * r ^ 2) • P (q' a), q' a⟫_ℝ) ≤ 0 at hnon
  have hPP : ⟪P (q' a),q' a⟫_ℝ = ‖P (q' a)‖ ^ 2 := by
    change ⟪plane u v (q' a),q' a⟫_ℝ = ‖plane u v (q' a)‖ ^ 2
    rw [← real_inner_self_eq_norm_sq, ← plane_selfAdjoint, h.plane_plane]
  have hNN : ⟪N (q' a),q' a⟫_ℝ = ‖N (q' a)‖ ^ 2 := by
    change ⟪normal u v (q' a),q' a⟫_ℝ = ‖normal u v (q' a)‖ ^ 2
    rw [← real_inner_self_eq_norm_sq, ← normal_selfAdjoint, h.normal_normal]
  rw [inner_sub_left,real_inner_smul_left,hPP,hNN] at hnon
  have hpn := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (h.norm_plane_le (q' a)) 2) (mul_nonneg hA (sq_nonneg r))
  have hG₀ : 0 ≤ B * r ^ 2 := (norm_nonneg _).trans hG
  have hg' := (abs_real_inner_le_norm (halfGradient u v d y r A (q a)) acc).trans
    (mul_le_mul hG hacc (norm_nonneg _) hG₀)
  have hl := (abs_le.mp hg').1
  change ‖N (q' a)‖ ^ 2 ≤ _
  nlinarith only [hnon,hpn,hl]

section ActualHull

open KKM.ShortGeodesicChart KKM.HullInterpolation KKM.ShortHullContact
open KKM.ShortHullSlab KKM.ShortHullTrapping KKM.ShortRadialTriangle
open KKM.ShortSegmentMinimization KKM.VariationalFlow

variable [CompleteSpace E] [FiniteDimensional ℝ E]
variable {Γ : E → E →L[ℝ] E →L[ℝ] E}

/-- The based triple of the variational proof. -/
noncomputable def corner (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (r : ℝ) (u v : E) : Set E :=
  {0, g.endpoint (0, r • u), g.endpoint (0, r • v)}

private theorem eventually_pos_mul_lt {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, C * r < δ := by
  have h : Tendsto (fun r : ℝ => C * r) (𝓝[>] 0) (𝓝 (C * 0)) :=
    ((continuous_const.mul continuous_id).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  rw [mul_zero] at h
  exact h.eventually (Iio_mem_nhds hδ)

omit [FiniteDimensional ℝ E] in
private theorem eventually_corner_subset_radialHull
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (u v : E) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, corner g r u v ⊆ shortHull g (radialTriangle g r u v) := by
  have h := (eventually_radial_base_phase g hΓ u (S := univ) univ_mem).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  filter_upwards [h] with r hr
  have hmem := subset_shortHull g (radialTriangle g r u v)
  have hm : g.segment (g.endpoint (0, (-r) • u), g.endpoint (0,r • u)) (1/2) ∈
      shortHull g (radialTriangle g r u v) :=
    shortHull_segmentClosed g _ _ hr.1 (hmem (by simp [radialTriangle]))
      (hmem (by simp [radialTriangle])) _ (by constructor <;> norm_num)
  have he := congrArg Prod.fst hr.2.2
  change g.segment (g.endpoint (0,(-r) • u),g.endpoint (0,r • u)) (1/2) = 0 at he
  rw [he] at hm
  rintro x (rfl | rfl | rfl)
  · exact hm
  · exact hmem (by simp [radialTriangle])
  · exact hmem (by simp [radialTriangle])

/-- Trap the actual based hull in a linearly small ball and a quadratic slab
normal to the generator plane. -/
theorem eventually_corner_slab
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) {u v : E} (h : OrthonormalPair u v) :
    ∃ K ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
      let Q := closure (shortHull g (corner g r u v))
      IsCompact Q ∧
      (∀ ab : E × E, ab.1 ∈ Q → ab.2 ∈ Q → ab ∈ g.segmentDomain ∧
        ∀ t ∈ Icc 0 1, g.segment ab t ∈ Q) ∧
      ∀ x ∈ Q, ‖x‖ ≤ K * r ∧ ‖normal u v x‖ ≤ C * r ^ 2 := by
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.refl ℝ E
  let b := stdOrthonormalBasis ℝ E
  let l := fun i => (innerSL ℝ (b i)).comp (normal u v)
  have hzero₁ i : l i u = 0 := by
    simp [l, h.plane_left]
  have hzero₂ i : l i v = 0 := by
    simp [l, h.plane_right]
  choose D hD hb using fun i => exists_radialTriangle_slab e (l i) g hΓ u v (hzero₁ i) (hzero₂ i)
  obtain ⟨K,hK,hsize⟩ := exists_radialTriangle_slab e (0 : E →L[ℝ] ℝ) g hΓ u v
    (by simp) (by simp)
  obtain ⟨R,hR,htrap⟩ := exists_coordinateBalls_trapping e g hΓ.continuousAt
  let C := ∑ i, D i
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ => hD i)
  refine ⟨K,hK,C,hC,?_⟩
  have hall := Filter.eventually_all.2 hb
  filter_upwards [eventually_corner_subset_radialHull g hΓ u v, hsize, hall,
    eventually_pos_mul_lt hR K] with r hsub hsize hall hsmall
  let G := corner g r u v
  let Q := closure (shortHull g G)
  let W := closure (shortHull g (radialTriangle g r u v))
  have hQW : Q ⊆ W := closure_mono
    (KKM.HullStageDescent.hull_minimal _ _ hsub (KKM.HullStageDescent.hull_segmentClosed _ _))
  have hGB : G ⊆ coordinateBall e 0 (K * r) := by
    intro x hx
    have hxW := hQW (subset_closure (subset_shortHull g G hx))
    have hh := (hsize.2.2 x hxW).1
    simpa only [coordinateBall,mem_preimage, mem_closedBall,e,ContinuousLinearEquiv.refl_apply,
      dist_zero_right] using hh
  obtain ⟨_,hcompact,hsegment⟩ := compact_closed_shortHull e g hGB (htrap _ hsmall.le)
  refine ⟨hcompact,hsegment,?_⟩
  intro x hx
  have hxW := hQW hx
  refine ⟨(hsize.2.2 x hxW).1,?_⟩
  have hbnd (i) : |⟪b i,normal u v x⟫_ℝ| ≤ D i * r ^ 2 := (hall i).2.2 x hxW |>.2
  calc
    ‖normal u v x‖ = ‖∑ i, ⟪b i,normal u v x⟫_ℝ • b i‖ := congrArg norm (b.sum_repr' _).symm
    _ ≤ ∑ i, ‖⟪b i,normal u v x⟫_ℝ • b i‖ := norm_sum_le _ _
    _ ≤ ∑ i, D i * r ^ 2 := Finset.sum_le_sum (fun i _ => by
      rw [norm_smul,Real.norm_eq_abs,b.orthonormal.norm_eq_one i,mul_one]
      exact hbnd i)
    _ = C * r ^ 2 := by rw [Finset.sum_mul]

omit [FiniteDimensional ℝ E] in
private theorem segment_deriv_at_rest
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) {a b : ℝ → E} {a' b' : E}
    (ha : HasDerivAt a a' 0) (hb : HasDerivAt b b' 0)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivAt (fun r => g.segment (a r,b r) t) (a' + t • (b' - a')) 0 := by
  have hp : g.endpointPair (0,0) = (0,0) := by
    change ((0 : E),g.endpoint (0,0)) = (0,0)
    rw [g.endpoint_at_rest]
  have hin : HasStrictFDerivAt g.endpointChart.symm
      ((ShortExponential.endpointLinear (E := E)).symm.toContinuousLinearMap) (0,0) := by
    simpa only [ShortExponential.endpointChart, HasStrictFDerivAt.localInverse_def, hp] using
      g.endpointPair_strict.to_localInverse
  have hlog := hin.hasFDerivAt.comp_hasDerivAt_of_eq 0 (ha.prodMk hb) (by simp [ha0,hb0])
  have hvel : HasDerivAt (fun r => pairLog g (a r) (b r)) (b' - a') 0 := by
    exact hlog.snd
  have hargs := ha.prodMk (hvel.const_smul t)
  have hzero : (a 0,t • pairLog g (a 0) (b 0)) = (0,0) := by
    simp [ha0,hb0,pairLog_diagonal g g.segmentDomain_base]
  have he := g.endpoint_strict.hasFDerivAt.comp_hasDerivAt_of_eq 0 hargs hzero.symm
  obtain ⟨U,hU,hU0,_,hUrad⟩ := exists_contact_neighborhood g (christoffel_spray_contDiffAt hΓ)
    christoffel_quadratic
  have hUab : ∀ᶠ r in 𝓝 0, a r ∈ U ∧ b r ∈ U := by
    have haU : ∀ᶠ r in 𝓝 0, a r ∈ U := ha.continuousAt (hU.mem_nhds (ha0.symm ▸ hU0))
    have hbU : ∀ᶠ r in 𝓝 0, b r ∈ U := hb.continuousAt (hU.mem_nhds (hb0.symm ▸ hU0))
    exact haU.and hbU
  have heq : (fun r => g.segment (a r,b r) t) =ᶠ[𝓝 0]
      (fun r => g.endpoint (a r,t • pairLog g (a r) (b r))) :=
    hUab.mono fun r hr => ((hUrad _ hr.1 _ hr.2).2 _ ht).2.symm
  exact he.congr_of_eventuallyEq heq

omit [FiniteDimensional ℝ E] in
noncomputable def cornerCompetitor (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (r : ℝ) (u v : E) : E :=
  g.segment (0,g.segment (g.endpoint (0,r • u),g.endpoint (0,r • v)) (1/2)) (2/3)

/-- The midpoint of the positive edge, followed by two thirds of the
radial segment from the origin, has the desired first-order centroid. -/
theorem eventually_corner_competitor_point
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) {u v : E} (h : OrthonormalPair u v) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let z := cornerCompetitor g r u v
      z ∈ shortHull g (corner g r u v) ∧
        ‖plane u v z - (r / 3) • (u + v)‖ ≤ r / 24 := by
  let f := fun r : ℝ => g.endpoint (0,r • u)
  let k := fun r : ℝ => g.endpoint (0,r • v)
  let m := fun r : ℝ => g.segment (f r,k r) (1/2)
  let z := fun r : ℝ => g.segment (0,m r) (2/3)
  have hd (x : E) : HasDerivAt (fun r : ℝ => g.endpoint (0,r • x)) x 0 := by
    have hh := (hasDerivAt_const (0 : ℝ) (0 : E)).prodMk
      ((hasDerivAt_id (0 : ℝ)).smul_const x)
    have he := g.endpoint_strict.hasFDerivAt.comp_hasDerivAt_of_eq 0 hh (by simp)
    have he' : ((ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)
        ((0 : E),(1 : ℝ) • x)) = x := by change 0 + (1 : ℝ) • x = x; simp
    rwa [he'] at he
  have hf0 : f 0 = 0 := by
    change g.endpoint (0,(0 : ℝ) • u) = 0
    rw [zero_smul,g.endpoint_at_rest]
  have hk0 : k 0 = 0 := by
    change g.endpoint (0,(0 : ℝ) • v) = 0
    rw [zero_smul,g.endpoint_at_rest]
  have hm0 : m 0 = 0 := by
    have hh := g.segment_constant g.segmentDomain_base (show (1/2 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    simpa only [m,hf0,hk0] using hh
  have hz0 : z 0 = 0 := by
    have hh := g.segment_constant g.segmentDomain_base (show (2/3 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    simpa only [z,hm0] using hh
  have hmid := segment_deriv_at_rest g hΓ (hd u) (hd v) hf0 hk0
    (show (1/2 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
  have hder := segment_deriv_at_rest g hΓ (hasDerivAt_const (0 : ℝ) (0 : E)) hmid rfl hm0
    (show (2/3 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
  have hv : HasDerivAt z ((1/3 : ℝ) • (u+v)) 0 := by
    convert hder using 1
    module
  have hc : HasDerivAt (fun r => plane u v (z r) - (r / 3) • (u + v)) 0 0 := by
    have hlin := ((hasDerivAt_id (0 : ℝ)).div_const 3).smul_const (u + v)
    simpa only [id_eq, ContinuousLinearMap.map_smul, map_add, h.plane_left,h.plane_right,sub_self]
      using ((plane u v).hasFDerivAt.comp_hasDerivAt 0 hv).sub hlin
  have herr := hc.tendsto_slope_zero_right
  have herr' : Tendsto (fun r : ℝ => ‖r⁻¹ • (plane u v (z r) - (r/3) • (u+v))‖)
      (𝓝[>] 0) (𝓝 0) := by simpa [hz0] using herr.norm
  have hdom := (g.segmentDomain_open.mem_nhds g.segmentDomain_base)
  have hfd : HasDerivAt f u 0 := hd u
  have hkd : HasDerivAt k v 0 := hd v
  have hmd : HasDerivAt m (u + (1/2 : ℝ) • (v-u)) 0 := hmid
  have ht₁ : Tendsto (fun r => (f r,k r)) (𝓝[>] 0) (𝓝 ((0 : E), (0 : E))) := by
    simpa only [hf0,hk0] using
      (hfd.continuousAt.tendsto.prodMk_nhds hkd.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have ht₂ : Tendsto (fun r => ((0 : E),m r)) (𝓝[>] 0) (𝓝 ((0 : E), (0 : E))) := by
    simpa only [hm0] using
      ((tendsto_const_nhds (x := (0 : E))).prodMk_nhds hmd.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, herr'.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/24)),
    ht₁.eventually hdom, ht₂.eventually hdom] with r hr hh hdom₁ hdom₂
  have hr' : 0 < r := hr
  let G := corner g r u v
  have hgen := subset_shortHull g G
  have hm : m r ∈ shortHull g G := shortHull_segmentClosed g _ _ hdom₁
    (hgen (by simp [G,corner,f])) (hgen (by simp [G,corner,k])) _ (by constructor <;> norm_num)
  have hz : z r ∈ shortHull g G := shortHull_segmentClosed g _ _ hdom₂
    (hgen (by simp [G,corner])) hm _ (by constructor <;> norm_num)
  refine ⟨hz,?_⟩
  have hq : ‖r⁻¹ • (plane u v (z r) - (r/3) • (u+v))‖ < 1/24 := hh
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr')] at hq
  rw [← div_eq_inv_mul] at hq
  have hh' := (div_lt_iff₀ hr').mp hq
  apply le_of_lt
  convert hh' using 1
  ring

theorem eventually_corner_competitor
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) {u v : E} (h : OrthonormalPair u v) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∃ z ∈ shortHull g (corner g r u v), ‖plane u v z - (r / 3) • (u + v)‖ ≤ r / 24 :=
  (eventually_corner_competitor_point g hΓ h).mono fun r hz => ⟨cornerCompetitor g r u v,hz⟩


omit [FiniteDimensional ℝ E] in
/-- Actual moving logarithms supply the three directions tested by
the support estimate. -/
theorem eventually_corner_log_tests
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) {u v : E} (h : OrthonormalPair u v)
    {K C : ℝ} (hC : 0 ≤ C)
    (hsize : ∀ᶠ r : ℝ in 𝓝[>] 0,
      let Q := closure (shortHull g (corner g r u v))
      (∀ ab : E × E, ab.1 ∈ Q → ab.2 ∈ Q → ab ∈ g.segmentDomain ∧
        ∀ t ∈ Icc 0 1, g.segment ab t ∈ Q) ∧
      ∀ x ∈ Q, ‖x‖ ≤ K * r ∧ ‖normal u v x‖ ≤ C * r ^ 2) :
    ∃ D ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
      let Q := closure (shortHull g (corner g r u v))
      ∀ q ∈ Q, ∀ i ∈ ({0,u,v} : Set E), ∃ b ∈ tangentCone Q q,
        ‖b - (r • i - plane u v q)‖ ≤ D * r ^ 2 := by
  obtain ⟨B,hB,δ,hδ,hExp,hLog⟩ := exists_quadratic_errors g hΓ
  obtain ⟨U,hU,hU0,hDif,hRad⟩ := exists_contact_neighborhood g (christoffel_spray_contDiffAt hΓ)
    christoffel_quadratic
  obtain ⟨ρ,hρ,hρU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hU0)
  let D := B * K ^ 2 + B + C
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  filter_upwards [hsize,self_mem_nhdsWithin,eventually_pos_mul_lt hδ 1,
    eventually_pos_mul_lt hδ K,eventually_pos_mul_lt hρ K] with r hh hr hrδ hkδ hkρ
  have hrp : 0 < r := hr
  let G := corner g r u v
  let Q := closure (shortHull g G)
  dsimp only
  intro q hq i hi
  have hgen : G ⊆ Q := (subset_shortHull g G).trans subset_closure
  have hgi : ∃ a ∈ G, ‖a - r • i‖ ≤ B * r ^ 2 := by
    have hex (w : E) (hw : ‖w‖ = 1) :
        ‖g.endpoint (0,r • w) - r • w‖ ≤ B * r ^ 2 := by
      have hn : ‖r • w‖ = r := by simp [norm_smul,Real.norm_eq_abs,abs_of_pos hrp,hw]
      have he := hExp (r • w) (by rw [hn]; simpa using hrδ)
      rwa [hn] at he
    rcases hi with h₀ | h₁ | h₂
    · rw [show i = 0 from h₀]
      exact ⟨0,by simp [G,corner],by simp [mul_nonneg hB (sq_nonneg r)]⟩
    · rw [show i = u from h₁]
      exact ⟨g.endpoint (0,r • u),by simp [G,corner],hex u h.norm_left⟩
    · rw [show i = v from h₂]
      exact ⟨g.endpoint (0,r • v),by simp [G,corner],hex v h.norm_right⟩
  obtain ⟨a,ha,he⟩ := hgi
  have haQ := hgen ha
  have hma := max_le (hh.2 q hq).1 (hh.2 a haQ).1
  have hlog := (hLog q a (hma.trans_lt hkδ)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hma 2) hB)
  have inU (x : E) (hx : x ∈ Q) : x ∈ U := hρU (by
    simpa [Metric.mem_ball,dist_zero_right] using (hh.2 x hx).1.trans_lt hkρ)
  have hmem : pairLog g q a ∈ tangentCone Q q := by
    apply subset_closure
    apply log_mem_arcVelocities (ex := fun z => g.endpoint (q,z)) (log := pairLog g q)
    · have hd := (hRad q (inU q hq) q (inU q hq))
      have H := (hd.2 0 (by simp)).2
      simpa only [zero_smul,g.segment_zero hd.1] using H
    · exact (hDif q (inU q hq)).1
    · intro t ht
      rw [((hRad q (inU q hq) a (inU a haQ)).2 t ht).2]
      exact (hh.1 (q,a) hq haQ).2 t ht
  refine ⟨_,hmem,?_⟩
  have heq : pairLog g q a - (r • i - plane u v q) =
      (pairLog g q a - (a-q)) + (a-r • i) - normal u v q := by simp only [normal_apply]; abel
  rw [heq]
  have hh' := (norm_sub_le ((pairLog g q a - (a-q)) + (a-r • i)) (normal u v q)).trans
    (add_le_add (norm_add_le (pairLog g q a - (a-q)) (a-r • i)) (le_refl ‖normal u v q‖))
  have hs := (hh.2 q hq).2
  exact hh'.trans ((add_le_add (add_le_add hlog he) hs).trans (le_of_eq (by dsimp [D]; ring)))

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem scale_gradient_near_axis {u v n y q : E}
    {r A M C : ℝ} (hr : 0 < r) (hA : 0 ≤ A)
    (hsmall : A * r ≤ 24)
    (hq : ‖plane u v q - y‖ ≤ r / 24)
    (hslab : ‖normal u v q‖ ≤ C * r ^ 2) :
    ‖(r ^ 2)⁻¹ • halfGradient u v (-(M • n)) y r A q - M • n‖ ≤ C + 1 := by
  have hR : r ^ 2 ≠ 0 := (pow_pos hr 2).ne'
  have he : (r ^ 2)⁻¹ • halfGradient u v (-(M • n)) y r A q - M • n =
      (r ^ 2)⁻¹ • normal u v q - A • (plane u v q - y) := by
    unfold halfGradient
    simp only [smul_sub,smul_neg,smul_smul]
    have hh : (r ^ 2)⁻¹ * (A * r ^ 2) = A := by field_simp
    rw [← mul_assoc,inv_mul_cancel₀ hR,one_mul,hh]
    abel
  rw [he]
  have h₁ : ‖(r ^ 2)⁻¹ • normal u v q‖ ≤ C := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos hr 2))]
    exact (mul_le_mul_of_nonneg_left hslab (inv_nonneg.mpr (sq_nonneg r))).trans
      (le_of_eq (by field_simp))
  have h₂ : ‖A • (plane u v q - y)‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hA]
    exact (mul_le_mul_of_nonneg_left hq hA).trans (by linarith)
  exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem not_corner_of_depth
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    {u v q : E} (h : OrthonormalPair u v) {r : ℝ} (hr : 0 < r)
    (hq : ‖plane u v q - (r/3) • (u+v)‖ ≤ r/12)
    (hu : ‖g.endpoint (0,r • u) - r • u‖ ≤ r/12)
    (hv : ‖g.endpoint (0,r • v) - r • v‖ ≤ r/12) :
    q ∉ corner g r u v := by
  have hq' : |⟪u,q⟫_ℝ - r/3| ≤ r/12 := by
    have hpq : ⟪u,plane u v q⟫_ℝ = ⟪u,q⟫_ℝ := by rw [← plane_selfAdjoint,h.plane_left]
    have hh := (abs_real_inner_le_norm u (plane u v q - (r/3) • (u+v))).trans
      (mul_le_mul_of_nonneg_left hq (norm_nonneg _))
    simpa only [inner_sub_right,hpq,real_inner_smul_right,inner_add_right,
      h.left_unit,h.orthogonal,add_zero,mul_one,h.norm_left,one_mul] using hh
  have hu' : |⟪u,g.endpoint (0,r•u)⟫_ℝ - r| ≤ r/12 := by
    have hh := (abs_real_inner_le_norm u (g.endpoint (0,r•u) - r•u)).trans
      (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
    simpa only [inner_sub_right,real_inner_smul_right,h.left_unit,mul_one,h.norm_left,one_mul] using hh
  have hv' : |⟪u,g.endpoint (0,r•v)⟫_ℝ| ≤ r/12 := by
    have hh := (abs_real_inner_le_norm u (g.endpoint (0,r•v) - r•v)).trans
      (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
    simpa only [inner_sub_right,real_inner_smul_right,h.orthogonal,mul_zero,sub_zero,h.norm_left,one_mul] using hh
  rintro (rfl | rfl | rfl)
  · simp only [inner_zero_right,zero_sub] at hq'
    linarith only [(abs_le.mp hq').1,hr]
  · linarith only [(abs_le.mp hq').2,(abs_le.mp hu').1,hr]
  · linarith only [(abs_le.mp hq').1,(abs_le.mp hv').2,hr]

/-- The variational maximizers on the based hull. The constants and the
support bound are uniform as the radius tends to zero. -/
theorem eventually_all_corner_maximizing_contacts
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) {u v n : E} (h : OrthonormalPair u v)
    (hn : ‖n‖ = 1) (hnN : plane u v n = 0) {η : ℝ} (hη : 0 < η) :
    ∃ M > (0 : ℝ), ∃ A > (0 : ℝ), ∃ D ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ),
      ∃ K ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
        let Q := closure (shortHull g (corner g r u v))
        let y := plane u v (cornerCompetitor g r u v)
        Q.Nonempty ∧ IsCompact Q ∧ plane u v y = y ∧
          ∀ q ∈ Q, IsMaxOn (objective u v (-(M • n)) y r A) Q q →
            ∃ ν : E, q ∉ corner g r u v ∧
              ‖halfGradient u v (-(M • n)) y r A q‖ ≤ B * r ^ 2 ∧
              ν ∈ outward (tangentCone Q q) ∧ ‖ν‖ = 1 ∧ ‖ν - n‖ ≤ η ∧
              (∀ m ∈ outward (tangentCone Q q), ‖plane u v m‖ ≤ D * r * ‖m‖) ∧
              ∀ q₀ ∈ Q, ‖Γ q₀‖ ≤ K := by
  obtain ⟨R,hR,C,hC,hs⟩ := eventually_corner_slab g hΓ h
  obtain ⟨D,hD,hlogs⟩ := eventually_corner_log_tests g hΓ h hC
    (hs.mono fun _ hdata => hdata.2)
  obtain ⟨B₀,hB₀,δ,hδ,hExp,_⟩ := exists_quadratic_errors g hΓ
  let M := 2 * (C + 1) / η + C + 2
  have hM : 0 < M := by dsimp [M]; positivity
  have hMC : C + 1 < M := by
    dsimp [M]
    linarith only [div_pos (show 0 < 2*(C+1) by positivity) hη]
  have hcap : (2 * (C+1)) / M ≤ η := by
    apply (div_le_iff₀ hM).mpr
    rw [mul_comm η M]
    dsimp [M]
    rw [add_mul,add_mul,div_mul_cancel₀ _ hη.ne']
    linarith only [mul_nonneg hC hη.le,hη.le]
  let A := (24 * (C + M + 1)) ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hdepth : (C + M) ^ 2 < A * (1/24 : ℝ) ^ 2 := by
    rw [show A * (1/24 : ℝ) ^ 2 = (C+M+1)^2 by dsimp [A]; ring]
    exact pow_lt_pow_left₀ (by linarith only [show C + M < C + M + 1 by linarith])
      (add_nonneg hC hM.le) (by decide)
  let K := ‖Γ (0 : E)‖ + 1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKnear : {q : E | ‖Γ q‖ < K} ∈ 𝓝 (0 : E) := by
    have hcΓ : ContinuousAt Γ (0 : E) := hΓ.continuousAt
    have hnorm : Continuous (fun B : E →L[ℝ] E →L[ℝ] E => ‖B‖) :=
      @continuous_norm (E →L[ℝ] E →L[ℝ] E) inferInstance
    have hc : ContinuousAt (fun q : E => ‖Γ q‖) 0 := hnorm.continuousAt.comp hcΓ
    exact hc (Iio_mem_nhds (show ‖Γ (0 : E)‖ < K by dsimp [K]; linarith))
  obtain ⟨ρ,hρ,hρbound⟩ := Metric.mem_nhds_iff.mp hKnear
  refine ⟨M,hM,A,hA,12*D,by positivity,C+M+1,by positivity,K,hK,?_⟩
  filter_upwards [hs,hlogs,eventually_corner_competitor_point g hΓ h,self_mem_nhdsWithin,
    eventually_pos_mul_lt (by norm_num : (0:ℝ)<24) A,
    eventually_pos_mul_lt (by norm_num : (0:ℝ)<1/12) B₀,
    eventually_pos_mul_lt hδ 1,eventually_pos_mul_lt hρ R] with r hs hl hz hr ha hrB hrδ hrρ
  have hrp : 0 < r := hr
  let Q := closure (shortHull g (corner g r u v))
  let z := cornerCompetitor g r u v
  obtain ⟨hz,hdepthz⟩ := hz
  let y := plane u v z
  have hy : plane u v y = y := h.plane_plane z
  have hDN : ‖-(M • n)‖ = M := by simp [norm_smul,Real.norm_eq_abs,abs_of_pos hM,hn]
  refine ⟨⟨z,subset_closure hz⟩,hs.1,hy,?_⟩
  intro q hq hmax
  have hdepthq := maximizer_depth (subset_closure hz) (rfl : plane u v z = y)
    (fun x hx => (hs.2.2 x hx).2) hrp hA (by norm_num : (0:ℝ) < 1/24)
    (by rw [hDN]; linarith only [hMC]) (by rwa [hDN]) hq hmax
  have hdeep : ‖plane u v q - (r/3) • (u+v)‖ ≤ r/12 := by
    have he := (norm_sub_le (plane u v q - y) ((r/3) • (u+v) - y))
    rw [sub_sub_sub_cancel_right, norm_sub_rev ((r/3) • (u+v)) y] at he
    change ‖y - (r/3) • (u+v)‖ ≤ r/24 at hdepthz
    linarith only [he,hdepthz,hdepthq]
  have hgen (w : E) (hw : ‖w‖ = 1) : ‖g.endpoint (0,r • w) - r • w‖ ≤ r/12 := by
    have hh : ‖r • w‖ = r := by simp [norm_smul,Real.norm_eq_abs,abs_of_pos hrp,hw]
    have hxp := hExp (r • w) (by rw [hh]; simpa using hrδ)
    rw [hh] at hxp
    nlinarith only [hxp,mul_lt_mul_of_pos_right hrB hrp]
  have haway := not_corner_of_depth g h hrp hdeep (hgen u h.norm_left) (hgen v h.norm_right)
  let G := halfGradient u v (-(M • n)) y r A q
  let m := (r ^ 2)⁻¹ • G
  have hnear : ‖m - M • n‖ ≤ C+1 := scale_gradient_near_axis hrp hA.le ha.le
    (by simpa only [div_eq_mul_inv, one_mul, mul_comm r] using hdepthq.le) (hs.2.2 q hq).2
  obtain ⟨hm0,hnorm,hnear'⟩ := normalized_near_axis hn hM hMC hnear
  have hdP : plane u v (-(M • n)) = 0 := by rw [map_neg,map_smul,hnN,smul_zero,neg_zero]
  have hG := outward_at_maximizer h hdP hy hmax
  have hmv : m ∈ outward (tangentCone Q q) := by
    intro t ht
    simp only [m,real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (sq_nonneg r)) (hG t ht)
  have hν : ‖m‖⁻¹ • m ∈ outward (tangentCone Q q) := by
    intro t ht
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (hmv t ht)
  have hmn : ‖m‖ ≤ C + M + 1 := by
    have ht := norm_add_le (m - M • n) (M • n)
    have hMn : ‖M • n‖ = M := by simp [norm_smul,Real.norm_eq_abs,abs_of_pos hM,hn]
    rw [sub_add_cancel,hMn] at ht
    linarith only [ht,hnear]
  have hscale : r ^ 2 • m = G := by
    simp only [m,smul_smul,mul_inv_cancel₀ (pow_pos hrp 2).ne',one_smul]
  have hGB : ‖G‖ ≤ (C + M + 1) * r ^ 2 := by
    rw [← hscale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r),mul_comm]
    exact mul_le_mul_of_nonneg_right hmn (sq_nonneg r)
  refine ⟨‖m‖⁻¹ • m,haway,hGB,hν,hnorm,hnear'.trans hcap, ?_,?_⟩
  · intro w hw
    exact support_confinement h hrp hdeep (hl q hq) hw
  · intro q₀ hq₀
    apply le_of_lt
    apply hρbound
    rw [Metric.mem_ball,dist_zero_right]
    exact (hs.2.2 q₀ hq₀).1.trans_lt hrρ

theorem eventually_corner_maximizing_contacts
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) {u v n : E} (h : OrthonormalPair u v)
    (hn : ‖n‖ = 1) (hnN : plane u v n = 0) {η : ℝ} (hη : 0 < η) :
    ∃ M > (0 : ℝ), ∃ A > (0 : ℝ), ∃ D ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ),
      ∃ K ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
        let Q := closure (shortHull g (corner g r u v))
        ∃ y q ν : E, q ∈ Q ∧ q ∉ corner g r u v ∧
          plane u v y = y ∧ IsMaxOn (objective u v (-(M • n)) y r A) Q q ∧
          ‖halfGradient u v (-(M • n)) y r A q‖ ≤ B * r ^ 2 ∧
          ν ∈ outward (tangentCone Q q) ∧ ‖ν‖ = 1 ∧ ‖ν - n‖ ≤ η ∧
          (∀ m ∈ outward (tangentCone Q q), ‖plane u v m‖ ≤ D * r * ‖m‖) ∧
          ∀ q₀ ∈ Q, ‖Γ q₀‖ ≤ K := by
  obtain ⟨M,hM,A,hA,D,hD,B,hB,K,hK,hall⟩ := eventually_all_corner_maximizing_contacts g hΓ h hn hnN hη
  refine ⟨M,hM,A,hA,D,hD,B,hB,K,hK,hall.mono ?_⟩
  intro r ⟨hne,hcomp,hy,hbound⟩
  let y := plane u v (cornerCompetitor g r u v)
  have hc : Continuous (objective u v (-(M • n)) y r A) := by unfold objective; fun_prop
  obtain ⟨q,hq,hmax⟩ := hcomp.exists_isMaxOn hne hc.continuousOn
  obtain ⟨ν,haway,hgrad,hnout,hnorm,hcap,hconf,hΓB⟩ := hbound q hq hmax
  exact ⟨y,q,ν,hq,haway,hy,hmax,hgrad,hnout,hnorm,hcap,hconf,hΓB⟩


omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- Apply the second variation at a maximizer on an actual chart chord.
The estimate is homogeneous in the chord's affine velocity. -/
theorem short_chord_normal_velocity_bound
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    {u v d y : E} (h : OrthonormalPair u v) (hd : plane u v d = 0) (hy : plane u v y = y)
    {r A B K : ℝ} (hA : 0 ≤ A) {Q : Set E} {z : E × E} (hz : z ∈ g.source)
    {a : ℝ} (ha : a ∈ Ioo 0 1)
    (hQ : ∀ t ∈ Icc 0 1, (g.path z t).1 ∈ Q)
    (hm : IsMaxOn (objective u v d y r A) Q (g.path z a).1)
    (hG : ‖halfGradient u v d y r A (g.path z a).1‖ ≤ B * r ^ 2)
    (hK : ‖Γ (g.path z a).1‖ ≤ K) :
    ‖normal u v (g.path z a).2‖ ^ 2 ≤ (A + B * K) * r ^ 2 * ‖(g.path z a).2‖ ^ 2 := by
  have ha₀ : ∀ᶠ t in 𝓝 a, t ∈ Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds ha
  have hdom (t : ℝ) (ht : t ∈ Ioo 0 1) : Icc (0 : ℝ) 1 ∈ 𝓝 t :=
    mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self
  have hh (t : ℝ) (ht : t ∈ Ioo 0 1) :=
    (g.follows z hz t (Ioo_subset_Icc_self ht)).hasDerivAt (hdom t ht)
  have hder : ∀ᶠ t in 𝓝 a, HasDerivAt (fun s => (g.path z s).1) (g.path z t).2 t :=
    ha₀.mono fun _ ht => (hh _ ht).fst
  have hmax : IsLocalMax (objective u v d y r A ∘ fun s => (g.path z s).1) a :=
    ha₀.mono fun t ht => hm (hQ t (Ioo_subset_Icc_self ht))
  refine normal_velocity_bound h hd hy hder (hh a ha).snd hmax hG ?_ hA
  change ‖-(Γ (g.path z a).1 (g.path z a).2 (g.path z a).2)‖ ≤ _
  rw [norm_neg,pow_two,← mul_assoc]
  exact ((Γ (g.path z a).1).le_opNorm₂ _ _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (norm_nonneg _)) (norm_nonneg _))

end ActualHull

section Limits

variable {ι : Type*} {l : Filter ι} [l.NeBot]

/-- The uniform estimates force every convergent sequence of unit chord
velocities and selected normals to have exactly the limiting conditions
used by the Weyl calculation. -/
theorem limiting_contact_directions {u v n : E} {r : ι → ℝ} {w m : ι → E}
    {w₀ m₀ : E} {D B η : ℝ}
    (hr : Tendsto r l (𝓝 0)) (hw : Tendsto w l (𝓝 w₀)) (hm : Tendsto m l (𝓝 m₀))
    (hb : ∀ᶠ i in l, ‖w i‖ = 1 ∧ ‖m i‖ = 1 ∧ ‖m i - n‖ ≤ η ∧
      ‖plane u v (m i)‖ ≤ D * r i ∧ ‖normal u v (w i)‖ ^ 2 ≤ B * (r i) ^ 2) :
    ‖w₀‖ = 1 ∧ ‖m₀‖ = 1 ∧ ‖m₀ - n‖ ≤ η ∧
      plane u v m₀ = 0 ∧ normal u v w₀ = 0 := by
  have hwP := ((normal u v).continuous.continuousAt.tendsto.comp hw).norm
  have hmP := ((plane u v).continuous.continuousAt.tendsto.comp hm).norm
  have h₁ := le_of_tendsto_of_tendsto hmP (tendsto_const_nhds.mul hr)
    (hb.mono fun _ hi => hi.2.2.2.1)
  have h₂ := le_of_tendsto_of_tendsto (hwP.pow 2) (tendsto_const_nhds.mul (hr.pow 2))
    (hb.mono fun _ hi => hi.2.2.2.2)
  simp only [mul_zero,norm_le_zero_iff] at h₁
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at h₂
  have h₂' : normal u v w₀ = 0 := norm_eq_zero.mp (by nlinarith only [h₂])
  exact ⟨tendsto_nhds_unique_of_eventuallyEq hw.norm tendsto_const_nhds (hb.mono fun _ hi => hi.1),
    tendsto_nhds_unique_of_eventuallyEq hm.norm tendsto_const_nhds (hb.mono fun _ hi => hi.2.1),
    le_of_tendsto ((hm.sub tendsto_const_nhds).norm) (hb.mono fun _ hi => hi.2.2.1), h₁,h₂'⟩

variable [CompleteSpace E]

open ContinuousLinearMap

/-- Uniform confinement transfers to a parallel coordinate representation.
The additional error is controlled by the distance of the inverse frame
from the identity in operator norm. -/
theorem confinement_under_frame {Q : Set E} {P T R : E →L[ℝ] E} {δ : ℝ}
    (hTR : ∀ v, T (R v) = v) (hδ : 0 ≤ δ)
    (h : ∀ x ∈ outward Q, ‖P x‖ ≤ δ * ‖x‖)
    {m : E} (hm : m ∈ outward (T ⁻¹' Q)) :
    ‖P m‖ ≤ (δ * ‖R‖ + ‖P‖ * ‖R - ContinuousLinearMap.id ℝ E‖) * ‖m‖ := by
  let j := adjoint R m
  have hj : j ∈ outward Q := by
    intro v hv
    rw [show j = adjoint R m from rfl, adjoint_inner_left]
    exact hm (R v) (by change T (R v) ∈ Q; rwa [hTR])
  have hnorm : ‖j‖ ≤ ‖R‖ * ‖m‖ := by
    have hh := (adjoint R).le_opNorm m
    rwa [LinearIsometryEquiv.norm_map] at hh
  have herr : ‖m - j‖ ≤ ‖R - ContinuousLinearMap.id ℝ E‖ * ‖m‖ := by
    have hh := (adjoint (R - ContinuousLinearMap.id ℝ E)).le_opNorm m
    rw [LinearIsometryEquiv.norm_map, map_sub,adjoint_id,sub_apply,id_apply] at hh
    simpa only [j,norm_sub_rev] using hh
  have he : P m = P j + P (m - j) := by rw [map_sub]; abel
  calc
    ‖P m‖ ≤ ‖P j‖ + ‖P (m - j)‖ := he ▸ norm_add_le _ _
    _ ≤ δ * (‖R‖ * ‖m‖) + ‖P‖ * (‖R - ContinuousLinearMap.id ℝ E‖ * ‖m‖) :=
      add_le_add ((h j hj).trans (mul_le_mul_of_nonneg_left hnorm hδ))
        ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_left herr (norm_nonneg _)))
    _ = _ := by ring

/-- A selected coordinate support represents the same covector in the
transported cone after applying the adjoint of the frame. -/
theorem support_under_frame {Q : Set E} (T : E →L[ℝ] E) {n : E}
    (hn : n ∈ outward Q) : adjoint T n ∈ outward (T ⁻¹' Q) := by
  intro v hv
  rw [adjoint_inner_left]
  exact hn (T v) hv



omit [l.NeBot] in
/-- The transported confinement coefficient tends to zero for frames
whose inverses tend to the identity in operator norm. -/
theorem confinement_under_converging_frames {Q : ι → Set E} {P : E →L[ℝ] E}
    {T R : ι → E →L[ℝ] E} {δ : ι → ℝ}
    (hR : Tendsto R l (𝓝 (ContinuousLinearMap.id ℝ E)))
    (hδ : Tendsto δ l (𝓝 0))
    (h : ∀ᶠ i in l, (∀ v, T i (R i v) = v) ∧ 0 ≤ δ i ∧
      ∀ x ∈ outward (Q i), ‖P x‖ ≤ δ i * ‖x‖) :
    ∃ c : ι → ℝ, Tendsto c l (𝓝 0) ∧
      ∀ᶠ i in l, ∀ m ∈ outward (T i ⁻¹' Q i), ‖P m‖ ≤ c i * ‖m‖ := by
  let c (i : ι) := δ i * ‖R i‖ + ‖P‖ * ‖R i - ContinuousLinearMap.id ℝ E‖
  have ht := (hδ.mul hR.norm).add
    ((tendsto_const_nhds (x := ‖P‖)).mul (hR.sub
      (tendsto_const_nhds (x := ContinuousLinearMap.id ℝ E))).norm)
  refine ⟨c,by simpa only [c,zero_mul,sub_self,norm_zero,mul_zero,add_zero] using ht,?_⟩
  filter_upwards [h] with i hi m hm
  exact confinement_under_frame hi.1 hi.2.1 hi.2.2 hm

omit [l.NeBot] in
/-- Normalizing the transformed support preserves its limit when the
frame tends to the identity and the original limit has unit norm. -/
theorem normalized_support_limit {T : ι → E →L[ℝ] E} {m : ι → E} {m₀ : E}
    (hT : Tendsto T l (𝓝 (ContinuousLinearMap.id ℝ E)))
    (hm : Tendsto m l (𝓝 m₀)) (hm₀ : ‖m₀‖ = 1) :
    Tendsto (fun i => ‖adjoint (T i) (m i)‖⁻¹ • adjoint (T i) (m i)) l (𝓝 m₀) := by
  have ht := (adjoint (𝕜 := ℝ) (E := E) (F := E)).continuous.continuousAt.tendsto.comp hT
  rw [adjoint_id] at ht
  have hc : Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have h : Tendsto (fun i => adjoint (T i) (m i)) l (𝓝 m₀) :=
    hc.continuousAt.tendsto.comp (ht.prodMk_nhds hm)
  have hnorm := h.norm.inv₀ (by rw [hm₀]; exact one_ne_zero)
  simpa only [hm₀,inv_one,one_smul] using hnorm.smul h

omit [CompleteSpace E] in
/-- Dividing by a nonzero affine speed preserves the quadratic tilt bound. -/
theorem normalized_chord_bound {u v w : E} (hw : w ≠ 0) {B r : ℝ}
    (h : ‖normal u v w‖ ^ 2 ≤ B * r ^ 2 * ‖w‖ ^ 2) :
    ‖‖w‖⁻¹ • w‖ = 1 ∧ ‖normal u v (‖w‖⁻¹ • w)‖ ^ 2 ≤ B * r ^ 2 := by
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  refine ⟨by simp [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),hn.ne'],?_⟩
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),mul_pow]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg ‖w‖⁻¹)).trans
    (le_of_eq (by field_simp))


variable [FiniteDimensional ℝ E]

omit [CompleteSpace E] in
/-- Compactness supplies a single subsequence on which both the chord
direction and the selected normal converge. -/
theorem subsequence_limiting_contact_directions {u v n : E} {r : ℕ → ℝ} {w m : ℕ → E}
    {D B η : ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hb : ∀ i, ‖w i‖ = 1 ∧ ‖m i‖ = 1 ∧ ‖m i - n‖ ≤ η ∧
      ‖plane u v (m i)‖ ≤ D * r i ∧ ‖normal u v (w i)‖ ^ 2 ≤ B * (r i) ^ 2) :
    ∃ (φ : ℕ → ℕ) (w₀ m₀ : E), StrictMono φ ∧
      Tendsto (w ∘ φ) atTop (𝓝 w₀) ∧ Tendsto (m ∘ φ) atTop (𝓝 m₀) ∧
      ‖w₀‖ = 1 ∧ ‖m₀‖ = 1 ∧ ‖m₀ - n‖ ≤ η ∧
      plane u v m₀ = 0 ∧ normal u v w₀ = 0 := by
  let S := sphere (0 : E) 1
  have hS : IsCompact S := isCompact_sphere _ _
  have hm' (i : ℕ) : (w i,m i) ∈ S ×ˢ S := by
    simpa only [S,mem_prod,mem_sphere,dist_zero_right] using ⟨(hb i).1,(hb i).2.1⟩
  obtain ⟨x,hx,φ,hφ,hlim⟩ := (hS.prod hS).tendsto_subseq hm'
  have hw := continuous_fst.continuousAt.tendsto.comp hlim
  have hm := continuous_snd.continuousAt.tendsto.comp hlim
  exact ⟨φ,x.1,x.2,hφ,hw,hm,
    limiting_contact_directions (hr.comp hφ.tendsto_atTop) hw hm
      (Eventually.of_forall fun i => hb (φ i))⟩

end Limits


section ParallelFrame

open KKM.ParallelJacobi

variable [CompleteSpace E]

omit [CompleteSpace E] in
private theorem op_path_close {P dP : ℝ → E →L[ℝ] E} {δ : ℝ}
    (hδ : 0 ≤ δ) (hsmall : δ ≤ 1/2)
    (h0 : P 0 = ContinuousLinearMap.id ℝ E)
    (hd : ∀ t ∈ Icc 0 1, HasDerivWithinAt P (dP t) (Icc 0 1) t)
    (hb : ∀ t ∈ Icc 0 1, ‖dP t‖ ≤ δ * ‖P t‖) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ‖P t - ContinuousLinearMap.id ℝ E‖ ≤ 2 * δ * ‖ContinuousLinearMap.id ℝ E‖ := by
  have hc : ContinuousOn (fun t => ‖P t‖) (Icc 0 1) :=
    fun t ht => (hd t ht).continuousWithinAt.norm
  obtain ⟨s,hs,hM⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) 1).Nonempty from ⟨0,by simp⟩) hc
  have hδP : 0 ≤ δ * ‖P s‖ := mul_nonneg hδ (norm_nonneg _)
  have he (x : ℝ) (hx : x ∈ Icc 0 1) :
      ‖P x - ContinuousLinearMap.id ℝ E‖ ≤ δ * ‖P s‖ := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' hd
      (fun y hy => (hb y (Ico_subset_Icc_self hy)).trans
        (mul_le_mul_of_nonneg_left (hM (Ico_subset_Icc_self hy)) hδ)) x hx
    rw [h0] at h
    exact h.trans (by simpa using mul_le_mul_of_nonneg_left hx.2 hδP)
  have hm : ‖P s‖ ≤ ‖ContinuousLinearMap.id ℝ E‖ + δ * ‖P s‖ := by
    have hn := norm_add_le (P s - ContinuousLinearMap.id ℝ E) (ContinuousLinearMap.id ℝ E)
    rw [sub_add_cancel] at hn
    exact hn.trans ((add_le_add_right (he s hs) _).trans_eq (add_comm _ _))
  have hmax : ‖P s‖ ≤ 2 * ‖ContinuousLinearMap.id ℝ E‖ := by
    have hb := mul_le_mul_of_nonneg_right hsmall (norm_nonneg (P s))
    linarith only [hm,hb]
  exact (he t ht).trans ((mul_le_mul_of_nonneg_left hmax hδ).trans_eq (by ring))

omit [CompleteSpace E] in
/-- Small connection coefficients make both directions of chord transport
uniformly close to the identity, independently of the contact time. -/
theorem parallel_frame_close {C : ℝ → E →L[ℝ] E} (P : ParallelFrame C)
    {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : δ ≤ 1/2)
    (hC : ∀ t ∈ Icc 0 1, ‖C t‖ ≤ δ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ‖P.P t - ContinuousLinearMap.id ℝ E‖ ≤ 2 * δ * ‖ContinuousLinearMap.id ℝ E‖ ∧
    ‖P.Q t - ContinuousLinearMap.id ℝ E‖ ≤ 2 * δ * ‖ContinuousLinearMap.id ℝ E‖ := by
  constructor
  · refine op_path_close hδ hsmall P.P₀ P.Pderiv (fun s hs => ?_) ht
    exact ((-(C s)).opNorm_comp_le (P.P s)).trans
      (by rw [norm_neg]; exact mul_le_mul_of_nonneg_right (hC s hs) (norm_nonneg _))
  · refine op_path_close hδ hsmall P.Q₀ P.Qderiv (fun s hs => ?_) ht
    exact ((P.Q s).opNorm_comp_le (C s)).trans (by
      rw [mul_comm δ]
      exact mul_le_mul_of_nonneg_left (hC s hs) (norm_nonneg _))


omit [CompleteSpace E] in
open KKM.ShortGeodesicChart KKM.GaussLemma in
/-- The coordinate parallel transports on a family of shrinking short
geodesics converge to the identity at arbitrary times in the segments. -/
theorem shrinking_chord_parallel_frames
    {ι : Type*} {l : Filter ι} {Γ : E → E →L[ℝ] E →L[ℝ] E} {p : E}
    (g : ShortExponential (christoffelAcceleration Γ) p)
    (hΓ : ContinuousAt Γ p) {z : ι → E × E} (hz : Tendsto z l (𝓝 (p, (0 : E))))
    (P : ∀ i, ParallelFrame (fun t => Γ (g.path (z i) t).1 (g.path (z i) t).2))
    (a : ι → ℝ) (ha : ∀ᶠ i in l, a i ∈ Icc 0 1) :
    Tendsto (fun i => (P i).P (a i)) l (𝓝 (ContinuousLinearMap.id ℝ E)) ∧
    Tendsto (fun i => (P i).Q (a i)) l (𝓝 (ContinuousLinearMap.id ℝ E)) := by
  let J := ContinuousLinearMap.id ℝ E
  have hApply : Continuous (fun w : (E →L[ℝ] E →L[ℝ] E) × E => w.1 w.2) :=
    continuous_fst.clm_apply continuous_snd
  have hpos : ContinuousAt (fun w : E × E => Γ w.1) (p,0) :=
    hΓ.comp (show ContinuousAt Prod.fst (p, (0 : E)) from continuous_fst.continuousAt)
  have hvel : ContinuousAt (fun w : E × E => w.2) (p,0) := continuous_snd.continuousAt
  have hcoeff : ContinuousAt (fun w : E × E => Γ w.1 w.2) (p,0) :=
    hApply.continuousAt.comp (hpos.prodMk hvel)
  have hboth (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in l,
      dist ((P i).P (a i)) J < ε ∧ dist ((P i).Q (a i)) J < ε := by
    let d := min (1/2 : ℝ) (ε / (2 * ‖J‖ + 1))
    have hd : 0 < d := lt_min (by norm_num) (div_pos hε (by positivity))
    have hC0 : (fun w : E × E => Γ w.1 w.2) (p,0) = 0 := by simp
    have hc : {w : E × E | ‖Γ w.1 w.2‖ < d} ∈ 𝓝 (p,0) := by
      have hb : ball (0 : E →L[ℝ] E) d ∈ 𝓝 ((fun w : E × E => Γ w.1 w.2) (p,0)) := by
        rw [hC0]
        exact ball_mem_nhds _ hd
      have hb' : (fun w : E × E => Γ w.1 w.2) ⁻¹' ball (0 : E →L[ℝ] E) d ∈ 𝓝 (p,0) := hcoeff hb
      simpa only [Metric.ball,dist_zero_right,preimage_setOf_eq] using hb'
    have hnear := hz.eventually (shortExponential_phase_stays_near g hc)
    filter_upwards [ha,hnear] with i hi hp
    have hclose := parallel_frame_close (P i) hd.le (min_le_left _ _) (fun t ht => (hp t ht).le) hi
    have hb := (le_div_iff₀ (show 0 < 2 * ‖J‖ + 1 by positivity)).mp
      (min_le_right (1/2 : ℝ) (ε / (2 * ‖J‖ + 1)))
    have he : 2 * d * ‖J‖ < ε := by linarith only [hb,hd]
    rw [dist_eq_norm,dist_eq_norm]
    exact ⟨hclose.1.trans_lt he,hclose.2.trans_lt he⟩
  exact ⟨Metric.tendsto_nhds.mpr (fun ε hε => (hboth ε hε).mono fun _ hi => hi.1),
    Metric.tendsto_nhds.mpr (fun ε hε => (hboth ε hε).mono fun _ hi => hi.2)⟩

end ParallelFrame

end KKM.MaximizingHullContact

#print axioms KKM.MaximizingHullContact.eventually_corner_slab
#print axioms KKM.MaximizingHullContact.eventually_corner_competitor
#print axioms KKM.MaximizingHullContact.eventually_corner_maximizing_contacts
#print axioms KKM.MaximizingHullContact.short_chord_normal_velocity_bound
#print axioms KKM.MaximizingHullContact.subsequence_limiting_contact_directions
#print axioms KKM.MaximizingHullContact.confinement_under_converging_frames
#print axioms KKM.MaximizingHullContact.normalized_support_limit
#print axioms KKM.MaximizingHullContact.shrinking_chord_parallel_frames
