import CartanHadamardGlobalEstimates
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Fixed-anchor endpoint estimates for the ordinary nested-hulls problem. -/

open Set Metric
open scoped InnerProductSpace ContDiff unitInterval

namespace KKM.NestedHullsEndpoint

noncomputable section

private abbrev times : Set ℝ := Icc 0 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The index of the Jacobi field is bounded by the index of the linear
trial field with the same endpoints, on the interval `[0,s]`. -/
theorem jacobi_endpoint_index_le_linear {C s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s ≤ 1) {A : ℝ → E →L[ℝ] E} {j dj : ℝ → E}
    (hj₀ : j 0 = 0)
    (hj : ∀ t ∈ times, HasDerivWithinAt j (dj t) times t)
    (hdj : ∀ t ∈ times, HasDerivWithinAt dj (-(A t (j t))) times t)
    (hself : ∀ t ∈ times, ∀ u v, ⟪A t u,v⟫_ℝ = ⟪u,A t v⟫_ℝ)
    (hcurv : ∀ t ∈ times, ∀ u, -C * ‖u‖ ^ 2 ≤ ⟪A t u,u⟫_ℝ ∧ ⟪A t u,u⟫_ℝ ≤ 0) :
    ⟪dj s,j s⟫_ℝ ≤ (s⁻¹ + C*s/3)*‖j s‖^2 := by
  let z (t : ℝ) := (t / s) • j s
  let dz := s⁻¹ • j s
  let f (t : ℝ) := ⟪dj t,(2:ℝ) • z t-j t⟫_ℝ
  let df (t : ℝ) := ⟪-(A t (j t)),(2:ℝ) • z t-j t⟫_ℝ +
    ⟪dj t,(2:ℝ) • dz-dj t⟫_ℝ
  let B (t : ℝ) := (t / s^2 + C*t^3/(3*s^2))*‖j s‖^2
  let F (t : ℝ) := B t - f t
  have hsub : Icc 0 s ⊆ times := Icc_subset_Icc_right hs₁
  have hF (t : ℝ) (ht : t ∈ Icc 0 s) : HasDerivWithinAt F
      (‖dz‖^2+C*‖z t‖^2-df t) (Icc 0 s) t := by
    have hz : HasDerivWithinAt z dz (Icc 0 s) t := by
      simpa [z,dz,id,one_div] using ((hasDerivAt_id t).div_const s).smul_const (j s) |>.hasDerivWithinAt
    have hf : HasDerivWithinAt f (df t) (Icc 0 s) t := by
      simpa only [f,df,add_comm] using ((hdj t (hsub ht)).mono hsub).inner ℝ
        ((hz.const_smul 2).sub ((hj t (hsub ht)).mono hsub))
    have hB : HasDerivAt B (‖dz‖^2+C*‖z t‖^2) t := by
      convert (((hasDerivAt_id t).div_const (s^2)).add
        ((((hasDerivAt_id t).pow 3).const_mul C).div_const (3*s^2))).mul_const (‖j s‖^2) using 1
      simp only [z,dz,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,id_eq]
      field_simp
      ring
    exact hB.hasDerivWithinAt.sub hf
  have hn (t : ℝ) (ht : t ∈ Icc 0 s) : df t ≤ ‖dz‖^2+C*‖z t‖^2 := by
    have h₁ := (hcurv t (hsub ht) (z t-j t)).2
    have h₂ := (hcurv t (hsub ht) (z t)).1
    have h₃ := sq_nonneg ‖dj t-dz‖
    rw [norm_sub_sq_real] at h₃
    simp only [map_sub,inner_sub_left,inner_sub_right] at h₁
    rw [hself t (hsub ht) (z t) (j t), ← real_inner_comm (z t) (A t (j t))] at h₁
    simp only [df,inner_neg_left,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    linear_combination h₁+h₂+h₃
  have hm : MonotoneOn F (Icc 0 s) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s)
      (fun t ht => (hF t ht).continuousWithinAt)
      (fun t ht => (hF t (interior_subset ht)).mono interior_subset)
    exact fun t ht => sub_nonneg.mpr (hn t (interior_subset ht))
  have H := hm ⟨le_rfl,hs₀.le⟩ ⟨hs₀.le,le_rfl⟩ hs₀.le
  have hB : B s = (s⁻¹+C*s/3)*‖j s‖^2 := by
    dsimp [B]
    field_simp
    ring
  have hF₀ : F 0 = 0 := by simp [F,B,f,z,hj₀]
  have hFₛ : F s = (s⁻¹+C*s/3)*‖j s‖^2-⟪dj s,j s⟫_ℝ := by
    simp [F,hB,f,z,hs₀.ne',two_smul]
  rw [hF₀,hFₛ] at H
  exact sub_nonneg.mp H

/-- Endpoint-normalized lower bound. Neither the endpoint nor the Jacobi
field is required to be nonzero. -/
theorem one_endpoint_jacobi {C p : ℝ} (hp : p ∈ times)
    {A : ℝ → E →L[ℝ] E} {j dj : ℝ → E} (hj₀ : j 0 = 0)
    (hj : ∀ t ∈ times, HasDerivWithinAt j (dj t) times t)
    (hdj : ∀ t ∈ times, HasDerivWithinAt dj (-(A t (j t))) times t)
    (hself : ∀ t ∈ times, ∀ u v, ⟪A t u,v⟫_ℝ = ⟪u,A t v⟫_ℝ)
    (hcurv : ∀ t ∈ times, ∀ u, -C * ‖u‖ ^ 2 ≤ ⟪A t u,u⟫_ℝ ∧ ⟪A t u,u⟫_ℝ ≤ 0) :
    p * Real.exp (-C*(1-p^2)/6) * ‖j 1‖ ≤ ‖j p‖ := by
  rcases hp.1.eq_or_lt with h | hp₀
  · subst p
    simp
  let g (t : ℝ) := t^2 * Real.exp (C*t^2/3)
  let Q (t : ℝ) := ‖j t‖^2 / g t
  have hsub : Icc p 1 ⊆ times := Icc_subset_Icc_left hp.1
  have hgpos (t : ℝ) (ht : t ∈ Icc p 1) : 0 < g t := by
    exact mul_pos (sq_pos_of_pos (hp₀.trans_le ht.1)) (Real.exp_pos _)
  have hQ (t : ℝ) (ht : t ∈ Icc p 1) : HasDerivWithinAt Q
      ((2*⟪dj t,j t⟫_ℝ-(2*(t⁻¹+C*t/3))*‖j t‖^2)*g t / (g t)^2) (Icc p 1) t := by
    have ht₀ := hp₀.trans_le ht.1
    have hg : HasDerivAt g ((2*(t⁻¹+C*t/3))*g t) t := by
      convert (((hasDerivAt_id t).pow 2).mul
        (((((hasDerivAt_id t).pow 2).const_mul C).div_const 3).exp)) using 1
      simp only [g,id_eq]
      field_simp
      ring
    have hJ : HasDerivWithinAt (fun s => ‖j s‖^2) (2*⟪dj t,j t⟫_ℝ) (Icc p 1) t := by
      have h := (hj t (hsub ht)).mono hsub
      simpa only [real_inner_self_eq_norm_sq, real_inner_comm (j t) (dj t), two_mul] using h.inner ℝ h
    convert hJ.div hg.hasDerivWithinAt (hgpos t ht).ne' using 1
    ring
  have hanti : AntitoneOn Q (Icc p 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc p 1)
      (fun t ht => (hQ t ht).continuousWithinAt)
      (fun t ht => (hQ t (interior_subset ht)).mono interior_subset)
    intro t ht
    have ht' : t ∈ Icc p 1 := interior_subset ht
    have hi := jacobi_endpoint_index_le_linear (hp₀.trans_le ht'.1) ht'.2 hj₀ hj hdj hself hcurv
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hi]) (hgpos t ht').le) (sq_nonneg _)
  have h := hanti ⟨le_rfl,hp.2⟩ ⟨hp.2,le_rfl⟩ hp.2
  have hh := (div_le_div_iff₀ (hgpos 1 ⟨hp.2,le_rfl⟩) (hgpos p ⟨le_rfl,hp.2⟩)).mp h
  have hsq : ‖j 1‖^2 * g p / g 1 ≤ ‖j p‖^2 :=
    (div_le_iff₀ (hgpos 1 ⟨hp.2,le_rfl⟩)).2 hh
  have he : (p * Real.exp (-C*(1-p^2)/6)*‖j 1‖)^2 = ‖j 1‖^2 * g p / g 1 := by
    simp only [g,one_pow,mul_one,one_mul,mul_pow,pow_two (Real.exp _)]
    rw [← Real.exp_add]
    rw [show -C*(1-p^2)/6 + -C*(1-p^2)/6 = C*p^2/3-C/3 by ring, Real.exp_sub]
    ring
  rw [← he] at hsq
  exact le_of_sq_le_sq hsq (norm_nonneg _)

open GaussLemma ParallelJacobi InterpolationRauch CovariantJacobi CoordinateCurvature
open ShortGeodesicChart VariationalFlow RadialJacobiIsometry ContinuousLinearMap

variable [CompleteSpace E] [FiniteDimensional ℝ E]

/-- Only curvature along the radial chord enters the estimate. -/
def RadialSectionalBounds (m : MetricConnection E) (v : E) (K : ℝ) : Prop :=
  ∀ t ∈ times, ∀ u w : E,
    -K * (m.g (t • v) u u * m.g (t • v) w w - (m.g (t • v) u w)^2) ≤
      m.g (t • v) (curvatureOperator m.Γ (t • v) u w) w ∧
    m.g (t • v) (curvatureOperator m.Γ (t • v) u w) w ≤ 0

/-- The lower bound for the fixed-anchor chord derivative in the
exponential chart, with the exact squared chord length in the exponent. -/
theorem normal_metric_radial_lower (m : MetricConnection E) (hdom : m.domain = univ)
    (hg : ContDiff ℝ 2 m.g) (hΓ : ContDiff ℝ 2 m.Γ)
    (hzero : ∀ x y, m.g 0 x y = ⟪x,y⟫_ℝ)
    (hrad : ∀ (t : ℝ) (v : E), m.Γ (t • v) v v = 0)
    {K p : ℝ} (hK : 0 ≤ K) {v : E} (hsec : RadialSectionalBounds m v K) (w : E) (hp : p ∈ times) :
    p * Real.exp (-K*‖v‖^2*(1-p^2)/6) * Real.sqrt (m.g v w w) ≤
      Real.sqrt (m.g (p • v) (p • w) (p • w)) := by
  let γ := normalRay v
  have hgdiff : ContDiff ℝ 1 m.Γ := hΓ.of_le (by norm_num)
  have hγ (t : ℝ) (_ : t ∈ times) : HasDerivWithinAt γ
      (spray (christoffelAcceleration m.Γ) (γ t)) times t := by
    have h := (((hasDerivAt_id t).smul_const v).prodMk (hasDerivAt_const t v)).hasDerivWithinAt (s := times)
    simpa only [γ, normalRay, spray, christoffelAcceleration, hrad, neg_zero, id_eq, one_smul] using h
  have hγc : Continuous γ := (continuous_id.smul continuous_const).prodMk continuous_const
  have hC : ContinuousOn (fun t => m.Γ (γ t).1 (γ t).2) times :=
    (((hΓ.continuous.comp (continuous_fst.comp hγc)).clm_apply (continuous_snd.comp hγc))).continuousOn
  obtain ⟨P⟩ := exists_parallelFrame hC
  have hmem (t : ℝ) (_ : t ∈ times) : (γ t).1 ∈ m.domain := by simp [hdom]
  have hmetric (t : ℝ) (ht : t ∈ times) (x y : E) :
      m.g (γ t).1 (P.P t x) (P.P t y) = ⟪x, y⟫_ℝ := by
    simpa only [γ, normalRay, zero_smul, hzero] using parallel_metric P hγ hmem x y ht
  have hvelocity (t : ℝ) (ht : t ∈ times) : P.P t v = v := parallel_velocity P hγ ht
  let Y := fun (t : ℝ) => (t • w, w + m.Γ (t • v) v (t • w))
  let y := fun t => P.Q t (Y t).1
  let dy := fun t => P.Q t (Y t).2
  let A := fun t => (P.Q t).comp ((curvatureOperator m.Γ (γ t).1 v).comp (P.P t))
  have hY : IsCovariantJacobi m.Γ γ Y := normal_ray_jacobi m hdom hgdiff hrad v w
  have hEq (t : ℝ) (ht : t ∈ times) :
      HasDerivWithinAt y (dy t) times t ∧ HasDerivWithinAt dy (-(A t (y t))) times t := by
    simpa only [y, dy, A, one_pow, one_smul, neg_smul, neg_one_smul] using
      jacobi_in_parallel_frame P hY (U := fun _ => v) (l := 1)
        (fun _ _ => (one_smul ℝ v).symm) t ht
  have hqp (t : ℝ) (ht : t ∈ times) (z : E) :
      P.P t (A t z) = curvatureOperator m.Γ (γ t).1 v (P.P t z) := P.PQ t ht _
  have hpair (t : ℝ) (ht : t ∈ times) (u z : E) :
      ⟪A t u,z⟫_ℝ = m.g (γ t).1 (curvatureOperator m.Γ (γ t).1 v (P.P t u)) (P.P t z) := by
    rw [← hmetric t ht, hqp t ht]
  have hself (t : ℝ) (ht : t ∈ times) (u z : E) : ⟪A t u,z⟫_ℝ = ⟪u,A t z⟫_ℝ := by
    rw [hpair t ht, ← hmetric t ht, hqp t ht]
    exact riemann_jacobi_self_adjoint m (by simp [hdom]) hg.contDiffAt
      (hgdiff.differentiable (by simp) _) v (P.P t u) (P.P t z)
  have hcurv (t : ℝ) (ht : t ∈ times) (u : E) :
      -(K*‖v‖^2) * ‖u‖^2 ≤ ⟪A t u,u⟫_ℝ ∧ ⟪A t u,u⟫_ℝ ≤ 0 := by
    have hh := hsec t ht v (P.P t u)
    change -K * (m.g (γ t).1 v v * m.g (γ t).1 (P.P t u) (P.P t u) -
      (m.g (γ t).1 v (P.P t u))^2) ≤
        m.g (γ t).1 (curvatureOperator m.Γ (γ t).1 v (P.P t u)) (P.P t u) ∧
      m.g (γ t).1 (curvatureOperator m.Γ (γ t).1 v (P.P t u)) (P.P t u) ≤ 0 at hh
    have hvel := hvelocity t ht
    have hvv : m.g (γ t).1 v v = ‖v‖^2 := by
      simpa only [hvel,real_inner_self_eq_norm_sq] using hmetric t ht v v
    rw [hvv, hmetric t ht, ← hpair t ht, real_inner_self_eq_norm_sq] at hh
    exact ⟨by nlinarith only [hh.1, mul_nonneg hK (sq_nonneg (m.g (γ t).1 v (P.P t u)))], hh.2⟩
  have h := one_endpoint_jacobi hp (by simp [y,Y]) (fun t ht => (hEq t ht).1)
    (fun t ht => (hEq t ht).2) hself hcurv
  have hnorm (t : ℝ) (ht : t ∈ times) :
      Real.sqrt (m.g (t • v) (t • w) (t • w)) = ‖y t‖ := by
    have hm := hmetric t ht (y t) (y t)
    change m.g (t • v) (P.P t (P.Q t (t • w))) (P.P t (P.Q t (t • w))) = _ at hm
    rw [P.PQ t ht, real_inner_self_eq_norm_sq] at hm
    rw [hm, Real.sqrt_sq (norm_nonneg _)]
  have hnorm₁ : Real.sqrt (m.g v w w) = ‖y 1‖ := by
    simpa only [one_smul] using hnorm 1 ⟨zero_le_one,le_rfl⟩
  rw [hnorm p hp, hnorm₁]
  simpa only [neg_mul] using h

/-- In the fixed anchor's exponential chart, the radial inverse is
dilation by `p⁻¹`. This controls its differential in the Riemannian metric. -/
theorem normal_metric_radial_inverse (m : MetricConnection E) (hdom : m.domain = univ)
    (hg : ContDiff ℝ 2 m.g) (hΓ : ContDiff ℝ 2 m.Γ)
    (hzero : ∀ x y, m.g 0 x y = ⟪x,y⟫_ℝ)
    (hrad : ∀ (t : ℝ) (v : E), m.Γ (t • v) v v = 0)
    {K p : ℝ} (hK : 0 ≤ K) {v : E} (hsec : RadialSectionalBounds m v K) (w : E) (hp : p ∈ Ioc (0 : ℝ) 1) :
    Real.sqrt (m.g v (p⁻¹ • w) (p⁻¹ • w)) ≤
      p⁻¹ * Real.exp (K*‖v‖^2*(1-p^2)/6) * Real.sqrt (m.g (p • v) w w) := by
  have h := normal_metric_radial_lower m hdom hg hΓ hzero hrad hK hsec (p⁻¹ • w)
    ⟨hp.1.le,hp.2⟩
  rw [smul_smul, mul_inv_cancel₀ hp.1.ne', one_smul] at h
  have hb : 0 < p * Real.exp (-(K*‖v‖^2)*(1-p^2)/6) := mul_pos hp.1 (Real.exp_pos _)
  have he : (p * Real.exp (-(K*‖v‖^2)*(1-p^2)/6))⁻¹ =
      p⁻¹ * Real.exp (K*‖v‖^2*(1-p^2)/6) := by
    rw [mul_inv, ← Real.exp_neg]
    congr 2
    ring
  rw [← he, inv_mul_eq_div, le_div_iff₀ hb]
  simpa only [mul_comm, neg_mul] using h


open CartanHadamardNormalAtlas ManifoldLength HullStageDescent InterpolationTreeClipping

section Constructed

variable {X ι : Type*} [MetricSpace X] [CompleteSpace X] [SimplyConnectedSpace X]
    (A : MetricAtlas ι E X) (hs : SmoothTransitions A)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
    (hnonpos : OriginalNonpositive A)
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)

local notation "G₀" => (constructedExponentialChart A hs hΓ hnonpos hdist)
local notation "B₀" => (extend hs (fun b => ExponentialChart.chart (G₀ b)))
local notation "g₀" => (constructedInterpolation A hs hg hΓ hnonpos hdist)

/-- The ambient fixed-anchor endpoint map is dilation in the very chart
used in its minimizing interpolation. -/
theorem constructed_radial_coordinate (o : X) (p : I) (v : E) :
    let c := (B₀).chart (Sum.inr o)
    c ((g₀).interp o (c.symm v) p) = (p : ℝ) • v := by
  let c := (B₀).chart (Sum.inr o)
  have htarget : c.target = univ := (G₀ o).target
  have hinv (v : E) : c (c.symm v) = v := c.right_inv (by simp [htarget])
  change c (c.symm ((p : ℝ) • c (c.symm v))) = (p : ℝ) • v
  rw [hinv, hinv]

/-- The inverse in ambient coordinates undoes the fixed-anchor map,
including at the anchor. -/
theorem constructed_radial_inverse_coordinate (o : X) (p : I) (hp : 0 < (p : ℝ)) :
    let c := (B₀).chart (Sum.inr o)
    Function.RightInverse (fun z => c.symm ((p : ℝ)⁻¹ • c z)) (fun x => (g₀).interp o x p) ∧
    Function.LeftInverse (fun z => c.symm ((p : ℝ)⁻¹ • c z)) (fun x => (g₀).interp o x p) := by
  let c := (B₀).chart (Sum.inr o)
  have hsource : c.source = univ := (G₀ o).source
  have htarget : c.target = univ := (G₀ o).target
  have hinv (v : E) : c (c.symm v) = v := c.right_inv (by simp [htarget])
  have hi (x : X) : c.symm (c x) = x := c.left_inv (by simp [hsource])
  constructor
  · intro z
    change c.symm ((p : ℝ) • c (c.symm ((p : ℝ)⁻¹ • c z))) = z
    rw [hinv, smul_smul, mul_inv_cancel₀ hp.ne', one_smul, hi]
  · intro x
    change c.symm ((p : ℝ)⁻¹ • c (c.symm ((p : ℝ) • c x))) = x
    rw [hinv, smul_smul, inv_mul_cancel₀ hp.ne', one_smul, hi]

/-- The coordinate derivatives of the endpoint map and its inverse are
scalar multiples of the identity, on and off the diagonal. -/
theorem constructed_radial_derivatives (o : X) (p : I) (v : E) :
    let c := (B₀).chart (Sum.inr o)
    HasFDerivAt (fun u => c ((g₀).interp o (c.symm u) p))
      ((p : ℝ) • ContinuousLinearMap.id ℝ E) v ∧
    (0 < (p : ℝ) → HasFDerivAt (fun u => c (c.symm ((p : ℝ)⁻¹ • c (c.symm u))))
      ((p : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E) v) := by
  let c := (B₀).chart (Sum.inr o)
  have htarget : c.target = univ := (G₀ o).target
  have hinv (u : E) : c (c.symm u) = u := c.right_inv (by simp [htarget])
  have hf : (fun u => c ((g₀).interp o (c.symm u) p)) = fun u => (p : ℝ) • u :=
    funext (constructed_radial_coordinate A hs hg hΓ hnonpos hdist o p)
  have hi : (fun u => c (c.symm ((p : ℝ)⁻¹ • c (c.symm u)))) = fun u => (p : ℝ)⁻¹ • u :=
    funext fun u => by rw [hinv,hinv]
  change HasFDerivAt _ _ v ∧ (0 < (p : ℝ) → HasFDerivAt _ _ v)
  rw [hf, hi]
  constructor
  · exact ((p : ℝ) • ContinuousLinearMap.id ℝ E).hasFDerivAt
  · intro _
    exact ((p : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E).hasFDerivAt

/-- An arbitrary continuation region may supply the curvature bound, as
long as it contains the radial minimizing segment. -/
theorem constructed_radial_estimates {U : Set X} {K : ℝ}
    (hK : 0 ≤ K) (hsec : OriginalSectionalBoundsOn (A := A) U K)
    (o x : X) (ho : o ∈ U) (hchord : ∀ t : I, (g₀).interp o x t ∈ U)
    (p : I) (w : E) :
    let c := (B₀).chart (Sum.inr o)
    let m := (B₀).metric (Sum.inr o)
    let z := (g₀).interp o x p
    (p : ℝ) * Real.exp (-K * dist o x ^ 2 * (1-(p : ℝ)^2)/6) *
        Real.sqrt (m.g (c x) w w) ≤ Real.sqrt (m.g (c z) ((p : ℝ) • w) ((p : ℝ) • w)) ∧
      (0 < (p : ℝ) → Real.sqrt (m.g (c x) ((p : ℝ)⁻¹ • w) ((p : ℝ)⁻¹ • w)) ≤
        (p : ℝ)⁻¹ * Real.exp (K * dist o x ^ 2 * (1-(p : ℝ)^2)/6) *
          Real.sqrt (m.g (c z) w w)) := by
  let c := (B₀).chart (Sum.inr o)
  let m := (B₀).metric (Sum.inr o)
  have hΓ₂ (i y) (hy : y ∈ (A.chart i).target) : ContDiffAt ℝ 2 (A.metric i).Γ y :=
    (hΓ i y hy).of_le (WithTop.coe_le_coe.mpr le_top)
  have N := normalAtlasData hs G₀ hg hΓ₂ hdist o
  have hdom : m.domain = univ := ((B₀).domain (Sum.inr o)).trans N.target
  have hsec' : RadialSectionalBounds m (c x) K := by
    intro t ht
    exact normalAtlas_sectionalBounds hs G₀ hg hΓ₂ hsec o ho (t • c x) (hchord ⟨t,ht⟩)
  have hlength : ‖c x‖ = dist o x := by
    rw [← (G₀ o).center]
    exact N.radialDistance x
  have hcoord : c ((g₀).interp o x p) = (p : ℝ) • c x := by
    have hsource : c.source = univ := N.source
    have hinv : c.symm (c x) = x := c.left_inv (by simp [hsource])
    have h := constructed_radial_coordinate A hs hg hΓ hnonpos hdist o p (c x)
    change c ((g₀).interp o (c.symm (c x)) p) = (p : ℝ) • c x at h
    rwa [hinv] at h
  dsimp only
  rw [show ((B₀).chart (Sum.inr o)) ((g₀).interp o x p) = (p : ℝ) • ((B₀).chart (Sum.inr o)) x from hcoord]
  rw [← hlength]
  exact ⟨normal_metric_radial_lower m hdom N.smoothMetric N.smoothSymbols N.metricZero N.radial
    hK hsec' w p.property, fun hp =>
      normal_metric_radial_inverse m hdom N.smoothMetric N.smoothSymbols N.metricZero N.radial
        hK hsec' w ⟨hp,p.property.2⟩⟩

/-- At coincident endpoints the exact norm factors follow from the metric
normalization, without a curvature hypothesis. -/
theorem constructed_radial_at_anchor (o : X) (p : I) (w : E) :
    let c := (B₀).chart (Sum.inr o)
    let m := (B₀).metric (Sum.inr o)
    (g₀).interp o o p = o ∧
      Real.sqrt (m.g (c o) ((p : ℝ) • w) ((p : ℝ) • w)) = (p : ℝ) * ‖w‖ ∧
      (0 < (p : ℝ) → Real.sqrt (m.g (c o) ((p : ℝ)⁻¹ • w) ((p : ℝ)⁻¹ • w)) =
        (p : ℝ)⁻¹ * ‖w‖) := by
  let c := (B₀).chart (Sum.inr o)
  have hΓ₂ (i y) (hy : y ∈ (A.chart i).target) : ContDiffAt ℝ 2 (A.metric i).Γ y :=
    (hΓ i y hy).of_le (WithTop.coe_le_coe.mpr le_top)
  have N := normalAtlasData hs G₀ hg hΓ₂ hdist o
  have hcenter : c.symm 0 = o := (G₀ o).center
  have hc : c o = 0 := by
    have htarget : c.target = univ := N.target
    rw [← hcenter, c.right_inv (by simp [htarget])]
  constructor
  · change c.symm ((p : ℝ) • c o) = o
    simpa only [hc,smul_zero] using hcenter
  · have hnorm (q : ℝ) (hq : 0 ≤ q) :
        Real.sqrt (((B₀).metric (Sum.inr o)).g (c o) (q • w) (q • w)) = q * ‖w‖ := by
      rw [hc, N.metricZero, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _),
        norm_smul, Real.norm_eq_abs, abs_of_nonneg hq]
    exact ⟨hnorm _ p.property.1, fun hp => hnorm _ (inv_nonneg.mpr hp.le)⟩

end Constructed

end
end KKM.NestedHullsEndpoint

#print axioms KKM.NestedHullsEndpoint.jacobi_endpoint_index_le_linear
#print axioms KKM.NestedHullsEndpoint.one_endpoint_jacobi
#print axioms KKM.NestedHullsEndpoint.constructed_radial_inverse_coordinate
#print axioms KKM.NestedHullsEndpoint.constructed_radial_derivatives
#print axioms KKM.NestedHullsEndpoint.constructed_radial_estimates
#print axioms KKM.NestedHullsEndpoint.constructed_radial_at_anchor
