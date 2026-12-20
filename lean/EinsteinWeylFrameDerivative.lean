import EinsteinHarmonicWeylAxis
import EinsteinRepeatedHull

/-! Differentiate the actual Einstein Weyl tensor in a frame that is
parallel to first order along the test curve. -/

open Filter Set ContinuousLinearMap
open scoped Topology Matrix BigOperators

namespace KKM.EinsteinWeylFrameDerivative

open GaussLemma ShortGeodesicChart CoordinateCurvature WeylJacobiCompression CovariantJacobi
  EinsteinRepeatedJacobi EinsteinHarmonicWeylAxis GibbonsHawkingFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coordinate derivative of the curvature with the three arguments held fixed. -/
noncomputable def curvaturePartial (Γ : Symbols E) (x X a b c : E) : E :=
  fderiv ℝ (fderiv ℝ Γ) x X a b c - fderiv ℝ (fderiv ℝ Γ) x X b a c +
    fderiv ℝ Γ x X a (Γ x b c) + Γ x a (fderiv ℝ Γ x X b c) -
    fderiv ℝ Γ x X b (Γ x a c) - Γ x b (fderiv ℝ Γ x X a c)

/-- Covariant curvature derivative with the output index raised. -/
noncomputable def covariantRiemann (Γ : Symbols E) (x X a b c : E) : E :=
  curvaturePartial Γ x X a b c + Γ x X (riemann Γ x a b c) -
    riemann Γ x (Γ x X a) b c - riemann Γ x a (Γ x X b) c -
    riemann Γ x a b (Γ x X c)

private noncomputable def exteriorDerivative (Γ : Symbols E) (x X a b c : E) : E :=
  curvaturePartial Γ x X a b c + Γ x X (riemann Γ x a b c) -
    riemann Γ x a b (Γ x X c)

set_option maxHeartbeats 1500000 in
private theorem exterior_bianchi {Γ : Symbols E} {x : E}
    (hΓ : ContDiffAt ℝ 2 Γ x) (X a b c : E) :
    exteriorDerivative Γ x X a b c + exteriorDerivative Γ x a b X c +
      exteriorDerivative Γ x b X a c = 0 := by
  have hswap (u v : E) :
      fderiv ℝ (fderiv ℝ Γ) x u v = fderiv ℝ (fderiv ℝ Γ) x v u :=
    (hΓ.isSymmSndFDerivAt (by simp)).eq u v
  unfold exteriorDerivative curvaturePartial riemann
  simp only [map_add,map_sub,hswap X a,hswap X b,hswap a b]
  abel

/-- Differential Bianchi for the same covariant derivative evaluated
on actual chart tangent vectors, with the Jacobi sign convention. -/
theorem covariantRiemann_bianchi (m : MetricConnection E) {x : E}
    (hx : x ∈ m.domain) (hΓ : ContDiffAt ℝ 2 m.Γ x) (X a b c : E) :
    covariantRiemann m.Γ x X a b c + covariantRiemann m.Γ x a b X c +
      covariantRiemann m.Γ x b X a c = 0 := by
  have h := exterior_bianchi hΓ X a b c
  have hs := m.torsion_free x hx
  have he (u v w : E) : covariantRiemann m.Γ x u v w c =
      exteriorDerivative m.Γ x u v w c -
      riemann m.Γ x (m.Γ x u v) w c - riemann m.Γ x v (m.Γ x u w) c := by
    unfold covariantRiemann exteriorDerivative
    abel
  simp only [he]
  rw [hs a X,hs b X,hs b a,riemann_swap m.Γ x b (m.Γ x X a) c,
    riemann_swap m.Γ x (m.Γ x X b) a c,riemann_swap m.Γ x X (m.Γ x a b) c]
  calc
    _ = exteriorDerivative m.Γ x X a b c + exteriorDerivative m.Γ x a b X c +
        exteriorDerivative m.Γ x b X a c := by abel
    _ = 0 := h

private theorem hasDerivAt_riemann {Γ : Symbols E} {q a b c : ℝ → E}
    {x X a' b' c' : E} {t : ℝ}
    (hq : HasDerivAt q X t) (hq₀ : q t = x)
    (hΓ : ContDiffAt ℝ 2 Γ x)
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) (hc : HasDerivAt c c' t) :
    HasDerivAt (fun s => riemann Γ (q s) (a s) (b s) (c s))
      (curvaturePartial Γ x X (a t) (b t) (c t) +
        riemann Γ x a' (b t) (c t) + riemann Γ x (a t) b' (c t) +
        riemann Γ x (a t) (b t) c') t := by
  subst x
  have h₁ := (hΓ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hq
  have hΓ' := (hΓ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h₂ := hΓ'.hasFDerivAt.comp_hasDerivAt t hq
  have hd₁ := ((h₂.clm_apply ha).clm_apply hb).clm_apply hc
  have hd₂ := ((h₂.clm_apply hb).clm_apply ha).clm_apply hc
  have hm₁ := (h₁.clm_apply ha).clm_apply ((h₁.clm_apply hb).clm_apply hc)
  have hm₂ := (h₁.clm_apply hb).clm_apply ((h₁.clm_apply ha).clm_apply hc)
  convert ((hd₁.sub hd₂).add hm₁).sub hm₂ using 1
  simp only [curvaturePartial,riemann,Function.comp_apply,add_apply,map_add]
  abel

set_option maxHeartbeats 800000 in
/-- Moving a parallel frame differentiates the lowered Riemann tensor
by its covariant derivative, including the metric compatibility term. -/
theorem hasDerivAt_loweredRiemann_parallel (m : MetricConnection E)
    {q a b c d : ℝ → E} {x X : E} {t : ℝ}
    (hq : HasDerivAt q X t) (hq₀ : q t = x) (hx : x ∈ m.domain)
    (hΓ : ContDiffAt ℝ 2 m.Γ x)
    (ha : HasDerivAt a (-m.Γ x X (a t)) t)
    (hb : HasDerivAt b (-m.Γ x X (b t)) t)
    (hc : HasDerivAt c (-m.Γ x X (c t)) t)
    (hd : HasDerivAt d (-m.Γ x X (d t)) t) :
    HasDerivAt (fun s => m.g (q s) (c s) (riemann m.Γ (q s) (a s) (b s) (d s)))
      (m.g x (c t) (covariantRiemann m.Γ x X (a t) (b t) (d t))) t := by
  subst x
  have hr := hasDerivAt_riemann hq rfl hΓ ha hb hd
  have hm : HasDerivAt (fun s => m.g (q s)) (m.dg (q t) X) t :=
    HasFDerivAt.comp_hasDerivAt (E := Pairing E) (F := E) t (m.deriv (q t) hx) hq
  have hmc : HasDerivAt (fun s => m.g (q s) (c s))
      (m.dg (q t) X (c t) + m.g (q t) (-m.Γ (q t) X (c t))) t :=
    hm.clm_apply hc
  refine (hmc.clm_apply hr).congr_deriv ?_
  simp only [add_apply,map_add,map_sub,map_neg,
    m.compatible _ hx,covariantRiemann,riemann,neg_apply,sub_apply]
  ring

/-- Pointwise Einstein conditions in the chosen orthonormal frame. -/
structure EinsteinFrameAt (m : MetricConnection E) (κ : ℝ) (x : E) (e : I4 → E) : Prop where
  domain : m.domain ∈ 𝓝 x
  smooth : ContDiffAt ℝ 2 m.g x
  symbols : DifferentiableAt ℝ m.Γ x
  frame : MetricFrame (m.g x) e
  ortho : ∀ i j, m.g x (e i) (e j) = if i = j then 1 else 0
  einstein : ricci m.Γ x e = κ • ContinuousLinearMap.id ℝ E

/-- The positive Weyl block is differentiably supplied by the metric
and the smooth orthonormal Einstein frame. -/
theorem positive_block_contDiffAt_of_order (m : MetricConnection E) (κ : ℝ) {x : E} {k : WithTop ℕ∞}
    (hk : k ≤ 2)
    (hΓ : ContDiffAt ℝ (k + 1) m.Γ x) (e : E → I4 → E)
    (he : ∀ i, ContDiffAt ℝ k (fun y => e y i) x)
    (hdata : ∀ᶠ y in 𝓝 x, EinsteinFrameAt m κ y (e y)) (i j : I3) :
    ContDiffAt ℝ k (fun y => chiralBlock (metricWeylTensor m y (e y)) 1 1 i j) x := by
  have hΓ' := hΓ.fderiv_right (m := k) le_rfl
  have hΓ₁ := hΓ.of_le (le_self_add : k ≤ k + 1)
  have hc (a b c d : I4) : ContDiffAt ℝ k (fun y => metricWeylTensor m y (e y) a b c d) x := by
    have hR : ContDiffAt ℝ k (fun y => riemann m.Γ y (e y a) (e y b) (e y d)) x := by
      unfold riemann
      exact ((((hΓ'.clm_apply (he a)).clm_apply (he b)).clm_apply (he d)).sub
        (((hΓ'.clm_apply (he b)).clm_apply (he a)).clm_apply (he d))).add
        ((hΓ₁.clm_apply (he a)).clm_apply ((hΓ₁.clm_apply (he b)).clm_apply (he d))) |>.sub
        ((hΓ₁.clm_apply (he b)).clm_apply ((hΓ₁.clm_apply (he a)).clm_apply (he d)))
    have hB := hdata.self_of_nhds.smooth.of_le hk
    let K := fun i j : I4 => if i = j then (1 : ℝ) else 0
    let C := (κ/3) * (K b d * K c a - K a d * K c b)
    have h := ((hB.clm_apply (he c)).clm_apply hR).sub (contDiffAt_const (c := C))
    apply h.congr_of_eventuallyEq
    filter_upwards [hdata] with t ht
    simp only [metricWeylTensor,lower_einstein _ _ _ _ ht.frame κ ht.einstein,ht.ortho,C,K]
  unfold chiralBlock
  exact (((hc _ _ _ _).add (contDiffAt_const.mul (hc _ _ _ _))).add
    (contDiffAt_const.mul (hc _ _ _ _))).add
    (contDiffAt_const.mul (hc _ _ _ _)) |>.div_const 2

theorem positive_block_contDiffAt (m : MetricConnection E) (κ : ℝ) {x : E}
    (hΓ : ContDiffAt ℝ 2 m.Γ x) (e : E → I4 → E)
    (he : ∀ i, ContDiffAt ℝ 1 (fun y => e y i) x)
    (hdata : ∀ᶠ y in 𝓝 x, EinsteinFrameAt m κ y (e y)) (i j : I3) :
    ContDiffAt ℝ 1 (fun y => chiralBlock (metricWeylTensor m y (e y)) 1 1 i j) x :=
  positive_block_contDiffAt_of_order m κ (k := 1) (by decide)
    (by simpa only [show (1 : WithTop ℕ∞) + 1 = 2 by norm_num] using hΓ) e he hdata i j

/-- The derivative of the actual Weyl tensor is the lowered covariant
curvature derivative in the first-order parallel Einstein frame. -/
theorem hasDerivAt_metricWeylTensor_parallel (m : MetricConnection E) (κ : ℝ)
    {q : ℝ → E} {x X : E} (hq : HasDerivAt q X 0) (hq₀ : q 0 = x)
    (hΓ : ContDiffAt ℝ 2 m.Γ x) (F : ℝ → I4 → E)
    (hF : ∀ i, HasDerivAt (fun t => F t i) (-m.Γ x X (F 0 i)) 0)
    (hdata : ∀ᶠ t in 𝓝 0, EinsteinFrameAt m κ (q t) (F t)) (a b c d : I4) :
    HasDerivAt (fun t => metricWeylTensor m (q t) (F t) a b c d)
      (m.g x (F 0 c) (covariantRiemann m.Γ x X (F 0 a) (F 0 b) (F 0 d))) 0 := by
  have hx : x ∈ m.domain := hq₀ ▸ mem_of_mem_nhds hdata.self_of_nhds.domain
  let K := fun i j : I4 => if i = j then (1 : ℝ) else 0
  let C := (κ/3) * (K b d * K c a - K a d * K c b)
  have he : (fun t => metricWeylTensor m (q t) (F t) a b c d) =ᶠ[𝓝 0]
      (fun t => m.g (q t) (F t c) (riemann m.Γ (q t) (F t a) (F t b) (F t d)) - C) := by
    filter_upwards [hdata] with t ht
    simp only [metricWeylTensor,lower_einstein _ _ _ _ ht.frame κ ht.einstein,ht.ortho,C,K]
  have h := (hasDerivAt_loweredRiemann_parallel m hq hq₀ hx hΓ
    (hF a) (hF b) (hF c) (hF d)).sub_const C
  exact h.congr_of_eventuallyEq he

/-- Alternation, pair exchange and the zero trace persist in the
derivative because the moving frame remains orthonormal. -/
theorem covariantWeylTensor_symmetries (m : MetricConnection E) (κ : ℝ)
    {q : ℝ → E} {x X : E} (hq : HasDerivAt q X 0) (hq₀ : q 0 = x)
    (hΓ : ContDiffAt ℝ 2 m.Γ x) (F : ℝ → I4 → E)
    (hF : ∀ i, HasDerivAt (fun t => F t i) (-m.Γ x X (F 0 i)) 0)
    (hdata : ∀ᶠ t in 𝓝 0, EinsteinFrameAt m κ (q t) (F t)) :
    WeylSymmetries (fun a b c d =>
      m.g x (F 0 c) (covariantRiemann m.Γ x X (F 0 a) (F 0 b) (F 0 d))) := by
  have hD := hasDerivAt_metricWeylTensor_parallel m κ hq hq₀ hΓ F hF hdata
  have hs : ∀ᶠ t in 𝓝 0, WeylSymmetries (metricWeylTensor m (q t) (F t)) :=
    hdata.mono fun _ h => metricWeylTensor_symmetries m h.domain h.smooth h.symbols _ h.frame κ h.einstein
  constructor
  · intro a b c d
    exact ((hD a b c d).congr_of_eventuallyEq (hs.mono fun _ h => (h.first a b c d).symm)).unique (hD b a c d).neg
  · intro a b c d
    exact ((hD a b c d).congr_of_eventuallyEq (hs.mono fun _ h => (h.last a b c d).symm)).unique (hD a b d c).neg
  · intro a b c d
    exact ((hD a b c d).congr_of_eventuallyEq (hs.mono fun _ h => (h.pair a b c d).symm)).unique (hD c d a b)
  · intro b d
    have h := HasDerivAt.sum (u := Finset.univ) fun a _ => hD b a d a
    exact (h.congr_of_eventuallyEq (hs.mono fun _ h => (h.trace b d).symm)).unique (hasDerivAt_const 0 (0 : ℝ))

private theorem reconstruct_derivative {A : ℝ → Block} {B : Block}
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) (B i j) 0)
    (a b c d : I4) :
    HasDerivAt (fun t => tensorFromSelfDual (A t) a b c d)
      (tensorFromSelfDual B a b c d) 0 := by
  unfold tensorFromSelfDual
  exact (HasDerivAt.sum (fun i _ => HasDerivAt.sum (fun j _ =>
    ((hA i j).const_mul (selfDualCoeff i a b)).mul_const (selfDualCoeff j c d)))).div_const 2

/-- In an Einstein orthonormal frame parallel to first order along the
test curve, the scalar-curvature subtraction is constant. Thus the
derivative of the reconstructed Weyl block is the actual lowered
covariant derivative of curvature. -/
theorem repeated_weyl_derivative (m : MetricConnection E) (κ : ℝ)
    {q : ℝ → E} {x X : E} (hq : HasDerivAt q X 0) (hq₀ : q 0 = x)
    (hΓ : ContDiffAt ℝ 2 m.Γ x) (F : ℝ → I4 → E)
    (hF : ∀ i, HasDerivAt (fun t => F t i) (-m.Γ x X (F 0 i)) 0)
    (n : ℝ → I3 → ℝ) (d : ℝ → ℝ) (η : I3 → ℝ) (d' : ℝ)
    (hn : ∀ j, HasDerivAt (fun t => n t j) (η j) 0)
    (hd : HasDerivAt d d' 0) (hd₀ : d 0 ≠ 0)
    (hunit : ∀ᶠ t in 𝓝 0, n t ⬝ᵥ n t = 1)
    (hdata : ∀ᶠ t in 𝓝 0,
      EinsteinFrameAt m κ (q t) (F t) ∧
      (∀ i j, chiralBlock (metricWeylTensor m (q t) (F t)) (-1) (-1) i j = 0) ∧
      chiralBlock (metricWeylTensor m (q t) (F t)) 1 1 =
        repeatedBlock (n t) (2 * d t / 3) (-d t / 3)) :
    (∑ j, n 0 j * η j = 0) ∧
    ∀ a b c e,
      m.g x (F 0 c) (covariantRiemann m.Γ x X (F 0 a) (F 0 b) (F 0 e)) =
      d 0 * tensorFromSelfDual (fun i j =>
        (if i = j then -(d' / (3 * d 0)) else 0) + 3 * (d' / (3 * d 0)) * n 0 i * n 0 j +
        η i * n 0 j + n 0 i * η j) a b c e := by
  obtain ⟨hu,hD⟩ := differentiate_repeatedBlock n d η d' hn hd hd₀ hunit
  refine ⟨hu,?_⟩
  intro a b c e
  let A := fun t => repeatedBlock (n t) (2 * d t / 3) (-d t / 3)
  have he : (fun t => metricWeylTensor m (q t) (F t) a b c e) =ᶠ[𝓝 0]
      (fun t => tensorFromSelfDual (A t) a b c e) := by
    filter_upwards [hdata] with t ⟨h,hminus,hplus⟩
    have hW := reconstruct_one_sided
      (metricWeylTensor_symmetries m h.domain h.smooth h.symbols _ h.frame κ h.einstein) hminus
    rw [hplus] at hW
    exact congrFun (congrFun (congrFun (congrFun hW a) b) c) e
  have hr := hasDerivAt_metricWeylTensor_parallel m κ hq hq₀ hΓ F hF
    (hdata.mono fun _ h => h.1) a b c e
  rw [(hr.congr_of_eventuallyEq he.symm).unique (reconstruct_derivative hD a b c e)]
  unfold tensorFromSelfDual
  rw [← mul_div_assoc (d 0),Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The actual curvature jets in the four frame directions imply the
conformal parallelism equation in frame coordinates. Each test uses
its own parallel-to-first-order orthonormal frame along the ray. -/
theorem conformal_parallel_in_frame (m : MetricConnection E) (κ : ℝ) {x : E}
    (hΓ : ContDiffAt ℝ 2 m.Γ x) (e : I4 → E) (n₀ : I3 → ℝ) (hn₀ : n₀ ⬝ᵥ n₀ = 1)
    (q : I4 → ℝ → E) (F : I4 → ℝ → I4 → E) (n : I4 → ℝ → I3 → ℝ)
    (d : I4 → ℝ → ℝ) (d₀ : ℝ) (hd₀ : d₀ ≠ 0) (d' : V) (η : I3 → V)
    (hq : ∀ a, HasDerivAt (q a) (e a) 0) (hq₀ : ∀ a, q a 0 = x)
    (hF₀ : ∀ a, F a 0 = e) (hn : ∀ a, n a 0 = n₀) (hd : ∀ a, d a 0 = d₀)
    (hF : ∀ a i, HasDerivAt (fun t => F a t i) (-m.Γ x (e a) (F a 0 i)) 0)
    (hn' : ∀ a i, HasDerivAt (fun t => n a t i) (η i a) 0)
    (hd' : ∀ a, HasDerivAt (d a) (d' a) 0)
    (hu : ∀ a, ∀ᶠ t in 𝓝 0, n a t ⬝ᵥ n a t = 1)
    (hdata : ∀ a, ∀ᶠ t in 𝓝 0,
      EinsteinFrameAt m κ (q a t) (F a t) ∧
      (∀ i j, chiralBlock (metricWeylTensor m (q a t) (F a t)) (-1) (-1) i j = 0) ∧
      chiralBlock (metricWeylTensor m (q a t) (F a t)) 1 1 =
        repeatedBlock (n a t) (2 * d a t / 3) (-d a t / 3))
    (X Y : V) :
    let H : V := fun a => d' a / (3 * d₀)
    axis (fun j => η j ⬝ᵥ X) Y + correction H X (axis n₀ Y) -
      axis n₀ (correction H X Y) = 0 := by
  let H : V := fun a => d' a / (3 * d₀)
  let T := fun a b c d e' =>
    m.g x (e d) (covariantRiemann m.Γ x (e a) (e b) (e c) (e e'))
  have hx : x ∈ m.domain := hq₀ 0 ▸ mem_of_mem_nhds (hdata 0).self_of_nhds.1.domain
  have hR (a : I4) := repeated_weyl_derivative m κ (hq a) (hq₀ a) hΓ (F a) (hF a)
    (n a) (d a) (fun i => η i a) (d' a) (hn' a) (hd' a) (by rwa [hd a]) (hu a) (hdata a)
  have hs (a : I4) : WeylSymmetries (T a) := by
    have h := covariantWeylTensor_symmetries m κ (hq a) (hq₀ a) hΓ (F a) (hF a)
      ((hdata a).mono fun _ ht => ht.1)
    simpa only [hF₀,T] using h
  have hU (a : I4) : ∑ i, n₀ i * η i a = 0 := by simpa only [hn] using (hR a).1
  have hshape (a b c d e' : I4) :
      T a b c d e' = d₀ * tensorFromSelfDual (normalizedBlockDerivative n₀ H η a) b c d e' := by
    simpa only [hF₀,hn,hd,T,normalizedBlockDerivative,H] using (hR a).2 b c d e'
  have hcyc (a b c d e' : I4) : T a b c d e' + T b c a d e' + T c a b d e' = 0 := by
    have h := congrArg (m.g x (e d))
      (covariantRiemann_bianchi m hx hΓ (e a) (e b) (e c) (e e'))
    simpa only [map_add,map_zero,T] using h
  exact conformal_parallel_from_curvature_jet n₀ hn₀ H η hU d₀ hd₀ T hshape
    (fun a => (hs a).first) (fun a => (hs a).last) (fun a => (hs a).pair) hcyc
    (fun b => (hs b).trace) X Y

end KKM.EinsteinWeylFrameDerivative

#print axioms KKM.EinsteinWeylFrameDerivative.repeated_weyl_derivative
#print axioms KKM.EinsteinWeylFrameDerivative.conformal_parallel_in_frame
