import GibbonsHawkingFamilyJet
import EinsteinPolarChord

/-! Rank-one Jacobi compression for the actual coordinate curvature in
the one-sided repeated Weyl case, with an arbitrary simple eigenaxis. -/

open scoped Matrix BigOperators InnerProductSpace Topology

namespace KKM.EinsteinRepeatedJacobi

open GibbonsHawkingAnsatz (cyclicLeft cyclicRight)
open GibbonsHawkingFamily (selfDualCoeff tensorFromSelfDual tensor_reconstruct chiralBlock)

abbrev I4 := Fin 4
abbrev I3 := Fin 3
abbrev Tensor := I4 → I4 → I4 → I4 → ℝ
abbrev Block := Matrix I3 I3 ℝ

private theorem s0 : (0 : I3).succ = (1 : I4) := rfl
private theorem s1 : (1 : I3).succ = (2 : I4) := rfl
private theorem s2 : (2 : I3).succ = (3 : I4) := rfl
private theorem l0 : cyclicLeft 0 = 2 := rfl
private theorem l1 : cyclicLeft 1 = 3 := rfl
private theorem l2 : cyclicLeft 2 = 1 := rfl
private theorem r0 : cyclicRight 0 = 3 := rfl
private theorem r1 : cyclicRight 1 = 1 := rfl
private theorem r2 : cyclicRight 2 = 2 := rfl

private theorem three_cases (i : I3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

private theorem four_cases (i : I4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

/-- The slots are (F(a,b,c,d)=g(e_c,W(e_a,e_b)e_d)). -/
structure WeylSymmetries (F : Tensor) : Prop where
  first : ∀ a b c d, F a b c d = -F b a c d
  last : ∀ a b c d, F a b c d = -F a b d c
  pair : ∀ a b c d, F a b c d = F c d a b
  trace : ∀ b d, ∑ a, F b a d a = 0

private theorem WeylSymmetries.first_zero {F : Tensor} (h : WeylSymmetries F)
    (a c d : I4) : F a a c d = 0 := by linarith only [h.first a a c d]

private theorem WeylSymmetries.last_zero {F : Tensor} (h : WeylSymmetries F)
    (a b c : I4) : F a b c c = 0 := by linarith only [h.last a b c c]

private theorem electric_eq_spatial {F : Tensor} (h : WeylSymmetries F) (i j : I3) :
    F 0 i.succ 0 j.succ = F (cyclicLeft i) (cyclicRight i) (cyclicLeft j) (cyclicRight j) := by
  have h00 := h.trace 0 0
  have h11 := h.trace 1 1
  have h22 := h.trace 2 2
  have h33 := h.trace 3 3
  have h12 := h.trace 1 2
  have h13 := h.trace 1 3
  have h23 := h.trace 2 3
  simp only [Fin.sum_univ_four, h.first_zero, h.last_zero, zero_add, add_zero] at *
  rw [h.first 1 0 1 0, h.last 0 1 1 0] at h11
  rw [h.first 2 0 2 0, h.last 0 2 2 0, h.first 2 1 2 1, h.last 1 2 2 1] at h22
  rw [h.first 3 0 3 0, h.last 0 3 3 0, h.first 3 1 3 1, h.last 1 3 3 1,
    h.first 3 2 3 2, h.last 2 3 3 2] at h33
  rw [h.first 1 0 2 0, h.last 0 1 2 0] at h12
  rw [h.first 1 0 3 0, h.last 0 1 3 0, h.last 1 2 3 2] at h13
  rw [h.first 2 0 3 0, h.last 0 2 3 0, h.first 2 1 3 1] at h23
  rcases three_cases i with rfl | rfl | rfl <;> rcases three_cases j with rfl | rfl | rfl <;>
    simp only [s0,s1,s2,l0,l1,l2,r0,r1,r2] <;>
    first
    | linarith only [h00,h11,h22,h33,h12,h13,h23,
        h.first 3 1 3 1,h.last 1 3 3 1,
        h.first 3 1 2 3,h.pair 1 3 2 3,h.pair 0 2 0 1,
        h.last 2 3 3 1,h.pair 0 3 0 1,h.pair 1 2 2 3,
        h.first 3 1 1 2,h.pair 1 2 3 1,h.pair 0 3 0 2]

private theorem electric_spatial_exchange {F : Tensor} (h : WeylSymmetries F) (i j : I3) :
    F 0 i.succ (cyclicLeft j) (cyclicRight j) = F (cyclicLeft i) (cyclicRight i) 0 j.succ := by
  have h01 := h.trace 0 1
  have h02 := h.trace 0 2
  have h03 := h.trace 0 3
  simp only [Fin.sum_univ_four, h.first_zero, h.last_zero, zero_add, add_zero] at *
  rw [h.last 0 3 1 3] at h01
  rw [h.last 0 1 2 1] at h02
  rw [h.last 0 2 3 2] at h03
  rcases three_cases i with rfl | rfl | rfl <;> rcases three_cases j with rfl | rfl | rfl <;>
    simp only [s0,s1,s2,l0,l1,l2,r0,r1,r2] <;>
    first
    | linarith only [h01,h02,h03,h.pair 2 3 0 1,h.pair 2 3 0 2,h.pair 2 3 0 3,
        h.pair 3 1 0 1,h.pair 3 1 0 2,h.pair 3 1 0 3,
        h.pair 1 2 0 1,h.pair 1 2 0 2,h.pair 1 2 0 3]

private theorem equal_alternating_pairs {f g : I4 → I4 → ℝ}
    (hf : ∀ a b, f a b = -f b a) (hg : ∀ a b, g a b = -g b a)
    (he : ∀ i : I3, f 0 i.succ = g 0 i.succ)
    (hs : ∀ i : I3, f (cyclicLeft i) (cyclicRight i) = g (cyclicLeft i) (cyclicRight i))
    (a b : I4) : f a b = g a b := by
  have h0 := he 0
  have h1 := he 1
  have h2 := he 2
  have h3 := hs 0
  have h4 := hs 1
  have h5 := hs 2
  simp only [s0,s1,s2,l0,l1,l2,r0,r1,r2] at h0 h1 h2 h3 h4 h5
  rcases four_cases a with rfl | rfl | rfl | rfl <;>
    rcases four_cases b with rfl | rfl | rfl | rfl <;>
    first
    | assumption
    | linarith only [hf 0 0,hg 0 0,hf 1 1,hg 1 1,hf 2 2,hg 2 2,hf 3 3,hg 3 3,
        h0,h1,h2,h3,h4,h5,hf 1 0,hg 1 0,hf 2 0,hg 2 0,hf 3 0,hg 3 0,
        hf 3 2,hg 3 2,hf 1 3,hg 1 3,hf 2 1,hg 2 1]

/-- A trace-free Weyl tensor with zero negative block is reconstructed
from its positive block in the same normalized Hodge basis. -/
theorem reconstruct_one_sided {F : Tensor} (h : WeylSymmetries F)
    (hminus : ∀ i j, chiralBlock F (-1) (-1) i j = 0) :
    F = tensorFromSelfDual (chiralBlock F 1 1) := by
  have hES (i j : I3) :
      F 0 i.succ 0 j.succ = F 0 i.succ (cyclicLeft j) (cyclicRight j) := by
    have hm := hminus i j
    simp only [chiralBlock, neg_one_mul, neg_mul_neg, one_mul] at hm
    linarith only [hm,electric_eq_spatial h i j,electric_spatial_exchange h i j]
  have hc (i : I3) (c d : I4) :
      F 0 i.succ c d = F (cyclicLeft i) (cyclicRight i) c d := by
    apply equal_alternating_pairs (h.last 0 i.succ) (h.last _ _) _ _ c d
    · intro j
      exact (hES i j).trans (electric_spatial_exchange h i j)
    · intro j
      exact (hES i j).symm.trans (electric_eq_spatial h i j)
  have he (i j : I3) : F 0 i.succ 0 j.succ = chiralBlock F 1 1 i j / 2 := by
    simp only [chiralBlock,one_mul]
    linarith only [hES i j,electric_eq_spatial h i j,electric_spatial_exchange h i j]
  funext a b c d
  exact tensor_reconstruct F _ h.first h.pair hc he a b c d


abbrev V := I4 → ℝ

/-- The unnormalized positive Hodge form evaluated on two vectors. -/
noncomputable def omega (i : I3) (u v : V) : ℝ :=
  ∑ a, ∑ b, selfDualCoeff i a b * u a * v b

/-- The skew endomorphism whose metric two-form is the chosen linear
combination of the unnormalized positive Hodge forms. A unit coefficient
vector gives an orthogonal complex structure. -/
noncomputable def axis (n : I3 → ℝ) (u : V) : V := fun b =>
  ∑ i, n i * ∑ a, selfDualCoeff i a b * u a

macro "hodge_coords" : tactic =>
  `(tactic| simp (disch := decide) only [omega,axis,dotProduct,Fin.sum_univ_four,Fin.sum_univ_three,
    selfDualCoeff,s0,s1,s2,l0,l1,l2,r0,r1,r2, ↓if_pos, ↓if_neg, ↓reduceIte,
    Pi.zero_apply,zero_mul,mul_zero,one_mul,mul_one,neg_one_mul,add_zero,zero_add])

theorem axis_pair (n : I3 → ℝ) (u v : V) :
    axis n u ⬝ᵥ v = ∑ i, n i * omega i u v := by
  hodge_coords
  ring

theorem axis_orthogonal (n : I3 → ℝ) (u : V) : axis n u ⬝ᵥ u = 0 := by
  hodge_coords
  ring

theorem axis_norm (n : I3 → ℝ) (u : V) :
    axis n u ⬝ᵥ axis n u = (n ⬝ᵥ n) * (u ⬝ᵥ u) := by
  hodge_coords
  ring

theorem axis_squared (n : I3 → ℝ) (u : V) (j : I4) :
    axis n (axis n u) j = -(n ⬝ᵥ n) * u j := by
  rcases four_cases j with rfl | rfl | rfl | rfl <;> hodge_coords <;> ring

private theorem weighted_omega_swap (n : I3 → ℝ) (u v : V) :
    (∑ i, n i * omega i u v) = -(∑ i, n i * omega i v u) := by
  hodge_coords
  ring

private theorem omega_completeness (U x y : V) :
    ∑ i, omega i x U * omega i y U = (U ⬝ᵥ U) * (x ⬝ᵥ y) - (x ⬝ᵥ U) * (y ⬝ᵥ U) := by
  hodge_coords
  ring

/-- Tensor evaluation in the ordered slots of the curvature convention. -/
noncomputable def contract (x U y V' : V) : Tensor →ₗ[ℝ] ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, (x a * U b * y c * V' d) •
    ((LinearMap.proj (R := ℝ) (φ := fun _ : I4 => ℝ) d).comp
      ((LinearMap.proj (R := ℝ) (φ := fun _ : I4 => I4 → ℝ) c).comp
      ((LinearMap.proj (R := ℝ) (φ := fun _ : I4 => I4 → I4 → ℝ) b).comp
      (LinearMap.proj (R := ℝ) (φ := fun _ : I4 => I4 → I4 → I4 → ℝ) a))))

theorem contract_apply (x U y V' : V) (F : Tensor) :
    contract x U y V' F = ∑ a, ∑ b, ∑ c, ∑ d, x a * U b * y c * V' d * F a b c d := by
  simp only [contract,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    LinearMap.proj_apply,smul_eq_mul]

private theorem contract_outer (x U y V' : V) (A B : I4 → I4 → ℝ) :
    contract x U y V' (fun a b c d => A a b * B c d) =
      (∑ a, ∑ b, A a b * x a * U b) * (∑ c, ∑ d, B c d * y c * V' d) := by
  rw [contract_apply]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  ring

private theorem weighted_omega (n : I3 → ℝ) (u v : V) :
    ∑ a, ∑ b, (∑ i, n i * selfDualCoeff i a b) * u a * v b =
      ∑ i, n i * omega i u v := by
  hodge_coords
  ring

/-- Repeated spectrum expressed as an eigenvalue on the perpendicular
plane and an eigenvalue on the unit simple eigenaxis. -/
noncomputable def repeatedBlock (n : I3 → ℝ) (simple repeated : ℝ) : Block :=
  fun i j => (if i = j then repeated else 0) + (simple-repeated) * n i * n j

/-- The two eigenspace equations give the matrix of the surviving Weyl block. -/
theorem repeatedBlock_of_eigenactions (A : Block) (n : I3 → ℝ) (simple repeated : ℝ)
    (hn : n ⬝ᵥ n = 1) (ha : A *ᵥ n = simple • n)
    (hb : ∀ z : I3 → ℝ, n ⬝ᵥ z = 0 → A *ᵥ z = repeated • z) :
    A = repeatedBlock n simple repeated := by
  ext i j
  let b : I3 → ℝ := Pi.single j 1
  let c := n ⬝ᵥ b
  let z := b - c • n
  have hc : c = n j := by simp [c, b, dotProduct]
  have hz : n ⬝ᵥ z = 0 := by
    simp only [z, dotProduct_sub, dotProduct_smul, hn, smul_eq_mul, mul_one, c, sub_self]
  have hAz := hb z hz
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, ha] at hAz
  have hi := congrFun hAz i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
  simp only [b, Matrix.mulVec_single_one] at hi
  have hbi : b i = if i = j then 1 else 0 := by simp [b, Pi.single_apply, eq_comm]
  change A i j - c * (simple * n i) = repeated * (b i - c * n i) at hi
  rw [hbi, hc] at hi
  unfold repeatedBlock
  by_cases h : i = j <;> simp only [h, if_true, if_false, mul_one, mul_zero] at hi ⊢ <;>
    linarith only [hi]

private theorem vec_three_last (a b c : ℝ) : (![a,b,c] : I3 → ℝ) 2 = c := rfl

/-- Standard diagonal blocks with the two possible signs of the eigenvalue gap. -/
theorem diagonal_blocks :
    let n : I3 → ℝ := ![1,0,0]
    n ⬝ᵥ n = 1 ∧
    repeatedBlock n 2 (-1) = Matrix.diagonal ![2,-1,-1] ∧
    repeatedBlock n (-2) 1 = Matrix.diagonal ![-2,1,1] ∧
    ((2 : ℝ) - (-1)) / 2 = 3/2 ∧ ((-2 : ℝ) - 1) / 2 = -(3/2) := by
  dsimp only
  have h02 : (0 : I3) ≠ 2 := by decide
  have h12 : (1 : I3) ≠ 2 := by decide
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num⟩
  · norm_num [dotProduct, Fin.sum_univ_three, vec_three_last]
  · ext i j
    rcases three_cases i with rfl | rfl | rfl <;>
      rcases three_cases j with rfl | rfl | rfl <;> norm_num [repeatedBlock, Matrix.diagonal, vec_three_last, h02, h02.symm, h12, h12.symm]
  · ext i j
    rcases three_cases i with rfl | rfl | rfl <;>
      rcases three_cases j with rfl | rfl | rfl <;> norm_num [repeatedBlock, Matrix.diagonal, vec_three_last, h02, h02.symm, h12, h12.symm]

private theorem repeated_tensor_decomposition (n : I3 → ℝ) (simple repeated : ℝ) :
    tensorFromSelfDual (repeatedBlock n simple repeated) =
      (repeated/2) • (∑ i : I3, fun a b c d => selfDualCoeff i a b * selfDualCoeff i c d) +
      ((simple-repeated)/2) • (fun a b c d =>
        (∑ i, n i * selfDualCoeff i a b) * (∑ j, n j * selfDualCoeff j c d)) := by
  funext a b c d
  simp (disch := decide) only [tensorFromSelfDual,repeatedBlock,Fin.sum_univ_three,
    ↓if_pos, ↓if_neg, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  ring

/-- The two factors of the normalized positive Hodge form give the
coefficient one half in the Jacobi contraction. -/
theorem repeated_weyl_contraction (n : I3 → ℝ) (simple repeated : ℝ) (U x y : V) :
    contract x U y U (tensorFromSelfDual (repeatedBlock n simple repeated)) =
      (repeated/2) * ((U ⬝ᵥ U) * (x ⬝ᵥ y) - (x ⬝ᵥ U) * (y ⬝ᵥ U)) +
      ((simple-repeated)/2) * (axis n U ⬝ᵥ x) * (axis n U ⬝ᵥ y) := by
  rw [repeated_tensor_decomposition, map_add, map_smul, map_smul, map_sum]
  have hs : (∑ i : I3, contract x U y U (fun a b c d =>
      selfDualCoeff i a b * selfDualCoeff i c d)) = ∑ i, omega i x U * omega i y U := by
    apply Finset.sum_congr rfl
    intro i _
    exact contract_outer x U y U _ _
  rw [hs,omega_completeness,contract_outer,weighted_omega,weighted_omega,
    weighted_omega_swap n x U,weighted_omega_swap n y U,axis_pair,axis_pair]
  simp only [smul_eq_mul]
  ring


section Metric

open GaussLemma CoordinateCurvature CovariantJacobi ParallelJacobi WeylJacobiCompression

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem einstein_schouten (B : Pairing E) (Γ : Symbols E) (p : E)
    (e : I4 → E) (he : MetricFrame B e) (κ : ℝ)
    (hRic : ricci Γ p e = κ • ContinuousLinearMap.id ℝ E) :
    schouten B e (ricci Γ p e) = (κ / 6) • ContinuousLinearMap.id ℝ E := by
  have ht : metricTrace B e (ricci Γ p e) = 4 * κ := by
    simp [metricTrace, hRic, he.unit, Fin.sum_univ_four]
  have hk : scalarTerm B e (ricci Γ p e) = (2 / 3) * κ := by
    unfold scalarTerm
    rw [ht]
    norm_num
    ring
  ext v
  rw [schouten_apply, hk, hRic]
  simp only [Fintype.card_fin, Nat.cast_ofNat, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply]
  module

private theorem einstein_schoutenPart (B : Pairing E) (Γ : Symbols E) (p : E)
    (e : I4 → E) (he : MetricFrame B e) (κ : ℝ)
    (hRic : ricci Γ p e = κ • ContinuousLinearMap.id ℝ E) (a b d : E) :
    schoutenPart B (schouten B e (ricci Γ p e)) a b d =
      (κ / 3) • (B b d • a - B a d • b) := by
  rw [einstein_schouten B Γ p e he κ hRic]
  simp only [schoutenPart, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul]
  module

/-- The lowered Weyl tensor of the coordinate Levi-Civita connection. -/
noncomputable def lowerWeyl (B : Pairing E) (Γ : Symbols E) (p : E)
    (e : I4 → E) (a b c d : E) : ℝ :=
  B c (weyl B Γ p e a b d)

noncomputable def metricWeylTensor (m : MetricConnection E) (p : E) (e : I4 → E) : Tensor :=
  fun a b c d => lowerWeyl (m.g p) m.Γ p e (e a) (e b) (e c) (e d)

theorem lower_einstein (B : Pairing E) (Γ : Symbols E) (p : E)
    (e : I4 → E) (he : MetricFrame B e) (κ : ℝ)
    (hRic : ricci Γ p e = κ • ContinuousLinearMap.id ℝ E) (a b c d : E) :
    lowerWeyl B Γ p e a b c d =
      B c (riemann Γ p a b d) - (κ / 3) * (B b d * B c a - B a d * B c b) := by
  rw [lowerWeyl, weyl, einstein_schoutenPart B Γ p e he κ hRic]
  simp only [map_sub, map_smul, smul_eq_mul]

/-- Pair exchange, obtained from metric skew symmetry and the first Bianchi identity. -/
private theorem lowered_riemann_swap_pairs (m : MetricConnection E) {p : E}
    (hN : m.domain ∈ 𝓝 p) (hg : ContDiffAt ℝ 2 m.g p) (hΓ : DifferentiableAt ℝ m.Γ p)
    (a b c d : E) :
    m.g p c (riemann m.Γ p a b d) = m.g p a (riemann m.Γ p c d b) := by
  have hp0 := mem_of_mem_nhds hN
  let r := fun u v w z : E => m.g p (riemann m.Γ p u v w) z
  have hAB (u v w z : E) : r u v w z = -r v u w z := by
    simp only [r, riemann_swap m.Γ p u v w, map_neg, ContinuousLinearMap.neg_apply]
  have hCD (u v w z : E) : r u v w z = -r u v z w := by
    have h := riemann_metric_skew m hN hg hΓ u v w z
    rw [m.symmetric p hp0 w] at h
    change r u v w z + r u v z w = 0 at h
    linarith only [h]
  have hb (u v w z : E) : r u v w z + r v w u z + r w u v z = 0 := by
    have h := riemann_bianchi hΓ (Filter.eventually_of_mem hN fun y hy => m.torsion_free y hy) u v w
    simpa only [map_add, map_zero, ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply, r]
      using congrArg (fun t : E => m.g p t z) h
  have hp (u v w z : E) : r u v w z = r w z u v := by
    have h1 := hb u v w z
    have h2 := hb u v z w
    have h3 := hb u w z v
    have h4 := hb v w z u
    rw [hAB w u v z] at h1
    rw [hCD u v z w, hAB z u v w] at h2
    rw [hCD u w z v, hAB z u w v, hCD u z w v] at h3
    rw [hCD v w z u, hCD w z v u, hAB z v w u, hCD v z w u] at h4
    linarith only [h1, h2, h3, h4]
  calc
    m.g p c (riemann m.Γ p a b d) = r a b d c := m.symmetric p hp0 _ _
    _ = -r a b c d := hCD _ _ _ _
    _ = -r c d a b := congrArg Neg.neg (hp _ _ _ _)
    _ = r c d b a := by rw [hCD c d a b, neg_neg]
    _ = m.g p a (riemann m.Γ p c d b) := m.symmetric p hp0 _ _

theorem metricWeylTensor_symmetries (m : MetricConnection E) {p : E}
    (hN : m.domain ∈ 𝓝 p) (hg : ContDiffAt ℝ 2 m.g p) (hΓ : DifferentiableAt ℝ m.Γ p)
    (e : I4 → E) (he : MetricFrame (m.g p) e) (κ : ℝ)
    (hRic : ricci m.Γ p e = κ • ContinuousLinearMap.id ℝ E) :
    WeylSymmetries (metricWeylTensor m p e) := by
  have hB : ∀ u v, m.g p u v = m.g p v u := m.symmetric p (mem_of_mem_nhds hN)
  have heq := lower_einstein (m.g p) m.Γ p e he κ hRic
  constructor
  · intro a b c d
    simp only [metricWeylTensor, heq]
    rw [riemann_swap m.Γ p (e a) (e b) (e d), map_neg]
    ring
  · intro a b c d
    simp only [metricWeylTensor, heq, hB (e b) (e d), hB (e b) (e c),
      hB (e a) (e d), hB (e a) (e c)]
    have hs := riemann_metric_skew m hN hg hΓ (e a) (e b) (e c) (e d)
    rw [hB (riemann m.Γ p (e a) (e b) (e c)) (e d)] at hs
    linarith only [hs]
  · intro a b c d
    simp only [metricWeylTensor, heq, lowered_riemann_swap_pairs m hN hg hΓ
      (e a) (e b) (e c) (e d)]
    rw [hB (e d) (e b), hB (e a) (e c), hB (e c) (e b)]
    ring
  · intro a c
    have hz := weyl_trace_zero (m.g p) m.Γ p e he hB (by norm_num) (e a)
    simpa only [metricWeylTensor, lowerWeyl, map_sum, map_zero] using
      congrArg (m.g p (e c)) hz

def coordinates (B : Pairing E) (e : I4 → E) (v : E) : V :=
  fun i => B (e i) v

private theorem coordinate_pairing (B : Pairing E) (e : I4 → E)
    (he : MetricFrame B e) (x y : E) :
    coordinates B e x ⬝ᵥ coordinates B e y = B x y := by
  have h := congrArg (fun v : E => B v y) (he.expand x)
  simpa only [coordinates, dotProduct, map_sum, map_smul, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul] using h

private theorem coord_sum (B : Pairing E) (e : I4 → E)
    (ho : ∀ i j, B (e i) (e j) = if i = j then 1 else 0) (v : V) :
    coordinates B e (∑ i, v i • e i) = v := by
  funext j
  simp only [coordinates, map_sum, map_smul, smul_eq_mul, ho, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem expand_slot (B : Pairing E) (e : I4 → E) (he : MetricFrame B e)
    (f : E → ℝ) (ha : ∀ x y, f (x + y) = f x + f y)
    (hs : ∀ (s : ℝ) x, f (s • x) = s * f x) (z : E) :
    f z = ∑ i, coordinates B e z i * f (e i) := by
  let L : E →ₗ[ℝ] ℝ :=
    { toFun := f
      map_add' := ha
      map_smul' := by simpa only [RingHom.id_apply, smul_eq_mul] using hs }
  have h := congrArg L (he.expand z).symm
  simpa only [map_sum, map_smul, coordinates, smul_eq_mul] using h

private theorem lowerWeyl_contract (m : MetricConnection E) (p : E) (e : I4 → E)
    (he : MetricFrame (m.g p) e) (a b c d : E) :
    lowerWeyl (m.g p) m.Γ p e a b c d =
      contract (coordinates (m.g p) e a) (coordinates (m.g p) e b)
        (coordinates (m.g p) e c) (coordinates (m.g p) e d) (metricWeylTensor m p e) := by
  let B := m.g p
  let F := lowerWeyl B m.Γ p e
  have ra (x y b d : E) :
      riemann m.Γ p (x + y) b d = riemann m.Γ p x b d + riemann m.Γ p y b d := by
    rw [riemann_swap m.Γ p (x+y) b d, riemann_add_middle,
      riemann_swap m.Γ p b x d, riemann_swap m.Γ p b y d]
    abel
  have aa (x y b c d : E) : F (x+y) b c d = F x b c d + F y b c d := by
    simp only [F, lowerWeyl, weyl, schoutenPart, ra, map_add, map_sub,
      ContinuousLinearMap.add_apply, add_smul, smul_add]
    ring
  have ab (a x y c d : E) : F a (x+y) c d = F a x c d + F a y c d := by
    simp only [F, lowerWeyl, weyl, schoutenPart, riemann_add_middle, map_add, map_sub,
      ContinuousLinearMap.add_apply, add_smul, smul_add]
    ring
  have ac (a b x y d : E) : F a b (x+y) d = F a b x d + F a b y d := by
    simp only [F, lowerWeyl, map_add, ContinuousLinearMap.add_apply]
  have ad (a b c x y : E) : F a b c (x+y) = F a b c x + F a b c y := by
    simp only [F, lowerWeyl, weyl, schoutenPart, riemann_add_last, map_add, map_sub, add_smul]
    ring
  have hs1 (s : ℝ) (x b c d : E) : F (s • x) b c d = s * F x b c d := by
    simp only [F, lowerWeyl, weyl_smul_first, map_smul, smul_eq_mul]
  have hs2 (s : ℝ) (a x c d : E) : F a (s • x) c d = s * F a x c d := by
    simp only [F, lowerWeyl, weyl_smul_middle, map_smul, smul_eq_mul]
  have hs3 (s : ℝ) (a b x d : E) : F a b (s • x) d = s * F a b x d := by
    simp only [F, lowerWeyl, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hs4 (s : ℝ) (a b c x : E) : F a b c (s • x) = s * F a b c x := by
    simp only [F, lowerWeyl, weyl_smul_last, map_smul, smul_eq_mul]
  change F a b c d = _
  rw [expand_slot B e he (fun z => F z b c d) (fun x y => aa x y b c d)
    (fun s x => hs1 s x b c d) a, contract_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [expand_slot B e he (fun z => F (e i) z c d) (fun x y => ab (e i) x y c d)
    (fun s x => hs2 s (e i) x c d) b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [expand_slot B e he (fun z => F (e i) (e j) z d) (fun x y => ac (e i) (e j) x y d)
    (fun s x => hs3 s (e i) (e j) x d) c]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [expand_slot B e he (fun z => F (e i) (e j) (e k) z) (ad (e i) (e j) (e k))
    (hs4 · (e i) (e j) (e k) ·) d]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  change _ * (_ * (_ * (_ * F (e i) (e j) (e k) (e l)))) =
    _ * _ * _ * _ * F (e i) (e j) (e k) (e l)
  ring

/-- The actual Weyl tensor in a new frame is obtained by contracting
the original tensor against the four change-of-frame columns. The
Einstein scalar term makes the lowered tensor independent of the
frame used in its Ricci subtraction. -/
theorem metricWeylTensor_change_frame (m : MetricConnection E) (x : E) (κ : ℝ)
    (e f : I4 → E) (he : MetricFrame (m.g x) e) (hf : MetricFrame (m.g x) f)
    (hRe : ricci m.Γ x e = κ • ContinuousLinearMap.id ℝ E)
    (hRf : ricci m.Γ x f = κ • ContinuousLinearMap.id ℝ E) (a b c d : I4) :
    metricWeylTensor m x f a b c d =
      contract (coordinates (m.g x) e (f a)) (coordinates (m.g x) e (f b))
        (coordinates (m.g x) e (f c)) (coordinates (m.g x) e (f d))
        (metricWeylTensor m x e) := by
  rw [← lowerWeyl_contract m x e he]
  change lowerWeyl (m.g x) m.Γ x f (f a) (f b) (f c) (f d) =
    lowerWeyl (m.g x) m.Γ x e (f a) (f b) (f c) (f d)
  rw [lower_einstein _ _ _ _ hf κ hRf,lower_einstein _ _ _ _ he κ hRe]

/-- The real action of the simple Hodge eigenaxis in the metric frame. -/
noncomputable def metricAxis (B : Pairing E) (e : I4 → E) (n : I3 → ℝ) (u : E) : E :=
  ∑ i, axis n (coordinates B e u) i • e i

private theorem metricAxis_pairing (B : Pairing E) (e : I4 → E)
    (he : MetricFrame B e)
    (ho : ∀ i j, B (e i) (e j) = if i = j then 1 else 0) (n : I3 → ℝ) (u y : E) :
    B (metricAxis B e n u) y = axis n (coordinates B e u) ⬝ᵥ coordinates B e y := by
  rw [← coordinate_pairing B e he, metricAxis, coord_sum B e ho]

/-- Pointwise actual Jacobi identity, in an orientation with zero negative block.
The hypotheses are imposed on the Hodge blocks of the coordinate metric. -/
theorem actual_repeated_jacobi (m : MetricConnection E) {p : E}
    (hN : m.domain ∈ 𝓝 p) (hg : ContDiffAt ℝ 2 m.g p) (hΓ : DifferentiableAt ℝ m.Γ p)
    (e : I4 → E) (he : MetricFrame (m.g p) e)
    (ho : ∀ i j, m.g p (e i) (e j) = if i = j then 1 else 0)
    (κ simple repeated : ℝ) (n : I3 → ℝ)
    (hRic : ricci m.Γ p e = κ • ContinuousLinearMap.id ℝ E)
    (hminus : ∀ i j, chiralBlock (metricWeylTensor m p e) (-1) (-1) i j = 0)
    (hplus : chiralBlock (metricWeylTensor m p e) 1 1 = repeatedBlock n simple repeated)
    (U v : E) (hU : m.g p U U = 1) (hv : m.g p U v = 0) :
    curvatureOperator m.Γ p U v = (κ/3 + repeated/2) • v +
      (((simple-repeated)/2) * m.g p (metricAxis (m.g p) e n U) v) •
        metricAxis (m.g p) e n U := by
  let B := m.g p
  let I := metricAxis B e n U
  have hB : ∀ x y, B x y = B y x := m.symmetric p (mem_of_mem_nhds hN)
  have hT := reconstruct_one_sided (metricWeylTensor_symmetries m hN hg hΓ e he κ hRic) hminus
  rw [hplus] at hT
  have hW (y : E) : B y (weyl B m.Γ p e v U U) =
      (repeated/2) * B y v + ((simple-repeated)/2) * B I v * B y I := by
    change lowerWeyl B m.Γ p e v U y U = _
    rw [lowerWeyl_contract m p e he, hT, repeated_weyl_contraction]
    simp only [coordinate_pairing (m.g p) e he]
    rw [← metricAxis_pairing (m.g p) e he ho n U v,
      ← metricAxis_pairing (m.g p) e he ho n U y, hB v U, hv, hU, hB v y, hB I y]
    ring
  have hwv : weyl B m.Γ p e v U U = (repeated/2) • v +
      (((simple-repeated)/2) * B I v) • I := by
    let z := (repeated/2) • v + (((simple-repeated)/2) * B I v) • I
    change weyl B m.Γ p e v U U = z
    calc
      _ = ∑ i, B (e i) (weyl B m.Γ p e v U U) • e i := (he.expand _).symm
      _ = ∑ i, B (e i) z • e i := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [z, map_add, map_smul, smul_eq_mul, hW]
      _ = z := he.expand _
  change curvatureOperator m.Γ p U v =
    (κ/3 + repeated/2) • v + (((simple-repeated)/2) * B I v) • I
  rw [← riemann_jacobi]
  calc
    _ = weyl B m.Γ p e v U U + schoutenPart B (schouten B e (ricci m.Γ p e)) v U U :=
      (sub_add_cancel _ _).symm
    _ = _ := by
      rw [hwv, einstein_schoutenPart B m.Γ p e he κ hRic, show B U U = 1 from hU,
        show B v U = 0 from (hB v U).trans hv, one_smul, zero_smul, sub_zero]
      module

theorem metricAxis_unit_orthogonal (B : Pairing E) (e : I4 → E)
    (he : MetricFrame B e) (hB : ∀ x y, B x y = B y x)
    (ho : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (n : I3 → ℝ) (hn : n ⬝ᵥ n = 1) (U : E) (hU : B U U = 1) :
    B (metricAxis B e n U) (metricAxis B e n U) = 1 ∧ B U (metricAxis B e n U) = 0 := by
  constructor
  · rw [← coordinate_pairing B e he, metricAxis, coord_sum B e ho,
      axis_norm, hn, coordinate_pairing B e he, hU, one_mul]
  · rw [hB, metricAxis_pairing B e he ho, axis_orthogonal]

/-- The unit Hodge eigenaxis acts as an orthogonal complex structure. -/
theorem metricAxis_square (B : Pairing E) (e : I4 → E) (he : MetricFrame B e)
    (ho : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (n : I3 → ℝ) (hn : n ⬝ᵥ n = 1) (U : E) :
    metricAxis B e n (metricAxis B e n U) = -U := by
  change (∑ i, axis n (coordinates B e (metricAxis B e n U)) i • e i) = _
  rw [metricAxis, coord_sum B e ho]
  simp only [axis_squared, hn, neg_mul, one_mul, neg_smul, Finset.sum_neg_distrib]
  exact congrArg Neg.neg (he.expand U)

end Metric

section Transport

open GaussLemma CoordinateCurvature CovariantJacobi ParallelJacobi WeylJacobiCompression
open Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- In an orthonormal comparison frame, the actual affine-speed chord
operator has the exact form used by the polar projection theorem. -/
theorem transported_repeated_jacobi (m : MetricConnection E) {p : E}
    (hN : m.domain ∈ 𝓝 p) (hg : ContDiffAt ℝ 2 m.g p) (hΓ : DifferentiableAt ℝ m.Γ p)
    (e : I4 → E) (he : MetricFrame (m.g p) e)
    (ho : ∀ i j, m.g p (e i) (e j) = if i = j then 1 else 0)
    (κ simple repeated : ℝ) (n : I3 → ℝ) (hn : n ⬝ᵥ n = 1)
    (hRic : ricci m.Γ p e = κ • ContinuousLinearMap.id ℝ E)
    (hminus : ∀ i j, chiralBlock (metricWeylTensor m p e) (-1) (-1) i j = 0)
    (hplus : chiralBlock (metricWeylTensor m p e) 1 1 = repeatedBlock n simple repeated)
    (T : F ≃L[ℝ] E) (hT : ∀ x y, m.g p (T x) (T y) = ⟪x,y⟫_ℝ)
    (u : F) (hu : ⟪u,u⟫_ℝ = 1) (speed : ℝ) :
    let w := T.symm (metricAxis (m.g p) e n (T u))
    let J := T.symm.toContinuousLinearMap.comp
      ((curvatureOperator m.Γ p (speed • T u)).comp T.toContinuousLinearMap)
    ⟪w,w⟫_ℝ = 1 ∧ ⟪u,w⟫_ℝ = 0 ∧
      (∀ x y, ⟪x,J y⟫_ℝ = ⟪J x,y⟫_ℝ) ∧
      ∀ x, ⟪u,x⟫_ℝ = 0 →
        J x = (speed ^ 2 * (κ/3 + repeated/2)) • x +
          ((speed ^ 2 * ((simple-repeated)/2)) * ⟪w,x⟫_ℝ) • w := by
  let a := metricAxis (m.g p) e n (T u)
  let w := T.symm a
  let J := T.symm.toContinuousLinearMap.comp
    ((curvatureOperator m.Γ p (speed • T u)).comp T.toContinuousLinearMap)
  have hU : m.g p (T u) (T u) = 1 := (hT u u).trans hu
  have hB := m.symmetric p (mem_of_mem_nhds hN)
  obtain ⟨hunit, hperp⟩ := metricAxis_unit_orthogonal (m.g p) e he hB ho n hn (T u) hU
  have hTw : T w = a := T.apply_symm_apply _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rwa [← hT w w, hTw]
  · rwa [← hT u w, hTw]
  · intro x y
    change ⟪x,J y⟫_ℝ = ⟪J x,y⟫_ℝ
    have hTJ (v : F) : T (J v) = curvatureOperator m.Γ p (speed • T u) (T v) :=
      T.apply_symm_apply _
    rw [← hT x (J y), ← hT (J x) y, hTJ y, hTJ x]
    simpa only [riemann_jacobi] using
      (riemann_jacobi_self_adjoint m hN hg hΓ (speed • T u) (T x) (T y)).symm
  · intro x hx
    have hv : m.g p (T u) (T x) = 0 := (hT u x).trans hx
    have hj := actual_repeated_jacobi m hN hg hΓ e he ho κ simple repeated n hRic hminus hplus
      (T u) (T x) hU hv
    have hw : m.g p a (T x) = ⟪w,x⟫_ℝ := by rw [← hT w x, hTw]
    change T.symm (curvature m.Γ p (speed • T u) (T x)) = _
    rw [curvature_smul]
    change T.symm (speed ^ 2 • curvatureOperator m.Γ p (T u) (T x)) = _
    rw [hj]
    change T.symm (speed ^ 2 •
      ((κ/3 + repeated/2) • T x + (((simple-repeated)/2) * m.g p a (T x)) • a)) = _
    simp only [hw, map_smul, map_add, T.symm_apply_apply, smul_smul, smul_add, w, a, mul_assoc]

/-- Pairing and inverse maps for the comparison frame used on an actual
parallel chord. The initial linear equivalence is assumed calibrated. -/
def parallelComparison (m : MetricConnection E) {q velocity : ℝ → E}
    (P : ParallelFrame (fun t => m.Γ (q t) (velocity t))) (T₀ : F ≃L[ℝ] E)
    {t : ℝ} (ht : t ∈ Icc 0 1) : F ≃L[ℝ] E :=
  T₀.trans
    { toFun := P.P t
      invFun := P.Q t
      left_inv := P.QP t ht
      right_inv := P.PQ t ht
      map_add' := map_add (P.P t)
      map_smul' := map_smul (P.P t)
      continuous_toFun := (P.P t).continuous
      continuous_invFun := (P.Q t).continuous }

theorem parallelComparison_pairing (m : MetricConnection E) {q velocity : ℝ → E}
    (P : ParallelFrame (fun t => m.Γ (q t) (velocity t))) (T₀ : F ≃L[ℝ] E)
    (hdom : ∀ t ∈ Icc 0 1, q t ∈ m.domain)
    (hq : ∀ t ∈ Icc 0 1, HasDerivWithinAt q (velocity t) (Icc 0 1) t)
    (hT₀ : ∀ x y, m.g (q 0) (T₀ x) (T₀ y) = ⟪x,y⟫_ℝ) {t : ℝ} (ht : t ∈ Icc 0 1)
    (x y : F) :
    m.g (q t) (parallelComparison m P T₀ ht x) (parallelComparison m P T₀ ht y) =
      ⟪x,y⟫_ℝ := by
  change m.g (q t) (P.P t (T₀ x)) (P.P t (T₀ y)) = _
  let f := fun s => m.g (q s) (P.P s (T₀ x)) (P.P s (T₀ y))
  have hf (s : ℝ) (hs : s ∈ Icc 0 1) : HasDerivWithinAt f 0 (Icc 0 1) s := by
    have hx := (P.Pderiv s hs).clm_apply (hasDerivWithinAt_const s _ (T₀ x))
    have hy := (P.Pderiv s hs).clm_apply (hasDerivWithinAt_const s _ (T₀ y))
    simpa only [f, ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply,
      map_zero, add_zero, neg_add_cancel, ContinuousLinearMap.zero_apply, zero_add] using
      m.pairing_deriv (hq s hs) (hdom s hs) hx hy
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hf
    (fun _ _ => (show ‖(0 : ℝ)‖ ≤ 0 by simp)) t ht
  have he : f t = f 0 := sub_eq_zero.mp (by simpa using h)
  simpa only [f, P.P₀, ContinuousLinearMap.id_apply, hT₀] using he

theorem parallelComparison_conjugate (m : MetricConnection E) {q velocity : ℝ → E}
    (P : ParallelFrame (fun t => m.Γ (q t) (velocity t))) (T₀ : F ≃L[ℝ] E)
    {t : ℝ} (ht : t ∈ Icc 0 1) (A : E →L[ℝ] E) (x : F) :
    (parallelComparison m P T₀ ht).symm (A (parallelComparison m P T₀ ht x)) =
      T₀.symm (P.Q t (A (P.P t (T₀ x)))) := rfl

variable [CompleteSpace F] [FiniteDimensional ℝ F]

/-- Both diagonal examples and their leading polar projections. -/
theorem diagonal_sign_regressions {K : Set F} (hK : IsClosed K)
    (hc : Convex ℝ K) (h0 : 0 ∈ K)
    (hs : ∀ v ∈ K, ∀ r : ℝ, 0 ≤ r → r • v ∈ K)
    (Jplus Jminus : F →L[ℝ] F)
    (hJplus : ∀ x y, ⟪x,Jplus y⟫_ℝ = ⟪Jplus x,y⟫_ℝ)
    (hJminus : ∀ x y, ⟪x,Jminus y⟫_ℝ = ⟪Jminus x,y⟫_ℝ)
    (hplus : ∀ n ∈ KKM.ProductHullContact.outward K, ∀ v ∈ K,
      ⟪n,v⟫_ℝ = 0 → ⟪n,Jplus v⟫_ℝ ≤ 0)
    (hminus : ∀ n ∈ KKM.ProductHullContact.outward K, ∀ v ∈ K,
      ⟪n,v⟫_ℝ = 0 → ⟪n,Jminus v⟫_ℝ ≤ 0)
    (S : Submodule ℝ F) (hS : KKM.ProductHullContact.outward K ⊆ S)
    {w : F} (hwS : w ∈ S) (hw : ⟪w,w⟫_ℝ = 1) (cplus cminus : ℝ)
    (hfplus : ∀ x ∈ S, Jplus x = cplus • x + ((((2 : ℝ) - -1)/2) * ⟪w,x⟫_ℝ) • w)
    (hfminus : ∀ x ∈ S, Jminus x = cminus • x + ((((-2 : ℝ) - 1)/2) * ⟪w,x⟫_ℝ) • w) :
    MapsTo (fun x : F => ⟪w,x⟫_ℝ • w) (KKM.ProductHullContact.outward K)
      (KKM.ProductHullContact.outward K) ∧
    MapsTo (KKM.EinsteinPolarRepeated.remove w) (KKM.ProductHullContact.outward K)
      (KKM.ProductHullContact.outward K) := by
  obtain ⟨hP, _⟩ := KKM.EinsteinPolarChord.spectral_projections_of_signed hK hc h0 hs Jplus
    hJplus hplus S hS hwS hw hfplus
  obtain ⟨_, hM⟩ := KKM.EinsteinPolarChord.spectral_projections_of_signed hK hc h0 hs Jminus
    hJminus hminus S hS hwS hw hfminus
  exact ⟨hP (by norm_num), hM (by norm_num)⟩

end Transport

end KKM.EinsteinRepeatedJacobi

#print axioms KKM.EinsteinRepeatedJacobi.actual_repeated_jacobi
#print axioms KKM.EinsteinRepeatedJacobi.transported_repeated_jacobi
#print axioms KKM.EinsteinRepeatedJacobi.diagonal_sign_regressions
#print axioms KKM.EinsteinRepeatedJacobi.diagonal_blocks
#print axioms KKM.EinsteinRepeatedJacobi.parallelComparison_pairing
