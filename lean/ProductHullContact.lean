import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The signed Jacobi inequality preserves all supports under a small
resolvent. The equal-curvature product excludes a mixed normal whose
first two Jacobi powers stay transverse. -/

open Set Filter
open scoped InnerProductSpace Topology

namespace KKM.ProductHullContact

section NormalCone
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The metric representatives of the outward supporting covectors. -/
def outward (K : Set E) : Set E := {n | ∀ v ∈ K, ⟪n, v⟫_ℝ ≤ 0}

omit [CompleteSpace E] in
private theorem small_step_positive (J : E →L[ℝ] E) {ε : ℝ} (he : 0 ≤ ε)
    (hs : ε * ‖J‖ < 1) {z : E} (hz : z ≠ 0) :
    0 < ⟪z, z⟫_ℝ - ε * ⟪z, J z⟫_ℝ := by
  have h := (real_inner_le_norm z (J z)).trans
    (mul_le_mul_of_nonneg_left (J.le_opNorm z) (norm_nonneg z))
  have hb := mul_le_mul_of_nonneg_left h he
  have ht := mul_pos (sub_pos.mpr hs) (sq_pos_of_pos (norm_pos_iff.mpr hz))
  rw [real_inner_self_eq_norm_sq]
  nlinarith only [hb, ht]

/-- A small backward Euler step for the signed Jacobi inequality. -/
theorem inverse_step_mem (K : Set E) (hK : IsClosed K) (hC : Convex ℝ K) (h0 : 0 ∈ K)
    (hscale : ∀ v ∈ K, ∀ t : ℝ, 0 ≤ t → t • v ∈ K)
    (J : E →L[ℝ] E)
    (hJ : ∀ n ∈ outward K, ∀ v ∈ K, ⟪n, v⟫_ℝ = 0 → ⟪n, J v⟫_ℝ ≤ 0)
    {ε : ℝ} (he : 0 ≤ ε) (hs : ε * ‖J‖ < 1) {y : E}
    (hy : y - ε • J y ∈ K) : y ∈ K := by
  obtain ⟨p, hp, hmin⟩ := exists_norm_eq_iInf_of_complete_convex ⟨0,h0⟩ hK.isComplete hC
    y
  let z := y - p
  have hproj (v : E) (hv : v ∈ K) : ⟪z, v - p⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hC hp).mp hmin v hv
  have hzp : ⟪z, p⟫_ℝ = 0 := by
    have hlo := hproj 0 h0
    have hhi := hproj (2 • p) (hscale p hp 2 (by norm_num))
    simp only [inner_sub_right, inner_zero_right, real_inner_smul_right] at hlo hhi
    linarith
  have hzK : z ∈ outward K := by
    intro v hv
    simpa only [inner_sub_right, hzp, sub_zero] using hproj v hv
  have hsigned := hJ z hzK p hp hzp
  have hout : ⟪z, y - ε • J y⟫_ℝ ≤ 0 := hzK _ hy
  have hyz : y = z + p := by simp [z]
  have he' := mul_nonpos_of_nonneg_of_nonpos he hsigned
  by_contra h
  have hz : z ≠ 0 := fun hz => h ((sub_eq_zero.mp hz).symm ▸ hp)
  have hpos := small_step_positive J he hs hz
  rw [show ⟪z, y - ε • J y⟫_ℝ =
      ⟪z, z⟫_ℝ - ε * ⟪z, J z⟫_ℝ - ε * ⟪z, J p⟫_ℝ by
    rw [hyz]
    simp only [inner_sub_right, real_inner_smul_right, map_add, inner_add_right, hzp, add_zero]
    ring] at hout
  linarith

omit [CompleteSpace E] in
private theorem inverse_step_surjective [FiniteDimensional ℝ E] (J : E →L[ℝ] E)
    {ε : ℝ} (he : 0 ≤ ε) (hs : ε * ‖J‖ < 1) :
    Function.Surjective (fun x => x - ε • J x) := by
  let L : E →ₗ[ℝ] E := LinearMap.id - ε • J.toLinearMap
  have hL (w : E) : L w = w - ε • J w := rfl
  have hInj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr fun z hz => ?_
    by_contra hnz
    have h := small_step_positive J he hs hnz
    rw [hL, sub_eq_zero] at hz
    rw [← real_inner_smul_right, ← hz, sub_self] at h
    exact (lt_irrefl _ h)
  exact LinearMap.surjective_of_injective hInj

/-- By symmetry the inverse step preserves the entire outward cone. -/
theorem inverse_step_outward (K : Set E) (hK : IsClosed K) (hC : Convex ℝ K) (h0 : 0 ∈ K)
    (hscale : ∀ v ∈ K, ∀ t : ℝ, 0 ≤ t → t • v ∈ K)
    (J : E →L[ℝ] E)
    (hSym : ∀ x y, ⟪x, J y⟫_ℝ = ⟪J x, y⟫_ℝ)
    (hJ : ∀ n ∈ outward K, ∀ v ∈ K, ⟪n, v⟫_ℝ = 0 → ⟪n, J v⟫_ℝ ≤ 0)
    {ε : ℝ} (he : 0 ≤ ε) (hs : ε * ‖J‖ < 1)
    [FiniteDimensional ℝ E] {n : E} (hn : n - ε • J n ∈ outward K) : n ∈ outward K := by
  intro v hv
  obtain ⟨w, hwv⟩ := inverse_step_surjective J he hs v
  rw [← hwv] at hv ⊢
  have hw := inverse_step_mem K hK hC h0 hscale J hJ he hs hv
  simpa only [inner_sub_left, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
    hSym n w] using hn w hw

omit [CompleteSpace E] in
/-- Closed subspace membership for the first two Jacobi powers follows
from membership of inverse-step solutions converging to the base normal. -/
theorem two_powers_mem_of_inverse_steps (N : Submodule ℝ E) (hN : IsClosed (N : Set E))
    (J : E →L[ℝ] E) {n : E} (hn : n ∈ N) (ε : ℕ → ℝ) (w : ℕ → E)
    (hε : ∀ j, ε j ≠ 0) (hw : ∀ j, w j ∈ N)
    (hStep : ∀ j, w j - ε j • J (w j) = n)
    (hlim : Tendsto w atTop (𝓝 n)) :
    J n ∈ N ∧ J (J n) ∈ N := by
  have step (j : ℕ) : J (w j) = (ε j)⁻¹ • (w j - n) := by
    rw [← hStep j, sub_sub_cancel, smul_smul, inv_mul_cancel₀ (hε j), one_smul]
  have h₁ (j : ℕ) : J (w j) ∈ N := by
    rw [step]
    exact N.smul_mem _ (N.sub_mem (hw j) hn)
  have hlim₁ : Tendsto (fun j => J (w j)) atTop (𝓝 (J n)) :=
    J.continuous.continuousAt.tendsto.comp hlim
  have hj : J n ∈ N := hN.mem_of_tendsto hlim₁ (Eventually.of_forall h₁)
  have h₂ (j : ℕ) : J (J (w j)) ∈ N := by
    have he : J (J (w j)) = (ε j)⁻¹ • (J (w j) - J n) := by
      calc
        J (J (w j)) = J ((ε j)⁻¹ • (w j - n)) := congrArg (fun z => J z) (step j)
        _ = _ := by rw [map_smul, map_sub]
    rw [he]
    exact N.smul_mem _ (N.sub_mem (h₁ j) hj)
  have hlim₂ : Tendsto (fun j => J (J (w j))) atTop (𝓝 (J (J n))) :=
    J.continuous.continuousAt.tendsto.comp hlim₁
  exact ⟨hj, hN.mem_of_tendsto hlim₂ (Eventually.of_forall h₂)⟩

/-- Pass to the limit at a fixed resolvent parameter while the supporting
cones approach the kernel of a fixed projection. -/
theorem inverse_step_limit_mem [FiniteDimensional ℝ E] {ι : Type*} {l : Filter ι} [l.NeBot]
    (P : E →L[ℝ] E) (K : ι → Set E) {A : ι → E →L[ℝ] E} {J : E →L[ℝ] E}
    {n : ι → E} {ν : E} {δ : ι → ℝ}
    (hA : Tendsto A l (𝓝 J)) (hn : Tendsto n l (𝓝 ν)) (hδ : Tendsto δ l (𝓝 0))
    (hcone : ∀ᶠ i in l, IsClosed (K i) ∧ Convex ℝ (K i) ∧ 0 ∈ K i ∧
      (∀ v ∈ K i, ∀ t : ℝ, 0 ≤ t → t • v ∈ K i) ∧ n i ∈ outward (K i) ∧
      (∀ x y, ⟪x, A i y⟫_ℝ = ⟪A i x, y⟫_ℝ) ∧
      (∀ x ∈ outward (K i), ∀ y ∈ K i, ⟪x,y⟫_ℝ = 0 → ⟪x,A i y⟫_ℝ ≤ 0) ∧
      ∀ x ∈ outward (K i), ‖P x‖ ≤ δ i * ‖x‖)
    {ε : ℝ} (he : 0 ≤ ε) (hε : ε * ‖J‖ < 1 / 2) {z : E}
    (hz : z - ε • J z = ν) : P z = 0 := by
  classical
  have hsmall : ∀ᶠ i in l, ε * ‖A i‖ < 1 / 2 :=
    (tendsto_const_nhds.mul hA.norm).eventually (Iio_mem_nhds hε)
  have hex (i : ι) : ∃ y : E, ε * ‖A i‖ < 1 / 2 → y - ε • A i y = n i := by
    by_cases h : ε * ‖A i‖ < 1 / 2
    · obtain ⟨y,hy⟩ := inverse_step_surjective (A i) he (h.trans (by norm_num)) (n i)
      exact ⟨y,fun _ => hy⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose y hy using hex
  have herror : Tendsto (fun i => n i - ν + ε • (A i z - J z)) l (𝓝 0) := by
    have hAz : Tendsto (fun i => A i z) l (𝓝 (J z)) :=
      ((ContinuousLinearMap.apply ℝ E z).continuous.continuousAt.tendsto).comp hA
    simpa only [sub_self, smul_zero, add_zero] using
      (hn.sub (tendsto_const_nhds (x := ν))).add
        ((tendsto_const_nhds (x := ε)).smul (hAz.sub (tendsto_const_nhds (x := J z))))
  have hdiff : ∀ᶠ i in l, ‖y i - z‖ ≤ 2 * ‖n i - ν + ε • (A i z - J z)‖ := by
    filter_upwards [hsmall] with i hi
    let d := y i - z
    let e := n i - ν + ε • (A i z - J z)
    have hd : d = e + ε • A i d := by
      dsimp only [d,e]
      rw [← hz,← hy i hi,map_sub]
      module
    have hb : ‖d‖ ≤ ‖e‖ + (ε * ‖A i‖) * ‖d‖ := by
      calc
        ‖d‖ = ‖e + ε • A i d‖ := congrArg norm hd
        _ ≤ ‖e‖ + ‖ε • A i d‖ := norm_add_le _ _
        _ ≤ _ := by rw [norm_smul, Real.norm_of_nonneg he,mul_assoc]; gcongr; exact (A i).le_opNorm d
    linarith [mul_le_mul_of_nonneg_right hi.le (norm_nonneg d)]
  have hyz : Tendsto y l (𝓝 z) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hdiff
      (by simpa using tendsto_const_nhds.mul herror.norm)
  have hp : ∀ᶠ i in l, ‖P (y i)‖ ≤ δ i * ‖y i‖ := by
    filter_upwards [hsmall,hcone] with i hi hc
    obtain ⟨hclosed,hconv,h0,hscale,hout,hsym,hsign,hP⟩ := hc
    apply hP _
    exact inverse_step_outward (K i) hclosed hconv h0 hscale (A i) hsym hsign he
      (hi.trans (by norm_num)) (hy i hi ▸ hout)
  have hc := le_of_tendsto_of_tendsto (P.continuous.continuousAt.tendsto.comp hyz).norm
    (hδ.mul hyz.norm) hp
  simpa only [zero_mul,norm_le_zero_iff] using hc

omit [CompleteSpace E] in
/-- A confined family of small resolvents forces the first two Jacobi
powers into the same normal subspace. -/
theorem two_powers_of_small_inverse_steps [FiniteDimensional ℝ E]
    (P J : E →L[ℝ] E) (ν : E)
    (h : ∀ ε : ℝ, 0 < ε → ε * ‖J‖ < 1 / 2 → ∀ z : E, z - ε • J z = ν → P z = 0) :
    P (J ν) = 0 ∧ P (J (J ν)) = 0 := by
  let c := (4 * (‖J‖ + 1))⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  let ε (j : ℕ) := c / ((j : ℝ) + 1)
  have hpos (j : ℕ) : 0 < ε j := by dsimp only [ε]; positivity
  have hsmall (j : ℕ) : ε j * ‖J‖ < 1 / 2 := by
    have he : ε j ≤ c := div_le_self hc.le (by linarith [Nat.cast_nonneg (α := ℝ) j])
    apply (mul_le_mul_of_nonneg_right he (norm_nonneg J)).trans_lt
    dsimp only [c]
    rw [inv_mul_eq_div, div_lt_iff₀ (by positivity)]
    linarith [norm_nonneg J]
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε,div_eq_mul_inv,one_div,one_mul,mul_zero] using
      (tendsto_const_nhds (x := c)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  choose z hz using fun j => inverse_step_surjective J (hpos j).le ((hsmall j).trans (by norm_num)) ν
  have hbound (j : ℕ) : ‖z j‖ ≤ 2 * ‖ν‖ := by
    have he : z j = ν + ε j • J (z j) := by rw [← hz j, sub_add_cancel]
    have hb : ‖z j‖ ≤ ‖ν‖ + (ε j * ‖J‖) * ‖z j‖ := by
      calc
        ‖z j‖ = ‖ν + ε j • J (z j)‖ := congrArg norm he
        _ ≤ ‖ν‖ + ‖ε j • J (z j)‖ := norm_add_le _ _
        _ ≤ _ := by
          rw [norm_smul,Real.norm_of_nonneg (hpos j).le,mul_assoc]
          gcongr
          exact J.le_opNorm _
    linarith [mul_le_mul_of_nonneg_right (hsmall j).le (norm_nonneg (z j))]
  have hlim : Tendsto z atTop (𝓝 ν) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have he (j : ℕ) : z j - ν = ε j • J (z j) := by rw [← hz j, sub_sub_cancel]
    refine squeeze_zero (g := fun j => ε j * (‖J‖ * (2 * ‖ν‖)))
      (fun _ => norm_nonneg _) (fun j => ?_) ?_
    · rw [he j, norm_smul, Real.norm_of_nonneg (hpos j).le]
      exact mul_le_mul_of_nonneg_left
        ((J.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hbound j) (norm_nonneg J))) (hpos j).le
    · simpa using hε.mul_const (‖J‖ * (2 * ‖ν‖))
  have hzero (j : ℕ) : P (z j) = 0 := h (ε j) (hpos j) (hsmall j) _ (hz j)
  have hν : P ν = 0 := tendsto_nhds_unique (P.continuous.continuousAt.tendsto.comp hlim)
    (tendsto_const_nhds.congr (fun j => (hzero j).symm))
  exact two_powers_mem_of_inverse_steps (LinearMap.ker (P : E →ₗ[ℝ] E))
    (isClosed_eq P.continuous continuous_const) J hν ε z (fun j => (hpos j).ne') hzero hz hlim

end NormalCone

/-- A uniform strict bound on the Jacobi differences in unit directions
is open in the tensor norm, and remains open relative to any tensor class. -/
theorem isOpen_uniform_jacobi_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℝ E) (J₀ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E) (b : ℝ) :
    IsOpen {J : E →L[ℝ] E →L[ℝ] E →L[ℝ] E | ∃ c < b,
      ∀ u ∈ L, ‖u‖ = 1 → ‖J u u - J₀ u u‖ ≤ c} := by
  letI : SeminormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toSeminormedAddCommGroup
  letI : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  letI : SeminormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toSeminormedAddCommGroup
  letI : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  letI : SeminormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toSeminormedAddCommGroup
  apply (Metric.isOpen_iff (α := E →L[ℝ] E →L[ℝ] E →L[ℝ] E)).mpr
  rintro J ⟨c,hc,hJ⟩
  refine ⟨b - c,sub_pos.mpr hc,?_⟩
  intro K hK
  have hnear : ‖K-J‖ < b - c := by simpa [Metric.mem_ball,dist_eq_norm] using hK
  refine ⟨c + ‖K-J‖,by linarith,?_⟩
  intro u hu hnorm
  have hb : ‖(K-J) u u‖ ≤ ‖K-J‖ := by
    calc
      ‖(K-J) u u‖ ≤ ‖(K-J) u‖ * ‖u‖ := ((K-J) u).le_opNorm u
      _ ≤ (‖K-J‖ * ‖u‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right ((K-J).le_opNorm u) (norm_nonneg u)
      _ = ‖K-J‖ := by simp [hnorm]
  calc
    ‖K u u - J₀ u u‖ = ‖(J u u - J₀ u u) + (K-J) u u‖ := by
      congr 1
      simp only [ContinuousLinearMap.sub_apply]
      abel
    _ ≤ ‖J u u - J₀ u u‖ + ‖(K-J) u u‖ := norm_add_le _ _
    _ ≤ c + ‖K-J‖ := add_le_add (hJ u hu hnorm) hb

/-- In particular the strict perturbation bound gives a neighborhood of
the reference tensor relative to the class of Einstein tensors. -/
theorem relative_jacobi_neighborhood {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℝ E) {S : Set (E →L[ℝ] E →L[ℝ] E →L[ℝ] E)} (J₀ : S) {b : ℝ} (hb : 0 < b) :
    let U := {J : S | ∃ c < b, ∀ u ∈ L, ‖u‖ = 1 → ‖J.val u u - J₀.val u u‖ ≤ c}
    IsOpen U ∧ J₀ ∈ U :=
  ⟨(isOpen_uniform_jacobi_bound L J₀.val b).preimage continuous_subtype_val,
    ⟨0,hb,by simp⟩⟩

abbrev V := (ℝ × ℝ) × (ℝ × ℝ)

private def det2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1
private def lengthSq (u : ℝ × ℝ) : ℝ := u.1 ^ 2 + u.2 ^ 2
private def dot2 (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- The product inner product in orthonormal factor frames. -/
def pairing (u v : V) : ℝ := dot2 u.1 v.1 + dot2 u.2 v.2

private def jacobi2 (κ : ℝ) (u v : ℝ × ℝ) : ℝ × ℝ :=
  (- (κ * det2 u v) * u.2, κ * det2 u v * u.1)

/-- Jacobi operator of the equal-curvature product in the factor frame. -/
def productJacobi (κ : ℝ) (u v : V) : V :=
  (jacobi2 κ u.1 v.1, jacobi2 κ u.2 v.2)

/-- Coordinates in the chosen generator plane and its orthogonal complement. -/
noncomputable def plane (x y : ℝ) : V :=
  ((4/5*x, 12/13*y), (3/5*x, 5/13*y))

noncomputable def normal (a b : ℝ) : V :=
  ((-(3/5)*a, -(5/13)*b), (4/5*a, 12/13*b))

/-- The product Jacobi operator on the second mixed generator, with the
first mixed generator as chord direction. -/
theorem productJacobi_first_second (κ : ℝ) :
    productJacobi κ (plane 1 0) (plane 0 1) =
      ((0, κ * (16/25) * (12/13)), (0, κ * (9/25) * (5/13))) := by
  simp only [productJacobi, jacobi2, det2, plane]
  apply Prod.ext <;> apply Prod.ext <;> ring

theorem plane_normal_orthogonal (x y a b : ℝ) :
    pairing (normal a b) (plane x y) = 0 := by
  unfold pairing dot2 normal plane
  simp only
  ring

theorem pairing_plane (x y s t : ℝ) : pairing (plane x y) (plane s t) = x*s + y*t := by
  unfold pairing dot2 plane
  simp only
  ring

theorem pairing_normal (x y s t : ℝ) : pairing (normal x y) (normal s t) = x*s + y*t := by
  unfold pairing dot2 normal
  simp only
  ring

/-- Orthogonal decomposition into the mixed plane and its normal plane. -/
theorem mixed_decomposition (w : V) :
    plane (pairing w (plane 1 0)) (pairing w (plane 0 1)) +
      normal (pairing w (normal 1 0)) (pairing w (normal 0 1)) = w := by
  rcases w with ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp only [pairing,dot2,plane,normal,Prod.fst_add,Prod.snd_add]
  apply Prod.ext <;> apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring

private theorem jacobi_pair (κ : ℝ) (u v w : V) :
    pairing (productJacobi κ u v) w =
      κ * (det2 u.1 v.1 * det2 u.1 w.1 + det2 u.2 v.2 * det2 u.2 w.2) := by
  unfold pairing dot2 productJacobi jacobi2 det2
  simp only
  ring

private theorem jacobi_det (κ : ℝ) (u v : ℝ × ℝ) :
    det2 u (jacobi2 κ u v) = (κ * lengthSq u) * det2 u v := by
  unfold det2 jacobi2 lengthSq
  simp only [det2]
  ring

/-- For either nonzero curvature sign, two Jacobi powers detect every
normal with both normal coordinates nonzero. -/
theorem two_powers_exclude_mixed_normal {κ x y a b : ℝ} (hk : κ ≠ 0)
    (hu : x ^ 2 + y ^ 2 = 1) (ha : a ≠ 0) (hb : b ≠ 0)
    (h₁ : pairing (productJacobi κ (plane x y) (normal a b)) (plane (-y) x) = 0)
    (h₂ : pairing (productJacobi κ (plane x y)
      (productJacobi κ (plane x y) (normal a b))) (plane (-y) x) = 0) : False := by
  let u := plane x y
  let n := normal a b
  let p := det2 u.1 n.1 * det2 u.1 (plane (-y) x).1
  let q := det2 u.2 n.2 * det2 u.2 (plane (-y) x).2
  let d₁ := lengthSq u.1
  let d₂ := lengthSq u.2
  have hsum : p + q = 0 := by
    rw [jacobi_pair] at h₁
    exact (mul_eq_zero.mp h₁).resolve_left hk
  have hw : d₁*p + d₂*q = 0 := by
    rw [jacobi_pair] at h₂
    have ht := (mul_eq_zero.mp h₂).resolve_left hk
    change det2 u.1 (jacobi2 κ u.1 n.1) * det2 u.1 (plane (-y) x).1 +
      det2 u.2 (jacobi2 κ u.2 n.2) * det2 u.2 (plane (-y) x).2 = 0 at ht
    rw [jacobi_det, jacobi_det] at ht
    apply (mul_eq_zero.mp (_ : κ * (d₁*p + d₂*q) = 0)).resolve_left hk
    dsimp [d₁,d₂,p,q]
    linear_combination ht
  have hd : 0 < d₁ - d₂ := by
    dsimp [d₁,d₂,u,plane,lengthSq]
    nlinarith only [hu, sq_nonneg x, sq_nonneg y]
  have hp : p = 0 := by
    apply (mul_eq_zero.mp (_ : (d₁-d₂)*p = 0)).resolve_left (ne_of_gt hd)
    linear_combination hw - d₂ * hsum
  have hq : q = 0 := by linarith
  have hc₁ : det2 u.1 (plane (-y) x).1 = 48/65 := by
    dsimp [u,plane,det2]
    nlinarith only [hu]
  have hc₂ : det2 u.2 (plane (-y) x).2 = 3/13 := by
    dsimp [u,plane,det2]
    nlinarith only [hu]
  have hv₁ : det2 u.1 n.1 = 0 := by
    dsimp [p] at hp
    rw [hc₁] at hp
    exact (mul_eq_zero.mp hp).resolve_right (by norm_num)
  have hv₂ : det2 u.2 n.2 = 0 := by
    dsimp [q] at hq
    rw [hc₂] at hq
    exact (mul_eq_zero.mp hq).resolve_right (by norm_num)
  dsimp [u,n,plane,normal,det2] at hv₁ hv₂
  have hya : y*a = 0 := by linear_combination (65*36/896 : ℝ) * hv₁ + (65*20/896 : ℝ) * hv₂
  have hxb : x*b = 0 := by linear_combination (65*20/896 : ℝ) * hv₁ + (65*36/896 : ℝ) * hv₂
  have hy := (mul_eq_zero.mp hya).resolve_right ha
  have hx := (mul_eq_zero.mp hxb).resolve_right hb
  norm_num [hx,hy] at hu

/-- A uniform residual gap for the normalized product on the compact
part of the normal circle where both coordinates have magnitude at least 1/2. -/
theorem product_residual_margin {x y a b : ℝ} (hu : x ^ 2 + y ^ 2 = 1)
    (ha : 1 / 2 ≤ |a|) (hb : 1 / 2 ≤ |b|) :
    1 / 1000 ≤ max
      |pairing (productJacobi 1 (plane x y) (normal a b)) (plane (-y) x)|
      |pairing (productJacobi 1 (plane x y)
        (productJacobi 1 (plane x y) (normal a b))) (plane (-y) x)| := by
  let u := plane x y
  let n := normal a b
  let t := plane (-y) x
  let p := det2 u.1 n.1 * det2 u.1 t.1
  let q := det2 u.2 n.2 * det2 u.2 t.2
  let d₁ := lengthSq u.1
  let d₂ := lengthSq u.2
  have e₁ : pairing (productJacobi 1 u n) t = p + q := by
    rw [jacobi_pair, one_mul]
  have e₂ : pairing (productJacobi 1 u (productJacobi 1 u n)) t = d₁*p + d₂*q := by
    rw [jacobi_pair, one_mul]
    change det2 u.1 (jacobi2 1 u.1 n.1) * det2 u.1 t.1 +
      det2 u.2 (jacobi2 1 u.2 n.2) * det2 u.2 t.2 = _
    rw [jacobi_det, jacobi_det]
    simp only [one_mul]
    dsimp [p,q,d₁,d₂]
    ring
  change _ ≤ max |pairing (productJacobi 1 u n) t|
    |pairing (productJacobi 1 u (productJacobi 1 u n)) t|
  rw [e₁,e₂]
  by_contra! h
  have hsum := (le_max_left |p+q| _).trans_lt h
  have hweighted := (le_max_right |p+q| _).trans_lt h
  have hgap : 7 / 25 ≤ d₁ - d₂ := by
    dsimp [d₁,d₂,u,plane,lengthSq]
    nlinarith only [hu, sq_nonneg x, sq_nonneg y]
  have hd₁ : |d₁| ≤ 1 := by
    rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    dsimp [d₁,u,plane,lengthSq]
    nlinarith only [hu, sq_nonneg x, sq_nonneg y]
  have hd₂ : |d₂| ≤ 1 := by
    rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    dsimp [d₂,u,plane,lengthSq]
    nlinarith only [hu, sq_nonneg x, sq_nonneg y]
  have hpq (d z : ℝ) (hd : |d| ≤ 1) (hz : |(d₁-d₂)*z| ≤ |d₁*p+d₂*q| + |d| * |p+q|) :
      |z| < 1/100 := by
    have hz' := (mul_le_mul_of_nonneg_right hgap (abs_nonneg z)).trans
      ((by simpa only [abs_mul, abs_of_nonneg (by linarith : 0 ≤ d₁-d₂)] using hz) :
        (d₁ - d₂) * |z| ≤ _)
    have hm := mul_le_mul_of_nonneg_right hd (abs_nonneg (p+q))
    linarith
  have hp : |p| < 1/100 := by
    apply hpq d₂ p hd₂
    rw [show (d₁-d₂)*p = (d₁*p+d₂*q) - d₂*(p+q) by ring, ← abs_mul]
    exact abs_sub _ _
  have hq : |q| < 1/100 := by
    apply hpq d₁ q hd₁
    calc
      |(d₁-d₂)*q| = |d₁*(p+q) - (d₁*p+d₂*q)| := by congr 1; ring
      _ ≤ |d₁*(p+q)| + |d₁*p+d₂*q| := abs_sub _ _
      _ = _ := by rw [abs_mul, add_comm (|d₁| * |p+q|)]
  have ht₁ : det2 u.1 t.1 = 48/65 := by
    dsimp [u,t,plane,det2]
    nlinarith only [hu]
  have ht₂ : det2 u.2 t.2 = 3/13 := by
    dsimp [u,t,plane,det2]
    nlinarith only [hu]
  have hv₁ : |det2 u.1 n.1| < 1/20 := by
    dsimp [p] at hp
    rw [ht₁, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 48/65)] at hp
    linarith
  have hv₂ : |det2 u.2 n.2| < 1/20 := by
    dsimp [q] at hq
    rw [ht₂, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3/13)] at hq
    linarith
  have hbound (z : ℝ) (v w : ℝ) (hv : |v| < 1/20) (hw : |w| < 1/20)
      (hz : z = (65*36/896 : ℝ)*v + (65*20/896 : ℝ)*w) : |z| < 1/4 := by
    rw [hz]
    apply lt_of_le_of_lt (abs_add_le _ _)
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 65*36/896),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 65*20/896)]
    linarith
  have hya : |y*a| < 1/4 := by
    apply hbound _ _ _ hv₁ hv₂
    dsimp [u,n,plane,normal,det2]
    ring
  have hxb : |x*b| < 1/4 := by
    apply hbound _ _ _ hv₂ hv₁
    dsimp [u,n,plane,normal,det2]
    ring
  rw [abs_mul] at hya hxb
  have hy := (mul_le_mul_of_nonneg_left ha (abs_nonneg y)).trans_lt hya
  have hx := (mul_le_mul_of_nonneg_left hb (abs_nonneg x)).trans_lt hxb
  have hxx : x^2 < 1/4 := by
    rw [← sq_abs x]
    nlinarith only [hx, abs_nonneg x, mul_pos (show 0 < 1/2 - |x| by linarith)
      (by linarith [abs_nonneg x] : 0 < 1/2 + |x|)]
  have hyy : y^2 < 1/4 := by
    rw [← sq_abs y]
    nlinarith only [hy, abs_nonneg y, mul_pos (show 0 < 1/2 - |y| by linarith)
      (by linarith [abs_nonneg y] : 0 < 1/2 + |y|)]
  linarith

section OperatorStability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The normalized operator perturbation budget preserves a 1/1000
two-power gap. The second residual uses the square of the operator. -/
theorem residual_gap_survives (J₀ J : E →L[ℝ] E) (h₀ : ‖J₀‖ ≤ 1)
    (hclose : ‖J - J₀‖ ≤ 1/10000) {v t : E} (hv : ‖v‖ ≤ 1) (ht : ‖t‖ ≤ 1)
    (hgap : 1/1000 ≤ max |⟪J₀ v, t⟫_ℝ| |⟪J₀ (J₀ v), t⟫_ℝ|) :
    ⟪J v, t⟫_ℝ ≠ 0 ∨ ⟪J (J v), t⟫_ℝ ≠ 0 := by
  let D := J - J₀
  have hD (w : E) : ‖D w‖ ≤ (1/10000)*‖w‖ :=
    (D.le_opNorm w).trans (mul_le_mul_of_nonneg_right hclose (norm_nonneg _))
  have hB (w : E) : ‖J₀ w‖ ≤ ‖w‖ := by
    simpa only [one_mul] using
      (J₀.le_opNorm w).trans (mul_le_mul_of_nonneg_right h₀ (norm_nonneg _))
  have hDv : ‖D v‖ ≤ 1/10000 := by linarith [hD v]
  have hJv : ‖J v‖ ≤ 1 + 1/10000 := by
    rw [show J v = D v + J₀ v by simp [D]]
    linarith [norm_add_le (D v) (J₀ v), hB v]
  have hfirst : |⟪J v, t⟫_ℝ - ⟪J₀ v, t⟫_ℝ| ≤ 1/10000 := by
    rw [← inner_sub_left]
    change |⟪D v, t⟫_ℝ| ≤ _
    exact (abs_real_inner_le_norm _ _).trans
      (by simpa using (mul_le_mul_of_nonneg_left ht (norm_nonneg (D v))).trans (by simpa using hDv))
  have hdiff : J (J v) - J₀ (J₀ v) = D (J v) + J₀ (D v) := by
    simp only [D, ContinuousLinearMap.sub_apply, map_sub]
    abel
  have hsum : ‖D (J v) + J₀ (D v)‖ ≤ 3/10000 := by
    linarith [norm_add_le (D (J v)) (J₀ (D v)), hD (J v), hB (D v)]
  have hsecond : |⟪J (J v), t⟫_ℝ - ⟪J₀ (J₀ v), t⟫_ℝ| ≤ 3/10000 := by
    rw [← inner_sub_left, hdiff]
    exact (abs_real_inner_le_norm _ _).trans
      (by simpa using (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans (by simpa using hsum))
  by_contra! hz
  rw [hz.1, zero_sub, abs_neg] at hfirst
  rw [hz.2, zero_sub, abs_neg] at hsecond
  have hmax := max_le (hfirst.trans (by norm_num : (1 : ℝ)/10000 ≤ 3/10000)) hsecond
  linarith

end OperatorStability

end KKM.ProductHullContact

#print axioms KKM.ProductHullContact.inverse_step_outward
#print axioms KKM.ProductHullContact.two_powers_mem_of_inverse_steps
#print axioms KKM.ProductHullContact.inverse_step_limit_mem
#print axioms KKM.ProductHullContact.two_powers_of_small_inverse_steps
#print axioms KKM.ProductHullContact.relative_jacobi_neighborhood
#print axioms KKM.ProductHullContact.two_powers_exclude_mixed_normal

#print axioms KKM.ProductHullContact.product_residual_margin
#print axioms KKM.ProductHullContact.residual_gap_survives
