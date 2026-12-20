import CoordinateCurvature
import Mathlib.Tactic.Module

/-! Ricci contraction, Weyl curvature, and the Jacobi compression at a point. -/

open scoped BigOperators

namespace KKM.WeylJacobiCompression

open CoordinateCurvature CovariantJacobi ParallelJacobi ShortGeodesicChart

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

abbrev Pairing (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

/-- Metric expansion in a pointwise orthonormal frame. -/
structure MetricFrame (B : Pairing E) (e : ι → E) : Prop where
  unit : ∀ i, B (e i) (e i) = 1
  expand : ∀ v, ∑ i, B (e i) v • e i = v

/-- The orthonormal contraction of the coordinate curvature. -/
noncomputable def ricci (Γ : Symbols E) (x : E) (e : ι → E) : E →L[ℝ] E :=
  ∑ i, curvatureOperator Γ x (e i)

noncomputable def metricTrace (B : Pairing E) (e : ι → E) (A : E →L[ℝ] E) : ℝ :=
  ∑ i, B (A (e i)) (e i)

/-- The scalar coefficient subtracted from Ricci before dividing by n−2. -/
noncomputable def scalarTerm (B : Pairing E) (e : ι → E) (A : E →L[ℝ] E) : ℝ :=
  metricTrace B e A / (2 * ((Fintype.card ι : ℝ) - 1))

noncomputable def schouten (B : Pairing E) (e : ι → E) (A : E →L[ℝ] E) : E →L[ℝ] E :=
  ((Fintype.card ι : ℝ) - 2)⁻¹ • (A - scalarTerm B e A • ContinuousLinearMap.id ℝ E)

theorem schouten_apply (B : Pairing E) (e : ι → E) (A : E →L[ℝ] E) (v : E) :
    schouten B e A v = ((Fintype.card ι : ℝ) - 2)⁻¹ • (A v - scalarTerm B e A • v) := rfl

/-- The curvature contribution of a Schouten endomorphism. -/
def schoutenPart (B : Pairing E) (S : E →L[ℝ] E) (a b c : E) : E :=
  B b c • S a - B a c • S b + B (S b) c • a - B (S a) c • b

/-- Weyl curvature as the Ricci-free remainder of the coordinate tensor. -/
noncomputable def weyl (B : Pairing E) (Γ : Symbols E) (x : E) (e : ι → E) (a b c : E) : E :=
  riemann Γ x a b c - schoutenPart B (schouten B e (ricci Γ x e)) a b c

theorem schouten_trace (B : Pairing E) (e : ι → E) (A : E →L[ℝ] E)
    (hframe : MetricFrame B e) (hn : 2 < (Fintype.card ι : ℝ)) :
    metricTrace B e (schouten B e A) = scalarTerm B e A := by
  simp only [metricTrace, schouten_apply, map_smul, map_sub, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, smul_eq_mul, hframe.unit, mul_one]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change ((Fintype.card ι : ℝ) - 2)⁻¹ *
    (metricTrace B e A - (Fintype.card ι : ℝ) * scalarTerm B e A) = scalarTerm B e A
  unfold scalarTerm
  have h₂ : (Fintype.card ι : ℝ) - 2 ≠ 0 := by linarith
  have h₁ : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  field_simp [h₁, h₂]
  ring

/-- Contracting the constructed Weyl tensor on a metric frame gives zero. -/
theorem weyl_trace_zero (B : Pairing E) (Γ : Symbols E) (x : E) (e : ι → E)
    (hframe : MetricFrame B e) (hB : ∀ u v, B u v = B v u)
    (hn : 2 < (Fintype.card ι : ℝ)) (v : E) :
    ∑ i, weyl B Γ x e v (e i) (e i) = 0 := by
  let A := ricci Γ x e
  let S := schouten B e A
  have hsum (w : E) : ∑ i, B w (e i) • e i = w := by
    simpa only [hB w] using hframe.expand w
  have hsumS : ∑ i, B v (e i) • S (e i) = S v := by
    calc
      _ = S (∑ i, B v (e i) • e i) := by simp only [map_sum, map_smul]
      _ = S v := congrArg S (hsum v)
  have hSc : ((Fintype.card ι : ℝ) - 2) • S v = A v - scalarTerm B e A • v := by
    change ((Fintype.card ι : ℝ) - 2) • schouten B e A v = _
    rw [schouten_apply, smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr hn.ne'), one_smul]
  have hric : (∑ i, riemann Γ x v (e i) (e i)) = A v := by
    simp only [riemann_jacobi, A, ricci, ContinuousLinearMap.sum_apply]
  have hsch : (∑ i, schoutenPart B S v (e i) (e i)) = A v := by
    simp only [schoutenPart, hframe.unit, one_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, ← Finset.sum_smul, metricTrace]
    rw [hsumS, hsum, show (∑ i, B (S (e i)) (e i)) = metricTrace B e S from rfl,
      schouten_trace B e A hframe hn, ← Nat.cast_smul_eq_nsmul ℝ]
    calc
      _ = ((Fintype.card ι : ℝ) - 2) • S v + scalarTerm B e A • v := by module
      _ = A v := by rw [hSc, sub_add_cancel]
  change (∑ i, (riemann Γ x v (e i) (e i) - schoutenPart B S v (e i) (e i))) = 0
  rw [Finset.sum_sub_distrib, hric, hsch, sub_self]

/-- Orthogonal projection onto the complement of a metric unit vector. -/
def project (B : Pairing E) (t v : E) : E := v - B t v • t

/-- The coordinate Jacobi operator decomposes into the compressed Schouten
operator, the scalar Schouten term, and the Weyl Jacobi operator. -/
theorem jacobi_compression (B : Pairing E) (Γ : Symbols E) (x : E) (e : ι → E)
    (hB : ∀ u v, B u v = B v u) {t : E} (ht : B t t = 1) (v : E) :
    let S := schouten B e (ricci Γ x e)
    curvatureOperator Γ x t v =
      project B t (S (project B t v)) + B (S t) t • project B t v + weyl B Γ x e v t t := by
  dsimp only
  rw [← riemann_jacobi, weyl]
  have h : project B t ((schouten B e (ricci Γ x e)) (project B t v)) +
      B ((schouten B e (ricci Γ x e)) t) t • project B t v =
      schoutenPart B (schouten B e (ricci Γ x e)) v t t := by
    simp only [project, schoutenPart, ht, one_smul, map_sub, map_smul,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [hB t ((schouten B e (ricci Γ x e)) v), hB t ((schouten B e (ricci Γ x e)) t), hB t v]
    module
  rw [h]
  abel

/-- The scalar coefficient in the Ricci form of the Jacobi compression. -/
noncomputable def jacobiScalar (B : Pairing E) (e : ι → E) (A : E →L[ℝ] E) (t : E) : ℝ :=
  ((Fintype.card ι : ℝ) - 2)⁻¹ * (B (A t) t - 2 * scalarTerm B e A)

theorem jacobi_ricci_compression (B : Pairing E) (Γ : Symbols E) (x : E) (e : ι → E)
    (hB : ∀ u v, B u v = B v u) {t : E} (ht : B t t = 1) (v : E) :
    let A := ricci Γ x e
    curvatureOperator Γ x t v =
      ((Fintype.card ι : ℝ) - 2)⁻¹ • project B t (A (project B t v)) +
        jacobiScalar B e A t • project B t v + weyl B Γ x e v t t := by
  let A := ricci Γ x e
  let w := project B t v
  let k := scalarTerm B e A
  have hw : B t w = 0 := by simp only [w, project, map_sub, map_smul, smul_eq_mul, ht,
    mul_one, sub_self]
  rw [jacobi_compression B Γ x e hB ht v]
  change project B t (schouten B e A w) + B (schouten B e A t) t • w + _ =
    _ • project B t (A w) + jacobiScalar B e A t • w + _
  simp only [jacobiScalar, schouten_apply, project, map_sub, map_smul,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, ht, mul_one]
  rw [hw]
  module

theorem weyl_smul_first (B : Pairing E) (Γ : Symbols E) (x : E) (e : ι → E)
    (a b c : E) (s : ℝ) :
    weyl B Γ x e (s • a) b c = s • weyl B Γ x e a b c := by
  simp only [weyl, schoutenPart, riemann_smul_first, map_smul, ContinuousLinearMap.smul_apply,
    smul_eq_mul, smul_sub, smul_add, smul_smul]
  module

theorem weyl_smul_middle (B : Pairing E) (Γ : Symbols E) (x : E) (e : ι → E)
    (a b c : E) (s : ℝ) :
    weyl B Γ x e a (s • b) c = s • weyl B Γ x e a b c := by
  simp only [weyl, schoutenPart, riemann_smul_middle, map_smul, ContinuousLinearMap.smul_apply,
    smul_eq_mul, smul_sub, smul_add, smul_smul]
  module

theorem weyl_smul_last (B : Pairing E) (Γ : Symbols E) (x : E) (e : ι → E)
    (a b c : E) (s : ℝ) :
    weyl B Γ x e a b (s • c) = s • weyl B Γ x e a b c := by
  simp only [weyl, schoutenPart, riemann_smul_last, map_smul, smul_eq_mul, smul_sub, smul_add,
    smul_smul]

end KKM.WeylJacobiCompression

#print axioms KKM.WeylJacobiCompression.weyl_trace_zero
#print axioms KKM.WeylJacobiCompression.jacobi_compression
#print axioms KKM.WeylJacobiCompression.jacobi_ricci_compression
