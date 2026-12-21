import CubicHullFrameVolumeAveraging
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

open Matrix MeasureTheory Set KKM.CubicHullTypicalFrames
open scoped Matrix InnerProductSpace

namespace CubicHullFrameVolume

abbrev RealOrthogonal (d : ℕ) := Matrix.orthogonalGroup (Fin d) ℝ

local instance (d : ℕ) : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))

local instance (d : ℕ) : SecondCountableTopology (RealOrthogonal d) :=
  (Topology.IsInducing.subtypeVal :
    Topology.IsInducing (fun A : RealOrthogonal d => (A.val : Matrix (Fin d) (Fin d) ℝ))).secondCountableTopology

local instance (d : ℕ) : ContinuousInv (RealOrthogonal d) := by
  constructor
  change Continuous (fun A : RealOrthogonal d => A⁻¹)
  exact ((continuous_star.comp continuous_subtype_val).subtype_mk _)

local instance (d : ℕ) : IsTopologicalGroup (RealOrthogonal d) := ⟨⟩

theorem orthogonal_entry_bound {d : ℕ} (A : RealOrthogonal d) (i j : Fin d) :
    A i j ∈ Icc (-1 : ℝ) 1 := by
  have hh := congrArg (fun B : Matrix (Fin d) (Fin d) ℝ => B j j)
    (Matrix.UnitaryGroup.star_mul_self A)
  have hs : (∑ k, A k j * A k j) = 1 := by
    simpa [Matrix.mul_apply, Matrix.star_apply] using hh
  have hle : A i j * A i j ≤ 1 := by
    rw [← hs]
    exact Finset.single_le_sum (fun k _ => mul_self_nonneg (A k j)) (Finset.mem_univ i)
  constructor <;> nlinarith

theorem compact_realOrthogonal (d : ℕ) : CompactSpace (RealOrthogonal d) := by
  have hc : IsClosed {A : Matrix (Fin d) (Fin d) ℝ | A ∈ Matrix.orthogonalGroup (Fin d) ℝ} := by
    have he : {A : Matrix (Fin d) (Fin d) ℝ | A ∈ Matrix.orthogonalGroup (Fin d) ℝ} =
        {A | star A * A = 1} := by
      ext A
      exact Matrix.mem_unitaryGroup_iff'
    rw [he]
    exact isClosed_eq (continuous_star.mul continuous_id) continuous_const
  have hb : IsCompact {A : Matrix (Fin d) (Fin d) ℝ | ∀ i j, A i j ∈ Icc (-1 : ℝ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_pi_infinite (fun _ => isCompact_Icc))
  apply isCompact_iff_compactSpace.mp
  exact hb.of_isClosed_subset hc (fun A hA i j => orthogonal_entry_bound ⟨A, hA⟩ i j)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}

/-- The matrix action in a fixed orthonormal coordinate system. -/
noncomputable def orthogonalVec (b : OrthonormalBasis (Fin d) ℝ E)
    (A : RealOrthogonal d) (x : E) : E :=
  b.repr.symm (Matrix.toEuclideanLin A.val (b.repr x))

theorem orthogonalVec_inner (b : OrthonormalBasis (Fin d) ℝ E)
    (A : RealOrthogonal d) (x y : E) :
    ⟪orthogonalVec b A x, orthogonalVec b A y⟫_ℝ = ⟪x,y⟫_ℝ := by
  have hh := Matrix.UnitaryGroup.star_mul_self A
  unfold orthogonalVec
  rw [b.repr.symm.inner_map_map, ← b.repr.inner_map_map x y]
  simp only [EuclideanSpace.inner_eq_star_dotProduct,
    Matrix.piLp_equiv_toEuclideanLin_apply, star_trivial]
  have ht : A.valᵀ = star A.val := by ext; simp [Matrix.star_apply]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, ht, hh,
    Matrix.one_mulVec]

/-- The coordinate matrix of an isometry in the chosen orthonormal basis. -/
noncomputable def orthogonalMatrix (b : OrthonormalBasis (Fin d) ℝ E)
    (L : E ≃ₗᵢ[ℝ] E) : RealOrthogonal d :=
  ⟨b.toBasis.toMatrix (b.map L), b.toMatrix_orthonormalBasis_mem_orthogonal (b.map L)⟩

theorem orthogonalVec_matrix (b : OrthonormalBasis (Fin d) ℝ E)
    (L : E ≃ₗᵢ[ℝ] E) (x : E) :
    orthogonalVec b (orthogonalMatrix b L) x = L x := by
  apply b.repr.injective
  simp only [orthogonalVec, LinearIsometryEquiv.apply_symm_apply]
  ext i
  change (WithLp.equiv 2 (Fin d → ℝ)) (Matrix.toEuclideanLin (b.toBasis.toMatrix (b.map L)) (b.repr x)) i = _
  rw [Matrix.piLp_equiv_toEuclideanLin_apply]
  have hm : b.toBasis.toMatrix (b.map L) =
      LinearMap.toMatrix b.toBasis b.toBasis L.toLinearMap := by
    ext i j
    simp [Basis.toMatrix_apply, LinearMap.toMatrix_apply]
  rw [hm]
  change ((LinearMap.toMatrix b.toBasis b.toBasis L.toLinearMap) *ᵥ
    (b.toBasis.repr x : Fin d → ℝ)) i = _
  rw [LinearMap.toMatrix_mulVec_repr]
  rfl


theorem orthogonalVec_mul (b : OrthonormalBasis (Fin d) ℝ E)
    (A B : RealOrthogonal d) (x : E) :
    orthogonalVec b (A * B) x = orthogonalVec b A (orthogonalVec b B x) := by
  unfold orthogonalVec
  rw [LinearIsometryEquiv.apply_symm_apply]
  congr 1
  apply (WithLp.equiv 2 (Fin d → ℝ)).injective
  simp only [Matrix.piLp_equiv_toEuclideanLin_apply]
  exact (Matrix.mulVec_mulVec _ _ _).symm

/-- Simultaneous action of an orthogonal matrix on a two-frame. -/
noncomputable def orthogonalFrame (b : OrthonormalBasis (Fin d) ℝ E)
    (A : RealOrthogonal d) (q : TwoFrame E) : TwoFrame E := by
  have hn (x : E) : ‖orthogonalVec b A x‖ = ‖x‖ := by
    have h := orthogonalVec_inner b A x x
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (orthogonalVec b A x), norm_nonneg x]
  exact ⟨(orthogonalVec b A q.val.1, orthogonalVec b A q.val.2),
    (hn _).trans q.prop.1, (hn _).trans q.prop.2.1,
    (orthogonalVec_inner b A _ _).trans q.prop.2.2⟩

theorem orthogonalFrame_mul (b : OrthonormalBasis (Fin d) ℝ E)
    (A B : RealOrthogonal d) (q : TwoFrame E) :
    orthogonalFrame b (A * B) q = orthogonalFrame b A (orthogonalFrame b B q) := by
  apply Subtype.ext
  exact Prod.ext (orthogonalVec_mul b A B _) (orthogonalVec_mul b A B _)

theorem orthogonalFrame_transitive [FiniteDimensional ℝ E]
    (b : OrthonormalBasis (Fin d) ℝ E) (q q' : TwoFrame E) :
    ∃ A : RealOrthogonal d, orthogonalFrame b A q = q' := by
  obtain ⟨L, h⟩ := exists_mapFrame_eq q q'
  refine ⟨orthogonalMatrix b L, ?_⟩
  apply Subtype.ext
  have hh := congrArg Subtype.val h
  change (L q.val.1, L q.val.2) = q'.val at hh
  change (orthogonalVec b (orthogonalMatrix b L) q.val.1,
    orthogonalVec b (orthogonalMatrix b L) q.val.2) = q'.val
  simpa only [orthogonalVec_matrix] using hh

/-- Joint continuity of the matrix action in orthonormal coordinates. -/
theorem continuous_orthogonalVec (b : OrthonormalBasis (Fin d) ℝ E) :
    Continuous (fun z : RealOrthogonal d × E => orthogonalVec b z.1 z.2) := by
  have hA : Continuous (fun z : RealOrthogonal d × E => z.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hx : Continuous (fun z : RealOrthogonal d × E =>
      (WithLp.equiv 2 (Fin d → ℝ)) (b.repr z.2)) :=
    (PiLp.continuous_equiv _ _).comp (b.repr.continuous.comp continuous_snd)
  have hh := (PiLp.continuous_equiv_symm 2 (fun _ : Fin d => ℝ)).comp (hA.matrix_mulVec hx)
  exact b.repr.symm.continuous.comp hh

attribute [local irreducible] orthogonalVec

set_option maxHeartbeats 500000 in
theorem measurable_orthogonalFrame (b : OrthonormalBasis (Fin d) ℝ E)
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] :
    letI : MeasurableSpace (RealOrthogonal d) := borel _
    Measurable (fun z : RealOrthogonal d × TwoFrame E => orthogonalFrame b z.1 z.2) := by
  letI : MeasurableSpace (RealOrthogonal d) := borel _
  letI : BorelSpace (RealOrthogonal d) := ⟨rfl⟩
  haveI : SecondCountableTopology (RealOrthogonal d) := inferInstance
  haveI : SecondCountableTopology (TwoFrame E) :=
    (Topology.IsInducing.subtypeVal :
      Topology.IsInducing (Subtype.val : TwoFrame E → E × E)).secondCountableTopology
  haveI : BorelSpace (TwoFrame E) := Subtype.borelSpace _
  haveI : BorelSpace (RealOrthogonal d × TwoFrame E) := inferInstance
  haveI : BorelSpace (E × E) := inferInstance
  have hv : Continuous (fun z : RealOrthogonal d × TwoFrame E => z.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have h₁' : Continuous (fun z : RealOrthogonal d × TwoFrame E =>
      (z.1, z.2.val.1)) := continuous_fst.prodMk (continuous_fst.comp hv)
  have h₂' : Continuous (fun z : RealOrthogonal d × TwoFrame E =>
      (z.1, z.2.val.2)) := continuous_fst.prodMk (continuous_snd.comp hv)
  have h₁ : Continuous (fun z : RealOrthogonal d × TwoFrame E =>
      orthogonalVec b z.1 z.2.val.1) := (continuous_orthogonalVec b).comp h₁'
  have h₂ : Continuous (fun z : RealOrthogonal d × TwoFrame E =>
      orthogonalVec b z.1 z.2.val.2) := (continuous_orthogonalVec b).comp h₂'
  have hh : Measurable (fun z : RealOrthogonal d × TwoFrame E =>
      (orthogonalVec b z.1 z.2.val.1, orthogonalVec b z.1 z.2.val.2)) :=
    (h₁.prodMk h₂).measurable
  exact hh.subtype_mk


local instance (d : ℕ) : CompactSpace (RealOrthogonal d) := compact_realOrthogonal d
local instance (d : ℕ) : MeasurableSpace (RealOrthogonal d) := borel _
local instance (d : ℕ) : BorelSpace (RealOrthogonal d) := ⟨rfl⟩

/-- Normalize Haar on the compact group, then invert to get right invariance. -/
noncomputable def orthogonalHaar (d : ℕ) : Measure (RealOrthogonal d) :=
  let K : TopologicalSpace.PositiveCompacts (RealOrthogonal d) :=
    ⟨⟨univ, isCompact_univ⟩, by simp⟩
  (Measure.haarMeasure K).inv

theorem orthogonalHaar_probability (d : ℕ) : IsProbabilityMeasure (orthogonalHaar d) := by
  constructor
  change (Measure.haarMeasure (⟨⟨univ, isCompact_univ⟩, by simp⟩ :
    TopologicalSpace.PositiveCompacts (RealOrthogonal d))).inv univ = 1
  simp only [Measure.inv_apply, preimage_univ]
  exact Measure.haarMeasure_self

theorem orthogonalHaar_right (d : ℕ) (A : RealOrthogonal d) :
    (orthogonalHaar d).map (fun B => B * A) = orthogonalHaar d := by
  unfold orthogonalHaar
  exact MeasureTheory.map_mul_right_eq_self _ A

/-- Every orthogonal matrix acts by a linear isometric equivalence. -/
noncomputable def orthogonalVecLin (b : OrthonormalBasis (Fin d) ℝ E)
    (A : RealOrthogonal d) : E →ₗ[ℝ] E :=
  b.repr.symm.toLinearEquiv.toLinearMap.comp
    ((Matrix.toEuclideanLin A.val).comp b.repr.toLinearEquiv.toLinearMap)

theorem orthogonalVec_one (b : OrthonormalBasis (Fin d) ℝ E) (x : E) :
    orthogonalVec b 1 x = x := by
  unfold orthogonalVec
  apply b.repr.injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply (WithLp.equiv 2 (Fin d → ℝ)).injective
  simp only [Matrix.piLp_equiv_toEuclideanLin_apply]
  simp

theorem exists_isometry_of_orthogonal (b : OrthonormalBasis (Fin d) ℝ E)
    (A : RealOrthogonal d) : ∃ L : E ≃ₗᵢ[ℝ] E, ∀ x, L x = orthogonalVec b A x := by
  let f := orthogonalVecLin b A
  have hf (x : E) : f x = orthogonalVec b A x := by
    unfold f orthogonalVecLin orthogonalVec
    rfl
  have hl (x : E) : orthogonalVec b A⁻¹ (f x) = x := by
    rw [hf, ← orthogonalVec_mul, inv_mul_cancel, orthogonalVec_one]
  have hr (x : E) : f (orthogonalVec b A⁻¹ x) = x := by
    rw [hf, ← orthogonalVec_mul, mul_inv_cancel, orthogonalVec_one]
  have hb : Function.Bijective f :=
    ⟨Function.LeftInverse.injective hl, Function.RightInverse.surjective hr⟩
  let e := LinearEquiv.ofBijective f hb
  have he (x : E) : e x = orthogonalVec b A x := hf x
  exact ⟨e.isometryOfInner (by intro x y; rw [he, he, orthogonalVec_inner]), he⟩

/-- Uniqueness of the invariant probability for the matrix action on frames. -/
theorem frame_probability_eq_orthogonal_orbit [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (b : OrthonormalBasis (Fin d) ℝ E) (q : TwoFrame E)
    (μ : Measure (TwoFrame E)) [IsProbabilityMeasure μ]
    (hi : ∀ A : RealOrthogonal d, μ.map (orthogonalFrame b A) = μ) :
    μ = (orthogonalHaar d).map (fun A => orthogonalFrame b A q) := by
  letI : IsProbabilityMeasure (orthogonalHaar d) := orthogonalHaar_probability d
  exact invariant_probability_eq_orbit (orthogonalHaar d) μ (orthogonalFrame b) q
    (measurable_orthogonalFrame b) (fun A => measurable_mul_const A)
    (orthogonalHaar_right d) (orthogonalFrame_mul b) (orthogonalFrame_transitive b q) hi

theorem frame_probability_unique [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (b : OrthonormalBasis (Fin d) ℝ E) (q : TwoFrame E)
    (μ : Measure (TwoFrame E)) [IsProbabilityMeasure μ]
    (hi : ∀ L : E ≃ₗᵢ[ℝ] E, μ.map (mapFrame L) = μ) :
    μ = (orthogonalHaar d).map (fun A => orthogonalFrame b A q) := by
  apply frame_probability_eq_orthogonal_orbit b q μ
  intro A
  obtain ⟨L, hL⟩ := exists_isometry_of_orthogonal b A
  have he : orthogonalFrame b A = mapFrame L := by
    funext x
    apply Subtype.ext
    exact Prod.ext (hL _).symm (hL _).symm
  rw [he, hi]

/-- The existing Gram–Schmidt law is exactly the orthogonal Haar orbit law. -/
theorem frameProbability_eq_orthogonalHaar [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (b : OrthonormalBasis (Fin d) ℝ E) (q fallback : TwoFrame E)
    (ν : Measure (E × E)) [ν.IsAddHaarMeasure] :
    frameProbability ν fallback = (orthogonalHaar d).map (fun A => orthogonalFrame b A q) := by
  letI := frameProbability_isProbability ν fallback
  exact frame_probability_unique b q (frameProbability ν fallback)
    (fun L => frameProbability_invariant ν fallback L)

/-- In particular the orbit law does not depend on the starting frame. -/
theorem orthogonalHaar_orbit_independent [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (b : OrthonormalBasis (Fin d) ℝ E) (q q' : TwoFrame E) :
    (orthogonalHaar d).map (fun A => orthogonalFrame b A q) =
      (orthogonalHaar d).map (fun A => orthogonalFrame b A q') := by
  classical
  let ν : Measure (E × E) := Measure.addHaarMeasure
    (Classical.choice (inferInstance : Nonempty (TopologicalSpace.PositiveCompacts (E × E))))
  letI : ν.IsAddHaarMeasure := inferInstance
  exact (frameProbability_eq_orthogonalHaar b q q ν).symm.trans
    (frameProbability_eq_orthogonalHaar b q' q ν)

/-- Any orthogonally invariant Borel probability equals the Gram–Schmidt law. -/
theorem frame_probability_unique_gramSchmidt [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (b : OrthonormalBasis (Fin d) ℝ E) (fallback : TwoFrame E)
    (μ : Measure (TwoFrame E)) [IsProbabilityMeasure μ]
    (hi : ∀ L : E ≃ₗᵢ[ℝ] E, μ.map (mapFrame L) = μ)
    (ν : Measure (E × E)) [ν.IsAddHaarMeasure] :
    μ = frameProbability ν fallback :=
  (frame_probability_unique b fallback μ hi).trans
    (frameProbability_eq_orthogonalHaar b fallback fallback ν).symm

#print axioms frame_probability_unique_gramSchmidt
#print axioms orthogonalHaar_orbit_independent
#print axioms frameProbability_eq_orthogonalHaar
#print axioms frame_probability_unique
#print axioms exists_isometry_of_orthogonal
#print axioms frame_probability_eq_orthogonal_orbit
#print axioms orthogonalHaar_probability
#print axioms orthogonalHaar_right
#print axioms measurable_orthogonalFrame
#print axioms continuous_orthogonalVec
#print axioms orthogonalFrame_transitive
#print axioms orthogonalFrame_mul
#print axioms orthogonalVec_matrix
#print axioms orthogonalVec_mul
#print axioms orthogonalVec_inner
#print axioms orthogonal_entry_bound
#print axioms compact_realOrthogonal
end CubicHullFrameVolume
