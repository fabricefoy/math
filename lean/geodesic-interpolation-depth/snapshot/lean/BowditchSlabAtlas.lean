import BowditchSlabTaper
import BowditchFootAtlas
import BowditchVolumeIdentification
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The finite and mixed volume estimates for complete pinched atlases. -/

open Metric Set MeasureTheory Real
open scoped ENNReal NNReal ContDiff

namespace KKM.BowditchSlabAtlas

open BowditchVolume BowditchSlabCover BowditchSlabTaper BowditchFreeFoot BowditchTubeVolume
  BowditchFinite BowditchVisual BowditchLimit BowditchNegativeComparison BowditchNormalNegative
  BowditchAnderson BowditchDistanceJets BowditchProjectionSmooth ManifoldLength CartanHadamardNormalAtlas
  InterpolationTreeClipping

noncomputable section

variable {X E ι : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [CompleteSpace X] [SimplyConnectedSpace X]
  (M : MetricAtlas ι E X) (hsm : SmoothTransitions M)
  (hg : ∀ i x, x ∈ (M.chart i).target → ContDiffAt ℝ 2 (M.metric i).g x)
  (hΓ : ∀ i x, x ∈ (M.chart i).target → ContDiffAt ℝ ∞ (M.metric i).Γ x)
  (hsec : OriginalAtMostNegOne M) (hd : ∀ x y, dist x y = M.pathLengthDistance x y)

local notation "hn" => (original_nonpositive_of_negOne M hsec)
local notation "g₀" => (constructedInterpolation M hsm hg hΓ hn hd)
local notation "d" => Module.finrank ℝ E
local notation "μ₀" => (BowditchNormalAtlas.volumeNormalization E • (μH[d] : Measure X))

noncomputable def atlasTaperConstant (dim : ℕ) (K : ℝ) (unitVol : ℝ≥0∞) : ℝ :=
  kernelAverageConstant K (halfBallBound dim unitVol).toReal
    (normalBallBound dim K unitVol 2).toReal

noncomputable def atlasSlabConstant (dim : ℕ) (K : ℝ) (unitVol : ℝ≥0∞) (ζ : ℝ) : ℝ≥0∞ :=
  let C := atlasTaperConstant dim K unitVol
  let R := taperRadius ζ C
  let A := ((BowditchNormalAtlas.expFactor K (2*R) : ℝ≥0∞)^dim * unitVol).toReal
  slabCoverConstant dim R (1+(taperRate ζ C)⁻¹) (exp (-taperRate ζ C)) A

private theorem atlasSlabConstant_ne_top (dim : ℕ) {K ζ : ℝ} (hK : 0 ≤ K)
    (unitVol : ℝ≥0∞) : atlasSlabConstant dim K unitVol ζ ≠ ⊤ := by
  apply slabCoverConstant_ne_top
  apply exp_lt_one_iff.mpr
  have hC : 0 < atlasTaperConstant dim K unitVol := by
    unfold atlasTaperConstant kernelAverageConstant kernelJetBounds
    dsimp
    positivity
  exact neg_lt_zero.mpr (lt_min (exp_pos _)
    (div_pos (by norm_num) (mul_pos hC ((exp_pos _).trans_le (le_max_left _ _)))))

set_option maxHeartbeats 1000000 in
theorem bowditch35_of_pinched_atlas_lineComparison (hdim : 2 ≤ d) {K : ℝ} (hK : 0 ≤ K)
    (hpinch : OriginalSectionalBoundsOn (A := M) univ K)
    (hline : ∀ (γ : ℝ → X) (hγ : Isometry γ), LineComparison g₀ γ hγ)
    (ζ : ℝ) (hζ : 0 < ζ) :
    Bowditch35 g₀ μ₀ ζ (atlasSlabConstant d K (volume (closedBall (0:E) 1)) ζ) := by
  let unitVol := volume (closedBall (0:E) 1)
  let low := halfBallBound d unitVol
  let coef (R : ℝ) := (BowditchNormalAtlas.expFactor K R : ℝ≥0∞)^d * unitVol
  have hunit : unitVol ≠ ⊤ := ((isCompact_closedBall (0:E) 1).measure_lt_top (μ := volume)).ne
  have hcoef (R : ℝ) : coef R ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hunit
  have hlp : 0 < low := ENNReal.mul_pos (measure_closedBall_pos (μ := volume) _ zero_lt_one).ne'
    (pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr (by norm_num)))
  have hlf : low ≠ ⊤ := ENNReal.mul_ne_top hunit (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hball₂ (p : X) : μ₀ (closedBall p 2) ≤ normalBallBound d K unitVol 2 :=
    (BowditchNormalAtlas.normalized_volume_closedBall_bounds M hsm hg hΓ hn hd hK
      (by norm_num) le_rfl hpinch p).2
  have hbf : normalBallBound d K unitVol 2 ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
      (ENNReal.mul_ne_top hunit (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
  have hf (p : X) : μ₀ (closedBall p 2) ≠ ⊤ := ne_top_of_le_ne_top hbf (hball₂ p)
  have hlow (p : X) : low ≤ μ₀ (closedBall p (1/2)) :=
    (BowditchNormalAtlas.normalized_volume_closedBall_bounds M hsm hg hΓ hn hd hK
      (by norm_num) (by norm_num : (1:ℝ)/2 ≤ 2) hpinch p).1
  have hhalf (p : X) : μ₀ (closedBall p (1/2)) ≠ ⊤ :=
    ne_top_of_le_ne_top (hf p) (measure_mono (closedBall_subset_closedBall (by norm_num)))
  have hgeo := constructed_visual_geometry M hsm hg hΓ hn hd
  have hseg := BowditchNormalAtlas.hasSegments_of_complete_atlas M hsm hg hΓ hn hd
  have hCN := BowditchNormalAtlas.squaredDistanceComparison_of_complete_atlas M hsm hg hΓ hn hd
  have hjets := (constructed_distance_jets M hsm hg hΓ hsec hd hK hpinch).2
  have htaper := hasSlabTapers_of_lineComparison hgeo.1
    (projectionCoord_lipschitz hgeo.1 hgeo.2 hseg hCN) hline hK hjets
    (ENNReal.toReal_pos_iff.mpr ⟨hlp,hlf.lt_top⟩) ENNReal.toReal_nonneg hf
    (fun p => ENNReal.toReal_mono (hhalf p) (hlow p))
    (fun p => ENNReal.toReal_mono hbf (hball₂ p)) hζ
  let R := taperRadius ζ (atlasTaperConstant d K unitVol)
  change Bowditch35 g₀ μ₀ ζ (slabCoverConstant d R _ _ (coef (2*R)).toReal)
  refine bowditch35_of_tapers (A := (coef (2*R)).toReal) htaper hdim ENNReal.toReal_nonneg ?_
  intro p t ht htR
  have hb := (BowditchNormalAtlas.normalized_volume_closedBall_bounds M hsm hg hΓ hn hd hK
    ht.le htR hpinch p).2
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (hcoef _),
    ENNReal.ofReal_pow ht.le]
  simpa only [coef,mul_assoc] using hb

theorem bowditch35_of_pinched_atlas_freeFoot (hdim : 2 ≤ d) {K : ℝ} (hK : 0 ≤ K)
    (hpinch : OriginalSectionalBoundsOn (A := M) univ K)
    (hfoot : ∀ (γ : ℝ → X) (hγ : Isometry γ), FreeFootVariation E g₀ γ hγ)
    (ζ : ℝ) (hζ : 0 < ζ) : ∃ V : ℝ≥0∞, V ≠ ⊤ ∧ Bowditch35 g₀ μ₀ ζ V :=
  ⟨_,atlasSlabConstant_ne_top d hK _,
    bowditch35_of_pinched_atlas_lineComparison M hsm hg hΓ hsec hd hdim hK hpinch
      (fun γ hγ => lineComparison_of_freeFootVariation (hfoot γ hγ)) ζ hζ⟩

theorem centered_finite_volume_le_of_freeFoot (hdim : 2 ≤ d) {K : ℝ} (hK : 0 ≤ K)
    (hpinch : OriginalSectionalBoundsOn (A := M) univ K)
    (hfoot : ∀ (γ : ℝ → X) (hγ : Isometry γ), FreeFootVariation E g₀ γ hγ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (o : X) (F : Finset X),
      μ₀ (closedHull (segment g₀) (insert o (F : Set X))) ≤ C*(F.card : ℝ≥0∞) :=
  centered_finite_volume_le_of_bowditch35 M hsm hg hΓ hsec hd (by omega : 0 < d) hK hpinch
    (bowditch35_of_pinched_atlas_freeFoot M hsm hg hΓ hsec hd hdim hK hpinch hfoot)

theorem mixed_volume_le_of_freeFoot (hdim : 2 ≤ d) {K : ℝ} (hK : 0 ≤ K)
    (hpinch : OriginalSectionalBoundsOn (A := M) univ K)
    (hfoot : ∀ (γ : ℝ → X) (hγ : Isometry γ), FreeFootVariation E g₀ γ hγ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (o : X) {ι : Type*} (J : Finset ι) (F : ι → X ⊕ BasedRay o),
        let V := BowditchConeBall.constructedConeBoundary M hsm hg hΓ hn hd o
        μ₀ (V.incl ⁻¹' closedHull (geometricSegment V)
          ((Sum.elim V.incl V.ideal ∘ F) '' (J : Set ι))) ≤ C*(J.card : ℝ≥0∞) :=
  mixed_volume_le_of_bowditch35 M hsm hg hΓ hsec hd (by omega : 0 < d) hK hpinch
    (bowditch35_of_pinched_atlas_freeFoot M hsm hg hΓ hsec hd hdim hK hpinch hfoot)

/-- The centered atlas theorem reduced to the Jacobi endpoint identities
of a minimizing normal variation. -/
theorem centered_finite_volume_le_of_jacobiIdentities (hdim : 2 ≤ d) {K : ℝ} (hK : 0 ≤ K)
    (hpinch : OriginalSectionalBoundsOn (A := M) univ K)
    (hJ : ∀ (γ : ℝ → X) (hγ : Isometry γ), FreeFootJacobiIdentities E g₀ γ hγ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (o : X) (F : Finset X),
      μ₀ (closedHull (segment g₀) (insert o (F : Set X))) ≤ C*(F.card : ℝ≥0∞) :=
  centered_finite_volume_le_of_freeFoot M hsm hg hΓ hsec hd hdim hK hpinch
    (fun γ hγ => freeFootVariation_of_atlas_jacobiIdentities M hsm hg hΓ hsec hd hK hpinch γ hγ (hJ γ hγ))

/-- The finite and ideal cone-ball theorem with the same endpoint input. -/
theorem mixed_volume_le_of_jacobiIdentities (hdim : 2 ≤ d) {K : ℝ} (hK : 0 ≤ K)
    (hpinch : OriginalSectionalBoundsOn (A := M) univ K)
    (hJ : ∀ (γ : ℝ → X) (hγ : Isometry γ), FreeFootJacobiIdentities E g₀ γ hγ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (o : X) {ι : Type*} (J : Finset ι) (F : ι → X ⊕ BasedRay o),
        let V := BowditchConeBall.constructedConeBoundary M hsm hg hΓ hn hd o
        μ₀ (V.incl ⁻¹' closedHull (geometricSegment V)
          ((Sum.elim V.incl V.ideal ∘ F) '' (J : Set ι))) ≤ C*(J.card : ℝ≥0∞) :=
  mixed_volume_le_of_freeFoot M hsm hg hΓ hsec hd hdim hK hpinch
    (fun γ hγ => freeFootVariation_of_atlas_jacobiIdentities M hsm hg hΓ hsec hd hK hpinch γ hγ (hJ γ hγ))

/-- The centered finite hull bound from the complete pinched atlas. -/
theorem centered_finite_volume_le (hdim : 2 ≤ d) {K : ℝ} (hK : 0 ≤ K)
    (hpinch : OriginalSectionalBoundsOn (A := M) univ K) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (o : X) (F : Finset X),
      μ₀ (closedHull (segment g₀) (insert o (F : Set X))) ≤ C*(F.card : ℝ≥0∞) :=
  centered_finite_volume_le_of_jacobiIdentities M hsm hg hΓ hsec hd hdim hK hpinch
    (constructed_freeFootJacobiIdentities M hsm hg hΓ hsec hd hK hpinch)

/-- The mixed finite and ideal hull bound in the constructed visual compactification. -/
theorem mixed_volume_le (hdim : 2 ≤ d) {K : ℝ} (hK : 0 ≤ K)
    (hpinch : OriginalSectionalBoundsOn (A := M) univ K) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (o : X) {ι : Type*} (J : Finset ι) (F : ι → X ⊕ BasedRay o),
        let V := BowditchConeBall.constructedConeBoundary M hsm hg hΓ hn hd o
        μ₀ (V.incl ⁻¹' closedHull (geometricSegment V)
          ((Sum.elim V.incl V.ideal ∘ F) '' (J : Set ι))) ≤ C*(J.card : ℝ≥0∞) :=
  mixed_volume_le_of_jacobiIdentities M hsm hg hΓ hsec hd hdim hK hpinch
    (constructed_freeFootJacobiIdentities M hsm hg hΓ hsec hd hK hpinch)

/-- Lebesgue volume of the Euclidean unit ball in dimension `d`. -/
noncomputable def unitBallVolume (dim : ℕ) : ℝ≥0∞ :=
  volume (closedBall (0 : EuclideanSpace ℝ (Fin dim)) 1)

private theorem unitBallVolume_eq :
    volume (closedBall (0:E) 1) = unitBallVolume d := by
  let b := stdOrthonormalBasis ℝ E
  have hpre : b.repr ⁻¹' closedBall 0 1 = closedBall (0:E) 1 := by
    ext x
    simp only [mem_preimage,mem_closedBall,dist_zero_right,LinearIsometryEquiv.norm_map]
  have h := b.measurePreserving_repr.measure_preimage
    (s := closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) measurableSet_closedBall.nullMeasurableSet
  rw [hpre] at h
  exact h

/-- A single bound determined by dimension and the lower pinching parameter. -/
noncomputable def uniformVolumeConstant (dim : ℕ) (K : ℝ) : ℝ≥0∞ :=
  let unitVol := unitBallVolume dim
  let B := atlasConeRadius dim K unitVol+2+2
  let L := ⌈B⌉₊+2
  volumeConstant (L+3) (normalBallBound dim K unitVol B)
    (atlasSlabConstant dim K unitVol ((L:ℝ)-B))

theorem uniformVolumeConstant_ne_top (dim : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    uniformVolumeConstant dim K ≠ ⊤ := by
  apply volumeConstant_ne_top
  · have hV : unitBallVolume dim ≠ ⊤ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin dim)) 1).measure_lt_top.ne
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
      (ENNReal.mul_ne_top hV (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
  · exact atlasSlabConstant_ne_top dim hK _

/-- Uniform centered finite bound, with no dependence on the manifold. -/
theorem uniform_centered_finite_volume_le (hdim : 2 ≤ d) {K : ℝ} (hK : 0 ≤ K)
    (hpinch : OriginalSectionalBoundsOn (A := M) univ K) (o : X) (F : Finset X) :
    μ₀ (closedHull (segment g₀) (insert o (F : Set X))) ≤ uniformVolumeConstant d K*(F.card : ℝ≥0∞) := by
  let R := atlasConeRadius d K (unitBallVolume d)
  let B := R+2+2
  let ζ := ((⌈B⌉₊+2 : ℕ) : ℝ)-B
  have hζ : 0 < ζ := by
    dsimp [ζ]
    push_cast
    linarith only [Nat.le_ceil B]
  have h26 := bowditch26_of_pinched_atlas M hsm hg hΓ hsec hd hK hpinch
  rw [unitBallVolume_eq (E := E)] at h26
  change 0 ≤ R ∧ Bowditch26 g₀ R at h26
  have hball (x : X) : μ₀ (closedBall x B) ≤ normalBallBound d K (unitBallVolume d) B := by
    rw [← unitBallVolume_eq (E := E)]
    exact (BowditchNormalAtlas.normalized_volume_closedBall_bounds M hsm hg hΓ hn hd hK
      (by dsimp [B]; linarith only [h26.1]) le_rfl hpinch x).2
  have hfoot := constructed_freeFootJacobiIdentities M hsm hg hΓ hsec hd hK hpinch
  have hslab := bowditch35_of_pinched_atlas_lineComparison M hsm hg hΓ hsec hd hdim hK hpinch
    (fun γ hγ => lineComparison_of_freeFootVariation
      (freeFootVariation_of_atlas_jacobiIdentities M hsm hg hΓ hsec hd hK hpinch γ hγ (hfoot γ hγ))) ζ hζ
  rw [unitBallVolume_eq (E := E)] at hslab
  exact centered_finite_volume_le_of_bounds M hsm hg hΓ hsec hd (by omega : 0 < d)
    hK hpinch h26.1 h26.2 hball hslab o F

/-- The same constant bounds the Riemannian volume of the visual hull's interior trace. -/
theorem uniform_mixed_volume_le (hdim : 2 ≤ d) {K : ℝ} (hK : 0 ≤ K)
    (hpinch : OriginalSectionalBoundsOn (A := M) univ K) (o q : X)
    {j : Type*} (J : Finset j) (F : j → X ⊕ BasedRay o) :
    let V := BowditchConeBall.constructedConeBoundary M hsm hg hΓ hn hd o
    BowditchVolumeIdentification.normalChartVolume M hsm hΓ hn hd q
      (V.incl ⁻¹' closedHull (geometricSegment V) ((Sum.elim V.incl V.ideal ∘ F) '' (J : Set j))) ≤
        uniformVolumeConstant d K*(J.card : ℝ≥0∞) := by
  rw [BowditchVolumeIdentification.normalChartVolume_eq M hsm hg hΓ hn hd hK hpinch]
  exact normalized_volume_le_of_pinched_atlas M hsm hg hΓ hsec hd hK hpinch
    o J F _ (uniform_centered_finite_volume_le M hsm hg hΓ hsec hd hdim hK hpinch o)


universe uX uE uι uj

/-- One finite constant for all manifolds of a fixed dimension and pinching.
The same constant handles finite hulls and the interior traces of visual hulls. -/
theorem exists_uniform_volume_bounds (dim : ℕ) (hdim : 2 ≤ dim) (κ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (Y : Type uX) [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
        [CompleteSpace Y] [SimplyConnectedSpace Y]
        (H : Type uE) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
        (j : Type uι) (A : MetricAtlas j H Y) (hs : SmoothTransitions A)
        (hg' : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
        (hΓ' : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
        (hneg : OriginalAtMostNegOne A)
        (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)
        (_ : Module.finrank ℝ H = dim)
        (_ : OriginalSectionalBoundsOn (A := A) univ (κ^2)),
        let hn' := original_nonpositive_of_negOne A hneg
        let g := constructedInterpolation A hs hg' hΓ' hn' hdist
        ∀ (o q : Y),
          let μ := BowditchVolumeIdentification.normalChartVolume A hs hΓ' hn' hdist q
          let V := BowditchConeBall.constructedConeBoundary A hs hg' hΓ' hn' hdist o
          (∀ F : Finset Y, μ (closedHull (segment g) (insert o (F : Set Y))) ≤ C*(F.card : ℝ≥0∞)) ∧
          (∀ (idx : Type uj) (J : Finset idx) (F : idx → Y ⊕ BasedRay o),
            μ (V.incl ⁻¹' closedHull (geometricSegment V)
              ((Sum.elim V.incl V.ideal ∘ F) '' (J : Set idx))) ≤ C*(J.card : ℝ≥0∞)) := by
  refine ⟨uniformVolumeConstant dim (κ^2), uniformVolumeConstant_ne_top dim (sq_nonneg κ), ?_⟩
  intro Y _ _ _ _ _ H _ _ _ _ _ j A hs hg' hΓ' hneg hdist hfinrank hpinch
  dsimp only
  intro o q
  have hdim' : 2 ≤ Module.finrank ℝ H := hfinrank ▸ hdim
  constructor
  · intro F
    rw [BowditchVolumeIdentification.normalChartVolume_eq A hs hg' hΓ'
      (original_nonpositive_of_negOne A hneg) hdist (sq_nonneg κ) hpinch, ← hfinrank]
    exact uniform_centered_finite_volume_le A hs hg' hΓ' hneg hdist hdim'
      (sq_nonneg κ) hpinch o F
  · intro idx J F
    rw [← hfinrank]
    exact uniform_mixed_volume_le A hs hg' hΓ' hneg hdist hdim' (sq_nonneg κ) hpinch o q J F


end
end KKM.BowditchSlabAtlas
