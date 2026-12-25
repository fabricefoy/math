import SmallComplexModelHulls

/-! Ambient nonclosed three-point hulls in the constant-gap branch. -/

open Filter Set
open scoped Topology Matrix LinearAlgebra.Projectivization

namespace KKM.EinsteinConstantGap

open GaussLemma EinsteinRepeatedJacobi EinsteinWeylFrameDerivative GibbonsHawkingFamily
  ManifoldLength ComplexSpaceFormJacobi RadialHullTransfer

noncomputable local instance : MetricSpace (ℙ ℂ (CPLift ModelTangent)) :=
  FubiniStudy.metricSpace
noncomputable local instance : MetricSpace (ComplexHyperbolic.Point ModelTangent) :=
  ComplexHyperbolic.metricSpace

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M]

/-- The constant nonzero repeated-Weyl gap gives an ambient
nonclosed three-point minimizing hull with compact closure. -/
theorem constant_gap_ambient_nonclosed_triple
    (A : MetricAtlas ι E M) (i : ι) (p : E) (hdim : Module.finrank ℝ E = 4)
    (κ d : ℝ) (hd : d ≠ 0) (e : E → I4 → E)
    (hE : ∀ᶠ x in 𝓝 p, EinsteinFrameAt (A.metric i) κ x (e x))
    (hΓ : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 2 (A.metric i).Γ x)
    (he : ∀ j, ContDiffAt ℝ 1 (fun x => e x j) p)
    (hinner : ∀ v, (A.metric i).g p v v = ‖v‖^2)
    (hminus : ∀ᶠ x in 𝓝 p, ∀ j k,
      chiralBlock (metricWeylTensor (A.metric i) x (e x)) (-1) (-1) j k = 0)
    (hplus : ∀ᶠ x in 𝓝 p, ∃ n : I3 → ℝ, n ⬝ᵥ n = 1 ∧
      chiralBlock (metricWeylTensor (A.metric i) x (e x)) 1 1 =
        repeatedBlock n (2*d/3) (-d/3)) :
    ∃ a b c : M, let H := EinsteinRepeatedAmbientHull.hull A {a,b,c}
      IsCompact (closure H) ∧ ¬ IsClosed H := by
  have hs : 0 < 6/|d| := div_pos (by norm_num) (abs_pos.mpr hd)
  have h := constant_gap_isometric_to_complex_two_plane (A.metric i) hdim κ d hd p e
    hE hΓ he hminus hplus
  dsimp only at h
  by_cases hpos : 0 < d
  · rw [if_pos hpos] at h
    obtain ⟨L,hLp,hL0⟩ := h
    obtain ⟨U,hU,hF⟩ := ambient_cp_hull_of_local_isometry A i p (6/|d|) hs L hLp hL0
      hΓ.self_of_nhds hinner
    obtain ⟨x,y,z,hsub,hcompact,hmiss⟩ := exists_small_cp_hull hU
    let F := (L.chart.trans cpChart).symm.trans (A.chart i).symm
    obtain ⟨_,hc,hn⟩ := hF {x,y,z} hsub hcompact hmiss
    refine ⟨F x,F y,F z,?_⟩
    simpa only [F,image_insert_eq,image_singleton] using And.intro hc hn
  · rw [if_neg hpos] at h
    obtain ⟨L,hLp,hL0⟩ := h
    obtain ⟨U,hU,hF⟩ := ambient_ch_hull_of_local_isometry A i p (6/|d|) hs L hLp hL0
      hΓ.self_of_nhds hinner
    obtain ⟨x,y,z,hsub,hcompact,hmiss⟩ := exists_small_ch_hull hU
    let F := (L.chart.trans chChart).symm.trans (A.chart i).symm
    obtain ⟨_,hc,hn⟩ := hF {x,y,z} hsub hcompact hmiss
    refine ⟨F x,F y,F z,?_⟩
    simpa only [F,image_insert_eq,image_singleton] using And.intro hc hn

end KKM.EinsteinConstantGap

#print axioms KKM.EinsteinConstantGap.constant_gap_ambient_nonclosed_triple
