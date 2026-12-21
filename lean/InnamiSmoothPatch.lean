import InnamiFinal
import InnamiTangentPatch
import InnamiPatchSmooth

open Set Filter
open scoped Topology ContDiff ENNReal

namespace Innami

open KKM.ManifoldLength KKM.ShortGeodesicChart KKM.ShortSegmentMinimization
  KKM.HullInterpolation

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MetricSpace M]

/-- Agreement with a smooth embedded plane in a chart, and local
preservation by the actual affine geodesics with tangent initial data. -/
def SmoothGeodesicPatch {A : E × E → E} {p : E} (g : ShortExponential A p)
    (P : Set E) (d : ℕ) (y : E) : Prop :=
  ∃ L : PartialHomeomorph E E, ∃ W : Submodule ℝ E,
    y ∈ L.source ∧ L y = 0 ∧ Module.finrank ℝ W = d ∧
    ContDiffOn ℝ ∞ L L.source ∧ ContDiffOn ℝ ∞ L.symm L.target ∧
    (∀ z ∈ L.source, z ∈ P ↔ L z ∈ W) ∧
    ∀ z ∈ P ∩ L.source, ∀ v : E, fderiv ℝ L z v ∈ W →
      ∀ᶠ t : ℝ in 𝓝 0, (z,t • v) ∈ g.source ∧
        ∀ s ∈ Icc (0 : ℝ) 1, (g.path (z,t • v) s).1 ∈ P ∩ L.source

set_option maxHeartbeats 1800000 in
/-- In a single small normal neighborhood, every nonempty minimizing-convex
set has dense smooth totally geodesic patches of maximal logarithmic
dimension, also its Hausdorff dimension. -/
theorem smooth_innami_patch (A : MetricAtlas ι E M) (i : ι) {c : E}
    (hc : c ∈ (A.chart i).target)
    (hΓ : ∀ᶠ x in 𝓝 c, ContDiffAt ℝ ∞ (A.metric i).Γ x)
    (hn : ∀ v, (A.metric i).g c v v = ‖v‖^2)
    (hd : ∀ a b, dist a b = A.pathLengthDistance a b) :
    ∃ g : ShortExponential (christoffelAcceleration (A.metric i).Γ) c,
      ∃ U ∈ 𝓝 ((A.chart i).symm c),
        (∀ a ∈ U, ∀ b ∈ U, ∃ D : AffineChord A a b, D.Minimizing ∧
          ∀ t ∈ Icc (0 : ℝ) 1, A.chart i (D.pos t) =
            g.endpoint (A.chart i a, t • pairLog g (A.chart i a) (A.chart i b))) ∧
        ∀ Q : Set M, Q ⊆ U → Q.Nonempty →
        MinimizingConvex A Q → ∃ p ∈ Q,
          let P := (A.chart i) '' Q
          let d := Module.finrank ℝ (Submodule.span ℝ (pairLog g (A.chart i p) '' P))
          Q ⊆ (A.chart i).source ∧
          (∀ z ∈ Q, Module.finrank ℝ (Submodule.span ℝ (pairLog g (A.chart i z) '' P)) ≤ d) ∧
          dimH Q = (d : ℝ≥0∞) ∧ ∀ x ∈ Q,
            x ∈ closure {y | y ∈ Q ∧ SmoothGeodesicPatch g P d (A.chart i y)} := by
  have hΓ₂ : ContDiffAt ℝ 2 (A.metric i).Γ c :=
    hΓ.self_of_nhds.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨g,V,_,hreg,U,hU,hch,hgeom⟩ := innami_normal_data A i hΓ₂ hc hn hd
  obtain ⟨N,hN,hNo,hpath⟩ := eventually_path_of_eventually_endpoint g
    ((christoffel_spray_smooth hΓ).self_of_nhds.of_le (WithTop.coe_le_coe.mpr le_top)) (by
      intro x v s
      simp only [christoffelAcceleration, map_smul, ContinuousLinearMap.smul_apply,
        smul_smul, ← smul_neg, pow_two])
  have hN' : ∀ᶠ y in 𝓝 c, y ∈ N := hN
  have hgood := hN'.and (exists_smooth_christoffel_normal_charts g hΓ)
  obtain ⟨W,hW,hWo,hcW⟩ := _root_.mem_nhds_iff.mp hgood
  let e := A.chart i
  have he : e.symm c ∈ e.source := e.map_target hc
  have hpre : e ⁻¹' W ∈ 𝓝 (e.symm c) := by
    apply ((e.continuousOn _ he).continuousAt (e.open_source.mem_nhds he))
    rw [e.right_inv hc]
    exact hWo.mem_nhds hcW
  refine ⟨g,U ∩ e ⁻¹' W,inter_mem hU hpre,fun a ha b hb => hch a ha.1 b hb.1,?_⟩
  intro Q hQ hne hconv
  obtain ⟨p,hp,hdense,hdim,hQs,hPV,hmax⟩ :=
    hgeom Q (hQ.trans inter_subset_left) hne hconv
  let P := e '' Q
  let d := Module.finrank ℝ (Submodule.span ℝ (pairLog g (e p) '' P))
  have hmax' : ∀ z ∈ P, Module.finrank ℝ (Submodule.span ℝ (pairLog g z '' P)) ≤ d := by
    rintro _ ⟨z,hz,rfl⟩
    exact hmax z hz
  refine ⟨p,hp,hQs,hmax,hdim,?_⟩
  intro x hx
  apply closure_mono _ (hdense x hx)
  rintro y ⟨hy,hyPatch⟩
  have hyW : e y ∈ W := (hQ hy).2
  obtain ⟨hyN,C,hyC,hC0,hCl,hCe,hCs,hCsi⟩ := hW hyW
  obtain ⟨L,S,hyL,hL0,hdS,hLs,hLsi,hLS⟩ := patch_straightens _ _ P d (e y)
    hyPatch C hyC hC0 hCl hCe hCs hCsi
  have hrad := patch_geodesically_invariant g hreg hPV d (e y) hyPatch hmax'
    L S hyL hLS hLs hLsi
  obtain ⟨T,hT,hTo,hyT⟩ := _root_.mem_nhds_iff.mp hrad
  let D := L.restrOpen (T ∩ N) (hTo.inter hNo)
  have hsrc : D.source ⊆ L.source := inter_subset_left
  have htgt : D.target ⊆ L.target := inter_subset_left
  refine ⟨hy,D,S,⟨hyL,hyT,hyN⟩,hL0,hdS,hLs.mono hsrc,hLsi.mono htgt,
    fun z hz => hLS z (hsrc hz),?_⟩
  intro z hz v hv
  have hzN : z ∈ N := hz.2.2.2
  have hzT : z ∈ T := hz.2.2.1
  have hr := hT hzT ⟨hz.1,hsrc hz.2⟩ v hv
  have hstay : T ∩ N ∈ 𝓝 z := (hTo.inter hNo).mem_nhds ⟨hzT,hzN⟩
  have hrest := hreg.atRest z (hPV hz.1)
  have hvcont : ContinuousAt (fun t : ℝ => t • v) 0 :=
    continuousAt_id.smul continuousAt_const
  have hrest' : ContinuousAt (fun t : ℝ => g.endpoint (z,t • v)) 0 := by
    exact hrest.1.comp_of_eq hvcont (zero_smul ℝ v)
  have hr' : ∀ᶠ t : ℝ in 𝓝 0, g.endpoint (z,t • v) ∈ T ∩ N :=
    hrest' (by simpa only [zero_smul,hrest.2] using hstay)
  apply hpath z hzN v (P ∩ D.source)
  filter_upwards [hr,hr'] with t ht ht'
  exact ⟨ht.1,ht.2,ht'⟩

#print axioms smooth_innami_patch

end Innami
