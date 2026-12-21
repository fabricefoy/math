import EinsteinPolarClassification
import EinsteinWeylFrameDerivative
import SelectedNormalHull

open Filter Set
open scoped Matrix Topology ContDiff

open private KKM.EinsteinRepeatedJacobi.lowered_riemann_swap_pairs
  KKM.EinsteinRepeatedJacobi.lowerWeyl_contract
  KKM.EinsteinRepeatedJacobi.coordinate_pairing KKM.EinsteinRepeatedJacobi.coord_sum
  from EinsteinRepeatedJacobi

namespace KKM.EinsteinPolarMetric

open CoordinateCurvature WeylJacobiCompression GaussLemma EinsteinRepeatedJacobi
  EinsteinWeylFrameDerivative EinsteinPolarObstruction EinsteinPolarCyclic
  EinsteinRepeatedAmbientHull ShortGeodesicChart ManifoldLength CubicHullSchur
open ParallelJacobi (curvatureOperator)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual Riemann tensor in a marked orthonormal frame. -/
noncomputable def frameRiemann (m : MetricConnection E) (x : E) (e : I4 → E) : EinsteinRepeatedJacobi.Tensor :=
  fun a b c d => m.g x (e c) (riemann m.Γ x (e a) (e b) (e d))

theorem actual_einstein (m : MetricConnection E) {x : E} {κ : ℝ} {e : I4 → E}
    (h : EinsteinFrameAt m κ x e) : AlgebraicEinstein (frameRiemann m x e) κ := by
  constructor
  · intro a b c d
    change m.g x (e c) (riemann m.Γ x (e a) (e b) (e d)) = _
    rw [riemann_swap m.Γ x (e a) (e b) (e d)]
    exact map_neg _ _
  · intro a b c d
    exact KKM.EinsteinRepeatedJacobi.lowered_riemann_swap_pairs m h.domain h.smooth h.symbols
      (e a) (e b) (e c) (e d)
  · intro a b c d
    have hb := riemann_bianchi (x := x) h.symbols
      (Filter.eventually_of_mem h.domain fun y hy => m.torsion_free y hy) (e a) (e b) (e d)
    simpa only [frameRiemann,map_add,map_zero] using congrArg (m.g x (e c)) hb
  · intro b d
    have he := congrArg (fun L : E →L[ℝ] E => m.g x (e b) (L (e d))) h.einstein
    simp only [WeylJacobiCompression.ricci,ContinuousLinearMap.sum_apply, map_sum,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,map_smul,
      smul_eq_mul,h.ortho] at he
    rw [← he]
    apply Finset.sum_congr rfl
    intro a _
    change m.g x (e a) (riemann m.Γ x (e a) (e b) (e d)) =
      m.g x (e b) (riemann m.Γ x (e d) (e a) (e a))
    have hpair := KKM.EinsteinRepeatedJacobi.lowered_riemann_swap_pairs m h.domain h.smooth
      h.symbols (e d) (e a) (e b) (e a)
    rw [hpair,riemann_swap m.Γ x (e b) (e a) (e a),map_neg]
    have hsk := riemann_metric_skew m h.domain h.smooth h.symbols (e a) (e b) (e d) (e a)
    rw [m.symmetric x (mem_of_mem_nhds h.domain) (riemann m.Γ x (e a) (e b) (e d)) (e a)] at hsk
    linarith only [hsk]

theorem actual_weyl (m : MetricConnection E) {x : E} {κ : ℝ} {e : I4 → E}
    (h : EinsteinFrameAt m κ x e) : weylPart (frameRiemann m x e) κ = metricWeylTensor m x e := by
  ext a b c d
  change _ = lowerWeyl (m.g x) m.Γ x e (e a) (e b) (e c) (e d)
  rw [lower_einstein _ _ _ _ h.frame κ h.einstein,h.ortho,h.ortho,h.ortho,h.ortho]
  simp only [weylPart,frameRiemann,spaceForm,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    @eq_comm _ c a,@eq_comm _ c b]
  ring

private theorem contract_actual (m : MetricConnection E) {x : E} {κ : ℝ} {e : I4 → E}
    (h : EinsteinFrameAt m κ x e) (a b c d : E) :
    let C := coordinates (m.g x) e
    contract (C a) (C b) (C c) (C d) (frameRiemann m x e) =
      m.g x c (riemann m.Γ x a b d) := by
  let C := coordinates (m.g x) e
  change contract (C a) (C b) (C c) (C d) _ = _
  have hR : frameRiemann m x e = metricWeylTensor m x e + (κ/3) • spaceForm := by
    rw [← actual_weyl m h,weylPart]
    abel
  rw [hR,map_add,map_smul,← KKM.EinsteinRepeatedJacobi.lowerWeyl_contract m x e h.frame,
    contract_spaceForm,lower_einstein _ _ _ _ h.frame κ h.einstein]
  simp only [C,KKM.EinsteinRepeatedJacobi.coordinate_pairing (m.g x) e h.frame,smul_eq_mul]
  rw [m.symmetric x (mem_of_mem_nhds h.domain) a c,
    m.symmetric x (mem_of_mem_nhds h.domain) b c]
  ring

/-- The coordinate components of the geometric Jacobi operator equal the
Jacobi vector in the algebraic test. -/
theorem metric_jacobi (m : MetricConnection E) {x : E} {κ : ℝ} {e : I4 → E}
    (h : EinsteinFrameAt m κ x e) (u v : E) :
    let C := coordinates (m.g x) e
    C (curvatureOperator m.Γ x u v) = jacobi (frameRiemann m x e) (C u) (C v) := by
  intro C
  ext j
  have hC : C (e j) = Pi.single j 1 := by
    ext k
    change m.g x (e k) (e j) = _
    rw [h.ortho,Pi.single_apply]
  have he := contract_actual m h (e j) u v u
  change contract (C (e j)) (C u) (C v) (C u) _ = _ at he
  rw [hC] at he
  change m.g x (e j) (riemann m.Γ x v u u) =
    contract (Pi.single j 1) (C u) (C v) (C u) (frameRiemann m x e)
  rw [he,m.symmetric x (mem_of_mem_nhds h.domain) v]
  exact (riemann_jacobi_self_adjoint m h.domain h.smooth h.symbols u (e j) v).symm

/-- The nonzero single Weyl block of the actual coordinate metric admits
a selected plane precisely when its spectrum is simple. -/
theorem actual_selected_iff_of_one_zero (m : MetricConnection E) {x : E} {κ : ℝ}
    {e : I4 → E} (h : EinsteinFrameAt m κ x e)
    (hz : GibbonsHawkingFamily.chiralBlock (metricWeylTensor m x e) 1 1 = 0 ∨
      GibbonsHawkingFamily.chiralBlock (metricWeylTensor m x e) (-1) (-1) = 0) :
    HasSelected (frameRiemann m x e) ↔
      (GibbonsHawkingFamily.chiralBlock (metricWeylTensor m x e) (-1) (-1) = 0 ∧
        EinsteinPolarClassification.SimpleSpectrum
          (GibbonsHawkingFamily.chiralBlock (metricWeylTensor m x e) 1 1)) ∨
      (GibbonsHawkingFamily.chiralBlock (metricWeylTensor m x e) 1 1 = 0 ∧
        EinsteinPolarClassification.SimpleSpectrum
          (GibbonsHawkingFamily.chiralBlock (metricWeylTensor m x e) (-1) (-1))) := by
  open EinsteinPolarClassification in
  have h' := selected_iff_polarSpectrum_of_one_zero (actual_einstein m h)
    (by simpa only [positiveBlock,negativeBlock,actual_weyl m h] using hz)
  constructor
  · intro hs
    have hh := h'.mp hs
    simp only [EinsteinPolarClassification.PolarSpectrum,EinsteinPolarClassification.positiveBlock,
      EinsteinPolarClassification.negativeBlock,actual_weyl m h] at hh
    exact hh.elim (fun hm => (hz.elim hm.1 hm.2).elim) id
  · intro hs
    apply h'.mpr
    simp only [EinsteinPolarClassification.PolarSpectrum,EinsteinPolarClassification.positiveBlock,
      EinsteinPolarClassification.negativeBlock,actual_weyl m h]
    exact Or.inr hs

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [FiniteDimensional ℝ E] [CompleteSpace E]

set_option maxRecDepth 4000 in
/-- A selected algebraic plane in the actual marked frame gives the
ordinary radial hull, with compact closure and an omitted extreme point. -/
theorem ordinary_hull_of_selected (G : SmoothRiemannianAtlas ι E M)
    (hd : Module.finrank ℝ E = 4) (i : ι) (p : M) (hp : p ∈ (G.chart i).source)
    {κ : ℝ} {e : I4 → E}
    (h : EinsteinFrameAt (G.toMetricAtlas.metric i) κ (G.chart i p) e)
    (hsel : HasSelected (frameRiemann (G.toMetricAtlas.metric i) (G.chart i p) e)) :
    ∃ (a b : E) (g : ShortExponential
        (christoffelAcceleration (G.toMetricAtlas.metric i).Γ) (G.chart i p)),
      (G.toMetricAtlas.metric i).g (G.chart i p) a a = 1 ∧
      (G.toMetricAtlas.metric i).g (G.chart i p) b b = 1 ∧
      (G.toMetricAtlas.metric i).g (G.chart i p) a b = 0 ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let exp := fun v : E => (G.chart i).symm (g.endpoint (G.chart i p,v))
        let H := hull G.toMetricAtlas ({p,exp (r • a),exp (r • b)} : Set M)
        IsCompact (closure H) ∧ ¬ IsClosed H ∧ MinimizingConvex G.toMetricAtlas (closure H) ∧
          ∃ z ∈ closure H, z ∉ H ∧
            ∀ u ∈ closure H, ∀ v ∈ closure H, u ≠ v →
              ∀ D : AffineChord G.toMetricAtlas u v, D.Minimizing →
                ∀ t ∈ Ioo (0 : ℝ) 1, D.pos t ≠ z := by
  let m := G.toMetricAtlas.metric i
  let x := G.chart i p
  let C := coordinates (m.g x) e
  let expand (v : EinsteinRepeatedJacobi.V) := ∑ i, v i • e i
  let R := frameRiemann m x e
  obtain ⟨v,w,ν,⟨hv,hw,_,hvw,hνv,hνw⟩,hpass⟩ := hsel
  let a := expand v
  let b := expand w
  let n := expand ν
  have he (u : EinsteinRepeatedJacobi.V) : C (expand u) = u :=
    KKM.EinsteinRepeatedJacobi.coord_sum _ _ h.ortho u
  have hCa : C a = v := he v
  have hCb : C b = w := he w
  have hCn : C n = ν := he ν
  have hpair (u v : E) : C u ⬝ᵥ C v = m.g x u v :=
    KKM.EinsteinRepeatedJacobi.coordinate_pairing _ _ h.frame _ _
  have ha : m.g x a a = 1 := by rw [← hpair,hCa,hv]
  have hb : m.g x b b = 1 := by rw [← hpair,hCb,hw]
  have hab : m.g x a b = 0 := by rw [← hpair,hCa,hCb,hvw]
  let L := Submodule.span ℝ ({a,b} : Set E)
  let N := {ν : E | ∀ w ∈ L, m.g x ν w = 0}
  let J := curvatureOperator m.Γ x a
  have hn : n ∈ N := by
    intro z hz
    obtain ⟨s,t,rfl⟩ := Submodule.mem_span_pair.mp hz
    have hna : m.g x n a = 0 := by rw [← hpair,hCn,hCa,hνv]
    have hnb : m.g x n b = 0 := by rw [← hpair,hCn,hCb,hνw]
    simp [map_add,map_smul,hna,hnb]
  have hvtest := (EinsteinPolarClassification.passes_iff_vector (actual_einstein _ h) v w ν).mp hpass
    1 0 (by norm_num)
  have htest : ¬ EinsteinPolarClassification.InNormal v w (jacobi R v ν) ∨
      ¬ EinsteinPolarClassification.InNormal v w (jacobi R v (jacobi R v ν)) := by
    simpa only [one_smul,zero_smul,add_zero] using hvtest
  have hj (u : E) : C (J u) = jacobi R v (C u) := by
    have hp := metric_jacobi m h a u
    change C (J u) = jacobi R (C a) (C u) at hp
    rwa [hCa] at hp
  have hJn : C (J n) = jacobi R v ν := by rw [hj,hCn]
  have hJJn : C (J (J n)) = jacobi R v (jacobi R v ν) := by rw [hj,hJn]
  have hN (u : E) (hu : u ∈ N) : EinsteinPolarClassification.InNormal v w (C u) := by
    have hv' := hu a (Submodule.subset_span (by simp))
    have hw' := hu b (Submodule.subset_span (by simp))
    rw [← hpair,hCa] at hv'
    rw [← hpair,hCb] at hw'
    exact ⟨hv',hw'⟩
  have htest' : J n ∉ N ∨ J (J n) ∉ N :=
    htest.imp (fun h hu => h (hJn ▸ hN _ hu)) (fun h hu => h (hJJn ▸ hN _ hu))
  obtain ⟨g,hg⟩ := CubicHullLocalTrap.selected_normal_ordinary_hull G
    (by omega) i p hp a b n ha hb hab ⟨hn,htest'⟩
  exact ⟨a,b,g,ha,hb,hab,hg⟩

/-- The selected pair works in every neighborhood of the marked point.
The closure of the ordinary hull stays inside that neighborhood. -/
theorem arbitrarily_small_hulls_of_selected (G : SmoothRiemannianAtlas ι E M)
    (hd : Module.finrank ℝ E = 4) (i : ι) (p : M) (hp : p ∈ (G.chart i).source)
    {κ : ℝ} {e : I4 → E}
    (h : EinsteinFrameAt (G.toMetricAtlas.metric i) κ (G.chart i p) e)
    (hsel : HasSelected (frameRiemann (G.toMetricAtlas.metric i) (G.chart i p) e)) :
    ∃ (a b : E) (g : ShortExponential
        (christoffelAcceleration (G.toMetricAtlas.metric i).Γ) (G.chart i p)),
      (G.toMetricAtlas.metric i).g (G.chart i p) a a = 1 ∧
      (G.toMetricAtlas.metric i).g (G.chart i p) b b = 1 ∧
      (G.toMetricAtlas.metric i).g (G.chart i p) a b = 0 ∧
      ∀ U ∈ 𝓝 p, ∀ᶠ r : ℝ in 𝓝[>] 0,
        let exp := fun v : E => (G.chart i).symm (g.endpoint (G.chart i p,v))
        let S : Set M := {p,exp (r • a),exp (r • b)}
        let H := hull G.toMetricAtlas S
        S.ncard = 3 ∧ closure H ⊆ U ∧
          IsCompact (closure H) ∧ ¬ IsClosed H ∧
          MinimizingConvex G.toMetricAtlas (closure H) ∧
          ∃ z ∈ closure H, z ∉ H ∧
            ∀ u ∈ closure H, ∀ v ∈ closure H, u ≠ v →
              ∀ D : AffineChord G.toMetricAtlas u v, D.Minimizing →
                ∀ t ∈ Ioo (0 : ℝ) 1, D.pos t ≠ z := by
  obtain ⟨a,b,g,ha,hb,hab,hmain⟩ := ordinary_hull_of_selected G hd i p hp h hsel
  refine ⟨a,b,g,ha,hb,hab,?_⟩
  have ha₀ : a ≠ 0 := by intro h; simp [h] at ha
  have hb₀ : b ≠ 0 := by intro h; simp [h] at hb
  have hab₀ : a ≠ b := by intro h; exact zero_ne_one (hab.symm.trans (h ▸ hb))
  intro U hU
  obtain ⟨K,hK,hKU,hKC,hconv⟩ := CubicHullLocalTrap.compact_convex_neighborhood_inside G p hU
  have hdist := CubicHullLocalTrap.eventually_radial_triple_in_neighborhood G i p hp g a b
    ha₀ hb₀ hab₀ hK
  filter_upwards [hmain,hdist] with r hr hS
  let exp := fun v : E => (G.chart i).symm (g.endpoint (G.chart i p,v))
  let S : Set M := {p,exp (r • a),exp (r • b)}
  have hH : hull G.toMetricAtlas S ⊆ K :=
    ((ordinaryHull_isLeast G.toMetricAtlas S).2 ⟨hS.1,hconv⟩)
  exact ⟨hS.2,(closure_minimal hH hKC.isClosed).trans hKU,hr⟩

#print axioms actual_einstein
#print axioms actual_weyl
#print axioms actual_selected_iff_of_one_zero
#print axioms metric_jacobi
#print axioms ordinary_hull_of_selected
#print axioms arbitrarily_small_hulls_of_selected

end KKM.EinsteinPolarMetric
