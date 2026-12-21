import CubicHullLocalTrap

open Filter Set
open scoped Topology ContDiff
open KKM KKM.ManifoldLength KKM.CoordinateCurvature KKM.CubicHullArbitraryPoint
  KKM.CubicHullLocalTrap KKM.ShortGeodesicChart KKM.EinsteinRepeatedAmbientHull

namespace KKM.CurvatureFourCorollary

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace M] [T2Space M]

/-- A transverse Jacobi vector obstructs compactness of every nearby
three-point hull in the original smooth metric atlas. -/
theorem not_locally_compact_of_transverse_jacobi
    (G : SmoothRiemannianAtlas ι E M) (hd : 2 < Module.finrank ℝ E)
    (i : ι) (p : M) (hp : p ∈ (G.chart i).source) (u v : E)
    (hu : (G.toMetricAtlas.metric i).g (G.chart i p) u u = 1)
    (hv : (G.toMetricAtlas.metric i).g (G.chart i p) v v = 1)
    (huv : (G.toMetricAtlas.metric i).g (G.chart i p) u v = 0)
    (hR : ∀ k : ℝ, riemann (G.toMetricAtlas.metric i).Γ (G.chart i p) v u u ≠ k • v) :
    ¬ ∃ U ∈ 𝓝 p, ∀ S : Set M, S ⊆ U → S.ncard = 3 →
      IsCompact (hull G.toMetricAtlas S) := by
  rintro ⟨U,hU,hcompact⟩
  let A := G.toMetricAtlas
  let x := G.chart i p
  let m := A.metric i
  have hx : x ∈ (A.chart i).target := (G.chart i).map_source hp
  have hx' : x ∈ m.domain := A.domain i ▸ hx
  have hdom : IsOpen m.domain := A.domain i ▸ (A.chart i).open_target
  have hsym := m.symmetric x hx'
  have hvu : m.g x v u = 0 := (hsym v u).trans huv
  have hu₀ : u ≠ 0 := by
    intro h
    have h' : m.g x u u = 1 := hu
    simp only [h,map_zero] at h'
    exact zero_ne_one h'
  have hv₀ : v ≠ 0 := by
    intro h
    have h' : m.g x v v = 1 := hv
    simp only [h,map_zero] at h'
    exact zero_ne_one h'
  have hv_not (c : ℝ) : v ≠ c • u := by
    intro he
    have h := hvu
    rw [he,map_smul,ContinuousLinearMap.smul_apply,hu,smul_eq_mul,mul_one] at h
    exact hv₀ (by simp [he,h])
  have huv' : u ≠ v := fun h => hv_not 1 (by rw [one_smul,h])
  have hΓ : ContDiffAt ℝ ∞ m.Γ x :=
    m.christoffel_smooth hdom (fun y hy => G.g_smooth i y (A.domain i ▸ hy))
      (fun y hy => A.positive i y (A.domain i ▸ hy)) x hx'
  have hskew := riemann_metric_skew m (hdom.mem_nhds hx')
    ((G.g_smooth i x hx).of_le (by decide)) (hΓ.differentiableAt (by decide)) v u u u
  let R := riemann m.Γ x v u u
  have horth : m.g x R u = 0 := by
    change m.g x R u + m.g x u R = 0 at hskew
    rw [hsym u R] at hskew
    linarith
  have ht : TransverseAt m x u v := by
    apply (transverseAt_iff m x hsym (A.positive i x hx) u v).mpr
    left
    intro hh
    let L := Submodule.span ℝ ({u,v} : Set E)
    have hmem : R ∈ L := by
      change riemann m.Γ x u v u ∈ L at hh
      rw [riemann_swap] at hh
      exact neg_neg R ▸ L.neg_mem hh
    obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp hmem
    rw [← hab,map_add,ContinuousLinearMap.add_apply,map_smul,map_smul,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,hu,hvu] at horth
    have ha : a = 0 := by simpa using horth
    exact hR b (by simpa [ha] using hab.symm)
  obtain ⟨g,_,hg⟩ := smooth_prescribed_pair_of_transverse G hd i p hp u v hu₀ hv_not ht
  have hS := eventually_radial_triple_in_neighborhood G i p hp g u v hu₀ hv₀ huv' hU
  obtain ⟨r,hr,h⟩ := (hg.and hS).exists
  exact hr.2.1 (hcompact _ h.1 h.2).isClosed

/-- The four-dimensional specialization keeps both original radial
velocities and the original ambient hull. -/
theorem radial_triples_have_interior
    (G : SmoothRiemannianAtlas ι E M) (hd : Module.finrank ℝ E = 4)
    (i : ι) (p : M) (hp : p ∈ (G.chart i).source) (u v : E)
    (hu : (G.toMetricAtlas.metric i).g (G.chart i p) u u = 1)
    (hv : (G.toMetricAtlas.metric i).g (G.chart i p) v v = 1)
    (huv : (G.toMetricAtlas.metric i).g (G.chart i p) u v = 0)
    (hR : ∀ k : ℝ, riemann (G.toMetricAtlas.metric i).Γ (G.chart i p) v u u ≠ k • v)
    (hcompact : ∃ U ∈ 𝓝 p, ∀ S : Set M, S ⊆ U → S.ncard = 3 →
      IsCompact (hull G.toMetricAtlas S))
    (g : ShortExponential (christoffelAcceleration (G.toMetricAtlas.metric i).Γ) (G.chart i p)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let exp := fun v : E => (G.chart i).symm (g.endpoint (G.chart i p,v))
      (interior (hull G.toMetricAtlas ({p,exp (r • u),exp (r • v)} : Set M))).Nonempty :=
  (not_locally_compact_of_transverse_jacobi G (by omega) i p hp u v hu hv huv hR
    hcompact).elim

#print axioms not_locally_compact_of_transverse_jacobi
#print axioms radial_triples_have_interior
end KKM.CurvatureFourCorollary
