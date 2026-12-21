import CubicHullLocalTrap

open Filter Set
open scoped Topology ContDiff

namespace KKM.CubicHullLocalTrap

open ShortGeodesicChart ManifoldLength EinsteinRepeatedAmbientHull
  CubicHullSchur CubicHullArbitraryPoint CoordinateCurvature

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace M] [T2Space M]

/-- A selected normal whose first or second Jacobi iterate leaves the
normal plane gives the ordinary hull in the original manifold. The
pointwise argument only needs this condition for the first generator. -/
theorem selected_normal_ordinary_hull
    (G : SmoothRiemannianAtlas ι E M) (hdim : 2 < Module.finrank ℝ E)
    (i : ι) (p : M) (hp : p ∈ (G.chart i).source) (a b n : E)
    (ha : (G.toMetricAtlas.metric i).g (G.chart i p) a a = 1)
    (hb : (G.toMetricAtlas.metric i).g (G.chart i p) b b = 1)
    (hab : (G.toMetricAtlas.metric i).g (G.chart i p) a b = 0)
    (htest : let m := G.toMetricAtlas.metric i
      let x := G.chart i p
      let L := Submodule.span ℝ ({a,b} : Set E)
      let N := {ν : E | ∀ w ∈ L, m.g x ν w = 0}
      let J := KKM.ParallelJacobi.curvatureOperator m.Γ x a
      n ∈ N ∧ (J n ∉ N ∨ J (J n) ∉ N)) :
    ∃ g : ShortExponential (christoffelAcceleration (G.toMetricAtlas.metric i).Γ) (G.chart i p),
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let exp := fun v : E => (G.chart i).symm (g.endpoint (G.chart i p,v))
        let H := hull G.toMetricAtlas ({p,exp (r • a),exp (r • b)} : Set M)
        IsCompact (closure H) ∧ ¬ IsClosed H ∧ MinimizingConvex G.toMetricAtlas (closure H) ∧
          ∃ z ∈ closure H, z ∉ H ∧
            ∀ u ∈ closure H, ∀ v ∈ closure H, u ≠ v →
              ∀ C : AffineChord G.toMetricAtlas u v, C.Minimizing →
                ∀ t ∈ Ioo (0 : ℝ) 1, C.pos t ≠ z := by
  let m := G.toMetricAtlas.metric i
  let x := G.chart i p
  let L := Submodule.span ℝ ({a,b} : Set E)
  let N := {ν : E | ∀ w ∈ L, m.g x ν w = 0}
  let J := KKM.ParallelJacobi.curvatureOperator m.Γ x a
  have hx : x ∈ (G.chart i).target := (G.chart i).map_source hp
  have hdom : m.domain ∈ 𝓝 x := G.toMetricAtlas.domain i ▸ (G.chart i).open_target.mem_nhds hx
  have ha' : a ≠ 0 := by
    intro h
    simp [h] at ha
  have hb' (t : ℝ) : b ≠ t • a := by
    intro h
    rw [h,map_smul,ha,smul_eq_mul,mul_one] at hab
    simp [h,hab] at hb
  have hT : TransverseAt m x a b := by
    apply (transverseAt_iff m x (m.symmetric _ (mem_of_mem_nhds hdom))
      (G.toMetricAtlas.positive i _ hx) a b).mpr
    left
    intro hR
    have hJL : MapsTo J L L := by
      change L ≤ L.comap J.toLinearMap
      apply Submodule.span_le.mpr
      intro w hw
      change J w ∈ L
      rcases (show w = a ∨ w = b by simpa using hw) with hw | hw
      · rw [hw,show J a = riemann m.Γ x a a a from rfl,riemann_same]
        exact L.zero_mem
      · rw [hw,show J b = riemann m.Γ x b a a from rfl,riemann_swap]
        exact L.neg_mem hR
    have hJN : MapsTo J N N := by
      intro u hu w hw
      change m.g x (J u) w = 0
      exact (riemann_jacobi_self_adjoint m hdom (G.g_smooth i _ hx |>.of_le (by decide))
        ((smooth_atlas_connection G i x hx).differentiableAt (by simp)) a u w).trans
        (hu _ (hJL hw))
    exact htest.2.elim (fun h => h (hJN htest.1)) (fun h => h (hJN (hJN htest.1)))
  obtain ⟨g,_,hg⟩ := smooth_prescribed_pair_of_transverse G hdim i p hp a b ha' hb' hT
  exact ⟨g,hg⟩

#print axioms selected_normal_ordinary_hull

end KKM.CubicHullLocalTrap
