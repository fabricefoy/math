import SprayGeneralThickness

/-! Restriction to a position neighborhood without changing the chosen short paths. -/
open Set Filter
open scoped Topology ContDiff ENNReal
namespace KKM.SprayGeneralThickness
open ShortGeodesicChart QuarticFinslerThickness SprayProjectiveReparametrization
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {p : E}

/-- Restricting the initial data retains the same endpoint and segment maps.
The new comparison domain is contained in the original domain. -/
theorem restrict_chart_with_segments {A B : E × E → E} (g : ShortExponential A p)
    (he : ∀ᶠ x in 𝓝 p, ∀ v, B (x,v) = A (x,v)) :
    ∃ h : ShortExponential B p, h.segmentDomain ⊆ g.segmentDomain ∧ h.segment = g.segment := by
  classical
  let D := {x : E | ∀ v, B (x,v) = A (x,v)}
  have H := g.stays_near D he
  obtain ⟨T,hT,hOp,h0⟩ := mem_nhds_iff.mp (inter_mem (g.source_open.mem_nhds g.rest_mem) H)
  have hs : T ⊆ g.source := fun x hx => (hT hx).1
  let h : ShortExponential B p := {
    source := T
    source_open := hOp
    rest_mem := h0
    path := g.path
    initial := fun z hz => g.initial z (hs hz)
    follows := by
      intro z hz t ht
      have hBA : B (g.path z t) = A (g.path z t) := (hT hz).2 t ht (g.path z t).2
      simpa only [spray,hBA] using g.follows z (hs hz) t ht
    continuous_path := g.continuous_path.mono (prod_mono hs Subset.rfl)
    stays_near := g.stays_near
    stationary := fun x hx => g.stationary x (hs hx)
    endpoint_strict := g.endpoint_strict }
  have hsub : h.segmentDomain ⊆ g.segmentDomain := by
    intro z hz
    exact ⟨⟨hz.1.1,hs hz.1.2⟩,hz.2.1,hs hz.2.2⟩
  exact ⟨h,hsub,rfl⟩

private theorem restrict_chart {A B : E × E → E} (g : ShortExponential A p)
    (he : ∀ᶠ x in 𝓝 p, ∀ v, B (x,v) = A (x,v)) :
    ∃ h : ShortExponential B p, ∀ (S : Set E) (n : ℕ), shortStage h S n ⊆ shortStage g S n := by
  obtain ⟨h,hsub,hseg⟩ := restrict_chart_with_segments g he
  classical
  refine ⟨h,?_⟩
  intro S n
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rintro z (hz|⟨x,hx,y,hy,t,rfl⟩)
    · exact Or.inl (ih hz)
    by_cases hd : (x,y) ∈ h.segmentDomain
    · refine Or.inr ⟨x,ih hx,y,ih hy,t,?_⟩
      simp only [if_pos hd,if_pos (hsub hd),hseg]
    · simp only [if_neg hd]
      exact Or.inl (ih hx)

/-- Local form of the fixed-triangle lower bound. Smoothness off rest and
quadratic homogeneity are required only over a neighborhood of the anchor. -/
theorem local_nonquadratic_spray_lower [FiniteDimensional ℝ E] {G : E × E → E}
    (g : ShortExponential (fun z => (-2:ℝ) • G z) p)
    (hom : ∀ᶠ x in 𝓝 p, ∀ (v : E) (r : ℝ), G (x,r • v) = r^2 • G (x,v))
    (hs : ∀ᶠ x in 𝓝 p, ∀ v ≠ 0, ContDiffAt ℝ ∞ G (x,v))
    (L : Plane →L[ℝ] E) (hL : Function.Injective L)
    (ν : E →L[ℝ] ℝ) (hν : ∀ z, ν (L z) = 0)
    (hn : ¬ ∃ a b c : ℝ, ∀ z : Plane, ν (G (p,L z)) = a*z.1^2 + b*z.1*z.2 + c*z.2^2) :
    ∃ U ∈ range L, ∃ V ∈ range L, ‖U‖ < 1 ∧ ‖V‖ < 1 ∧
      (∃ π : E →L[ℝ] Plane, π U = (1,0) ∧ π V = (0,1)) ∧
      ∃ k > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), ENNReal.ofReal (k*r^4) ≤
        SprayContent3.content (shortStage g {p,p+r • U,p+r • V} 2) := by
  classical
  obtain ⟨D,hD,ho,hp⟩ := mem_nhds_iff.mp hom
  let F := fun z : E × E => if z.1 ∈ D then G z else 0
  have hF (x v : E) (r : ℝ) : F (x,r • v) = r^2 • F (x,v) := by
    by_cases hx : x ∈ D
    · simp only [F,if_pos hx,hD hx v r]
    · simp only [F,if_neg hx,smul_zero]
  have hFs : ∀ᶠ x in 𝓝 p, ∀ v ≠ 0, ContDiffAt ℝ ∞ F (x,v) := by
    filter_upwards [ho.mem_nhds hp,hs] with x hx h v hv
    refine (h v hv).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (ho.mem_nhds hx)] with z hz
    exact if_pos hz
  obtain ⟨g',hsub⟩ := restrict_chart (B := fun z => (-2:ℝ) • F z) g (by
    filter_upwards [ho.mem_nhds hp] with x hx v
    simp only [F,if_pos hx])
  obtain ⟨U,hU,V,hV,hu,hv,hπ,k,hk,hS⟩ := nonquadratic_spray_lower g' hF hFs L hL ν hν
    (by simpa only [F,if_pos hp] using hn)
  exact ⟨U,hU,V,hV,hu,hv,hπ,k,hk,hS.mono fun r hr =>
    hr.trans (SprayContent3.content_mono (hsub _ 2))⟩

end
end KKM.SprayGeneralThickness
