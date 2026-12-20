import MetricGeodesicChart
import HullInterpolation

/-! Local geodesic and hull transport by a linear change of coordinates. -/

open Filter Metric Set
open scoped Topology unitInterval

namespace KKM.GaussLemma

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem metric_along_line (m : MetricConnection E) (x u v w : E) (hx : x ∈ m.domain) :
    HasDerivAt (fun t : ℝ => m.g (x + t • u) v w) (m.dg x u v w) 0 := by
  let line (t : ℝ) := x + t • u
  have hl : HasDerivAt line u 0 := by
    simpa [line] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have hm : line 0 ∈ m.domain := by simpa [line] using hx
  have hv : HasDerivAt (fun _ : ℝ => v) (0 : E) 0 := hasDerivAt_const 0 v
  have hw : HasDerivAt (fun _ : ℝ => w) (0 : E) 0 := hasDerivAt_const 0 w
  have h := m.pairing_deriv (S := Set.univ) hl.hasDerivWithinAt hm
    hv.hasDerivWithinAt hw.hasDerivWithinAt
  have hh : line 0 = x := by simp [line]
  rw [hasDerivWithinAt_univ, hh, zero_add, zero_add, ← m.compatible x hx] at h
  exact h

/-- Metric compatibility and torsion freeness give the coordinate transformation
of the connection under a constant linear isometry of the metric fields. -/
theorem MetricConnection.linear_change (m n : MetricConnection E) (F : E ≃L[ℝ] E)
    (hg : ∀ x v w, n.g x v w = m.g (F x) (F v) (F w))
    (x : E) (hn : x ∈ n.domain) (hm : F x ∈ m.domain)
    (hpos : ∀ z, m.g (F x) z z = 0 → z = 0)
    (u v : E) :
    F (n.Γ x u v) = m.Γ (F x) (F u) (F v) := by
  let B := m.g (F x)
  let d (a b : E) := F (n.Γ x a b) - m.Γ (F x) (F a) (F b)
  have hsym (a b : E) : d a b = d b a := by
    simp only [d, n.torsion_free x hn a b, m.torsion_free (F x) hm (F a) (F b)]
  have hd (a b c : E) : n.dg x a b c = m.dg (F x) (F a) (F b) (F c) := by
    have h₁ := metric_along_line n x a b c hn
    have h₂ := metric_along_line m (F x) (F a) (F b) (F c) hm
    have he : (fun t : ℝ => n.g (x + t • a) b c) =
        fun t : ℝ => m.g (F x + t • F a) (F b) (F c) := by
      funext t
      rw [hg, map_add, map_smul]
    rw [he] at h₁
    exact h₁.unique h₂
  have hsum (a b c : E) : B (d a b) (F c) + B (d a c) (F b) = 0 := by
    have h := hd a b c
    rw [n.compatible x hn, m.compatible (F x) hm, hg, hg,
      m.symmetric (F x) hm (F b) (F (n.Γ x a c)),
      m.symmetric (F x) hm (F b) (m.Γ (F x) (F a) (F c))] at h
    dsimp only [B, d]
    simp only [map_sub, ContinuousLinearMap.sub_apply]
    linarith only [h]
  have hz (w : E) : B (d u v) (F w) = 0 := by
    have h₁ := hsum u v w
    have h₂ := hsum v u w
    have h₃ := hsum w u v
    rw [hsym v u] at h₂
    rw [hsym w u, hsym w v] at h₃
    linarith only [h₁, h₂, h₃]
  exact sub_eq_zero.mp (hpos (d u v) (by simpa using hz (F.symm (d u v))))

end KKM.GaussLemma

namespace KKM.ShortGeodesicChart

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {A : E × E → E} {A' : E' × E' → E'}

private theorem endpointLinear_change (F : E ≃L[ℝ] E') :
    (F : E →L[ℝ] E').comp
        ((ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E).comp
          ((F.prod F).symm : E' × E' →L[ℝ] E × E)) =
      ContinuousLinearMap.fst ℝ E' E' + ContinuousLinearMap.snd ℝ E' E' := by
  ext z <;> simp [ContinuousLinearEquiv.prod_symm]

/-- Transport the actual short paths. The source is shrunk so the local
identity of the two accelerations applies on each entire path. -/
theorem ShortExponential.exists_linear_change_at
    (F : E ≃L[ℝ] E') {p : E} {p' : E'} (g : ShortExponential A p)
    (hFp : F p = p') (hA : ∀ᶠ x in 𝓝 p, ∀ v, F (A (x, v)) = A' (F x, F v)) :
    ∃ g' : ShortExponential A' p', ∀ z t,
      g'.path (F.prod F z) t = F.prod F (g.path z t) := by
  let S := F.prod F
  have hnear := g.stays_near {x | ∀ v, F (A (x, v)) = A' (F x, F v)} hA
  obtain ⟨U, hU, hUo, hU0⟩ := _root_.eventually_nhds_iff.mp hnear
  let src := S.symm ⁻¹' (g.source ∩ U)
  let path (z : E' × E') (t : ℝ) := S (g.path (S.symm z) t)
  have hS₀ : S.symm (p', (0 : E')) = (p, 0) := by
    simp [S,← hFp,ContinuousLinearEquiv.prod_symm]
  refine ⟨⟨src, (g.source_open.inter hUo).preimage S.symm.continuous,
    by
      change S.symm (p',0) ∈ g.source ∩ U
      rw [hS₀]
      exact ⟨g.rest_mem, hU0⟩,
    path, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro z hz
    simp only [path]
    rw [g.initial _ hz.1, S.apply_symm_apply]
  · intro z hz t ht
    have h := (S : E × E →L[ℝ] E' × E').hasFDerivAt.comp_hasDerivWithinAt t
      (g.follows (S.symm z) hz.1 t ht)
    have hh := hU (S.symm z) hz.2 t ht
    change ∀ v, F (A ((g.path (S.symm z) t).1, v)) =
      A' (F (g.path (S.symm z) t).1, F v) at hh
    change HasDerivWithinAt (path z) (S (spray A (g.path (S.symm z) t))) (Icc 0 1) t at h
    simpa only [path, spray, S, ContinuousLinearEquiv.prod_apply, hh] using h
  · exact S.continuous.comp_continuousOn (g.continuous_path.comp
      ((S.symm.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun _ hz => ⟨hz.1.1, hz.2⟩))
  · intro V hV
    have hFV : F ⁻¹' V ∈ 𝓝 p :=
      F.continuous.continuousAt.tendsto (by rwa [hFp])
    have h := (S.symm.continuous.continuousAt (x := (p', (0 : E')))).tendsto
    rw [hS₀] at h
    exact h.eventually (g.stays_near (F ⁻¹' V) hFV)
  · intro x hx t ht
    have h0 : S.symm (x, 0) = (F.symm x, 0) := by simp [S, ContinuousLinearEquiv.prod_symm]
    simp only [path]
    rw [h0, g.stationary (F.symm x) (h0 ▸ hx.1) t ht]
    simp [S]
  · have hs := S.symm.hasStrictFDerivAt (x := (p', (0 : E')))
    have hg : HasStrictFDerivAt (fun z => (g.path z 1).1)
        (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) (S.symm (p',0)) := by
      rw [hS₀]
      exact g.endpoint_strict
    have h := hg.comp (p', (0 : E')) hs
    have h' := (F.hasStrictFDerivAt (x := (g.path (S.symm (p',0)) 1).1)).comp
      (p', (0 : E')) h
    rw [show (F : E →L[ℝ] E').comp
      ((ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E).comp
        (S.symm : E' × E' →L[ℝ] E × E)) =
      ContinuousLinearMap.fst ℝ E' E' + ContinuousLinearMap.snd ℝ E' E' from endpointLinear_change F] at h'
    exact h'
  · intro z t
    change S (g.path (S.symm (S z)) t) = S (g.path z t)
    rw [S.symm_apply_apply]

theorem ShortExponential.exists_linear_change {A' : E × E → E}
    (F : E ≃L[ℝ] E) (g : ShortExponential A (0 : E))
    (hA : ∀ᶠ x in 𝓝 (0 : E), ∀ v, F (A (x, v)) = A' (F x, F v)) :
    ∃ g' : ShortExponential A' (0 : E), ∀ z t,
      g'.path (F.prod F z) t = F.prod F (g.path z t) :=
  g.exists_linear_change_at F F.map_zero hA

variable [CompleteSpace E] [CompleteSpace E']

/-- The chosen local inverses of the endpoint maps agree under the linear
change near rest, so the actual short segment maps agree there as well. -/
theorem ShortExponential.eventually_segment_linear_change_at
    (F : E ≃L[ℝ] E') {p : E} {p' : E'} (g : ShortExponential A p) (g' : ShortExponential A' p')
    (hFp : F p = p') (hp : ∀ z t, g'.path (F.prod F z) t = F.prod F (g.path z t)) :
    ∀ᶠ ab in 𝓝 (p,p),
      ab ∈ g.segmentDomain ∧ F.prod F ab ∈ g'.segmentDomain ∧
        ∀ t, g'.segment (F.prod F ab) t = F (g.segment ab t) := by
  let S := F.prod F
  have hS₀ : S (p,(0 : E)) = (p',0) := by simp [S,hFp]
  have hSp : S (p,p) = (p',p') := by simp [S,hFp]
  have hrest : g.endpointChart.symm (p,p) = (p,0) := by
    have h := g.endpointChart.left_inv g.endpointChart_rest_mem
    rwa [g.endpointChart_apply, g.endpoint_at_rest] at h
  have hcont : ContinuousAt (fun ab : E × E => S (g.endpointChart.symm ab)) (p,p) :=
    S.continuous.continuousAt.comp (g.endpointChart.continuousAt_symm g.endpointChart_base_mem)
  have he₁ := hcont.tendsto
  rw [show S (g.endpointChart.symm (p,p)) = (p',0) by rw [hrest, hS₀]] at he₁
  have he₂ := S.continuous.continuousAt.tendsto (x := (p,p))
  rw [hSp] at he₂
  filter_upwards [g.segmentDomain_open.mem_nhds g.segmentDomain_base,
    he₂.eventually (g'.segmentDomain_open.mem_nhds g'.segmentDomain_base),
    he₁.eventually (g'.endpointChart.open_source.mem_nhds g'.endpointChart_rest_mem)]
    with ab hab hab' hin
  refine ⟨hab, hab', fun t => ?_⟩
  have hmap : g'.endpointChart (S (g.endpointChart.symm ab)) = S ab := by
    rw [g'.endpointChart_apply, ShortExponential.endpoint, hp]
    change S ((g.endpointChart.symm ab).1, (g.path (g.endpointChart.symm ab) 1).1) = S ab
    change S (g.endpointChart (g.endpointChart.symm ab)) = S ab
    rw [g.endpointChart.right_inv hab.1.1]
  have hinv : g'.endpointChart.symm (S ab) = S (g.endpointChart.symm ab) := by
    rw [← hmap, g'.endpointChart.left_inv hin]
  change (g'.path (g'.endpointChart.symm (S ab)) t).1 = _
  rw [hinv, hp]
  rfl

theorem ShortExponential.eventually_segment_linear_change {A' : E × E → E}
    (F : E ≃L[ℝ] E) (g : ShortExponential A (0 : E)) (g' : ShortExponential A' (0 : E))
    (hp : ∀ z t, g'.path (F.prod F z) t = F.prod F (g.path z t)) :
    ∀ᶠ ab in 𝓝 ((0 : E), (0 : E)),
      ab ∈ g.segmentDomain ∧ F.prod F ab ∈ g'.segmentDomain ∧
        ∀ t, g'.segment (F.prod F ab) t = F (g.segment ab t) :=
  g.eventually_segment_linear_change_at F g' F.map_zero hp

end KKM.ShortGeodesicChart

namespace KKM.HullInterpolation

open ShortGeodesicChart

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {A : E × E → E} {A' : E' × E' → E'}

/-- Local agreement on the points of a short hull suffices to identify
the transported ordinary hull. -/
theorem shortHull_image_of_segment_map (F : E → E') {p : E} {p' : E'}
    (g : ShortExponential A p) (g' : ShortExponential A' p') (G : Set E)
    (hs : ∀ a ∈ shortHull g G, ∀ b ∈ shortHull g G,
      (a, b) ∈ g.segmentDomain ∧ (F a, F b) ∈ g'.segmentDomain ∧
        ∀ t ∈ Icc 0 (1 : ℝ), g'.segment (F a, F b) t = F (g.segment (a, b) t)) :
    F '' shortHull g G = shortHull g' (F '' G) := by
  classical
  let J := shortHull g G
  let J' := shortHull g' (F '' G)
  let I₀ (a b : E) (t : I) := if (a, b) ∈ g.segmentDomain then g.segment (a, b) t else a
  let I₁ (a b : E') (t : I) := if (a, b) ∈ g'.segmentDomain then g'.segment (a, b) t else a
  change F '' J = J'
  apply Subset.antisymm
  · have h : J ⊆ J ∩ F ⁻¹' J' :=
      HullStageDescent.hull_minimal I₀ G
        (fun a ha => ⟨subset_shortHull g G ha, subset_shortHull g' _ ⟨a, ha, rfl⟩⟩) (by
        intro a ha b hb t
        obtain ⟨hab, hab', hEq⟩ := hs a ha.1 b hb.1
        change I₀ a b t ∈ J ∧ F (I₀ a b t) ∈ J'
        rw [show I₀ a b t = g.segment (a, b) t by simp [I₀, hab]]
        exact ⟨shortHull_segmentClosed g G (a, b) hab ha.1 hb.1 t t.2,
          (hEq t t.2) ▸ shortHull_segmentClosed g' (F '' G) (F a, F b) hab' ha.2 hb.2 t t.2⟩)
    rintro _ ⟨a, ha, rfl⟩
    exact (h ha).2
  · exact HullStageDescent.hull_minimal I₁ (F '' G)
      (image_mono (subset_shortHull g G)) (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ t
      obtain ⟨hab, hab', hEq⟩ := hs a ha b hb
      refine ⟨g.segment (a, b) t, shortHull_segmentClosed g G (a, b) hab ha hb t t.2, ?_⟩
      simpa [I₁, hab'] using (hEq t t.2).symm)

/-- The linear-coordinate specialization of the segment transport theorem. -/
theorem shortHull_image_of_segments (F : E ≃L[ℝ] E')
    (g : ShortExponential A (0 : E)) (g' : ShortExponential A' (0 : E')) (G : Set E)
    (hs : ∀ a ∈ shortHull g G, ∀ b ∈ shortHull g G,
      (a, b) ∈ g.segmentDomain ∧ (F a, F b) ∈ g'.segmentDomain ∧
        ∀ t ∈ Icc 0 (1 : ℝ), g'.segment (F a, F b) t = F (g.segment (a, b) t)) :
    F '' shortHull g G = shortHull g' (F '' G) :=
  shortHull_image_of_segment_map F g g' G hs

end KKM.HullInterpolation
