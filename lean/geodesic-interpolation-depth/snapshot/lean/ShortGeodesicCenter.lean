import ShortGeodesicChange
import ParallelJacobi

/-! Translation of the chart base point to the origin. -/

open Filter Set
open scoped Topology

namespace KKM.ShortGeodesicChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : E × E → E} {p : E}

/-- The same short geodesics, with their position coordinates centered at p. -/
noncomputable def ShortExponential.center (g : ShortExponential A p) :
    ShortExponential (fun z => A (z.1 + p, z.2)) (0 : E) := by
  let sh : E × E → E × E := fun z => z + (p, 0)
  let path : (E × E) → ℝ → E × E := fun z t => g.path (sh z) t - (p, 0)
  have hsh : Continuous sh := continuous_id.add continuous_const
  have hrest : sh (0, 0) = (p, 0) := by simp [sh]
  refine ⟨sh ⁻¹' g.source, g.source_open.preimage hsh, by change sh (0, 0) ∈ g.source; rw [hrest]; exact g.rest_mem, path,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [show path z 0 = g.path (sh z) 0 - (p, 0) from rfl, g.initial _ hz]
    exact add_sub_cancel_right _ _
  · intro z hz t ht
    have h := (g.follows (sh z) hz t ht).sub_const (p, (0 : E))
    have he : spray (fun w : E × E => A (w.1 + p, w.2)) (path z t) =
        spray A (g.path (sh z) t) := by
      simp [spray, path, sub_add_cancel]
    exact he ▸ h
  · let f : (E × E) × ℝ → (E × E) × ℝ := fun w => (sh w.1, w.2)
    have hf : Continuous f := (hsh.comp continuous_fst).prodMk continuous_snd
    have hc := g.continuous_path.comp hf.continuousOn
      (show MapsTo f ((sh ⁻¹' g.source) ×ˢ Icc 0 1) (g.source ×ˢ Icc 0 1) from
        fun _ hw => ⟨hw.1, hw.2⟩)
    exact hc.sub continuousOn_const
  · intro U hU
    have hU' : (fun x : E => x - p) ⁻¹' U ∈ 𝓝 p :=
      (continuous_id.sub (continuous_const : Continuous (fun _ : E => p))).continuousAt.tendsto (by simpa only [id_eq, sub_self] using hU)
    have h := hsh.continuousAt (x := ((0 : E), (0 : E))) |>.tendsto
    rw [hrest] at h
    exact h.eventually (g.stays_near _ hU')
  · intro x hx t ht
    have hh : sh (x, 0) = (x + p, 0) := by simp [sh]
    change g.path (sh (x, 0)) t - (p, 0) = (x, 0)
    rw [hh, g.stationary _ (hh ▸ hx) t ht]
    simp
  · have h := g.endpoint_strict
    rw [← hrest] at h
    have hs : HasStrictFDerivAt sh (ContinuousLinearMap.id ℝ (E × E)) (0, 0) :=
      (hasStrictFDerivAt_id (0, 0)).add_const (p, 0)
    have h' := (h.comp (0, 0) hs).sub_const p
    simpa only [ContinuousLinearMap.comp_id] using h'

theorem ShortExponential.center_path (g : ShortExponential A p) (z : E × E) (t : ℝ) :
    g.center.path z t = g.path (z + (p, 0)) t - (p, 0) := rfl

theorem ShortExponential.center_endpoint (g : ShortExponential A p) (z : E × E) :
    g.center.endpoint z = g.endpoint (z + (p, 0)) - p := rfl

theorem ShortExponential.center_radial_endpoint (g : ShortExponential A p) (u : E) :
    g.center.endpoint (0, u) + p = g.endpoint (p, u) := by
  rw [g.center_endpoint, sub_add_cancel]
  simp only [Prod.mk_add_mk, zero_add, add_zero]

variable [CompleteSpace E]

/-- The chosen endpoint inverses agree locally under the translation. -/
theorem ShortExponential.eventually_center_segments (g : ShortExponential A p) :
    ∀ᶠ ab : E × E in 𝓝 ((0 : E), (0 : E)),
      let ab' := ab + (p, p)
      let z := g.center.endpointChart.symm ab
      ab ∈ g.center.segmentDomain ∧ ab' ∈ g.segmentDomain ∧
        g.endpointChart.symm ab' = z + (p, 0) ∧
        ∀ t, g.segment ab' t = g.center.segment ab t + p := by
  let sh : E × E → E × E := fun z => z + (p, 0)
  let sh' : E × E → E × E := fun ab => ab + (p, p)
  have hz0 := g.center.endpointChart.left_inv g.center.endpointChart_rest_mem
  rw [g.center.endpointChart_apply, g.center.endpoint_at_rest] at hz0
  change g.center.endpointChart.symm (0, 0) = (0, 0) at hz0
  have hs : Tendsto (fun ab => sh (g.center.endpointChart.symm ab))
      (𝓝 ((0 : E), (0 : E))) (𝓝 (p, (0 : E))) := by
    have h := ((continuous_id.add continuous_const : Continuous sh).continuousAt.comp
      (g.center.endpointChart.continuousAt_symm g.center.endpointChart_base_mem)).tendsto
    simpa only [Function.comp_def, id_eq, hz0, sh, Prod.mk_add_mk, zero_add] using h
  have hsh : Tendsto sh' (𝓝 ((0 : E), (0 : E))) (𝓝 (p,p)) := by
    simpa only [sh', id_eq, Prod.mk_add_mk, zero_add] using
      ((continuous_id.add (continuous_const : Continuous (fun _ : E × E => (p,p)))).continuousAt
        (x := ((0 : E), (0 : E)))).tendsto
  filter_upwards [g.center.segmentDomain_open.mem_nhds g.center.segmentDomain_base,
    hsh.eventually (g.segmentDomain_open.mem_nhds g.segmentDomain_base),
    hs.eventually (g.endpointChart.open_source.mem_nhds g.endpointChart_rest_mem)]
    with ab hab hab' hs'
  let z := g.center.endpointChart.symm ab
  have hmap : g.endpointChart (sh z) = sh' ab := by
    have h := g.center.endpointChart.right_inv hab.1.1
    rw [g.center.endpointChart_apply, g.center_endpoint] at h
    change (z.1, g.endpoint (z + (p, 0)) - p) = ab at h
    rw [← h, g.endpointChart_apply]
    simp [sh, sh']
  have hinv : g.endpointChart.symm (sh' ab) = sh z := by
    rw [← hmap, g.endpointChart.left_inv hs']
  refine ⟨hab, hab', hinv, ?_⟩
  intro t
  change (g.path (g.endpointChart.symm (sh' ab)) t).1 = (g.center.path z t).1 + p
  rw [hinv, g.center_path]
  change (g.path (z + (p, 0)) t).1 = (g.path (z + (p, 0)) t).1 - p + p
  rw [sub_add_cancel]

omit [CompleteSpace E] in
private theorem fderiv_at_center {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : E → B} (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ (fun x => f (x + p)) 0 = fderiv ℝ f p := by
  let τ : E → E := fun x => x + p
  have hτ : τ 0 = p := zero_add p
  have hs : HasFDerivAt τ (ContinuousLinearMap.id ℝ E) 0 :=
    (hasFDerivAt_id (𝕜 := ℝ) (0 : E)).add_const p
  have hh : DifferentiableAt ℝ f (τ 0) := hτ.symm ▸ hf
  change fderiv ℝ (f ∘ τ) 0 = _
  rw [fderiv_comp (0 : E) hh hs.differentiableAt, hτ, hs.fderiv, ContinuousLinearMap.comp_id]

omit [CompleteSpace E] in
theorem ShortExponential.center_christoffel_curvature
    {Γ : E → E →L[ℝ] E →L[ℝ] E} (hΓ : ContDiffAt ℝ 1 Γ p) (u : E) :
    ParallelJacobi.curvatureOperator (fun x => Γ (x + p)) 0 u =
      ParallelJacobi.curvatureOperator Γ p u := by
  have hd := fderiv_at_center (E := E) (B := E →L[ℝ] E →L[ℝ] E) (p := p) (f := Γ)
    (hΓ.differentiableAt (by norm_num))
  simp only [ParallelJacobi.curvatureOperator, zero_add, hd]

end KKM.ShortGeodesicChart

namespace KKM.TangentChord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Translating the coordinate origin preserves the set of tangent velocities. -/
theorem tangentCone_translate (Q : Set E) (x p : E) :
    tangentCone ((fun z => z + p) '' Q) (x + p) = tangentCone Q x := by
  have h : arcVelocities ((fun z => z + p) '' Q) (x + p) = arcVelocities Q x := by
    ext v
    constructor
    · rintro ⟨f, h0, hd, hQ⟩
      refine ⟨fun t => f t - p, by dsimp only; rw [h0, add_sub_cancel_right], hd.sub_const p, ?_⟩
      filter_upwards [hQ] with t ht
      obtain ⟨z, hz, he⟩ := ht
      rwa [← he, add_sub_cancel_right]
    · rintro ⟨f, h0, hd, hQ⟩
      exact ⟨fun t => f t + p, by dsimp only; rw [h0], hd.add_const p,
        hQ.mono fun _ h => mem_image_of_mem _ h⟩
  rw [tangentCone, tangentCone, h]

end KKM.TangentChord
