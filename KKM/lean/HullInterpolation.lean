import HullContactGeometry
import AffineSubchord
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.NormedSpace.OperatorNorm.Prod

/-! The derivative of successive short geodesic interpolations. -/

open Filter Set
open scoped Topology BigOperators unitInterval

namespace KKM.HullInterpolation

open ShortGeodesicChart VariationalFlow AffineSubchord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem endpointPair_contDiffAt {A : E × E → E} {p : E}
    (g : ShortExponential A p) (hV : ContDiffAt ℝ 2 (spray A) (p, 0)) :
    ContDiffAt ℝ 1 g.endpointPair (p, 0) := by
  obtain ⟨U, hUo, hU₀, _, _, J, hJ, hJc⟩ := shortExponential_differentiable g hV
  let fst := ContinuousLinearMap.fst ℝ E E
  let B (z : E × E) := fst.prod (fst.comp (J z 1))
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hB (z : E × E) (hz : z ∈ U) : HasFDerivAt g.endpointPair (B z) z :=
    fst.hasFDerivAt.prodMk (fst.hasFDerivAt.comp z (((hJ z hz).2 1 h1).2))
  have hBc : ContinuousOn B U :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn
      (continuousOn_const.prodMk (continuousOn_const.clm_comp (hJc 1 h1)))
  apply ContDiffOn.contDiffAt _ (hUo.mem_nhds hU₀)
  refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hUo).mpr ⟨?_, by simp, ?_⟩
  · exact fun z hz => (hB z hz).differentiableAt.differentiableWithinAt
  · exact contDiffOn_zero.mpr (hBc.congr fun z hz => (hB z hz).fderiv)

/-- The endpoint-pair inverse is continuously differentiable near the base pair. -/
theorem endpointInverse_contDiffAt {A : E × E → E} {p : E}
    (g : ShortExponential A p) (hV : ContDiffAt ℝ 2 (spray A) (p, 0)) :
    ContDiffAt ℝ 1 g.endpointChart.symm (p, p) := by
  have h := (endpointPair_contDiffAt g hV).to_localInverse
    g.endpointPair_strict.hasFDerivAt le_rfl
  have hp : g.endpointPair (p, 0) = (p, p) := by simp [ShortExponential.endpointPair, g.endpoint_at_rest]
  rw [hp] at h
  exact h

/-- The interpolation extended across time zero by scaling the initial velocity. -/
noncomputable def radialStep {A : E × E → E} {p : E} (g : ShortExponential A p)
    (y : E) (z : E × ℝ) : E :=
  g.endpoint (z.1, z.2 • (g.endpointChart.symm (z.1, y)).2)

/-- For nearby endpoint pairs the extension agrees with the original segment
on the whole unit interval. -/
theorem eventually_radialStep_eq_segment {A : E × E → E} {p : E}
    (g : ShortExponential A p) (hV : ContDiffAt ℝ 2 (spray A) (p, 0))
    (hquad : ∀ x v : E, ∀ s : ℝ, A (x, s • v) = s ^ 2 • A (x, v)) :
    ∀ᶠ ab in 𝓝 (p, p), ab ∈ g.segmentDomain ∧
      ∀ t ∈ Icc 0 (1 : ℝ), radialStep g ab.2 (ab.1, t) = g.segment ab t := by
  have hx := g.endpointChart.left_inv g.endpointChart_rest_mem
  rw [g.endpointChart_apply, g.endpoint_at_rest] at hx
  have hi : Tendsto g.endpointChart.symm (𝓝 (p, p)) (𝓝 (p, (0 : E))) := by
    have h := (g.endpointChart.continuousOn_symm _ g.endpointChart_base_mem).continuousAt
      (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)
    exact hx ▸ h.tendsto
  have hL := (hV.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).exists_lipschitzOnWith
  filter_upwards [g.segmentDomain_open.mem_nhds g.segmentDomain_base,
    hi.eventually (short_geodesic_affine_data g hquad hL)] with ab hab hdata
  refine ⟨hab, ?_⟩
  intro t ht
  let z := g.endpointChart.symm ab
  have hd := (hdata.2 0 ⟨le_rfl, zero_le_one⟩ t ht).2.2
    (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  simpa [affinePhase, radialStep, ShortExponential.endpoint, ShortExponential.segment,
    g.initial _ hab.1.2, g.inverse_initial_position hab.1.1] using congrArg Prod.fst hd

/-- At time zero an interpolation retains the base variation and adds the
time variation times the initial velocity toward the chosen endpoint. -/
theorem eventually_radialStep_strict {A : E × E → E} {p : E}
    (g : ShortExponential A p) (hV : ContDiffAt ℝ 2 (spray A) (p, 0)) :
    ∀ᶠ y in 𝓝 p, radialStep g y (p, 0) = p ∧
      HasStrictFDerivAt (radialStep g y)
        (ContinuousLinearMap.fst ℝ E ℝ +
          (ContinuousLinearMap.snd ℝ E ℝ).smulRight (g.endpointChart.symm (p, y)).2) (p, 0) := by
  have hpair : Continuous (fun y : E => (p, y)) := continuous_const.prodMk continuous_id
  have hl := (endpointInverse_contDiffAt g hV).eventually (by norm_num)
  filter_upwards [hpair.continuousAt.tendsto.eventually hl] with y hy
  let v := (g.endpointChart.symm (p, y)).2
  have ha : HasStrictFDerivAt (fun z : E × ℝ => (z.1, y))
      ((ContinuousLinearMap.fst ℝ E ℝ).prod (0 : E × ℝ →L[ℝ] E)) (p, 0) :=
    (ContinuousLinearMap.fst ℝ E ℝ).hasStrictFDerivAt.prodMk (hasStrictFDerivAt_const y _)
  have hb := (ContinuousLinearMap.snd ℝ E E).hasStrictFDerivAt.comp (p, (0 : ℝ))
    ((hy.hasStrictFDerivAt le_rfl).comp (p, (0 : ℝ)) ha)
  have hs := (ContinuousLinearMap.snd ℝ E ℝ).hasStrictFDerivAt.smul hb
  have hs' : HasStrictFDerivAt (fun z : E × ℝ => z.2 • (g.endpointChart.symm (z.1, y)).2)
      ((ContinuousLinearMap.snd ℝ E ℝ).smulRight v) (p, 0) := by
    simpa [v] using hs
  have harg := (ContinuousLinearMap.fst ℝ E ℝ).hasStrictFDerivAt.prodMk hs'
  have hbase : radialStep g y (p, 0) = p := by
    simpa only [radialStep, zero_smul] using g.endpoint_at_rest
  refine ⟨hbase, ?_⟩
  have he : HasStrictFDerivAt g.endpoint
      (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)
        (p, (0 : ℝ) • v) := by simpa only [zero_smul] using g.endpoint_strict
  have h := he.comp (p, (0 : ℝ)) harg
  exact h

/-- Earlier interpolations are evaluated first, starting at the base point. -/
noncomputable def iterate {A : E × E → E} {p : E} {n : ℕ}
    (g : ShortExponential A p) (y : Fin n → E) (t : Fin n → ℝ) : List (Fin n) → E
  | [] => p
  | i :: is => radialStep g (y i) (iterate g y t is, t i)

/-- Apply the segment from the current point toward each of the targets
in order, with one independent time parameter for each segment. -/
noncomputable def interpolate {A : E × E → E} {p : E} {n : ℕ}
    (g : ShortExponential A p) (y : Fin n → E) (t : Fin n → ℝ) : E :=
  iterate g y t (List.finRange n).reverse

private theorem iterate_strict {A : E × E → E} {p : E} {n : ℕ}
    (g : ShortExponential A p) (y : Fin n → E)
    (hy : ∀ i, radialStep g (y i) (p, 0) = p ∧ HasStrictFDerivAt (radialStep g (y i))
      (ContinuousLinearMap.fst ℝ E ℝ + (ContinuousLinearMap.snd ℝ E ℝ).smulRight
        (g.endpointChart.symm (p, y i)).2) (p, 0))
    (l : List (Fin n)) :
    let v := fun i => (g.endpointChart.symm (p, y i)).2
    (iterate g y 0 l = p) ∧ HasStrictFDerivAt (fun t => iterate g y t l)
      ((l.map fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).smulRight
        (v i)).sum) 0 := by
  induction l with
  | nil => exact ⟨rfl, hasStrictFDerivAt_const p 0⟩
  | cons i l ih =>
    obtain ⟨h₀, hd⟩ := ih
    let v := (g.endpointChart.symm (p, y i)).2
    let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
    have harg := hd.prodMk P.hasStrictFDerivAt
    have ha : (iterate g y 0 l, P 0) = (p, (0 : ℝ)) := by rw [h₀, map_zero]
    refine ⟨by simpa only [iterate, h₀, Pi.zero_apply] using (hy i).1, ?_⟩
    have hs := (hy i).2
    rw [← ha] at hs
    have h := hs.comp 0 harg
    convert h using 1
    ext t
    simp [P, add_comm]

/-- The strict derivative has the initial logarithmic velocities as its
columns. The identity base derivative makes all preceding columns persist. -/
theorem interpolate_strict {A : E × E → E} {p : E} {n : ℕ}
    (g : ShortExponential A p) (hV : ContDiffAt ℝ 2 (spray A) (p, 0)) :
    ∃ U : Set E, IsOpen U ∧ p ∈ U ∧ ∀ y : Fin n → E, (∀ i, y i ∈ U) →
      interpolate g y 0 = p ∧ HasStrictFDerivAt (interpolate g y)
        (∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).smulRight
          (g.endpointChart.symm (p, y i)).2) 0 := by
  obtain ⟨U, hU, hUo, hp⟩ := eventually_nhds_iff.mp (eventually_radialStep_strict g hV)
  refine ⟨U, hUo, hp, fun y hy => ?_⟩
  have h := iterate_strict g y (fun i => hU _ (hy i)) (List.finRange n).reverse
  simpa only [interpolate, List.map_reverse, List.sum_reverse, ← List.ofFn_eq_map, List.sum_ofFn] using h

open TangentChord

/-- Full cone span gives spanning logarithms from any neighborhood of the base.
Each one-sided velocity is a limit of scaled logarithms of points in the set. -/
theorem span_nearby_logs [FiniteDimensional ℝ E] {A : E × E → E} {p : E}
    (g : ShortExponential A p) {Q U : Set E} (hU : U ∈ 𝓝 p)
    (hspan : Submodule.span ℝ (tangentCone Q p) = ⊤) :
    Submodule.span ℝ ((fun y => (g.endpointChart.symm (p, y)).2) '' (Q ∩ U)) = ⊤ := by
  let log := fun y => (g.endpointChart.symm (p, y)).2
  let S := Submodule.span ℝ (log '' (Q ∩ U))
  have hp : log p = 0 := by
    have h := g.endpointChart.left_inv g.endpointChart_rest_mem
    rw [g.endpointChart_apply, g.endpoint_at_rest] at h
    exact congrArg Prod.snd h
  have hK : tangentCone Q p ⊆ (S : Set E) := by
    apply closure_minimal _ S.closed_of_finiteDimensional
    rintro v ⟨f, hf0, hf, hfQ⟩
    have hd : HasDerivAt (fun t => log (f t)) v 0 := by
      simpa only [ContinuousLinearMap.id_apply] using
        g.inverse_velocity_deriv.hasFDerivAt.comp_hasDerivAt_of_eq 0 hf hf0.symm
    have ht : Tendsto (fun t => t⁻¹ • log (f t)) (𝓝[>] 0) (𝓝 v) := by
      simpa only [slope_def_field, hf0, hp, sub_zero, zero_add] using hd.tendsto_slope_zero_right
    apply S.closed_of_finiteDimensional.mem_of_tendsto ht
    have hc : Tendsto f (𝓝 0) (𝓝 p) := by simpa only [hf0] using hf.continuousAt.tendsto
    have hu : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ U :=
      (hc.eventually hU).filter_mono nhdsWithin_le_nhds
    filter_upwards [hfQ, hu] with t htq htu
    exact S.smul_mem _ (Submodule.subset_span ⟨f t, ⟨htq, htu⟩, rfl⟩)
  exact top_unique (hspan ▸ Submodule.span_le.mpr hK)

set_option maxHeartbeats 700000 in
/-- Full tangent-cone span forces interior in any set closed under the local
geodesics. The interpolation uses only finite iterations inside the chart. -/
theorem interior_of_short_segment_span [FiniteDimensional ℝ E] {A : E × E → E} {p : E}
    (g : ShortExponential A p) (hV : ContDiffAt ℝ 2 (spray A) (p, 0))
    (hquad : ∀ x v : E, ∀ s : ℝ, A (x, s • v) = s ^ 2 • A (x, v))
    {Q : Set E} (hpQ : p ∈ Q)
    (hseg : ∀ ab ∈ g.segmentDomain, ab.1 ∈ Q → ab.2 ∈ Q →
      ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Q)
    (hspan : Submodule.span ℝ (tangentCone Q p) = ⊤) :
    (interior Q).Nonempty := by
  classical
  let n := Module.finrank ℝ E
  let log := fun y => (g.endpointChart.symm (p, y)).2
  obtain ⟨V, hVrad, hVo, hVp⟩ := eventually_nhds_iff.mp (eventually_radialStep_eq_segment g hV hquad)
  let U₀ := (fun y : E => (p, y)) ⁻¹' V
  have hU₀ : IsOpen U₀ := hVo.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨W, hW, hWo, hWp⟩ := eventually_nhds_iff.mp (eventually_radialStep_strict g hV)
  let U := U₀ ∩ W
  have hU : U ∈ 𝓝 p := (hU₀.inter hWo).mem_nhds ⟨hVp, hWp⟩
  have htop : ⊤ ≤ Submodule.span ℝ (log '' (Q ∩ U)) := by
    rw [span_nearby_logs g hU hspan]
  let b₀ := Basis.ofSpan htop
  letI := FiniteDimensional.fintypeBasisIndex b₀
  let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b₀).symm
  let b : Basis (Fin n) ℝ E := b₀.reindex e
  have hb (i : Fin n) : b i ∈ log '' (Q ∩ U) :=
    Basis.ofSpan_subset htop ⟨e.symm i, (Basis.reindex_apply b₀ e i).symm⟩
  choose y hy he using hb
  have hyD (i : Fin n) := hW _ (hy i).2.2
  have hrad (i : Fin n) : (p, y i) ∈ V := (hy i).2.1
  have hmem (l : List (Fin n)) :
      ∀ᶠ t : Fin n → ℝ in 𝓝 0, (∀ i, t i ∈ Ioo (0 : ℝ) 1) → iterate g y t l ∈ Q := by
    induction l with
    | nil => exact .of_forall fun _ _ => hpQ
    | cons i l ih =>
      obtain ⟨hz, hd⟩ := iterate_strict g y hyD l
      have hc : Tendsto (fun t => (iterate g y t l, y i)) (𝓝 0) (𝓝 (p, y i)) := by
        simpa only [hz] using hd.continuousAt.tendsto.prodMk_nhds (tendsto_const_nhds (x := y i))
      filter_upwards [ih, hc.eventually (hVo.mem_nhds (hrad i))] with t ht htV hpos
      obtain ⟨hdom, hsame⟩ := hVrad _ htV
      have htime := Ioo_subset_Icc_self (hpos i)
      rw [iterate, hsame _ htime]
      exact hseg _ hdom (ht hpos) (hy i).1 _ htime
  have hD := (iterate_strict g y hyD (List.finRange n).reverse).2
  have hsum : (((List.finRange n).reverse.map fun i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).smulRight
        (log (y i))).sum) = (b.equivFunL.symm : (Fin n → ℝ) →L[ℝ] E) := by
    rw [List.map_reverse, List.sum_reverse, ← List.ofFn_eq_map, List.sum_ofFn]
    ext t
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, he]
    change (∑ i, t i • b i) = b.equivFun.symm t
    exact (b.equivFun_symm_apply t).symm
  exact HullContactGeometry.interior_nonempty_of_local_positive_interpolation
    (hsum ▸ hD) (hmem (List.finRange n).reverse)

/-- Generate the finite-stage hull using only segments in the chart domain.
An endpoint pair outside the domain adds no point. -/
noncomputable def shortHull {A : E × E → E} {p : E} (g : ShortExponential A p)
    (generators : Set E) : Set E := by
  classical
  exact HullStageDescent.hull
    (fun x y t => if (x, y) ∈ g.segmentDomain then g.segment (x, y) t else x) generators

theorem subset_shortHull {A : E × E → E} {p : E} (g : ShortExponential A p)
    (generators : Set E) : generators ⊆ shortHull g generators := by
  intro x hx
  exact mem_iUnion.mpr ⟨0, hx⟩

theorem shortHull_segmentClosed {A : E × E → E} {p : E} (g : ShortExponential A p)
    (generators : Set E) : ∀ ab ∈ g.segmentDomain, ab.1 ∈ shortHull g generators →
      ab.2 ∈ shortHull g generators → ∀ t ∈ Icc 0 (1 : ℝ),
        g.segment ab t ∈ shortHull g generators := by
  classical
  intro ab hab hx hy t ht
  have h := HullStageDescent.hull_segmentClosed
    (fun x y s : _ => if (x, y) ∈ g.segmentDomain then g.segment (x, y) s else x)
      generators ab.1 hx ab.2 hy (⟨t, ht⟩ : I)
  simpa only [hab, if_pos] using h

end KKM.HullInterpolation


#print axioms KKM.HullInterpolation.interpolate_strict
#print axioms KKM.HullInterpolation.span_nearby_logs
#print axioms KKM.HullInterpolation.interior_of_short_segment_span
