import VariationalFlow
import Mathlib.Analysis.NormedSpace.OperatorNorm.Prod

/-! The two-point boundary problem for the linearized geodesic spray. -/

open Filter Set
open scoped Topology NNReal

namespace KKM.EndpointJacobi

open KKM.ShortGeodesicChart KKM.ShortGeodesicChart.ShortExponential KKM.GaussLemma KKM.VariationalFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A coordinate Jacobi field and its ordinary velocity variation, in
the first-order form of the linearized geodesic equation. -/
def IsPhaseJacobi {A : E × E → E} {p : E} (g : ShortExponential A p)
    (z : E × E) (Y : ℝ → E × E) : Prop :=
  ∀ t ∈ Icc 0 (1 : ℝ), HasDerivWithinAt Y
    (fderiv ℝ (spray A) (g.path z t) (Y t)) (Icc 0 1) t

private theorem phase_unique {A : E × E → E} {p : E} (g : ShortExponential A p)
    {z : E × E} {K : ℝ≥0}
    (hK : ∀ t ∈ Icc 0 (1 : ℝ), ‖fderiv ℝ (spray A) (g.path z t)‖ ≤ K)
    {Y W : ℝ → E × E} (hY : IsPhaseJacobi g z Y) (hW : IsPhaseJacobi g z W)
    (heq : Y 0 = W 0) : EqOn Y W (Icc 0 1) := by
  exact ODE_solution_unique_of_mem_Icc_right
    (v := fun t => fderiv ℝ (spray A) (g.path z t)) (s := fun _ => univ)
    (K := K) (fun t ht => (fderiv ℝ (spray A) (g.path z t)).lipschitz
      |>.weaken (hK t (Ico_subset_Icc_self ht)) |>.lipschitzOnWith)
    (fun t ht => (hY t ht).continuousWithinAt)
    (fun t ht => (hY t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun _ _ => mem_univ _)
    (fun t ht => (hW t ht).continuousWithinAt)
    (fun t ht => (hW t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun _ _ => mem_univ _) heq

private theorem apply_variation {A : E × E → E} {p : E} (g : ShortExponential A p)
    {z : E × E} {J : ℝ → (E × E) →L[ℝ] (E × E)}
    (hJ : ∀ t ∈ Icc 0 (1 : ℝ), HasDerivWithinAt J
      ((fderiv ℝ (spray A) (g.path z t)).comp (J t)) (Icc 0 1) t)
    (v : E × E) : IsPhaseJacobi g z (fun t => J t v) :=
  fun t ht => (ContinuousLinearMap.apply ℝ (E × E) v).hasFDerivAt.comp_hasDerivWithinAt t (hJ t ht)

private theorem solve_boundary {A : E × E → E} {p : E} (g : ShortExponential A p)
    {z : E × E} {J : ℝ → (E × E) →L[ℝ] (E × E)}
    (hJ0 : J 0 = ContinuousLinearMap.id ℝ (E × E))
    (hJ : ∀ t ∈ Icc 0 (1 : ℝ), HasDerivWithinAt J
      ((fderiv ℝ (spray A) (g.path z t)).comp (J t)) (Icc 0 1) t)
    {K : ℝ≥0} (hK : ∀ t ∈ Icc 0 (1 : ℝ), ‖fderiv ℝ (spray A) (g.path z t)‖ ≤ K)
    (L : (E × E) ≃L[ℝ] (E × E)) (hL : ∀ v, L v = (v.1, (J 1 v).1))
    (u : E × E) :
    let Y := fun t => J t (L.symm u)
    IsPhaseJacobi g z Y ∧ (Y 0).1 = u.1 ∧ (Y 1).1 = u.2 ∧
      ∀ W, IsPhaseJacobi g z W → (W 0).1 = u.1 → (W 1).1 = u.2 →
        EqOn W Y (Icc 0 1) := by
  dsimp
  have hJsol (v : E × E) := apply_variation g hJ v
  have h₀ (v : E × E) : J 0 v = v := by simp [hJ0]
  have hpair := hL (L.symm u)
  rw [L.apply_symm_apply] at hpair
  refine ⟨hJsol _, by rw [h₀]; exact (congrArg Prod.fst hpair).symm,
    (congrArg Prod.snd hpair).symm, ?_⟩
  intro W hW hW0 hW1
  have hmatch := phase_unique g hK hW (hJsol (W 0)) (h₀ _).symm
  have hseed : W 0 = L.symm u := by
    apply L.injective
    have hh : W 1 = J 1 (W 0) := hmatch (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
    rw [L.apply_symm_apply, hL, ← hh, hW0, hW1]
  simpa only [hseed] using hmatch

set_option maxHeartbeats 700000 in
/-- Endpoint variation for a differentiable phase field with locally
Lipschitz derivative at rest. -/
theorem endpoint_variation_of_lipschitz [CompleteSpace E] {A : E × E → E} {p : E}
    (g : ShortExponential A p)
    (hLipD : ∃ L : ℝ≥0, ∃ S ∈ 𝓝 (p, (0 : E)), LipschitzOnWith L (fderiv ℝ (spray A)) S)
    (hLipV : ∃ K : ℝ≥0, ∃ S ∈ 𝓝 (p, (0 : E)), LipschitzOnWith K (spray A) S)
    (hdiff : ∀ᶠ z in 𝓝 (p, (0 : E)), DifferentiableAt ℝ (spray A) z) :
    ∃ W : Set (E × E), IsOpen W ∧ (p, p) ∈ W ∧ W ⊆ g.segmentDomain ∧
      ∀ ab ∈ W, ∃ D : ℝ → (E × E) →L[ℝ] (E × E),
        (∀ t ∈ Icc 0 (1 : ℝ), HasFDerivAt (fun z => g.path (g.endpointChart.symm z) t) (D t) ab) ∧
        ∀ u : E × E,
          let Y := fun t => D t u
          IsPhaseJacobi g (g.endpointChart.symm ab) Y ∧ (Y 0).1 = u.1 ∧ (Y 1).1 = u.2 ∧
            ∀ Z, IsPhaseJacobi g (g.endpointChart.symm ab) Z →
              (Z 0).1 = u.1 → (Z 1).1 = u.2 → EqOn Z Y (Icc 0 1) := by
  obtain ⟨U, hUo, hU₀, _hUs, _hVdiff, J, hJ, hJc⟩ :=
    shortExponential_differentiable_of_lipschitz g hLipD hLipV hdiff
  let q := (p, (0 : E))
  let L₀ : (E × E) ≃L[ℝ] (E × E) := endpointLinear
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  let fst := ContinuousLinearMap.fst ℝ E E
  let B (z : E × E) := fst.prod (fst.comp (J z 1))
  have hB (z : E × E) (hz : z ∈ U) : HasFDerivAt g.endpointPair (B z) z :=
    fst.hasFDerivAt.prodMk (fst.hasFDerivAt.comp z (((hJ z hz).2 1 h1).2))
  have hBc : ContinuousOn B U :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn
      (continuousOn_const.prodMk (continuousOn_const.clm_comp (hJc 1 h1)))
  have hrestd : HasFDerivAt g.endpointPair
      L₀.toContinuousLinearMap q :=
    g.endpointPair_strict.hasFDerivAt
  have hBq : B q = L₀.toContinuousLinearMap := by
    have hbq : HasFDerivAt g.endpointPair (B q) q := hB q hU₀
    have hf₁ : fderiv ℝ g.endpointPair q = B q := hbq.fderiv
    have hf₂ : fderiv ℝ g.endpointPair q = L₀.toContinuousLinearMap := hrestd.fderiv
    exact hf₁.symm.trans hf₂
  have hInv : ∀ᶠ z in 𝓝 q, ∃ L : (E × E) ≃L[ℝ] (E × E), (L : (E × E) →L[ℝ] (E × E)) = B z := by
    have hc := (hBc q hU₀).continuousAt (hUo.mem_nhds hU₀)
    have hn : range (fun L : (E × E) ≃L[ℝ] (E × E) => L.toContinuousLinearMap) ∈ 𝓝 (B q) := by
      rw [hBq]
      exact L₀.nhds
    exact hc.tendsto.eventually hn
  let S := fderiv ℝ (spray A)
  let K : ℝ≥0 := ⟨‖S q‖ + 1, by positivity⟩
  have hS : ContinuousAt S q := by
    obtain ⟨L, W, hW, hL⟩ := hLipD
    exact (hL.continuousOn _ (mem_of_mem_nhds hW)).continuousAt hW
  have hbound : {z | ‖S z‖ ≤ K} ∈ 𝓝 q := by
    have h := hS.norm.tendsto.eventually (Iio_mem_nhds (show ‖S q‖ < (K : ℝ) from lt_add_of_pos_right _ zero_lt_one))
    exact h.mono fun z hz => le_of_lt hz
  have hCoeff := shortExponential_phase_stays_near g hbound
  obtain ⟨N, hNsub, hNo, hN₀⟩ := eventually_nhds_iff.mp
    ((show ∀ᶠ z in 𝓝 q, z ∈ U from hUo.mem_nhds hU₀).and (hInv.and hCoeff))
  let W := g.segmentDomain ∩ (g.endpointChart.target ∩ g.endpointChart.symm ⁻¹' N)
  have hW₀ : (p, p) ∈ W := by
    have hh := g.endpointChart.left_inv g.endpointChart_rest_mem
    rw [g.endpointChart_apply, g.endpoint_at_rest] at hh
    refine ⟨g.segmentDomain_base, g.endpointChart_base_mem, ?_⟩
    change g.endpointChart.symm (p, p) ∈ N
    rw [show g.endpointChart.symm (p, p) = (p, 0) from hh]
    exact hN₀
  refine ⟨W, g.segmentDomain_open.inter (g.endpointChart.isOpen_inter_preimage_symm hNo),
    hW₀, fun _ hz => hz.1, ?_⟩
  intro ab hab
  let z := g.endpointChart.symm ab
  obtain ⟨hz, ⟨L, hL⟩, hK⟩ := hNsub z hab.2.2
  have hInvD : HasFDerivAt g.endpointChart.symm (L.symm : (E × E) →L[ℝ] (E × E)) ab := by
    apply g.endpointChart.hasFDerivAt_symm hab.2.1
    change HasFDerivAt g.endpointPair (L : (E × E) →L[ℝ] (E × E)) z
    rw [hL]
    exact hB z hz
  refine ⟨fun t => (J z t).comp (L.symm : (E × E) →L[ℝ] (E × E)), ?_, ?_⟩
  · intro t ht
    have hh : HasFDerivAt (fun z => g.path z t) (J z t) (g.endpointChart.symm ab) :=
      ((hJ z hz).2 t ht).2
    exact hh.comp ab hInvD
  · intro u
    exact solve_boundary g (hJ z hz).1 (fun t ht => ((hJ z hz).2 t ht).1)
      hK L (fun v => congrArg (fun f : (E × E) →L[ℝ] (E × E) => f v) hL) u

theorem endpoint_variation [CompleteSpace E] {A : E × E → E} {p : E}
    (g : ShortExponential A p) (hV : ContDiffAt ℝ 2 (spray A) (p, 0)) :
    ∃ W : Set (E × E), IsOpen W ∧ (p, p) ∈ W ∧ W ⊆ g.segmentDomain ∧
      ∀ ab ∈ W, ∃ D : ℝ → (E × E) →L[ℝ] (E × E),
        (∀ t ∈ Icc 0 (1 : ℝ), HasFDerivAt (fun z => g.path (g.endpointChart.symm z) t) (D t) ab) ∧
        ∀ u : E × E,
          let Y := fun t => D t u
          IsPhaseJacobi g (g.endpointChart.symm ab) Y ∧ (Y 0).1 = u.1 ∧ (Y 1).1 = u.2 ∧
            ∀ Z, IsPhaseJacobi g (g.endpointChart.symm ab) Z →
              (Z 0).1 = u.1 → (Z 1).1 = u.2 → EqOn Z Y (Icc 0 1) := by
  have hD : ContDiffAt ℝ 1 (fderiv ℝ (spray A)) (p, (0 : E)) := hV.fderiv_right (by norm_num)
  have hV₁ : ContDiffAt ℝ 1 (spray A) (p, (0 : E)) := hV.of_le (by norm_num)
  exact endpoint_variation_of_lipschitz g hD.exists_lipschitzOnWith hV₁.exists_lipschitzOnWith
    ((hV₁.eventually (by simp)).mono fun _ h => h.differentiableAt le_rfl)


end KKM.EndpointJacobi

#print axioms KKM.EndpointJacobi.endpoint_variation
