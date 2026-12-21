import EinsteinGermHomeomorph
import HarmonicFinalRegularity

open Filter Set
open scoped Topology ContDiff

noncomputable section
namespace KKM.HarmonicFinalRegularity

open CoordinateMetricJet CoordinateRicci GaussianMetricPullback AffineMetricReduction

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "X" => Coords ι

/-- Form the actual inverse neighborhoods from finite inverse germs, then
bootstrap the same chart after the coefficient analyticity theorem. -/
theorem original_chart_from_analytic_germs
    (g : X → Mat ι) (p : X) (L : X ≃L[ℝ] X)
    (gp : ∀ᶠ x in 𝓝 p, (g x).PosDef)
    (gs : ∀ᶠ x in 𝓝 p, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x)
    {q φ : X → X} (hq0 : q 0 = 0) (hφ0 : φ 0 = 0)
    (hq : ContDiffAt ℝ 3 q 0) (hφ : ContDiffAt ℝ 1 φ 0)
    (hl : φ ∘ q =ᶠ[𝓝 0] id) (hr : q ∘ φ =ᶠ[𝓝 0] id)
    (hp : ∀ᶠ x in 𝓝 0, (pullback (pullback g (frameMap p L)) q x).PosDef)
    (ha : ∀ i j, AnalyticAt ℝ (fun x => pullback (pullback g (frameMap p L)) q x i j) 0) :
    ∃ q' φ' : X → X, q' 0 = p ∧ φ' p = 0 ∧
      (∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ q' x) ∧
      (∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ φ' x) ∧
      φ' ∘ q' =ᶠ[𝓝 0] id ∧ q' ∘ φ' =ᶠ[𝓝 p] id ∧
      ∀ i j, AnalyticAt ℝ (fun x => pullback g q' x i j) 0 := by
  let F := frameMap p L
  let h := pullback (pullback g F) q
  let S : Set X := {x | ContDiffAt ℝ 3 q x ∧ (h x).PosDef ∧
    ∀ i j, AnalyticAt ℝ (fun y => h y i j) x}
  let T : Set X := {x | ContDiffAt ℝ 1 φ x ∧ (g (F x)).PosDef ∧
    ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) (F x)}
  have hs : S ∈ 𝓝 (0 : X) := (hq.eventually (by decide)).and (hp.and
    (Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      (ha i j).eventually_analyticAt))
  have hF : Tendsto F (𝓝 0) (𝓝 p) := by
    have h := (frameMap_contDiff p L 1).continuous.continuousAt (x := (0 : X))
    simpa [F, frameMap] using h.tendsto
  have ht : T ∈ 𝓝 (0 : X) := (hφ.eventually (by decide)).and (hF.eventually (gp.and gs))
  obtain ⟨Q, hqQ, hφQ, hx, _, hS, hT⟩ :=
    exists_partialHomeomorph_of_inverse_germs hq0 hφ0 hl hr
      (hq.eventually (by decide) |>.mono fun _ h => h.continuousAt)
      (hφ.eventually (by decide) |>.mono fun _ h => h.continuousAt) hs ht
  have hq0' : Q 0 = 0 := by change (Q : X → X) 0 = 0; rw [hqQ, hq0]
  have hq' : ContDiffOn ℝ 3 (Q : X → X) Q.source := by
    rw [hqQ]
    exact fun x hx => (hS hx).1.contDiffWithinAt
  have hφ' : ContDiffOn ℝ 1 (Q.symm : X → X) Q.target := by
    rw [hφQ]
    exact fun x hx => (hT hx).1.contDiffWithinAt
  obtain ⟨q',φ', hq0',hφ0',hqs,hφs,hqat,hφat,hl',hr',ha'⟩ :=
    original_chart_seam g h p L Q hx hq0' hq' hφ'
      (fun _ hx => (hT hx).2.1) (fun _ hx => (hT hx).2.2)
      (fun _ hx => (hS hx).2.1) (fun _ hx => (hS hx).2.2)
      (fun _ _ => by rw [hqQ])
  have hV : IsOpen (frameInv p L ⁻¹' Q.target) :=
    Q.open_target.preimage (frameInv_contDiff p L 1).continuous
  have hxV : p ∈ frameInv p L ⁻¹' Q.target := by
    change frameInv p L p ∈ Q.target
    have hz := Q.map_source hx
    change (Q : X → X) 0 ∈ Q.target at hz
    rw [hqQ, hq0] at hz
    simpa [frameInv] using hz
  have hsource : ∀ᶠ x in 𝓝 0, x ∈ Q.source := Q.open_source.mem_nhds hx
  have htarget : ∀ᶠ x in 𝓝 p, x ∈ frameInv p L ⁻¹' Q.target := hV.mem_nhds hxV
  exact ⟨q',φ',hq0',hφ0',
    hsource.mono (fun _ h => hqs.contDiffAt (Q.open_source.mem_nhds h)),
    htarget.mono (fun _ h => hφs.contDiffAt (hV.mem_nhds h)),
    hl',hr',ha'⟩

end KKM.HarmonicFinalRegularity
