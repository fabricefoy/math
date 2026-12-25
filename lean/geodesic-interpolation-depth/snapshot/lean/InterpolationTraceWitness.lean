import InterpolationTraceApply

open scoped Classical
open InterpolationOrderedPair
open Real Filter
open scoped Topology
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false

open Finset
namespace Witness

open Set MeasureTheory
open scoped Interval

open KKM KKM.OscillatoryChordHeight Excursion.Witness.Tape
open KKM.OscillatoryDepthLowerBound KKM.HullStageDescent Program
open KKM.OscillatorySharpStability Metric KKM.OscillatoryKleinFan KKM.OscillatoryHadamard
open Metric KKM.InterpolationTreeClipping KKM.OscillatoryKleinFan KKM.OscillatoryHadamard

/-- The evaluation, visit law and stopped estimates all refer to the same trimmed program. -/
theorem metric_launch :
    ∃ a₀ > (0 : ℝ), ∃ fan > (0 : ℝ), ∃ R₀ > (0 : ℝ),
    ∀ (a δ s : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) (hδ : δ ∈ Set.Icc (0:ℝ) 1), a ≤ a₀ → 0 < a →
    ∀ _hdp : 0 < δ, δ ≤ 1/2 → 1 ≤ s → δ*s ≤ R₀ → δ*s ≤ 1/100000 →
    fan*(δ*s) ≤ 1 → 128*(1+670) ≤ fan*s →
    letI : MetricSpace Domain := lengthMetric ha hδ
    letI : PseudoMetricSpace Domain := (lengthMetric ha hδ).toPseudoMetricSpace
    ∃ g : Interpolation Domain, ∃ S : Set Domain,
    S = KKM.OscillatoryKleinFan.seeds (δ*s) ∧ S.ncard = 3 ∧
    S ⊆ closedBall center (600*(δ*s)) ∧
    ∃ m : ℕ, ∃ y ∈ stage g.interp S m,
    ∀ {N : ℕ} {L : Finset (Fin N)} {z : Fin N → Domain} {D : Tape N L}
      {out : Fin N} {A u C h : ℝ},
    ∀ (_hz : D.Realizes g z)
    (_inputs : ∀ i ∉ L, z i ∈ S)
    (_F : D.Recipe δ s A 600 u C)
    (_close : dist (z out) y ≤ fan/64*(a*δ*(δ*s)^2))
    (_small : 8 ≤ fan*s^2)
    (_radius : 16*600*(32*600+2)*(100*600^2+1)*(δ*s) ≤ fan/16)
    (_scale : 1600*(1+C)*600^2 ≤ fan*s)
    (_fee : 64*(5*u) ≤ h) (_target : h ≤ fan/8) (_hp : 0 < h),
    ∃ w : Fin N → ℝ, (∀ i, 0 ≤ w i) ∧ D.Balance out w ∧
    ∃ V : D.Trim out w, V.L'.card ≤ L.card ∧
    ∃ hn : (Plateau.chosen V.tape (z ∘ V.idV) (w ∘ V.idV) δ s A 600 u C).Nonempty,
    let R := V.tape.replay (coords (Equiv.refl Domain) (z ∘ V.idV)) (w ∘ V.idV) _hdp V.inside (show Plateau.chosen V.tape (z ∘ V.idV) (w ∘ V.idV) δ s A 600 u C ⊆ V.L' from marked_sub) hn
    ∃ Q : R.Prepared a (V.tape.span (z ∘ V.idV) δ) s A 600 u C fan h, Q.S.out = V.root ∧
    launchFloor fan C ≤ R.graph.totalLoad/s^2 ∧
    ∀ {b β br r θ E₁ u₀ : ℝ} (U : R.graph.Selected b β br r) (_same : s = U.s)
    (_hc : 1+(600:ℝ)^2/u ≤ C) (_hu : u ≤ 1) (_hA : 1 ≤ A)
    (_size : U.c = allowance fan 600 C u A)
    (_feeOne : 4 ≤ E₁)
    (_theta : 0 < θ)
    (_small : θ ≤ 1/4)
    (_angle : θ*(1+4*600^2) ≤ h/16)
    (_discard : θ⁻¹*(1+E₁)*(5*u) ≤ h/32)
    (_minorPos : 0 < u₀)
    (_transverse : 4096*(θ⁻¹)^2*(1+4*600^2)*u₀ ≤ h^2)
    (_rank : 64*U.c^2*b ≤ h)
    (_ceiling : 4 ≤ U.M)
    (_ceilingFee : 128*U.c^3 ≤ h*U.M)
    (_floor : 8*U.c*U.ell ≤ u₀)
    (_epos : 0 < U.e)
    (_accuracy : U.e ≤ u₀/(8*U.c))
    (_exception : U.p ≤ u₀/(8*U.c^2))
    (_cutoff : U.t ≤ u₀/(16*U.c^2))
    (_horizon : 64*θ⁻¹*U.c ≤ (U.n:ℝ)*h)
    (_deficit : U.c^2*((U.n:ℝ)/R.graph.totalLoad) ≤ h/128)
    (_spatial : 32*θ⁻¹*U.c ≤ h*U.s),
    R.graph.LaunchData (R.witnessSignal R.Kgood) U θ h (4*600^2) E₁ (5*u) u₀ := by
  obtain ⟨a₀,ha₀,fan,hfan,R₀,hR₀,H⟩ := metric_trace
  refine ⟨a₀,ha₀,fan,hfan,R₀,hR₀,?_⟩
  intro a δ s ha hδ h1 h2 h3 h4 h5 h6 h7 h8 h9
  obtain ⟨g,S,named,hS,hB,m,y,hy,H'⟩ := H a δ s ha hδ h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine ⟨g,S,named,hS,hB,m,y,hy,?_⟩
  intro N L z D out A u C h hz inputs F close small radius scale fee target pos
  obtain ⟨w,hw,bal,V,size,hn,Q,hq⟩ := H' hz inputs F close small radius scale fee target pos
  refine ⟨w,hw,bal,V,size,hn,Q,hq,Q.trace_mass.1,?_⟩
  exact fun U => Q.from_program U

end Witness
end Excursion
