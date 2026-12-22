import QuarticFinslerActualFiveArcsFeet
import SprayFrontierSupport

/-! Nonclosedness and the attained frontier for the fixed quartic triangle. -/

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff

namespace KKM.QuarticFinslerActualFiveArcs

open ShortGeodesicChart SprayScaledEndpoints SprayMovingPlanes SprayFiveArcJoins
open SprayFiveArcCompletion QuarticFinslerACModel FinslerAction FinslerShortMinimization
open FinslerEnergyComparison HullStageDescent
open FinslerMinimizingRigidity (minimizingHull)
open QuarticFinslerThickness (energy)
open private hull_eq_shortHull_of_closed from SprayAffineReduction

/-- Union of the images of all length minimizers among absolutely continuous
curves with the given endpoints in Ω. -/
def acSegment (a : ℝ) (Ω : Set Coord3) (x y : Coord3) : Set Coord3 :=
  {z | ∃ d : ACCurve x y, MinimizingIn (energy a) Ω d ∧ z ∈ range d.position}

/-- The three generator edges and the two chords from the exact printed
base feet to the apex, expressed in the original metric coordinates. -/
def ordinaryFiveArcs (a : ℝ) (Ω : Set Coord3) (r : ℝ) : Set Coord3 :=
  acSegment a Ω (r • leftPt) (r • rightPt) ∪
  acSegment a Ω (r • leftPt) (r • apex) ∪
  acSegment a Ω (r • rightPt) (r • apex) ∪
  acSegment a Ω (r • lift (-1/4,0)) (r • apex) ∪
  acSegment a Ω (r • lift (1/4,0)) (r • apex)

variable {a : ℝ} {Ω N : Set Coord3} {g : ShortExponential (acceleration a) 0}

theorem acSegment_eq (T : ACTrap a Ω g N) {x y : Coord3} (hx : x ∈ N) (hy : y ∈ N) :
    acSegment a Ω x y = g.segment (x,y) '' Icc (0 : ℝ) 1 := by
  obtain ⟨_,_,c,hc,he,hu⟩ := T.images x hx y hy
  rw [← he]
  ext z
  constructor
  · rintro ⟨d,hd,hz⟩
    rwa [← hu d hd]
  · exact fun hz => ⟨c,hc,hz⟩

theorem eventually_ordinary_arcs (T : ACTrap a Ω g N) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ordinaryFiveArcs a Ω r =
      physicalFiveArcs g (r • leftPt) (r • rightPt) (r • apex) (3/8) (5/8) := by
  filter_upwards [T.scaled_triple leftPt rightPt apex, straight_base g,
    scaledBase_actual g leftPt rightPt, self_mem_nhdsWithin (s := Ioi (0 : ℝ))]
    with r hG hbase hactual hr
  have hl := hG (show r • leftPt ∈ ({r • leftPt,r • rightPt,r • apex} : Set Coord3) by simp)
  have hb := hG (show r • rightPt ∈ ({r • leftPt,r • rightPt,r • apex} : Set Coord3) by simp)
  have hc := hG (show r • apex ∈ ({r • leftPt,r • rightPt,r • apex} : Set Coord3) by simp)
  have he (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      g.segment (r • leftPt,r • rightPt) t = r • lift (-1 + 2*t,0) := by
    rw [← printed_foot, ← show (scaledBase g leftPt rightPt (r,t)).1 = foot t from
      congrArg Prod.fst (hbase t ht), hactual.2 t]
    exact (smul_inv_smul₀ (ne_of_gt hr) _).symm
  have he₁ : g.segment (r • leftPt,r • rightPt) (3/8) = r • lift (-1/4,0) := by
    simpa only [show (-1:ℝ) + 2*(3/8) = -1/4 by norm_num] using he (3/8) (by norm_num)
  have he₂ : g.segment (r • leftPt,r • rightPt) (5/8) = r • lift (1/4,0) := by
    simpa only [show (-1:ℝ) + 2*(5/8) = 1/4 by norm_num] using he (5/8) (by norm_num)
  have hstay := (T.images _ hl _ hb).2.1
  rw [ordinaryFiveArcs,physicalFiveArcs,← he₁,← he₂,acSegment_eq T hl hb,acSegment_eq T hl hc,
    acSegment_eq T hb hc,acSegment_eq T (hstay (by norm_num : (3/8 : ℝ) ∈ Icc 0 1)) hc,
    acSegment_eq T (hstay (by norm_num : (5/8 : ℝ) ∈ Icc 0 1)) hc]

/-- The fixed shape works in any open metric domain containing the origin.
All five comparison arcs and the ordinary hull use AC competitors in Ω. -/
theorem actual_five_arcs_of_energy (ha : 0 < a) (hΩ : IsOpen Ω) (h₀ : 0 ∈ Ω)
    (F : FinslerEnergy (energy a) Ω) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      let H := minimizingHull (energy a) Ω (paperGenerators r)
      ¬ IsClosed H ∧ IsCompact (closure H) ∧ closure H ⊆ Ω ∧
      H ∩ frontier (closure H) ⊆ ordinaryFiveArcs a Ω r := by
  obtain ⟨g,hs⟩ := fixed_supported_hull ha
  obtain ⟨N,T⟩ := exists_ac_trap a hΩ h₀ F g
  have hC (v : Coord3) (hv : v ≠ 0) : ContDiffAt ℝ 2 (acceleration a) (0,v) :=
    ((energySpray a hΩ F).smooth 0 h₀ v hv).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨ε,hε,hfront⟩ := frontier_hasSupport g (accel_hom a) hC
  have hsmall := (actual_triangle_traps g (accel_hom a) hC leftPt rightPt apex).1 ε hε
  filter_upwards [hs,T.paper_stages,eventually_ordinary_arcs T,hsmall] with r hS hT he ht
  rw [printed_vertices] at ht
  have hEq := (hull_eq_shortHull_of_closed g (paperGenerators r) hS.chordClosed).trans hT.2.1.symm
  rw [← hEq, he]
  refine ⟨hS.nonclosed,hS.compact,?_,?_⟩
  · rw [hEq]
    exact hT.2.2.2
  · rintro x ⟨hx,hf⟩
    exact hS.supported ⟨hx,hfront ht hS.compact hS.chordClosed x hf⟩

/-- Theorem 3 with the metric constructed from the positive parameter alone.
The comparison domain is fixed before the scale tends to zero. -/
theorem actual_five_arcs (ha : 0 < a) :
    ∃ R > (0 : ℝ), ∀ Ω : Set Coord3, IsOpen Ω → 0 ∈ Ω → Ω ⊆ ball 0 R →
      FinslerEnergy (energy a) Ω ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        let H := minimizingHull (energy a) Ω (paperGenerators r)
        ¬ IsClosed H ∧ IsCompact (closure H) ∧ closure H ⊆ Ω ∧
        H ∩ frontier (closure H) ⊆ ordinaryFiveArcs a Ω r := by
  obtain ⟨R,hR,_,h⟩ := exists_ac_subdomains a
  refine ⟨R,hR,?_⟩
  intro Ω hΩ h₀ hsub
  have F := (h Ω hΩ h₀ hsub).1
  exact ⟨F,actual_five_arcs_of_energy ha hΩ h₀ F⟩

end KKM.QuarticFinslerActualFiveArcs
