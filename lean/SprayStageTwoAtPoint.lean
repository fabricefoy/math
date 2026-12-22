import SprayStageTwoMeasure
import SprayContentTransport
import ShortGeodesicCenter
import FinslerMinimizingRigidity
import SprayGeneralThicknessLocal

open Filter Set Metric MeasureTheory
open scoped Topology ContDiff ENNReal MeasureTheory

namespace KKM.SprayChordDefect

open ShortGeodesicChart SprayProjectiveReparametrization SprayContent3
open ShortHullTrapping FinslerMinimizingRigidity
open private coordinate_trap_of_equiv from FinslerMinimizingRigidity

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [ProperSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace E] [BorelSpace E]

/-- The shape-uniform upper bound transfers from the centered exponential to
the actual exponential at an arbitrary point of a Euclidean chart. -/
theorem spray_stage_two_measure_le_at_point {A : E × E → E} {p : E}
    (e : E ≃L[ℝ] H) (g : ShortExponential A p)
    (hhom : ∀ (x v : E) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hsmooth : ∀ v ≠ 0, ContDiffAt ℝ ∞ A (p,v)) :
    ∃ D > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ v : Fin 3 → E, (∀ i, ‖v i-p‖ ≤ r) →
      μH[3] (shortStage g (range v) 2) ≤ ENNReal.ofReal (D*r^4) := by
  let f (x : E) := x+p
  have hhom' (x v : E) (r : ℝ) : A (x+p,r • v) = r^2 • A (x+p,v) := hhom _ _ _
  have hs' (v : E) (hv : v ≠ 0) :
      ContDiffAt ℝ ∞ (fun z : E × E => A (z.1+p,z.2)) (0,v) := by
    have h : ContDiffAt ℝ ∞ A ((0 : E)+p,v) := by simpa only [zero_add] using hsmooth v hv
    exact h.comp (0,v) ((contDiffAt_fst.add contDiffAt_const).prodMk contDiffAt_snd)
  obtain ⟨D,hD,hupper⟩ := spray_stage_two_measure_le g.center hhom'
    (fun v hv => (hs' v hv).of_le (WithTop.coe_le_coe.mpr le_top))
  obtain ⟨ε,hε,htrap⟩ := coordinate_trap_of_equiv e g.center hhom' hs'
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp g.eventually_center_segments
  have hback : Tendsto e.symm (𝓝 (0 : H)) (𝓝 (0 : E)) := by
    simpa only [map_zero] using (e.symm.continuous.continuousAt (x := 0)).tendsto
  obtain ⟨δ,hδ,hδUV⟩ := Metric.mem_nhds_iff.mp (hback (inter_mem hU hV))
  let R := min ε (δ/2)
  have hR : 0 < R := lt_min hε (half_pos hδ)
  let N := coordinateBall e (0 : E) R
  have hN : N ⊆ U ∩ V := by
    intro x hx
    change e x ∈ closedBall (e 0) R at hx
    rw [map_zero] at hx
    have h := hδUV (closedBall_subset_ball
      ((min_le_right _ _).trans_lt (half_lt_self hδ)) hx)
    simpa only [mem_preimage,e.symm_apply_apply] using h
  have hbox (x : E) (hx : x ∈ N) (y : E) (hy : y ∈ N) :
      (x,y) ∈ g.center.segmentDomain ∧ (f x,f y) ∈ g.segmentDomain ∧
      ∀ t ∈ Icc 0 (1 : ℝ), g.center.segment (x,y) t ∈ N ∧
        f (g.center.segment (x,y) t) = g.segment (f x,f y) t := by
    have h := hUV (show (x,y) ∈ U ×ˢ V from ⟨(hN hx).1,(hN hy).2⟩)
    have ht := htrap R (min_le_left _ _) x hx y hy
    exact ⟨h.1,h.2.1,fun t ht' => ⟨ht.2 t ht',(h.2.2.2 t).symm⟩⟩
  have hnhood : N ∈ 𝓝 (0 : E) :=
    e.continuous.continuousAt.tendsto (closedBall_mem_nhds _ hR)
  obtain ⟨η,hη,hηN⟩ := Metric.mem_nhds_iff.mp hnhood
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < η := nhdsWithin_le_nhds (Iio_mem_nhds hη)
  refine ⟨D,hD,?_⟩
  filter_upwards [hupper,hsmall] with r hupper hr v hv
  let w (i : Fin 3) := v i-p
  have hw : range w ⊆ N := by
    rintro _ ⟨i,rfl⟩
    exact hηN (by simpa only [mem_ball,dist_zero_right,w] using (hv i).trans_lt hr)
  have heq : f '' range w = range v := by
    ext x
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,by simp [f,w]⟩
    · rintro ⟨i,rfl⟩
      exact ⟨w i,⟨i,rfl⟩,by simp [f,w]⟩
  have hStage := (shortStage_image_on f hw hbox 2).2
  rw [heq] at hStage
  have hLip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul (by simp [f])
  rw [← hStage]
  refine (hLip.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 3) _).trans ?_
  simpa only [ENNReal.coe_one,ENNReal.one_rpow,one_mul] using hupper w hv

#print axioms spray_stage_two_measure_le_at_point

/-- The upper bound uses homogeneity and smoothness only on a neighborhood
of the marked point. Restricting the chart retains its selected segments. -/
theorem local_spray_stage_two_measure_le {A : E × E → E} {p : E}
    (e : E ≃L[ℝ] H) (g : ShortExponential A p)
    (hhom : ∀ᶠ x in 𝓝 p, ∀ (v : E) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hsmooth : ∀ v ≠ 0, ContDiffAt ℝ ∞ A (p,v)) :
    ∃ D > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ v : Fin 3 → E, (∀ i, ‖v i-p‖ ≤ r) →
      μH[3] (shortStage g (range v) 2) ≤ ENNReal.ofReal (D*r^4) := by
  classical
  obtain ⟨U,hU,ho,hp⟩ := _root_.mem_nhds_iff.mp hhom
  let B (z : E × E) := if z.1 ∈ U then A z else 0
  have hB (x v : E) (r : ℝ) : B (x,r • v) = r^2 • B (x,v) := by
    by_cases hx : x ∈ U
    · simp only [B,if_pos hx,hU hx v r]
    · simp only [B,if_neg hx,smul_zero]
  have hsB (v : E) (hv : v ≠ 0) : ContDiffAt ℝ ∞ B (p,v) := by
    refine (hsmooth v hv).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (ho.mem_nhds hp)] with z hz
    exact if_pos hz
  obtain ⟨g',hsub,hseg⟩ := SprayGeneralThickness.restrict_chart_with_segments (B := B) g (by
    filter_upwards [ho.mem_nhds hp] with x hx v
    exact if_pos hx)
  obtain ⟨D,hD,hbound⟩ := spray_stage_two_measure_le_at_point e g' hB hsB
  obtain ⟨ε,hε,htrap⟩ := coordinate_trap_of_equiv e g' hB hsB
  let N := coordinateBall e p ε
  have hnhood : N ∈ 𝓝 p :=
    e.continuous.continuousAt.tendsto (closedBall_mem_nhds _ hε)
  obtain ⟨η,hη,hηN⟩ := Metric.mem_nhds_iff.mp hnhood
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < η := nhdsWithin_le_nhds (Iio_mem_nhds hη)
  refine ⟨D,hD,?_⟩
  filter_upwards [hsmall,hbound] with r hr hb v hv
  have hgen : range v ⊆ N := by
    rintro _ ⟨i,rfl⟩
    exact hηN (by simpa only [mem_ball,dist_eq_norm] using (hv i).trans_lt hr)
  have hStage := (shortStage_image_on (id : E → E) hgen (g := g') (g' := g) (by
    intro x hx y hy
    have h := htrap ε le_rfl x hx y hy
    exact ⟨h.1,hsub h.1,fun t ht => ⟨h.2 t ht,congrFun (congrFun hseg (x,y)) t⟩⟩) 2).2
  simp only [Set.image_id] at hStage
  rw [← hStage]
  exact hb v hv

#print axioms local_spray_stage_two_measure_le

open FinslerEnergyComparison FinslerShortMinimization in
/-- The shape-uniform upper bound holds for the actual minimizing stages
with absolutely continuous competitors in the given coordinate domain. -/
theorem minimizing_stage_two_measure_le {A : E × E → E} {p : E} {U : Set E}
    (e : E ≃L[ℝ] H)
    {L : Energy E} (F : FinslerEnergy L U) (S : EnergySpray L U A) (hU : IsOpen U) (hp : p ∈ U)
    (g : ShortExponential A p) :
    ∃ D > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ v : Fin 3 → E, (∀ i, ‖v i-p‖ ≤ r) →
      μH[3] (minimizingStage L U (range v) 2) ≤ ENNReal.ofReal (D*r^4) := by
  obtain ⟨D,hD,h⟩ := spray_stage_two_measure_le_at_point e g S.homogeneous (S.smooth p hp)
  obtain ⟨N,hN,hStage⟩ := all_minimizing_stages_eq_in_neighborhood e F S hU hp g
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hN
  refine ⟨D,hD,?_⟩
  filter_upwards [h,nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with r h hr v hv
  have hV : range v ⊆ N := by
    rintro x ⟨i,rfl⟩
    exact hball (by simpa only [mem_ball,dist_eq_norm] using (hv i).trans_lt hr)
  rw [(hStage _ hV 2).1]
  exact h v hv

omit [MeasurableSpace E] [BorelSpace E] in
open FinslerEnergyComparison FinslerShortMinimization in
/-- The fixed-triangle content lower bound also holds for minimizing stages in
the same coordinate domain. -/
theorem minimizing_stage_two_content_lower [FiniteDimensional ℝ E]
    {G : E × E → E} {p : E} {U : Set E} {L : Energy E}
    (e : E ≃L[ℝ] H)
    (F : FinslerEnergy L U) (S : EnergySpray L U (fun z => (-2 : ℝ) • G z))
    (hU : IsOpen U) (hp : p ∈ U) (g : ShortExponential (fun z => (-2 : ℝ) • G z) p)
    (B : (ℝ × ℝ) →L[ℝ] E) (hB : Function.Injective B)
    (ν : E →L[ℝ] ℝ) (hν : ∀ z, ν (B z) = 0)
    (hn : ¬ ∃ a b c : ℝ, ∀ z : ℝ × ℝ, ν (G (p,B z)) = a*z.1^2 + b*z.1*z.2 + c*z.2^2) :
    ∃ u ∈ range B, ∃ v ∈ range B, ‖u‖ < 1 ∧ ‖v‖ < 1 ∧
      (∃ π : E →L[ℝ] (ℝ × ℝ), π u = (1,0) ∧ π v = (0,1)) ∧
      ∃ k > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), ENNReal.ofReal (k*r^4) ≤
        content (minimizingStage L U {p,p+r • u,p+r • v} 2) := by
  have hc : (-1/2 : ℝ) * (-2) = 1 := by norm_num
  have hG : ∀ᶠ x in 𝓝 p, ∀ (v : E) (r : ℝ), G (x,r • v) = r^2 • G (x,v) := by
    apply Eventually.of_forall
    intro x v r
    have h := congrArg (fun y : E => (-1/2 : ℝ) • y) (S.homogeneous x v r)
    change (-1/2 : ℝ) • ((-2 : ℝ) • G (x,r • v)) =
      (-1/2 : ℝ) • (r^2 • (-2 : ℝ) • G (x,v)) at h
    rw [smul_comm (-1/2 : ℝ) (r^2), smul_smul, smul_smul (-1/2 : ℝ) (-2),hc,one_smul,one_smul] at h
    exact h
  have hs : ∀ᶠ x in 𝓝 p, ∀ v ≠ 0, ContDiffAt ℝ ∞ G (x,v) := by
    filter_upwards [hU.mem_nhds hp] with x hx v hv
    have h := (contDiffAt_const (c := (-1/2 : ℝ))).smul (S.smooth x hx v hv)
    simpa only [smul_smul,hc,one_smul] using h
  obtain ⟨u,hu,v,hv,hu',hv',hπ,k,hk,h⟩ :=
    SprayGeneralThickness.local_nonquadratic_spray_lower g hG hs B hB ν hν hn
  obtain ⟨N,hN,hStage⟩ := all_minimizing_stages_eq_in_neighborhood e F S hU hp g
  have hnear (w : E) : ∀ᶠ r in 𝓝[>] (0 : ℝ), p+r • w ∈ N := by
    apply nhdsWithin_le_nhds
    have hc : Continuous (fun r : ℝ => p+r • w) := by fun_prop
    exact hc.continuousAt (x := 0) |>.tendsto.eventually (by simpa using hN)
  refine ⟨u,hu,v,hv,hu',hv',hπ,k,hk,?_⟩
  filter_upwards [h,hnear u,hnear v] with r hr hru hrv
  have hsub : ({p,p+r • u,p+r • v} : Set E) ⊆ N := by
    rintro x (rfl | rfl | hx)
    · exact mem_of_mem_nhds hN
    · exact hru
    · obtain rfl : x = p+r • v := hx
      exact hrv
  simpa only [(hStage _ hsub 2).1] using hr

#print axioms minimizing_stage_two_measure_le
#print axioms minimizing_stage_two_content_lower

open FinslerEnergyComparison FinslerShortMinimization in
/-- The upper bound for a reversible Finsler energy, with the Euler–Lagrange
spray and its short chart constructed from that energy. -/
theorem canonical_minimizing_stage_two_measure_le {n : ℕ} {X : Set (Fin n → ℝ)}
    {L : Energy (Fin n → ℝ)} (F : FinslerEnergy L X) (hX : IsOpen X) {p : Fin n → ℝ} (hp : p ∈ X) :
    ∃ D > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ v : Fin 3 → (Fin n → ℝ), (∀ i, ‖v i-p‖ ≤ r) →
      letI : MeasurableSpace (Fin n → ℝ) := borel _
      letI : BorelSpace (Fin n → ℝ) := ⟨rfl⟩
      μH[3] (minimizingStage L X (range v) 2) ≤ ENNReal.ofReal (D*r^4) := by
  letI : MeasurableSpace (Fin n → ℝ) := borel _
  letI : BorelSpace (Fin n → ℝ) := ⟨rfl⟩
  have S := canonical_energySpray F hX
  obtain ⟨g⟩ := (S.short_chart_and_lipschitz hp).1
  exact minimizing_stage_two_measure_le (EuclideanSpace.equiv (Fin n) ℝ).symm F S hX hp g

#print axioms canonical_minimizing_stage_two_measure_le

open FinslerEnergyComparison FinslerShortMinimization in
/-- The fixed-triangle lower bound for the Euler–Lagrange spray of a
reversible Finsler energy, tested on a transverse planar profile. -/
theorem canonical_minimizing_stage_two_content_lower {n : ℕ} {X : Set (Fin n → ℝ)}
    {L : Energy (Fin n → ℝ)} (F : FinslerEnergy L X) (hX : IsOpen X) {p : Fin n → ℝ} (hp : p ∈ X)
    (B : (ℝ × ℝ) →L[ℝ] (Fin n → ℝ)) (hB : Function.Injective B)
    (ν : (Fin n → ℝ) →L[ℝ] ℝ) (hν : ∀ z, ν (B z) = 0)
    (hn : ¬ ∃ a b c : ℝ, ∀ z : ℝ × ℝ,
      ν (FinslerMinimizingRigidity.acceleration L X (p,B z)) = a*z.1^2 + b*z.1*z.2 + c*z.2^2) :
    ∃ u ∈ range B, ∃ v ∈ range B, ‖u‖ < 1 ∧ ‖v‖ < 1 ∧
      (∃ π : (Fin n → ℝ) →L[ℝ] (ℝ × ℝ), π u = (1,0) ∧ π v = (0,1)) ∧
      ∃ k > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), ENNReal.ofReal (k*r^4) ≤
        content (minimizingStage L X {p,p+r • u,p+r • v} 2) := by
  let A := FinslerMinimizingRigidity.acceleration L X
  let G (z : (Fin n → ℝ) × (Fin n → ℝ)) := (-1/2 : ℝ) • A z
  have he : (fun z => (-2 : ℝ) • G z) = A := by
    funext z
    simp only [G,smul_smul]
    rw [show (-2 : ℝ)*(-1/2) = 1 by norm_num,one_smul]
  have hnG : ¬ ∃ a b c : ℝ, ∀ z : ℝ × ℝ,
      ν (G (p,B z)) = a*z.1^2 + b*z.1*z.2 + c*z.2^2 := by
    rintro ⟨a,b,c,h⟩
    apply hn
    refine ⟨-2*a,-2*b,-2*c, fun z => ?_⟩
    change ν (A (p,B z)) = _
    calc
      _ = ν ((-2 : ℝ) • G (p,B z)) :=
        congrArg ν (congrFun he (p,B z)).symm
      _ = _ := by rw [map_smul,h,smul_eq_mul]; ring
  have S : EnergySpray L X (fun z => (-2 : ℝ) • G z) := he.symm ▸ canonical_energySpray F hX
  obtain ⟨g⟩ := (S.short_chart_and_lipschitz hp).1
  exact minimizing_stage_two_content_lower (EuclideanSpace.equiv (Fin n) ℝ).symm
    F S hX hp g B hB ν hν hnG

#print axioms canonical_minimizing_stage_two_content_lower

end KKM.SprayChordDefect
