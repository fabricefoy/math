import QuarticFinslerActualFiveArcsTests
import SprayFixedApexFoot

/-! The two selected roots are constant in the physical quartic metric. -/

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff Matrix

namespace KKM.QuarticFinslerActualFiveArcs

open ShortGeodesicChart SprayScaledEndpoints SprayMovingPlanes SprayFiveArcJoins
open SprayFiveArcCompletion HullStageDescent QuarticFinslerACModel
open QuarticFinslerThickness (rotateQuartic rotated_candidate_spray_zero
  eventually_scaled_straight_of_zero_acceleration quarticSpray_origin_horizontal)
open private minor_ne_nonzero_left minor_ne_nonzero_right from SprayFiveArcTriangle
open private spray_zero from QuarticFinslerACModel
open private c s from QuarticFinslerRotation

variable {a : ℝ}

theorem printed_vertices (r : ℝ) :
    fiveVertices leftPt rightPt apex r = paperGenerators r := by
  have h₁ : leftPt = ![-c,-s,0] := by simp [leftPt,lift,rotateQuartic]
  have h₂ : rightPt = ![c,s,0] := by simp [rightPt,lift,rotateQuartic]
  have h₃ : apex = ![-s/4,c/4,0] := by
    funext i
    fin_cases i <;> simp [apex,lift,rotateQuartic] <;> ring
  rw [fiveVertices,h₁,h₂,h₃]
  rfl

@[simp] theorem foot_hor (t : ℝ) : foot t 2 = 0 := by simp [foot,leftPt,rightPt]

theorem printed_foot (t : ℝ) : foot t = lift (-1 + 2*t,0) := by
  rw [← lift_xy (foot_hor t)]
  apply congrArg lift
  ext <;> simp [foot,leftPt,rightPt]
  ring

private theorem on_plane {x v : Coord3} (hx : x 2 = 0) (hv : v 2 = 0) :
    acceleration a (x,v) = acceleration a (0,v) := by
  by_cases hn : v = 0
  · simp [hn, acceleration, spray_zero]
  have he : QuarticFinslerThickness.quarticSpray a x v =
      QuarticFinslerThickness.quarticSpray a 0 v := by
    funext i
    rw [QuarticFinslerContact.quarticSpray_horizontal_plane a hn hx hv,
      quarticSpray_origin_horizontal a hn hv]
  exact congrArg ((-2 : ℝ) • ·) he

private theorem straight (g : ShortExponential (acceleration a) 0)
    {x y : Coord3} (hx : x 2 = 0) (hy : y 2 = 0) {b : ℝ} (hb : b ≠ 0)
    (hd : xy (y-x) = (b,0) ∨ xy (y-x) = (b,b) ∨ xy (y-x) = (b,-b)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, (∀ t ∈ Icc (0 : ℝ) 1, scaledBase g x y (r,t) = (x+t • (y-x),y-x)) ∧
      scaledLog g (r,x,y) = y-x := by
  obtain ⟨R,hR,_,S,_⟩ := exists_ac_model a
  apply eventually_scaled_straight_of_zero_acceleration g x y
    (S.short_chart_and_lipschitz (mem_ball_self hR)).2
  apply Eventually.of_forall
  intro r t _
  have hhor : (y-x) 2 = 0 := by simp [hx,hy]
  rw [accel_hom, on_plane (by simp [hx,hy]) hhor]
  have hz : QuarticFinslerThickness.quarticSpray a 0 (y-x) = 0 := by
    have h0 : lift (0,0) = 0 := by simp [lift,rotateQuartic]
    conv_lhs => rw [← lift_xy hhor,← h0]
    rcases hd with h|h|h <;> rw [h]
    · exact rotated_candidate_spray_zero a (x := ![0,0,0]) rfl hb (.inl rfl)
    · exact rotated_candidate_spray_zero a (x := ![0,0,0]) rfl hb (.inr (.inl rfl))
    · exact rotated_candidate_spray_zero a (x := ![0,0,0]) rfl hb (.inr (.inr rfl))
  simp [acceleration,hz]

theorem straight_base (g : ShortExponential (acceleration a) 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (0 : ℝ) 1,
      scaledBase g leftPt rightPt (r,t) = (foot t,rightPt-leftPt) :=
  (straight g (x := leftPt) (y := rightPt) rfl rfl (by norm_num : (2:ℝ) ≠ 0)
    (.inl (by norm_num [leftPt,rightPt]))).mono fun _ h => h.1

theorem fixed_root (g : ShortExponential (acceleration a) 0) (ha : 0 < a)
    {σ : ℝ} (hs : σ = 1 ∨ σ = -1) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, apexFootEquation g leftPt rightPt apex σ (r,1/2-σ/8) = 0 := by
  let t : ℝ := 1/2-σ/8
  have ht : t ∈ Icc (0 : ℝ) 1 := by unfold t; rcases hs with rfl|rfl <;> norm_num
  have hline : ∀ᶠ r : ℝ in 𝓝[>] 0, scaledLog g (r,foot t,apex) = apex-foot t := by
    apply (straight g (foot_hor t) (show apex 2 = 0 from rfl)
      (show σ/4 ≠ 0 by rcases hs with rfl|rfl <;> norm_num) ?_).mono (fun _ h => h.2)
    unfold t
    rcases hs with rfl|rfl <;> norm_num [foot,leftPt,rightPt,apex]
  obtain ⟨R,hR,hC⟩ := accel_smooth a
  have h₀ (v : Coord3) (hv : v ≠ 0) : DifferentiableAt ℝ (acceleration a) (0,v) :=
    (hC 0 v (by simpa using hR) hv).differentiableAt (by simp)
  have hsmall : Tendsto (fun r : ℝ => r • foot t) (𝓝[>] 0) (𝓝 (0 : Coord3)) := by
    simpa using ((continuous_id.smul (continuous_const (y := foot t))).continuousAt
      (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hdet := base_minor t
  filter_upwards [straight_base g,hline,hsmall.eventually (ball_mem_nhds _ hR)] with r hb hl hr
  have hd (w : Coord3) (hw : w ≠ 0) : DifferentiableAt ℝ (acceleration a) (r • foot t,w) ∧
      DifferentiableAt ℝ (acceleration a) (0,w) :=
    ⟨(hC _ _ (by simpa using hr) hw).differentiableAt (by simp),h₀ w hw⟩
  change apexFootEquation g leftPt rightPt apex σ (r,t) = 0
  rw [apexFootEquation_eq_zeroScale_of_straight g leftPt rightPt apex σ r t rfl rfl rfl
    (hb t ht) hl (fun w hw => on_plane (x := r • foot t) (by simp) hw) hd
    (sub_ne_zero.mp (minor_ne_nonzero_left hdet)) (sub_ne_zero.mp (minor_ne_nonzero_right hdet)),
    apexFootEquation_zero g leftPt rightPt apex σ t (h₀ _ (minor_ne_nonzero_right hdet))
      (h₀ _ (minor_ne_nonzero_left hdet))]
  exact (base_simple ha hs).contact

theorem fixed_supported_hull (ha : 0 < a) :
    ∃ g : ShortExponential (acceleration a) 0, ∀ᶠ r : ℝ in 𝓝[>] 0,
      SupportedFiveArcHull g (hull (interpolation g) (paperGenerators r))
        (physicalFiveArcs g (r • leftPt) (r • rightPt) (r • apex) (3/8) (5/8)) := by
  obtain ⟨g,f₁,f₂,hf₁,hf₂,hroot,R,hR,h⟩ := selected_physical ha
  have h₁ : (1/2:ℝ) - 1/8 = 3/8 := by norm_num
  have h₂ : (1/2:ℝ) - (-1)/8 = 5/8 := by norm_num
  have hn (t : ℝ) : apex ≠ foot t := sub_ne_zero.mp (minor_ne_nonzero_right (base_minor t))
  have hfix := eventually_selected_feet_eq_fixed g (accel_hom a) (accel_smooth a)
    (a := leftPt) (b := rightPt) (c := apex) (sub_ne_zero.mp (minor_ne_nonzero_left (base_minor 0)))
    (by norm_num : (3/8:ℝ) ∈ Ioo 0 1) (by norm_num : (5/8:ℝ) ∈ Ioo 0 1) (by norm_num)
    (hn _) (hn _) (by simpa only [h₁] using base_simple ha (.inl rfl))
    (by simpa only [h₂] using base_simple ha (.inr rfl)) hf₁ hf₂ hroot
    (by simpa only [h₁,h₂] using (fixed_root g ha (.inl rfl)).and (fixed_root g ha (.inr rfl)))
  refine ⟨g,?_⟩
  filter_upwards [hfix, eventually_physicalFiveArcs g leftPt rightPt apex f₁ f₂,
    Ioo_mem_nhdsGT hR] with r he he' hr
  have hh := (h r hr).2.2.2
  rw [printed_vertices,he',he.1,he.2] at hh
  exact hh

end KKM.QuarticFinslerActualFiveArcs
