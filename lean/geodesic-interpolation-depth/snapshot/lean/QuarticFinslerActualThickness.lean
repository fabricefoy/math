import QuarticFinslerLocalHull
import QuarticFinslerChordEstimates

/-! A common phase region for the actual minimizing chords. -/

noncomputable section
open Set Metric Filter
open scoped NNReal ENNReal ContDiff Topology

namespace KKM.QuarticFinslerThickness

open private nonsingular_near from QuarticFinslerChords
open private boxPairs boxPairs_compact boxPairs_separated left_flat right_flat
  left_flat_norm right_flat_norm from QuarticFinslerLocalHull

private def slope : Point →L[ℝ] ℝ :=
  20 • ContinuousLinearMap.proj 0 - ContinuousLinearMap.proj 1

private theorem slope_apply (v : Point) : slope v = 20*v 0-v 1 := by
  simp [slope,smul_eq_mul]

private def velocities := closedBall (0 : Point) 5 ∩ {v | 1/2 ≤ slope v}

private theorem velocities_compact : IsCompact velocities :=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const slope.continuous)

private theorem velocities_convex : Convex ℝ velocities :=
  (convex_closedBall _ _).inter ((convex_Ici (1/2 : ℝ)).linear_preimage slope.toLinearMap)

private theorem velocity_ne_zero {v : Point} (hv : v ∈ velocities) : v ≠ 0 := by
  rintro rfl
  have H := hv.2
  change 1/2 ≤ slope 0 at H
  norm_num at H

private theorem phase_bounds (a : ℝ) :
    ∃ ε > 0, ∃ (M : ℝ) (K : ℝ≥0), 0 ≤ M ∧
      LipschitzOnWith K (fun z : Point × Point => quarticSpray a z.1 z.2)
        (closedBall 0 ε ×ˢ velocities) ∧
      ∀ z ∈ closedBall 0 ε ×ˢ velocities, ‖quarticSpray a z.1 z.2‖ ≤ M := by
  have hD : ∀ᶠ x in 𝓝 (0 : Point), ∀ v ∈ velocities, (fundamental a x v).det ≠ 0 :=
    velocities_compact.eventually_forall_of_forall_eventually
      (fun v hv => nonsingular_near a (velocity_ne_zero hv))
  obtain ⟨ε,hε,hD⟩ := Metric.mem_nhds_iff.mp hD
  let S := closedBall (0 : Point) (ε/2) ×ˢ velocities
  let G := fun z : Point × Point => quarticSpray a z.1 z.2
  have hS : IsCompact S := (isCompact_closedBall _ _).prod velocities_compact
  have hdiff (z : Point × Point) (hz : z ∈ S) : ContDiffAt ℝ 1 G z :=
    quarticSpray_smooth a (velocity_ne_zero hz.2)
      (hD (closedBall_subset_ball (half_lt_self hε) hz.1) _ hz.2)
  have hc : ContinuousOn G S := fun z hz => (hdiff z hz).continuousAt.continuousWithinAt
  have hc' : ContinuousOn (fun z => ‖fderiv ℝ G z‖₊) S := fun z hz =>
    (((hdiff z hz).fderiv_right (m := 0) (by norm_num)).continuousAt.nnnorm).continuousWithinAt
  obtain ⟨M,hM⟩ := (hS.image_of_continuousOn hc.norm).bddAbove
  obtain ⟨K,hK⟩ := (hS.image_of_continuousOn hc').bddAbove
  refine ⟨ε/2,half_pos hε,max 0 M,K,le_max_left ..,?_,?_⟩
  · exact Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z hz => (hdiff z hz).differentiableAt le_rfl)
      (fun z hz => hK ⟨z,hz,rfl⟩) ((convex_closedBall _ _).prod velocities_convex)
  · intro z hz
    exact (hM ⟨z,hz,rfl⟩).trans (le_max_right ..)

private theorem pair_norm {p q : Point} (h : (p,q) ∈ boxPairs) :
    ‖p‖ ≤ 2 ∧ ‖q‖ ≤ 2 := by
  rcases h with h | h
  · rcases h with h | h
    · have hp := congrArg Prod.fst h
      have hq := congrArg Prod.snd h
      dsimp only at hp hq
      rw [hp,hq]
      have Ha : ‖apex‖ ≤ 1 := by simpa [t₀,apex,leftEdge] using left_flat_norm t₀
      exact ⟨by linarith, by simp⟩
    · have hp := congrArg Prod.fst h
      have hq := congrArg Prod.snd h
      dsimp only at hp hq
      rw [hp,hq]
      have Ha : ‖apex‖ ≤ 1 := by simpa [t₀,apex,leftEdge] using left_flat_norm t₀
      have Hb : ‖planeVector 1 0‖ ≤ 1 := by simpa [t₁,rightEdge] using right_flat_norm t₁
      exact ⟨by linarith, by linarith⟩
  · have H := mem_closedBall.mp h.1
    rwa [Prod.dist_eq, show ((0 : Point × Point).1) = 0 from rfl,
      show ((0 : Point × Point).2) = 0 from rfl, dist_zero_right,dist_zero_right,max_le_iff] at H

private theorem pair_slope {p q : Point} (h : (p,q) ∈ boxPairs) : 1 ≤ slope (q-p) := by
  rcases h with h | h
  · rcases h with h | h
    · have hp := congrArg Prod.fst h
      have hq := congrArg Prod.snd h
      dsimp only at hp hq
      rw [hp,hq,slope_apply]
      norm_num [apex,Pi.sub_apply]
    · have hp := congrArg Prod.fst h
      have hq := congrArg Prod.snd h
      dsimp only at hp hq
      rw [hp,hq,slope_apply]
      norm_num [apex,Pi.sub_apply]
  · have hgap : 1/4 ≤ q 0-p 0 := h.2
    have H := pair_norm (Or.inr h)
    have hq := abs_le.mp ((norm_le_pi_norm q 1).trans H.2)
    have hp := abs_le.mp ((norm_le_pi_norm p 1).trans H.1)
    rw [slope_apply]
    simp only [Pi.sub_apply]
    linarith only [hgap,hq.2,hp.1]

private theorem pair_velocity {p q v : Point} (h : (p,q) ∈ boxPairs)
    (hv : ‖v-(q-p)‖ ≤ 1/100) : v ∈ velocities := by
  have H := pair_norm h
  refine ⟨?_,?_⟩
  · rw [mem_closedBall,dist_zero_right]
    have hb := norm_sub_le q p
    have ht := norm_sub_le_norm_sub_add_norm_sub v (q-p) 0
    rw [sub_zero,sub_zero] at ht
    linarith only [H.1,H.2,hb,ht,hv]
  · change 1/2 ≤ slope v
    have h0 := abs_le.mp ((norm_le_pi_norm (v-(q-p)) 0).trans hv)
    have h1 := abs_le.mp ((norm_le_pi_norm (v-(q-p)) 1).trans hv)
    have hs := pair_slope h
    rw [slope_apply] at hs ⊢
    simp only [Pi.sub_apply] at *
    linarith only [hs,h0.1,h1.2]

private theorem pair_phase {a r ε δ : ℝ} {p q : Point}
    (c : ChordSolution (quarticSpray a) r p q δ) (hp : (p,q) ∈ boxPairs)
    (hr : 0 < r) (hrε : r*7 ≤ ε) (hδ : δ ≤ 1/100) (t : Time) :
    ‖c.position t‖ ≤ 7 ∧
      (r • c.position t,c.velocity t) ∈ closedBall 0 ε ×ˢ velocities ∧
      ((0 : Point),q-p) ∈ closedBall 0 ε ×ˢ velocities := by
  have hD := pair_norm hp
  have hn := (c.near_flat t).trans hδ
  have hlin : ‖p + (t : ℝ) • (q-p)‖ ≤ 6 := by
    apply (norm_add_le ..).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.2.1]
    have H := (mul_le_of_le_one_left (norm_nonneg (q-p)) t.2.2).trans (norm_sub_le q p)
    linarith only [H,hD.1,hD.2]
  have hx : ‖c.position t‖ ≤ 7 := by
    have H := norm_sub_le_norm_sub_add_norm_sub (c.position t) (p+(t : ℝ) • (q-p)) 0
    rw [sub_zero,sub_zero] at H
    linarith only [H,hn,hlin]
  have H := (c.velocity - ContinuousMap.const Time (q-p)).norm_coe_le_norm t
  have hnorm := mem_closedBall.mp c.speed
  rw [dist_eq_norm] at hnorm
  refine ⟨hx,⟨?_, pair_velocity hp ((H.trans hnorm).trans hδ)⟩,
    ⟨mem_closedBall_self (by linarith),pair_velocity hp (by simp)⟩⟩
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  exact (mul_le_mul_of_nonneg_left hx hr.le).trans hrε

private theorem pair_height {a r ε δ M : ℝ} {K : ℝ≥0} {p q : Point}
    (c : ChordSolution (quarticSpray a) r p q δ) (hp : (p,q) ∈ boxPairs)
    (hr : 0 < r) (hrε : r*7 ≤ ε) (hδ : δ ≤ 1/100)
    (hM : 0 ≤ M)
    (hG : LipschitzOnWith K (fun z : Point × Point => quarticSpray a z.1 z.2)
        (closedBall 0 ε ×ˢ velocities))
    (hB : ∀ z ∈ closedBall 0 ε ×ˢ velocities, ‖quarticSpray a z.1 z.2‖ ≤ M)
    (t : Time) :
    |c.position t 2/r - ((1-(t : ℝ))*(p 2/r) + (t : ℝ)*(q 2/r) +
      (t : ℝ)*(1-(t : ℝ))*quarticSpray a 0 (q-p) 2)| ≤ 4*(K : ℝ)*(7+4*M)*r := by
  have ht0 : time 0 = t₀ := time_eq t₀.2
  have ht1 : time 1 = t₁ := time_eq t₁.2
  have ht : time (t : ℝ) = t := time_eq t.2
  have hx (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1) : ‖c.position (time s)‖ ≤ 7 :=
    (pair_phase c hp hr hrε hδ (time s)).1
  have hb (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1) :=
    hB _ (pair_phase c hp hr hrε hδ (time s)).2.1
  have hl (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1) :
      |quarticSpray a (r • c.position (time s)) (c.velocity (time s)) 2 -
        quarticSpray a 0 (c.position (time 1) - c.position (time 0)) 2| ≤
      (K : ℝ)*(‖r • c.position (time s)‖ +
        ‖c.velocity (time s) - (c.position (time 1) - c.position (time 0))‖) := by
    rw [ht0,ht1,c.start,c.finish]
    have H := hG.dist_le_mul _ (pair_phase c hp hr hrε hδ (time s)).2.1 _
      (pair_phase c hp hr hrε hδ (time s)).2.2
    rw [Prod.dist_eq,dist_zero_right,dist_eq_norm (c.velocity (time s)),dist_eq_norm] at H
    exact ((norm_le_pi_norm _ 2).trans H).trans
      (mul_le_mul_of_nonneg_left (max_le_iff.2 ⟨le_add_of_nonneg_right (norm_nonneg _),
        le_add_of_nonneg_left (norm_nonneg _)⟩) K.coe_nonneg)
  have H := (scaled_chord_height hr (by norm_num : (0 : ℝ) ≤ 7) hM K.coe_nonneg
    c.position_deriv c.velocity_deriv hx hb hl t.2).2
  simp only [Function.comp_apply,ht,ht0,ht1,c.start,c.finish] at H
  exact H

private def parameterBox : Set (Plane × ℝ) :=
  closedBall centroid boxRadius ×ˢ Icc (1/2 : ℝ) (3/5)

private theorem fractions (x : parameterBox) :
    x.1.1.1/(1-x.1.2) ∈ Icc (0 : ℝ) 1 ∧ x.1.1.2/x.1.2 ∈ Icc (0 : ℝ) 1 ∧
      1/2 ≤ x.1.1.2/x.1.2 := by
  obtain ⟨hl,hu⟩ := edge_fractions_interior (by norm_num [boxRadius]) x.2.1 x.2.2
  have hb : ‖x.1.1-centroid‖ ≤ boxRadius := by
    simpa [dist_eq_norm] using x.2.1
  have hy : |x.1.1.2-1/3| ≤ boxRadius := (norm_snd_le _).trans hb
  refine ⟨⟨hl.1.le,hl.2.le⟩,⟨hu.1.le,hu.2.le⟩,
    (le_div_iff₀ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) x.2.2.1)).2 ?_⟩
  have H := x.2.2.2
  have H' := (abs_le.mp hy).1
  norm_num [boxRadius] at H'
  linarith

private theorem join_pair {a r dl dr : ℝ}
    (L : ChordSolution (quarticSpray a) r apex 0 dl)
    (R : ChordSolution (quarticSpray a) r apex (planeVector 1 0) dr)
    (hdl : dl ≤ 1/100) (hdr : dr ≤ 1/100) {s u : Time} (hu : 1/2 ≤ (u : ℝ)) :
    (L.position s,R.position u) ∈ boxPairs := by
  have Hl := (L.near_flat s).trans hdl
  have Hr := (R.near_flat u).trans hdr
  rw [left_flat] at Hl
  rw [right_flat] at Hr
  refine Or.inr ⟨?_,?_⟩
  · rw [mem_closedBall,Prod.dist_eq]
    change max (dist (L.position s) 0) (dist (R.position u) 0) ≤ 2
    simp only [dist_zero_right,max_le_iff]
    have hb (x y : Point) (hxy : ‖x-y‖ ≤ 1/100) (hy : ‖y‖ ≤ 1) : ‖x‖ ≤ 2 := by
      have H := norm_sub_le_norm_sub_add_norm_sub x y 0
      rw [sub_zero,sub_zero] at H
      linarith only [H,hxy,hy]
    exact ⟨hb _ _ Hl (left_flat_norm s),hb _ _ Hr (right_flat_norm u)⟩
  · have h₁ : |L.position s 0| ≤ 1/100 := by
      simpa [leftEdge] using (norm_le_pi_norm (L.position s-leftEdge s) 0).trans Hl
    have h₂ : |R.position u 0-(u : ℝ)| ≤ 1/100 := by
      simpa [rightEdge] using (norm_le_pi_norm (R.position u-rightEdge u) 0).trans Hr
    change 1/4 ≤ R.position u 0-L.position s 0
    linarith only [hu,(abs_le.mp h₁).2,(abs_le.mp h₂).1]

private theorem nominal_velocity {s u : Time} (hu : 1/2 ≤ (u : ℝ)) :
    rightEdge u-leftEdge s ∈ velocities := by
  have hn := (norm_sub_le (rightEdge u) (leftEdge s)).trans
    (add_le_add (right_flat_norm u) (left_flat_norm s))
  refine ⟨?_,?_⟩
  · rw [mem_closedBall,dist_zero_right]
    linarith
  · change 1/2 ≤ slope (rightEdge u-leftEdge s)
    rw [slope_apply]
    simp only [Pi.sub_apply,leftEdge,rightEdge,planeVector_zero,planeVector_one]
    linarith only [hu,s.2.2]

private theorem flat_delta (p q : Point) (t : ℝ) :
    p + t • (q-p) = (1-t) • p + t • q := by
  rw [smul_sub,sub_smul,one_smul]
  abel

private def hor : Point →L[ℝ] Plane :=
  let p₀ : Point →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p₁ : Point →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  (-(p₀+p₁)).prod p₀

private theorem hor_apply (p : Point) : hor p = (-(p 0+p 1),p 0) := by simp [hor]

private theorem hor_bound (p : Point) : ‖hor p‖ ≤ 2*‖p‖ := by
  rw [hor_apply,Prod.norm_def,max_le_iff]
  have h0 := norm_le_pi_norm p 0
  have h1 := norm_le_pi_norm p 1
  simp only [norm_neg]
  refine ⟨(norm_add_le ..).trans ?_,?_⟩ <;> linarith [norm_nonneg p]

private theorem normalized_scale {r : ℝ} (hr : 0 < r) (p : Point) :
    normalized r (r • p) = ((1,0) + hor p,p 2/r) := by
  unfold normalized
  rw [hor_apply]
  simp only [Pi.smul_apply,smul_eq_mul,Prod.mk_add_mk,zero_add]
  congr 1
  · apply Prod.ext <;> dsimp <;> field_simp [hr.ne']
    ring
  · field_simp [hr.ne']; ring

private theorem weighted_bound {u v w : ℝ} (hu : |u| ≤ w) (hv : |v| ≤ w)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |(1-t)*u+t*v| ≤ w := by
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
  calc
    _ ≤ (1-t)*w+t*w :=
      add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left hv ht.1)
    _ = _ := by ring

private theorem weight_norm_bound {u v : Point} {w t : ℝ}
    (hu : ‖u‖ ≤ w) (hv : ‖v‖ ≤ w) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(1-t) • u + t • v‖ ≤ w := by
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
  calc
    _ ≤ (1-t)*w+t*w :=
      add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left hv ht.1)
    _ = _ := by ring

private theorem weighted_height_error {u u' v v' w w' z H J t : ℝ}
    (hu : |u-u'| ≤ H) (hv : |v-v'| ≤ H) (hw : |w-w'| ≤ J)
    (hz : |z-((1-t)*u+t*v+t*(1-t)*w)| ≤ H) (ht : t ∈ Icc (0 : ℝ) 1) :
    |z-((1-t)*u'+t*v'+t*(1-t)*w')| ≤ 2*H+J := by
  have hw' : |t*(1-t)*(w-w')| ≤ J := by
    have T : 0 ≤ t*(1-t) := by nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    have T' : t*(1-t) ≤ 1 := by nlinarith [sq_nonneg t,ht.2]
    rw [abs_mul,abs_of_nonneg T]
    exact (mul_le_of_le_one_left (abs_nonneg _) T').trans hw
  rw [show z-((1-t)*u'+t*v'+t*(1-t)*w') =
    (z-((1-t)*u+t*v+t*(1-t)*w)) + (((1-t)*(u-u')+t*(v-v'))+t*(1-t)*(w-w')) by ring]
  have H := (abs_add_le ((1-t)*(u-u')+t*(v-v')) (t*(1-t)*(w-w'))).trans
    (add_le_add (weighted_bound hu hv ht) hw')
  exact (abs_add_le ..).trans (by linarith only [hz,H])

private theorem chord_position_error_sum {a r : ℝ} {e : Point × Point} {δ : ℝ}
    (c : ChordSolution (quarticSpray a) r e.1 e.2 δ) (t : Time) :
    c.position t = (1-(t : ℝ)) • e.1 + (t : ℝ) • e.2 + c.flatError t := by
  rw [c.flatError_apply,flat_delta]
  abel

private theorem edge_time {G : Point → Point → Point} {r δ : ℝ} {p q : Point}
    (c : ChordSolution G r p q δ) {A : ℝ}
    (hA : ‖c.velocity - ContinuousMap.const Time (q-p)‖ ≤ A)
    (hΔ : ‖q-p‖ ≤ 1) (s t : Time) :
    dist (c.position t) (c.position s) ≤ (1+A)*|(t : ℝ)-(s : ℝ)| := by
  rw [dist_eq_norm,show c.position t-c.position s =
      ((t : ℝ)-(s : ℝ)) • (q-p) + (c.flatError t-c.flatError s) by
        rw [c.flatError_apply,c.flatError_apply,sub_smul]; abel]
  apply (norm_add_le ..).trans
  rw [norm_smul,Real.norm_eq_abs]
  have h := c.flatError_time_bound hA s t
  have H := mul_le_mul_of_nonneg_left hΔ (abs_nonneg ((t : ℝ)-(s : ℝ)))
  nlinarith only [H,h]

private theorem endpoint_stage {a r η : ℝ}
    {dl dr δ : ℝ} (L : ChordSolution (quarticSpray a) r apex 0 dl)
    (R : ChordSolution (quarticSpray a) r apex (planeVector 1 0) dr)
    (s u : Time) (c : ChordSolution (quarticSpray a) r (L.position s) (R.position u) δ)
    (hL : MinimizingIn a (ball 0 η) L.physical)
    (hR : MinimizingIn a (ball 0 η) R.physical)
    (hc : MinimizingIn a (ball 0 η) c.physical) (t : Time) :
    r • c.position t ∈ localStage a (ball 0 η) {0,r • planeVector 1 0,r • apex} 2 := by
  have hA : r • apex ∈ ({0,r • planeVector 1 0,r • apex} : Set Point) := by simp
  have hB : (r • (0 : Point)) ∈ ({0,r • planeVector 1 0,r • apex} : Set Point) := by simp
  have hC : r • planeVector 1 0 ∈ ({0,r • planeVector 1 0,r • apex} : Set Point) := by simp
  exact mem_localStage_of_minimizer
    (mem_localStage_of_minimizer hA hB hL (mem_range_self s))
    (mem_localStage_of_minimizer hA hC hR (mem_range_self u)) hc (mem_range_self t)

set_option maxHeartbeats 1000000 in
/-- The actual quartic minimizers fill the explicit box in their intrinsic
second hull stage at every sufficiently small positive scale. -/
theorem quartic_second_stage_box {a : ℝ} (ha : 0 < a) :
    ∃ η > 0, ∀ᶠ r : ℝ in 𝓝 0, 0 < r →
      physicalBox a boxRadius r ⊆ localStage a (ball 0 η) {0, r • planeVector 1 0, r • apex} 2 := by
  classical
  obtain ⟨ε,hε,M,K,hM,hG,hB⟩ := phase_bounds a
  obtain ⟨η,hη,h⟩ := uniform_quartic_minimizers a boxPairs_compact boxPairs_separated
    (ζ := 1/100) (by norm_num)
  let H : ℝ := 4*(K : ℝ)*(7+4*M)
  have hn (B e : ℝ) (he : 0 < e) : ∀ᶠ r : ℝ in 𝓝 0, B*r ≤ e :=
    (((continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
      (by simpa using he : B*0 < e))).mono fun _ h => h.le
  refine ⟨η,hη,?_⟩
  filter_upwards [h,hn 1 1 (by norm_num),hn 7 ε hε,hn (4*M) 1 (by norm_num),
    hn (4*(K : ℝ)) (1/2) (by norm_num),
    hn (24*M+288*(K : ℝ)) (1/2) (by norm_num),
    hn (16*M) (boxRadius/4) (by norm_num [boxRadius]),
    hn (2*H+8*(K : ℝ)*M) (a/30) (by positivity)] with r h hr₁ hrε hrM hrK hrLip hrCent hrH hr
  have hr₁' : r ≤ 1 := by linarith
  have hrε' : r*7 ≤ ε := by linarith
  have hrK' : 4*r*(K : ℝ) ≤ 1/2 := by linarith
  let Lp : boxPairs := ⟨(apex,0),Or.inl (Or.inl rfl)⟩
  let Rp : boxPairs := ⟨(apex,planeVector 1 0),Or.inl (Or.inr rfl)⟩
  have hsupply (e : boxPairs) := h e.1 e.2 hr
  choose δ hδ hδ' c hc using hsupply
  let L := c Lp
  let R := c Rp
  have ph (e : boxPairs) (t : Time) := pair_phase (c e) e.2 hr hrε' (hδ' e) t
  have vErr (e : boxPairs) := (c e).velocity_error_bound hr.le hM hG (fun t => (ph e t).2.1) hB
  have eBound (e : boxPairs) (t : Time) := (c e).flatError_bound hr.le hM hG
    (fun t => (ph e t).2.1) hB t
  have eLip (e f : boxPairs) := (c e).flatError_endpoint_bound (c f) hr.le hr₁' hrK'
    hG (fun t => (ph e t).2.1) (fun t => (ph f t).2.1)
  have timeLip (e : boxPairs) (hΔ : ‖e.1.2-e.1.1‖ ≤ 1) (s t : Time) :
      dist ((c e).position t) ((c e).position s) ≤ 2*|(t : ℝ)-(s : ℝ)| :=
    (edge_time (c e) (vErr e) hΔ s t).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hrM]) (abs_nonneg _))
  have hlΔ : (0 : Point)-apex = planeVector 0 (-1) := by
    funext i; fin_cases i <;> norm_num [Pi.sub_apply,apex,planeVector,Matrix.cons_val_succ]
  have hrΔ : planeVector 1 0-apex = planeVector 1 (-1) := by
    funext i; fin_cases i <;> norm_num [Pi.sub_apply,apex,planeVector,Matrix.cons_val_succ]
  have hlNorm : ‖Lp.1.2-Lp.1.1‖ ≤ 1 := by
    change ‖(0 : Point)-apex‖ ≤ 1
    rw [hlΔ]
    exact (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
      (fun i => by fin_cases i <;> norm_num [Real.norm_eq_abs,planeVector,Matrix.cons_val_succ])
  have hrNorm : ‖Rp.1.2-Rp.1.1‖ ≤ 1 := by
    change ‖planeVector 1 0-apex‖ ≤ 1
    rw [hrΔ]
    exact (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
      (fun i => by fin_cases i <;> norm_num [Real.norm_eq_abs,planeVector,Matrix.cons_val_succ])
  let s (x : parameterBox) : Time := ⟨x.1.1.1/(1-x.1.2),(fractions x).1⟩
  let u (x : parameterBox) : Time := ⟨x.1.1.2/x.1.2,(fractions x).2.1⟩
  let t (x : parameterBox) : Time := ⟨x.1.2,
    ⟨by linarith [x.2.2.1],by linarith [x.2.2.2]⟩⟩
  let e (x : parameterBox) : boxPairs :=
    ⟨(L.position (s x),R.position (u x)),
      join_pair L R (hδ' Lp) (hδ' Rp) (fractions x).2.2⟩
  let P (x : parameterBox) : Point := (c (e x)).position (t x)
  let F (x : Plane × ℝ) := if hx : x ∈ parameterBox then normalized r (r • P ⟨x,hx⟩) else 0
  have f_eq (x : parameterBox) : F x = ((1,0) + hor (P x),P x 2/r) := by
    simpa only [F,dif_pos x.2] using normalized_scale hr (P x)
  have tcont : Continuous t := continuous_subtype_val.snd.subtype_mk _
  have scont : Continuous s := ((continuous_subtype_val.fst.fst).div
    (continuous_const.sub continuous_subtype_val.snd) (by intro x; linarith [x.2.2.2])).subtype_mk _
  have ucont : Continuous u := ((continuous_subtype_val.fst.snd).div
    continuous_subtype_val.snd (by intro x; linarith [x.2.2.1])).subtype_mk _
  have econt : Continuous e :=
    ((L.position.continuous.comp scont).prodMk (R.position.continuous.comp ucont)).subtype_mk _
  have errCont : Continuous (fun e : boxPairs => (c e).flatError) := by
    let B : ℝ≥0 := ⟨24*r*(K : ℝ),by positivity⟩
    exact (LipschitzWith.of_dist_le_mul (K := B) (fun e f => by
      simpa only [dist_eq_norm,Subtype.coe_mk,B] using eLip e f)).continuous
  have evalCont : Continuous (fun w : Curve × Time => w.1 w.2) := continuous_eval
  have Pcont : Continuous P := by
    have hu := (L.position.continuous.comp scont)
    have hv := (R.position.continuous.comp ucont)
    have hw := evalCont.comp ((errCont.comp econt).prodMk tcont)
    have ht := continuous_subtype_val.comp tcont
    convert (((continuous_const.sub ht).smul hu).add (ht.smul hv)).add hw using 1
    funext x
    exact chord_position_error_sum (c (e x)) (t x)
  have hF : ContinuousOn F parameterBox := continuousOn_iff_continuous_restrict.2 (by
    change Continuous (fun x : parameterBox => F x)
    simp_rw [f_eq]
    exact (continuous_const.add (hor.continuous.comp Pcont)).prodMk
      (((continuous_apply 2).comp Pcont).div_const r))
  let E (x : parameterBox) :=
    (1-(t x : ℝ)) • L.flatError (s x) + (t x : ℝ) • R.flatError (u x) +
      (c (e x)).flatError (t x)
  have hproj (x : parameterBox) : (F x).1-x.1.1 = hor (E x) := by
    rw [f_eq]
    have hX : P x = (1-(t x : ℝ)) • leftEdge (s x) + (t x : ℝ) • rightEdge (u x) + E x := by
      dsimp [E]
      rw [show P x = (c (e x)).position (t x) from rfl, chord_position_error_sum]
      change (1-(t x : ℝ)) • L.position (s x) + (t x : ℝ) • R.position (u x) +
        (c (e x)).flatError (t x) = _
      rw [show L.position (s x) = leftEdge (s x) + L.flatError (s x) by
          rw [L.flatError_apply,left_flat]; abel,
        show R.position (u x) = rightEdge (u x) + R.flatError (u x) by
          rw [R.flatError_apply,right_flat]; abel, smul_add, smul_add]
      abel
    have HN := nominal_projection x.1.1 x.2.2
    have HN' : (1,0) + hor ((1-(t x : ℝ)) • leftEdge (s x) + (t x : ℝ) • rightEdge (u x))
        = x.1.1 := by
      rw [hor_apply,Prod.mk_add_mk,zero_add]
      change (_,_) = _
      rw [← sub_eq_add_neg]
      exact HN
    change (1,0) + hor (P x) - x.1.1 = _
    rw [hX,map_add,← add_assoc,HN']
    abel
  have frac (x y : parameterBox) (ht : x.1.2 = y.1.2) :
      |(s x : ℝ)-(s y : ℝ)| ≤ 3*dist x.1.1 y.1.1 ∧
      |(u x : ℝ)-(u y : ℝ)| ≤ 3*dist x.1.1 y.1.1 := by
    have hx : |x.1.1.1-y.1.1.1| ≤ dist x.1.1 y.1.1 := by
      rw [Prod.dist_eq,Real.dist_eq]
      exact le_max_left _ _
    have hy : |x.1.1.2-y.1.1.2| ≤ dist x.1.1 y.1.1 := by
      rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
      exact le_max_right _ _
    have ht0 : 0 < 1-x.1.2 := by linarith [x.2.2.2]
    have ht1 : 0 < x.1.2 := by linarith [x.2.2.1]
    constructor
    · change |x.1.1.1/(1-x.1.2)-y.1.1.1/(1-y.1.2)| ≤ _
      rw [← ht,← sub_div,abs_div,abs_of_pos ht0,div_le_iff₀ ht0]
      have hD : 0 ≤ dist x.1.1 y.1.1 := dist_nonneg
      have hT : 1 ≤ 3*(1-x.1.2) := by linarith [x.2.2.2]
      exact hx.trans (by nlinarith only [mul_le_mul_of_nonneg_right hT hD])
    · change |x.1.1.2/x.1.2-y.1.1.2/y.1.2| ≤ _
      rw [← ht,← sub_div,abs_div,abs_of_pos ht1,div_le_iff₀ ht1]
      have hD : 0 ≤ dist x.1.1 y.1.1 := dist_nonneg
      have hT : 1 ≤ 3*x.1.2 := by linarith [x.2.2.1]
      exact hy.trans (by nlinarith only [mul_le_mul_of_nonneg_right hT hD])
  have hELip (x y : parameterBox) (ht : x.1.2 = y.1.2) :
      ‖E x-E y‖ ≤ (12*M+144*(K : ℝ))*r*dist x.1.1 y.1.1 := by
    let D := dist x.1.1 y.1.1
    have hD : 0 ≤ D := dist_nonneg
    have ht' : t x = t y := Subtype.ext ht
    obtain ⟨hS,hU⟩ := frac x y ht
    have hLeft := (L.flatError_time_bound (vErr Lp) (s y) (s x)).trans
      (mul_le_mul_of_nonneg_right hS (by positivity : 0 ≤ 4*r*M))
    have hRight := (R.flatError_time_bound (vErr Rp) (u y) (u x)).trans
      (mul_le_mul_of_nonneg_right hU (by positivity : 0 ≤ 4*r*M))
    have he : dist (e x).1 (e y).1 ≤ 6*D := by
      rw [Prod.dist_eq,max_le_iff]
      exact ⟨(timeLip Lp hlNorm (s y) (s x)).trans (by linarith only [hS]),
        (timeLip Rp hrNorm (u y) (u x)).trans (by linarith only [hU])⟩
    have hJoin := (((c (e x)).flatError-(c (e y)).flatError).norm_coe_le_norm (t x)).trans
      ((eLip (e x) (e y)).trans (mul_le_mul_of_nonneg_left he (by positivity)))
    have hh := weight_norm_bound hLeft hRight (t x).2
    dsimp [E]
    rw [← ht',add_sub_add_comm,add_sub_add_comm,← smul_sub,← smul_sub]
    apply (norm_add_le ..).trans
    have ht2 := add_le_add hh hJoin
    exact ht2.trans_eq (by dsimp only [D]; ring)
  have hLip (tt : ℝ) (htt : tt ∈ Icc (1/2 : ℝ) (3/5)) :
      LipschitzOnWith (1/2 : ℝ≥0) (fun z => (F (z,tt)).1-z) (closedBall centroid boxRadius) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    let X : parameterBox := ⟨(x,tt),⟨hx,htt⟩⟩
    let Y : parameterBox := ⟨(y,tt),⟨hy,htt⟩⟩
    change dist ((F X).1-X.1.1) ((F Y).1-Y.1.1) ≤ _
    rw [hproj X,hproj Y,dist_eq_norm,← map_sub]
    refine (hor_bound _).trans ((mul_le_mul_of_nonneg_left (hELip X Y rfl) (by norm_num)).trans ?_)
    change 2*((12*M+144*(K : ℝ))*r*dist x y) ≤ (1/2)*dist x y
    have H : 2*((12*M+144*(K : ℝ))*r) ≤ 1/2 := by linarith only [hrLip]
    nlinarith only [mul_le_mul_of_nonneg_right H (dist_nonneg (x := x) (y := y))]
  have hcenter (tt : ℝ) (htt : tt ∈ Icc (1/2 : ℝ) (3/5)) :
      ‖(F (centroid,tt)).1-centroid‖ ≤ boxRadius/4 := by
    let X : parameterBox := ⟨(centroid,tt),⟨mem_closedBall_self (by norm_num [boxRadius]),htt⟩⟩
    change ‖(F X).1-X.1.1‖ ≤ _
    rw [hproj X]
    have hh := weight_norm_bound (eBound Lp (s X)) (eBound Rp (u X)) (t X).2
    have hb := eBound (e X) (t X)
    have he' : ‖E X‖ ≤ 8*r*M := (norm_add_le ..).trans (by linarith only [hh,hb])
    exact (hor_bound _).trans (by linarith only [he',hrCent])
  have height (x : parameterBox) :
      |(F x).2-leadingHeight a x.1.1 x.1.2| ≤ a/30 := by
    have hl := pair_height L Lp.2 hr hrε' (hδ' Lp) hM hG hB (s x)
    have hr' := pair_height R Rp.2 hr hrε' (hδ' Rp) hM hG hB (u x)
    change |L.position (s x) 2/r - ((1-(s x : ℝ))*(apex 2/r) + (s x : ℝ)*((0 : Point) 2/r) +
      (s x : ℝ)*(1-(s x : ℝ))*quarticSpray a 0 ((0 : Point)-apex) 2)| ≤ H*r at hl
    change |R.position (u x) 2/r - ((1-(u x : ℝ))*(apex 2/r) +
      (u x : ℝ)*(planeVector 1 0 2/r) +
      (u x : ℝ)*(1-(u x : ℝ))*quarticSpray a 0 (planeVector 1 0-apex) 2)| ≤ H*r at hr'
    rw [hlΔ] at hl
    rw [hrΔ] at hr'
    simp only [apex,planeVector_two,Pi.zero_apply,zero_div,mul_zero,add_zero,zero_add] at hl hr'
    have hjoin := pair_height (c (e x)) (e x).2 hr hrε' (hδ' (e x)) hM hG hB (t x)
    have hFroz := hG.dist_le_mul (0,(e x).1.2-(e x).1.1) (ph (e x) (t x)).2.2
      (0,rightEdge (u x)-leftEdge (s x))
      ⟨mem_closedBall_self hε.le,nominal_velocity (fractions x).2.2⟩
    rw [Prod.dist_eq] at hFroz
    simp only [dist_self,dist_eq_norm,max_eq_right (norm_nonneg _)] at hFroz
    have hbL := eBound Lp (s x)
    have hbR := eBound Rp (u x)
    rw [L.flatError_apply,left_flat] at hbL
    rw [R.flatError_apply,right_flat] at hbR
    have hDiff : ‖((e x).1.2-(e x).1.1)-(rightEdge (u x)-leftEdge (s x))‖ ≤ 8*r*M := by
      change ‖(R.position (u x)-L.position (s x))-(rightEdge (u x)-leftEdge (s x))‖ ≤ _
      rw [sub_sub_sub_comm]
      exact (norm_sub_le ..).trans (by linarith only [hbL,hbR])
    have hval : |quarticSpray a 0 ((e x).1.2-(e x).1.1) 2 -
      quarticSpray a 0 (rightEdge (u x)-leftEdge (s x)) 2| ≤ 8*(K : ℝ)*M*r :=
      ((norm_le_pi_norm _ 2).trans hFroz).trans (by
        have hK := mul_le_mul_of_nonneg_left hDiff K.coe_nonneg
        linarith only [hK])
    rw [f_eq,leadingHeight_eq_frozenSprays a (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2)
      (fractions x).2.2)]
    have HE := weighted_height_error hl hr' hval hjoin (t x).2
    have HE' := HE.trans (show 2*(H*r) + 8*(K : ℝ)*M*r ≤ a/30 by linarith only [hrH])
    convert HE' using 1
    congr 1
    congr 1
    change _ = (1-(t x : ℝ))*((s x : ℝ)*(1-(s x : ℝ)) * _) +
      (t x : ℝ)*((u x : ℝ)*(1-(u x : ℝ)) * _) +
      (t x : ℝ)*(1-(t x : ℝ))*_
    dsimp [t,s,u]
    ring
  have himage : MapsTo F parameterBox
      (normalized r '' localStage a (ball 0 η) {0,r • planeVector 1 0,r • apex} 2) := by
    intro xx hxx
    let x : parameterBox := ⟨xx,hxx⟩
    refine ⟨r • P x, endpoint_stage L R (s x) (u x) (c (e x)) (hc Lp) (hc Rp)
      (hc (e x)) (t x),?_⟩
    simp only [F,dif_pos hxx,x]
  obtain ⟨h₀,h₁⟩ := numeric_box_controls
  exact physicalBox_subset ha (by norm_num [boxRadius]) hr hF hLip hcenter h₀ h₁
    (fun z hz tt htt => height ⟨(z,tt),⟨hz,by
      rcases htt with ht|ht <;> rw [ht] <;> norm_num⟩⟩) himage

theorem quartic_second_stage_content {a : ℝ} (ha : 0 < a) :
    ∃ η > 0, ∀ᶠ r : ℝ in 𝓝 0, 0 < r →
      ENNReal.ofReal (a*r^4/9600000000000) ≤
        content3 (localStage a (ball 0 η) {0, r • planeVector 1 0, r • apex} 2) := by
  obtain ⟨η,hη,h⟩ := quartic_second_stage_box ha
  refine ⟨η,hη,?_⟩
  filter_upwards [h] with r h hr
  convert content3_lower ha.le (by norm_num [boxRadius]) hr.le (h hr) using 1
  norm_num [boxRadius]
  ring_nf

end KKM.QuarticFinslerThickness
