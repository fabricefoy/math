import QuarticFinslerSpray
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Topology.MetricSpace.Contracting

/-! A contraction for the two-endpoint equation on the full unit interval. -/

noncomputable section
open Filter Set Metric MeasureTheory Function
open scoped Topology Interval NNReal

namespace KKM.QuarticFinslerThickness

abbrev Time := Set.Icc (0 : ℝ) 1
abbrev Curve := C(Time, Point)

def t₀ : Time := ⟨0, by norm_num⟩
def t₁ : Time := ⟨1, by norm_num⟩
def time (s : ℝ) : Time := projIcc 0 1 zero_le_one s

theorem time_eq {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    time s = ⟨s,hs⟩ := projIcc_of_mem zero_le_one hs

theorem continuous_extend (v : Curve) : Continuous (v ∘ time) :=
  v.continuous.comp (continuous_projIcc (h := zero_le_one))

def primitive (v : Curve) : Curve where
  toFun t := ∫ s in (0 : ℝ)..(t : ℝ), v (time s)
  continuous_toFun := (intervalIntegral.continuous_primitive
    (continuous_extend v).intervalIntegrable 0).comp continuous_subtype_val

private theorem primitive_zero (v : Curve) : primitive v t₀ = 0 := by
  simp [primitive,t₀]

private theorem primitive_sub (v w : Curve) : primitive (v-w) = primitive v-primitive w := by
  apply ContinuousMap.ext
  intro t
  exact intervalIntegral.integral_sub (μ := volume) ((continuous_extend v).intervalIntegrable _ _)
    ((continuous_extend w).intervalIntegrable _ _)

private theorem primitive_const (w : Point) (t : Time) :
    primitive (ContinuousMap.const Time w) t = (t : ℝ) • w := by
  change (∫ _ in (0 : ℝ)..(t : ℝ), w) = _
  rw [intervalIntegral.integral_const, sub_zero]

private theorem primitive_bound (v : Curve) : ‖primitive v‖ ≤ ‖v‖ := by
  refine ((ContinuousMap.norm_le _) (norm_nonneg _)).2 fun t => ?_
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := (t : ℝ)) (f := v ∘ time) (fun _ _ => v.norm_coe_le_norm _)
  rw [sub_zero, abs_of_nonneg t.2.1] at h
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _) t.2.2)

private theorem primitive_deriv (v : Curve) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (primitive v ∘ time) (v (time t)) (Icc 0 1) t := by
  have hc := continuous_extend v
  have h := intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) (b := t)
    (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  refine h.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ ht
  filter_upwards [self_mem_nhdsWithin] with s hs
  change (∫ x in (0 : ℝ)..(time s : ℝ), v (time x)) = _
  rw [show (time s : ℝ) = s from congrArg Subtype.val (time_eq hs)]
  rfl

theorem primitive_eq_sub {X V : Curve}
    (hX : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (X ∘ time) (V (time t)) (Icc 0 1) t)
    (t : Time) : primitive V t = X t-X t₀ := by
  change (∫ s in (0 : ℝ)..(t : ℝ), (V ∘ time) s) = _
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right (a := (0 : ℝ)) (b := (t : ℝ))
    ((continuous_extend X).continuousOn)
    (fun s hs => by
      rw [min_eq_left t.2.1,max_eq_right t.2.1] at hs
      have hh := hX s ⟨hs.1.le,hs.2.le.trans t.2.2⟩
      exact hh.mono_of_mem_nhdsWithin (by
        have hI : Icc (0 : ℝ) 1 ∈ 𝓝 s := Icc_mem_nhds hs.1 (hs.2.trans_le t.2.2)
        exact mem_nhdsWithin_of_mem_nhds hI))
    ((continuous_extend V).intervalIntegrable _ _)
  simp only [Function.comp_apply] at h
  rw [show time (t : ℝ) = t from time_eq t.2, show time 0 = t₀ from time_eq t₀.2] at h
  exact h

private def correction (A : Curve) : Curve :=
  primitive A-ContinuousMap.const Time (primitive (primitive A) t₁)

private theorem primitive_correction_one (A : Curve) : primitive (correction A) t₁ = 0 := by
  rw [correction,primitive_sub]
  simp [primitive_const,t₁]

private theorem correction_sub (A B : Curve) : correction (A-B) = correction A-correction B := by
  simp only [correction,primitive_sub,ContinuousMap.sub_apply]
  apply ContinuousMap.ext
  intro t
  simp only [ContinuousMap.sub_apply,ContinuousMap.const_apply]
  abel

private theorem correction_bound (A : Curve) : ‖correction A‖ ≤ 2*‖A‖ := by
  refine ((ContinuousMap.norm_le _) (by positivity)).2 fun t => ?_
  apply (norm_sub_le _ _).trans
  have h₁ := ((primitive A).norm_coe_le_norm t).trans (primitive_bound A)
  have h₂ := ((primitive (primitive A)).norm_coe_le_norm t₁).trans
    ((primitive_bound (primitive A)).trans (primitive_bound A))
  simp only [ContinuousMap.const_apply]
  linarith

/-- A solution in a given uniform velocity neighborhood. Positions and
velocities are continuous maps on the full closed interval. -/
structure ChordSolution (G : Point → Point → Point) (r : ℝ) (u v : Point) (δ : ℝ) where
  position : Curve
  velocity : Curve
  start : position t₀ = u
  finish : position t₁ = v
  speed : velocity ∈ closedBall (ContinuousMap.const Time (v-u)) δ
  position_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt (position ∘ time) (velocity (time t)) (Icc 0 1) t
  velocity_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt (velocity ∘ time)
      ((-2*r) • G (r • position (time t)) (velocity (time t))) (Icc 0 1) t

/-- The boundary conditions are built into the velocity correction. A
uniform bound on the spray sends the velocity ball into itself, and a
uniform Lipschitz bound makes the map a contraction. -/
theorem exists_unique_chord_in_ball {G : Point → Point → Point} {r : ℝ} {u v : Point}
    {δ M : ℝ} {K : ℝ≥0} {S : Set (Point × Point)}
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hG : LipschitzOnWith K (fun p : Point × Point => G p.1 p.2) S)
    (hB : ∀ p ∈ S, ‖G p.1 p.2‖ ≤ M)
    (hPhase : ∀ w ∈ closedBall (ContinuousMap.const Time (v-u)) δ, ∀ t : Time,
      (r • (u+primitive w t),w t) ∈ S)
    (hsize : 4*r*M ≤ δ) (hcon : 4*r*(K : ℝ) < 1) :
    ∃ c : ChordSolution G r u v δ, ∀ c' : ChordSolution G r u v δ,
      c'.position = c.position ∧ c'.velocity = c.velocity := by
  classical
  let d := ContinuousMap.const Time (v-u)
  let D := closedBall d δ
  let acc (w : Curve) (hw : w ∈ D) : Curve :=
    ⟨fun t => (-2*r) • G (r • (u+primitive w t)) (w t),
      continuous_iff_continuousOn_univ.mpr (continuousOn_const.smul
        (hG.continuousOn.comp
          ((continuous_const.smul (continuous_const.add (primitive w).continuous)).prodMk
            w.continuous).continuousOn
          (fun t _ => hPhase w hw t)))⟩
  have hab (w : Curve) (hw : w ∈ D) : ‖acc w hw‖ ≤ 2*r*M := by
    refine ((ContinuousMap.norm_le _) (by positivity)).2 fun t => ?_
    change ‖(-2*r) • G (r • (u+primitive w t)) (w t)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0),abs_of_nonneg hr]
    norm_num only [neg_neg]
    exact mul_le_mul_of_nonneg_left (hB _ (hPhase w hw t)) (by positivity)
  have hal (w : Curve) (hw : w ∈ D) (z : Curve) (hz : z ∈ D) :
      ‖acc w hw-acc z hz‖ ≤ 2*r*(K : ℝ)*‖w-z‖ := by
    refine ((ContinuousMap.norm_le _) (by positivity)).2 fun t => ?_
    simp only [ContinuousMap.sub_apply]
    change ‖(-2*r) • G (r • (u+primitive w t)) (w t) -
      (-2*r) • G (r • (u+primitive z t)) (z t)‖ ≤ _
    rw [← smul_sub,norm_smul, Real.norm_eq_abs,abs_mul,abs_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0),
      abs_of_nonneg hr,mul_assoc]
    have h := hG.dist_le_mul _ (hPhase w hw t) _ (hPhase z hz t)
    rw [dist_eq_norm, Prod.dist_eq, dist_eq_norm, dist_eq_norm, ← smul_sub, add_sub_add_left_eq_sub,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hr] at h
    have hpos : ‖primitive w t-primitive z t‖ ≤ ‖w-z‖ := by
      rw [← ContinuousMap.sub_apply,← primitive_sub]
      exact ((primitive (w-z)).norm_coe_le_norm t).trans (primitive_bound _)
    have hvel : ‖w t-z t‖ ≤ ‖w-z‖ := (w-z).norm_coe_le_norm t
    have H := h.trans (mul_le_mul_of_nonneg_left
      (max_le_iff.2 ⟨(mul_le_of_le_one_left (norm_nonneg _) hr₁).trans hpos,hvel⟩) K.coe_nonneg)
    calc
      _ = (2*r)*‖G (r • (u+primitive w t)) (w t)-G (r • (u+primitive z t)) (z t)‖ := by ring
      _ ≤ (2*r)*((K : ℝ)*‖w-z‖) := mul_le_mul_of_nonneg_left H (by positivity)
      _ = _ := by ring
  let g (w : Curve) : Curve := if hw : w ∈ D then d+correction (acc w hw) else d
  have hg (w : Curve) (hw : w ∈ D) : g w = d+correction (acc w hw) := dif_pos hw
  have hmap : MapsTo g D D := by
    intro w hw
    rw [hg w hw, show D = closedBall d δ from rfl, mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact (correction_bound _).trans ((mul_le_mul_of_nonneg_left (hab w hw) (by norm_num)).trans
      (by linarith))
  let C : ℝ≥0 := ⟨4*r*(K : ℝ),by positivity⟩
  have hcontract : ContractingWith C (hmap.restrict g D D) := by
    refine ⟨hcon,LipschitzWith.of_dist_le_mul fun w z => ?_⟩
    change dist (g w) (g z) ≤ (C : ℝ)*dist (w : Curve) z
    rw [hg w w.prop,hg z z.prop,dist_eq_norm,dist_eq_norm,add_sub_add_left_eq_sub,← correction_sub]
    exact (correction_bound _).trans ((mul_le_mul_of_nonneg_left (hal w w.prop z z.prop)
      (by norm_num)).trans_eq (by dsimp [C]; ring))
  obtain ⟨w,hw,hfix,-⟩ := hcontract.exists_fixedPoint' isClosed_closedBall.isComplete hmap
    (mem_closedBall_self hδ) (edist_ne_top _ _)
  have hw_eq : w = d+correction (acc w hw) := hfix.symm.trans (hg w hw)
  let x := ContinuousMap.const Time u + primitive w
  have hstart : x t₀ = u := by simp [x,primitive_zero]
  have hend : x t₁ = v := by
    simp only [x, ContinuousMap.add_apply, ContinuousMap.const_apply]
    rw [hw_eq,show ∀ A B : Curve, primitive (A+B) = primitive A+primitive B by
      intro A B
      have H := primitive_sub (A+B) B
      rw [add_sub_cancel_right] at H
      exact (sub_eq_iff_eq_add.mp H.symm), ContinuousMap.add_apply, primitive_correction_one, add_zero,
      primitive_const]
    simp [d,t₁]
  have hX (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (x ∘ time) (w (time t)) (Icc 0 1) t :=
    (primitive_deriv w ht).const_add u
  have hV (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (w ∘ time) ((-2*r) • G (r • x (time t)) (w (time t))) (Icc 0 1) t := by
    have H := ((primitive_deriv (acc w hw) ht).sub_const
      (primitive (primitive (acc w hw)) t₁)).const_add (v-u)
    rw [show (w ∘ time) = ((d+correction (acc w hw)) ∘ time) from congrArg (fun f : Curve => f ∘ time) hw_eq]
    exact H
  refine ⟨⟨x,w,hstart,hend,hw,hX,hV⟩,?_⟩
  intro c'
  have hx' : c'.position = ContinuousMap.const Time u + primitive c'.velocity := by
    ext t
    have h := primitive_eq_sub c'.position_deriv t
    rw [c'.start] at h
    simp [h]
  let w' := c'.velocity
  have hw' : w' ∈ D := c'.speed
  let a' := acc w' hw'
  have hA' (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (w' ∘ time) (a' (time s)) (Icc 0 1) s := by
    have H := c'.velocity_deriv s hs
    rw [hx'] at H
    exact H
  have hVel : w' = ContinuousMap.const Time (w' t₀) + primitive a' := by
    ext t
    have h := primitive_eq_sub hA' t
    simp [h]
  have hEnd' : v-u = w' t₀ + primitive (primitive a') t₁ := by
    have H := primitive_eq_sub c'.position_deriv t₁
    rw [c'.start,c'.finish,show c'.velocity = w' from rfl,hVel,
      show ∀ A B : Curve, primitive (A+B) = primitive A+primitive B by
        intro A B
        have HH := primitive_sub (A+B) B
        rw [add_sub_cancel_right] at HH
        exact (sub_eq_iff_eq_add.mp HH.symm),
      ContinuousMap.add_apply,primitive_const] at H
    simpa [t₁] using H.symm
  have hW' : IsFixedPt g w' := by
    rw [IsFixedPt,hg w' hw']
    conv_rhs => rw [hVel]
    apply ContinuousMap.ext
    intro t
    simp only [d,correction,ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.const_apply]
    rw [hEnd']
    change _ + _ + (primitive a' t - primitive (primitive a') t₁) = _
    abel
  have hsub : (⟨w',hw'⟩ : D) = ⟨w,hw⟩ := by
    apply hcontract.fixedPoint_unique'
    · exact Subtype.ext hW'
    · exact Subtype.ext hfix
  have he := congrArg Subtype.val hsub
  exact ⟨hx'.trans (by rw [show c'.velocity = w from he]), he⟩

theorem ChordSolution.near_flat {G : Point → Point → Point} {r : ℝ} {u v : Point} {δ : ℝ}
    (c : ChordSolution G r u v δ) (t : Time) :
    ‖c.position t-(u+(t : ℝ) • (v-u))‖ ≤ δ := by
  let d := ContinuousMap.const Time (v-u)
  have H := (mem_closedBall.mp c.speed)
  rw [dist_eq_norm] at H
  have hp := primitive_eq_sub c.position_deriv t
  rw [c.start] at hp
  have he : c.position t-(u+(t : ℝ) • (v-u)) = primitive (c.velocity-d) t := by
    simp only [primitive_sub,ContinuousMap.sub_apply]
    rw [hp,primitive_const]
    abel
  rw [he]
  exact ((primitive (c.velocity-d)).norm_coe_le_norm t).trans ((primitive_bound _).trans H)

private theorem norm_le_difference_add (x y : Point) : ‖x‖ ≤ ‖x-y‖+‖y‖ := by
  simpa only [sub_add_cancel] using (norm_add_le (x-y) y)

private theorem nonsingular_near (a : ℝ) {v : Point} (hv : v ≠ 0) :
    {p : Point × Point | (fundamental a p.1 p.2).det ≠ 0} ∈ 𝓝 (0,v) := by
  let A (p : Point × Point) : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
    (if j = i then 1 else 0)-2*a*p.1 2*CoordinateMetricJet.D j
      (CoordinateMetricJet.D i quarticRatio) p.2
  have he : (fun p : Point × Point => fundamental a p.1 p.2) =ᶠ[𝓝 (0,v)] A := by
    filter_upwards [continuous_snd.continuousAt.eventually (isOpen_ne.mem_nhds hv)] with p hp
    exact Matrix.ext (fundamental_eq a _ _ hp)
  have hc (i j : Fin 3) : ContDiffAt ℝ 0 (fun p : Point × Point => A p i j) (0,v) := by
    have H : ContDiffAt ℝ 0 (CoordinateMetricJet.D j
        (CoordinateMetricJet.D i quarticRatio)) v := CoordinateMetricJet.D_smooth (n := 0) j
      (CoordinateMetricJet.D_smooth (n := 1) i (quarticRatio_smooth hv))
    have H' : ContDiffAt ℝ 0 (CoordinateMetricJet.D j
        (CoordinateMetricJet.D i quarticRatio) ∘ (Prod.snd : Point × Point → Point)) (0,v) :=
      H.comp (0,v) contDiffAt_snd
    exact contDiffAt_const.sub ((contDiffAt_const.mul
      ((contDiff_apply ℝ ℝ 2).contDiffAt.comp _ contDiffAt_fst)).mul H')
  have hdet' : ContDiffAt ℝ 0 (fun p => (A p).det) (0,v) := by
    classical
    simp only [Matrix.det_apply']
    exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hc (σ i) i)
  have hdet := hdet'.continuousAt
  have h0 : (A (0,v)).det ≠ 0 := by
    rw [← he.eq_of_nhds,fundamental_zero,Matrix.det_one]
    norm_num
  have H := hdet.eventually (isOpen_ne.mem_nhds h0)
  filter_upwards [he,H] with p hp hnp
  simpa only [mem_setOf_eq,hp] using hnp

private theorem local_quartic_chords (a : ℝ) (b : Point × Point) (hb : b.2 ≠ b.1)
    {η ζ : ℝ} (hη : 0 < η) (hζ : 0 < ζ) :
    ∃ δ > 0, δ ≤ ζ ∧ ∀ᶠ z : ℝ × (Point × Point) in 𝓝 (0,b), 0 ≤ z.1 →
      ∃ c : ChordSolution (quarticSpray a) z.1 z.2.1 z.2.2 δ,
        (∀ t, c.velocity t ≠ 0 ∧ (fundamental a (z.1 • c.position t) (c.velocity t)).det ≠ 0 ∧
          ‖z.1 • c.position t‖ < η ∧ ‖z.1 • c.velocity t‖ < η) ∧
        ∀ c' : ChordSolution (quarticSpray a) z.1 z.2.1 z.2.2 δ,
          c'.position = c.position ∧ c'.velocity = c.velocity := by
  let d := b.2-b.1
  have hd : d ≠ 0 := sub_ne_zero.mpr hb
  obtain ⟨K,S,hS,hG⟩ := (quarticSpray_smooth_origin (n := 1) a hd).exists_lipschitzOnWith
  let N := {p : Point × Point | (fundamental a p.1 p.2).det ≠ 0}
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hS (nonsingular_near a hd))
  let R := min (ε/2) (‖d‖/2)
  have hR : 0 < R := lt_min (half_pos hε) (half_pos (norm_pos_iff.mpr hd))
  let δ := min (R/4) ζ
  have hδ : 0 < δ := lt_min (by positivity) hζ
  have hδR : δ ≤ R/4 := min_le_left _ _
  let M := ‖quarticSpray a 0 d‖ + (K : ℝ)*R
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let B := ‖b.1‖+1+‖d‖+R
  have hB : 0 < B := by dsimp [B]; positivity
  have hsubN : closedBall ((0 : Point),d) R ⊆ S ∩ N := by
    refine (closedBall_subset_ball ?_).trans hball
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have hsub : closedBall ((0 : Point),d) R ⊆ S := hsubN.trans inter_subset_left
  have hg (p : Point × Point) (hp : p ∈ closedBall ((0 : Point),d) R) : ‖quarticSpray a p.1 p.2‖ ≤ M := by
    have H := hG.dist_le_mul p (hsub hp) (0,d) (mem_of_mem_nhds hS)
    rw [dist_eq_norm] at H
    exact (norm_le_difference_add _ _).trans (by
      dsimp [M]
      linarith only [H, mul_le_mul_of_nonneg_left (mem_closedBall.mp hp) K.coe_nonneg])
  refine ⟨δ,hδ,min_le_right _ _,?_⟩
  have hU : ∀ᶠ z : ℝ × (Point × Point) in 𝓝 (0,b), ‖z.2.1‖ < ‖b.1‖+1 :=
    (continuous_snd.fst.norm.continuousAt).eventually_lt continuousAt_const (by linarith)
  have hd' : ∀ᶠ z : ℝ × (Point × Point) in 𝓝 (0,b), ‖(z.2.2-z.2.1)-d‖ < R/2 := by
    have H : Continuous (fun z : ℝ × (Point × Point) => ‖(z.2.2-z.2.1)-d‖) := by fun_prop
    apply H.continuousAt.eventually_lt continuousAt_const
    simpa [d] using half_pos hR
  have hr' : ∀ᶠ z : ℝ × (Point × Point) in 𝓝 (0,b),
      z.1 < 1 ∧ z.1*B < R ∧ 4*z.1*M < δ ∧ 4*z.1*(K : ℝ) < 1 ∧ z.1*B < η := by
    have h₁ : ∀ᶠ z : ℝ × (Point × Point) in 𝓝 (0,b), z.1 < 1 :=
      continuous_fst.continuousAt.eventually_lt continuousAt_const (by norm_num)
    have h₂ : ∀ᶠ z : ℝ × (Point × Point) in 𝓝 (0,b), z.1*B < R :=
      (continuous_fst.mul continuous_const).continuousAt.eventually_lt continuousAt_const
        (by simpa using hR)
    have h₃ : ∀ᶠ z : ℝ × (Point × Point) in 𝓝 (0,b), 4*z.1*M < δ :=
      ((continuous_const.mul continuous_fst).mul continuous_const).continuousAt.eventually_lt
        continuousAt_const (by simpa using hδ)
    have h₄ : ∀ᶠ z : ℝ × (Point × Point) in 𝓝 (0,b), 4*z.1*(K : ℝ) < 1 :=
      ((continuous_const.mul continuous_fst).mul continuous_const).continuousAt.eventually_lt
        continuousAt_const (by norm_num)
    have h₅ : ∀ᶠ z : ℝ × (Point × Point) in 𝓝 (0,b), z.1*B < η :=
      (continuous_fst.mul continuous_const).continuousAt.eventually_lt continuousAt_const
        (by simpa using hη)
    filter_upwards [h₁,h₂,h₃,h₄,h₅] with z h₁ h₂ h₃ h₄ h₅ using ⟨h₁,h₂,h₃,h₄,h₅⟩
  filter_upwards [hU,hd',hr'] with z hU hd' hr' hr
  have hvb (w : Curve) (hw : w ∈ closedBall (ContinuousMap.const Time (z.2.2-z.2.1)) δ)
      (t : Time) : ‖w t-d‖ ≤ R := by
    have H := ((w-ContinuousMap.const Time (z.2.2-z.2.1)).norm_coe_le_norm t).trans
      (by simpa [dist_eq_norm] using hw : ‖w-ContinuousMap.const Time (z.2.2-z.2.1)‖ ≤ δ)
    calc
      _ ≤ ‖w t-(z.2.2-z.2.1)‖+‖(z.2.2-z.2.1)-d‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by change ‖w t-(z.2.2-z.2.1)‖ ≤ δ at H; linarith only [H,hd',hδR,hR]
  have hwb (w : Curve) (hw : w ∈ closedBall (ContinuousMap.const Time (z.2.2-z.2.1)) δ) :
      ‖w‖ ≤ ‖d‖+R := ((ContinuousMap.norm_le _) (by positivity)).2 fun s =>
    (norm_le_difference_add _ d).trans (by linarith only [hvb w hw s])
  have hP (w : Curve) (hw : w ∈ closedBall (ContinuousMap.const Time (z.2.2-z.2.1)) δ) (t : Time) :
      ‖z.2.1+primitive w t‖ ≤ B := (norm_add_le ..).trans (by
    have HH := ((primitive w).norm_coe_le_norm t).trans ((primitive_bound w).trans (hwb w hw))
    dsimp [B]
    linarith only [HH,hU])
  have hphase (w : Curve) (hw : w ∈ closedBall (ContinuousMap.const Time (z.2.2-z.2.1)) δ) (t : Time) :
      (z.1 • (z.2.1+primitive w t),w t) ∈ closedBall ((0 : Point),d) R := by
    rw [mem_closedBall,Prod.dist_eq,dist_zero_right,dist_eq_norm,max_le_iff,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg hr]
    exact ⟨(mul_le_mul_of_nonneg_left (hP w hw t) hr).trans hr'.2.1.le,hvb w hw t⟩
  obtain ⟨c,hc⟩ := exists_unique_chord_in_ball hr hr'.1.le hδ.le hM
    (hG.mono hsub) hg hphase hr'.2.2.1.le hr'.2.2.2.1
  refine ⟨c,fun t => ?_,hc⟩
  have hp : c.position t = z.2.1+primitive c.velocity t := by
    rw [primitive_eq_sub c.position_deriv t,c.start,add_sub_cancel]
  refine ⟨fun ht => ?_,?_,?_,?_⟩
  · have H := hvb c.velocity c.speed t
    rw [ht,zero_sub,norm_neg] at H
    exact (not_le_of_gt (half_lt_self (norm_pos_iff.mpr hd))) (H.trans (min_le_right _ _))
  · rw [hp]
    exact (hsubN (hphase c.velocity c.speed t)).2
  · rw [hp,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left (hP c.velocity c.speed t) hr).trans_lt hr'.2.2.2.2
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
    have hm := (c.velocity.norm_coe_le_norm t).trans (hwb c.velocity c.speed)
    exact (mul_le_mul_of_nonneg_left (hm.trans (by dsimp [B]; linarith [norm_nonneg b.1])) hr).trans_lt hr'.2.2.2.2

/-- All separated endpoint pairs in one compact set admit a common scale
threshold for the quartic spray. The uniqueness assertion concerns solutions
whose velocities lie in the stated neighborhood of the flat velocity. -/
theorem uniform_quartic_chords (a : ℝ) {K : Set (Point × Point)} (hK : IsCompact K)
    (hsep : ∀ p ∈ K, p.2 ≠ p.1) {η ζ : ℝ} (hη : 0 < η) (hζ : 0 < ζ) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ p ∈ K, 0 ≤ r →
      ∃ δ > 0, δ ≤ ζ ∧ ∃ c : ChordSolution (quarticSpray a) r p.1 p.2 δ,
        (∀ t, c.velocity t ≠ 0 ∧ (fundamental a (r • c.position t) (c.velocity t)).det ≠ 0 ∧
          ‖r • c.position t‖ < η ∧ ‖r • c.velocity t‖ < η) ∧
        ∀ c' : ChordSolution (quarticSpray a) r p.1 p.2 δ,
          c'.position = c.position ∧ c'.velocity = c.velocity := by
  apply hK.eventually_forall_of_forall_eventually
  intro p hp
  obtain ⟨δ,hδ,hδζ,h⟩ := local_quartic_chords a p (hsep p hp) hη hζ
  filter_upwards [h] with z hz hr
  exact ⟨δ,hδ,hδζ,hz hr⟩

end KKM.QuarticFinslerThickness
