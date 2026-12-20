import QuarticFinslerChords

/-! Uniform endpoint and time estimates for the scaled two-endpoint equation. -/

noncomputable section
open Set Metric MeasureTheory Function
open scoped Interval NNReal

namespace KKM.QuarticFinslerThickness

open private primitive_sub primitive_const primitive_bound
  correction correction_sub correction_bound from QuarticFinslerChords

private theorem primitive_add (v w : Curve) : primitive (v+w) = primitive v+primitive w := by
  have h := primitive_sub (v+w) w
  rw [add_sub_cancel_right] at h
  exact sub_eq_iff_eq_add.mp h.symm

variable {G : Point → Point → Point} {r : ℝ} {S : Set (Point × Point)} {K : ℝ≥0}
  {p q p' q' : Point} {δ δ' : ℝ}

/-- The scaled position minus the Euclidean chord with the same endpoints. -/
def ChordSolution.flatError (c : ChordSolution G r p q δ) : Curve :=
  primitive (c.velocity - ContinuousMap.const Time (q-p))

theorem ChordSolution.position_eq (c : ChordSolution G r p q δ) :
    c.position = ContinuousMap.const Time p + primitive c.velocity := by
  ext t
  have h := primitive_eq_sub c.position_deriv t
  rw [c.start] at h
  simp [h]

theorem ChordSolution.flatError_apply (c : ChordSolution G r p q δ) (t : Time) :
    c.flatError t = c.position t - (p + (t : ℝ) • (q-p)) := by
  simp only [flatError, primitive_sub, ContinuousMap.sub_apply, primitive_const]
  have h := primitive_eq_sub c.position_deriv t
  rw [c.start] at h
  rw [h, sub_add_eq_sub_sub]

private def acceleration (c : ChordSolution G r p q δ)
    (hG : LipschitzOnWith K (fun z : Point × Point => G z.1 z.2) S)
    (hc : ∀ t, (r • c.position t,c.velocity t) ∈ S) : Curve :=
  ⟨fun t => (-2*r) • G (r • c.position t) (c.velocity t),
    continuous_iff_continuousOn_univ.mpr (continuousOn_const.smul
      (hG.continuousOn.comp
        ((continuous_const.smul c.position.continuous).prodMk c.velocity.continuous).continuousOn
        (fun t _ => hc t)))⟩

private theorem velocity_eq (c : ChordSolution G r p q δ)
    (hG : LipschitzOnWith K (fun z : Point × Point => G z.1 z.2) S)
    (hc : ∀ t, (r • c.position t,c.velocity t) ∈ S) :
    c.velocity = ContinuousMap.const Time (q-p) + correction (acceleration c hG hc) := by
  let A := acceleration c hG hc
  have Hv : c.velocity = ContinuousMap.const Time (c.velocity t₀) + primitive A := by
    ext t
    have H := primitive_eq_sub (X := c.velocity) (V := A) c.velocity_deriv t
    simp [H]
  have Hd : q-p = c.velocity t₀ + primitive (primitive A) t₁ := by
    have H := primitive_eq_sub c.position_deriv t₁
    rw [c.start,c.finish,Hv,primitive_add,ContinuousMap.add_apply,primitive_const] at H
    simpa [t₁] using H.symm
  conv_lhs => rw [Hv]
  apply ContinuousMap.ext
  intro t
  simp only [ContinuousMap.add_apply,ContinuousMap.const_apply,correction,ContinuousMap.sub_apply]
  rw [Hd]
  change _ = _ + _ + (primitive A t - primitive (primitive A) t₁)
  abel

theorem ChordSolution.velocity_error_bound (c : ChordSolution G r p q δ)
    (hr : 0 ≤ r) {M : ℝ} (hM : 0 ≤ M)
    (hG : LipschitzOnWith K (fun z : Point × Point => G z.1 z.2) S)
    (hc : ∀ t, (r • c.position t,c.velocity t) ∈ S)
    (hB : ∀ z ∈ S, ‖G z.1 z.2‖ ≤ M) :
    ‖c.velocity - ContinuousMap.const Time (q-p)‖ ≤ 4*r*M := by
  rw [velocity_eq c hG hc, add_sub_cancel_left]
  apply (correction_bound _).trans
  have hA : ‖acceleration c hG hc‖ ≤ 2*r*M := by
    apply ((ContinuousMap.norm_le _) (by positivity)).2
    intro t
    change ‖(-2*r) • G (r • c.position t) (c.velocity t)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,show (-2*r : ℝ) = -(2*r) by ring,abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ 2*r)]
    exact mul_le_mul_of_nonneg_left (hB _ (hc t)) (by positivity)
  linarith

theorem ChordSolution.flatError_bound (c : ChordSolution G r p q δ)
    (hr : 0 ≤ r) {M : ℝ} (hM : 0 ≤ M)
    (hG : LipschitzOnWith K (fun z : Point × Point => G z.1 z.2) S)
    (hc : ∀ t, (r • c.position t,c.velocity t) ∈ S)
    (hB : ∀ z ∈ S, ‖G z.1 z.2‖ ≤ M) (t : Time) :
    ‖c.flatError t‖ ≤ 4*r*M :=
  (c.flatError.norm_coe_le_norm t).trans
    ((primitive_bound _).trans (c.velocity_error_bound hr hM hG hc hB))

theorem ChordSolution.flatError_time_bound (c : ChordSolution G r p q δ)
    {A : ℝ} (hA : ‖c.velocity - ContinuousMap.const Time (q-p)‖ ≤ A)
    (s t : Time) :
    ‖c.flatError t - c.flatError s‖ ≤ |(t : ℝ)-(s : ℝ)| * A := by
  let v : Curve := c.velocity - ContinuousMap.const Time (q-p)
  change ‖primitive v t - primitive v s‖ ≤ _
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((continuous_extend v).intervalIntegrable 0 (s : ℝ))
    ((continuous_extend v).intervalIntegrable (s : ℝ) (t : ℝ))
  have he : primitive v t - primitive v s = ∫ x in (s : ℝ)..(t : ℝ), v (time x) := by
    exact sub_eq_of_eq_add (by simpa [primitive,Function.comp_apply,add_comm] using h.symm)
  rw [he]
  simpa only [mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (s : ℝ)) (b := (t : ℝ))
    (fun x _ => (v.norm_coe_le_norm (time x)).trans hA)

theorem ChordSolution.flatError_endpoint_bound (c : ChordSolution G r p q δ)
    (d : ChordSolution G r p' q' δ') (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hsmall : 4*r*(K : ℝ) ≤ 1/2)
    (hG : LipschitzOnWith K (fun z : Point × Point => G z.1 z.2) S)
    (hc : ∀ t, (r • c.position t,c.velocity t) ∈ S)
    (hd : ∀ t, (r • d.position t,d.velocity t) ∈ S) :
    ‖c.flatError-d.flatError‖ ≤ 24*r*(K : ℝ)*dist (p,q) (p',q') := by
  let D := dist (p,q) (p',q')
  let V := ‖c.velocity-d.velocity‖
  let A := acceleration c hG hc
  let B := acceleration d hG hd
  let F : ℝ := 4*r*(K : ℝ)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hD : 0 ≤ D := dist_nonneg
  have hV : 0 ≤ V := norm_nonneg _
  have hp : ‖p-p'‖ ≤ D := by
    dsimp [D]; rw [Prod.dist_eq, ← dist_eq_norm]; exact le_max_left _ _
  have hq : ‖q-q'‖ ≤ D := by
    dsimp [D]; rw [Prod.dist_eq, ← dist_eq_norm]; exact le_max_right _ _
  have hpos (t : Time) : ‖c.position t-d.position t‖ ≤ D+V := by
    rw [c.position_eq,d.position_eq]
    simp only [ContinuousMap.add_apply,ContinuousMap.const_apply]
    rw [add_sub_add_comm,← ContinuousMap.sub_apply,← primitive_sub]
    exact (norm_add_le ..).trans (add_le_add hp
      (((primitive _).norm_coe_le_norm t).trans (primitive_bound _)))
  have hAB : ‖A-B‖ ≤ 2*r*(K : ℝ)*(D+V) := by
    apply ((ContinuousMap.norm_le _) (by positivity)).2
    intro t
    change ‖(-2*r) • G (r • c.position t) (c.velocity t) -
      (-2*r) • G (r • d.position t) (d.velocity t)‖ ≤ _
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,
      show (-2*r : ℝ) = -(2*r) by ring,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 2*r),mul_assoc]
    have H := hG.dist_le_mul _ (hc t) _ (hd t)
    rw [dist_eq_norm,Prod.dist_eq,dist_eq_norm,dist_eq_norm,← smul_sub,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg hr] at H
    have hv : ‖c.velocity t-d.velocity t‖ ≤ V := (c.velocity-d.velocity).norm_coe_le_norm t
    have hh := mul_le_mul_of_nonneg_left (H.trans (mul_le_mul_of_nonneg_left
      (max_le_iff.2 ⟨(mul_le_of_le_one_left (norm_nonneg _) hr₁).trans (hpos t),
        hv.trans (le_add_of_nonneg_left hD)⟩) K.coe_nonneg)) (show 0 ≤ 2*r by positivity)
    simpa only [mul_assoc] using hh
  have hC : ‖correction A-correction B‖ ≤ F*(D+V) := by
    rw [← correction_sub]
    apply (correction_bound _).trans
    dsimp [F]
    linarith only [hAB]
  have hdelta : ‖(q-p)-(q'-p')‖ ≤ 2*D := by
    rw [sub_sub_sub_comm]
    exact (norm_sub_le ..).trans (by linarith only [hp,hq])
  have hu : V ≤ 2*D + F*(D+V) := by
    have hw : c.velocity-d.velocity =
        (ContinuousMap.const Time (q-p) - ContinuousMap.const Time (q'-p')) +
          (correction A - correction B) := by
      rw [velocity_eq c hG hc,velocity_eq d hG hd,add_sub_add_comm]
    have he : ‖ContinuousMap.const Time (q-p) - ContinuousMap.const Time (q'-p')‖ ≤ 2*D :=
      ((ContinuousMap.norm_le _) (by positivity)).2 (fun t => by simpa using hdelta)
    change ‖c.velocity-d.velocity‖ ≤ _
    rw [hw]
    exact (norm_add_le ..).trans (add_le_add he hC)
  have hV' : V ≤ 5*D := by
    have hh := mul_le_mul_of_nonneg_right (show F ≤ 1/2 from hsmall) (add_nonneg hD hV)
    linarith
  have hc' : c.flatError = primitive (correction A) := by
    unfold ChordSolution.flatError
    rw [velocity_eq c hG hc, add_sub_cancel_left]
  have hd' : d.flatError = primitive (correction B) := by
    unfold ChordSolution.flatError
    rw [velocity_eq d hG hd, add_sub_cancel_left]
  change ‖c.flatError-d.flatError‖ ≤ 24*r*(K : ℝ)*D
  rw [hc',hd',← primitive_sub]
  apply (primitive_bound _).trans (hC.trans ?_)
  calc
    _ ≤ F*(6*D) := mul_le_mul_of_nonneg_left (by linarith only [hV']) hF
    _ = _ := by dsimp [F]; ring

end KKM.QuarticFinslerThickness
