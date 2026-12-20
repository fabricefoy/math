import InterpolationSetStability
import OscillatoryHullSplit

/-! Quadratic chord defects and the stability lower bound for powers from zero to two. -/

open Filter Set Metric
open scoped Topology unitInterval

namespace KKM.InterpolationPowerStability

open KKM.ClippedChordHeight KKM.HullStageDescent
open KKM.InterpolationSetStability KKM.InterpolationTreeClipping

noncomputable section

private abbrev J := Icc (0 : ℝ) 1

/-- Use the derivative of the one-form when the chord is short.
The sign condition is needed only at positive height. -/
theorem quadratic_height_defect {M B : ℝ} (C : MomentumChord M) (hB : 0 ≤ B)
    (hforce : ∀ x ∈ J, |C.domega x/C.y x-2*(C.omega x/C.y x)*(C.dy x/C.y x)| ≤ B)
    {t : ℝ} (ht : t ∈ J) :
    C.height t ≤ (1-t)*C.height 0+t*C.height 1+(B/2)*t*(1-t) := by
  obtain ⟨dF,hF,hDD,_⟩ :=
    normalized_height_jet C.y_pos C.h_deriv C.y_deriv C.dy_deriv C.omega_deriv C.velocity_eq
  let ddF (x : ℝ) :=
    ((2*C.dy x^2-C.y x*C.ddy x)/C.y x^2)*(C.h x/C.y x)-
      (C.domega x*C.y x-C.omega x*C.dy x)/C.y x^2+
      (C.omega x/C.y x)*(C.dy x/C.y x)
  have hDD' (x) (hx : x ∈ J) : HasDerivAt dF (ddF x) x := hDD x hx
  have hlow (x) (hx : x ∈ J) (hFx : 0 < C.h x/C.y x) :
      -B ≤ ddF x+(0 : ℝ) := by
    have hp := mul_nonneg (div_nonneg (C.coefficient_sign x hx) (sq_nonneg (C.y x))) hFx.le
    have hf := (abs_le.mp (hforce x hx)).2
    have he : ddF x = ((2*C.dy x^2-C.y x*C.ddy x)/C.y x^2)*(C.h x/C.y x)-
        (C.domega x/C.y x-2*(C.omega x/C.y x)*(C.dy x/C.y x)) := by
      dsimp only [ddF]
      field_simp [(C.y_pos x hx).ne']
      ring
    rw [he]
    linarith only [hp,hf]
  have hc := positive_part_chord_defect (M := 0) (Q := fun _ => 0) (dQ := fun _ => 0)
    le_rfl hB hF hDD' (fun x _ => hasDerivAt_const x 0)
    (fun _ _ => by simp) hlow ht
  simpa only [MomentumChord.height,mul_zero,zero_add] using hc

/-- The derivative of the oscillatory one-form along a chord is bounded
by the squared chord speed. -/
theorem oscillatory_derivative_bound {a δ ell L : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hell : 0 ≤ ell) (hL : 0 ≤ L)
    {s θ v w v' w' : ℝ} (hs : |s| ≤ 1)
    (hv : |v| ≤ 2*ell) (hw : |w| ≤ 2*ell)
    (hv' : |v'| ≤ L*ell^2) (hw' : |w'| ≤ L*ell^2) :
    |a*δ*KKM.OscillatoryHullSplit.directional s v w+
      a*δ^2*(-(Real.sin (2*θ)/2)*v'+Real.sin θ*w')| ≤ (8+3*L/2)*a*δ*ell^2 := by
  have hss := pow_le_pow_left₀ (abs_nonneg s) hs 2
  rw [sq_abs] at hss
  have hB : |1-2*s^2| ≤ 1 := by
    refine abs_le.2 ⟨?_,?_⟩
    · linarith only [hss]
    · linarith only [sq_nonneg s]
  have hf : |KKM.OscillatoryHullSplit.directional s v w| ≤ 8*ell^2 := by
    unfold KKM.OscillatoryHullSplit.directional
    calc
      _ ≤ |(1-2*s^2)*v^2|+|s*v*w| := abs_add_le _ _
      _ = |1-2*s^2| * |v|^2+|s| * |v| * |w| := by simp only [abs_mul,abs_pow]
      _ ≤ 1*(2*ell)^2+1*(2*ell)*(2*ell) := by gcongr
      _ = _ := by ring
  have hg : |-(Real.sin (2*θ)/2)*v'+Real.sin θ*w'| ≤ (3*L/2)*ell^2 := by
    calc
      _ ≤ |-(Real.sin (2*θ)/2)*v'|+|Real.sin θ*w'| := abs_add_le _ _
      _ = (|Real.sin (2*θ)|/2)* |v'|+|Real.sin θ| * |w'| := by simp [abs_mul,abs_div]
      _ ≤ (1/2)*(L*ell^2)+1*(L*ell^2) := by gcongr <;> exact Real.abs_sin_le_one _
      _ = _ := by ring
  have haδ : 0 ≤ a*δ := mul_nonneg ha hδ.le
  have haδsq : 0 ≤ a*δ^2 := mul_nonneg ha (sq_nonneg _)
  calc
    _ ≤ |a*δ*KKM.OscillatoryHullSplit.directional s v w|+
        |a*δ^2*(-(Real.sin (2*θ)/2)*v'+Real.sin θ*w')| := abs_add_le _ _
    _ ≤ (a*δ)*(8*ell^2)+(a*δ^2)*((3*L/2)*ell^2) := by
      simp only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hδ.le,abs_of_nonneg (sq_nonneg δ)]
      gcongr
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hδ₁ (show 0 ≤ a*δ*((3*L/2)*ell^2) by positivity)
      linarith only [h]

/-- The quadratic bound on an actual chord in the cutoff plateau.
The coordinate speed and acceleration estimates enter explicitly. -/
theorem oscillatory_quadratic_height_defect {a δ ell L : ℝ}
    (ha : 0 ≤ a) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hell : 0 ≤ ell) (hL : 0 ≤ L)
    (C : MomentumChord ((3/2)*a*δ^2*ell)) {x v₁ w₁ : ℝ → ℝ}
    (hx : ∀ t ∈ J, HasDerivAt x (v₁ t) t)
    (hv : ∀ t ∈ J, HasDerivAt v₁ (w₁ t) t)
    (hform : ∀ t ∈ J, C.omega =ᶠ[𝓝 t] fun u =>
      a*δ^2*(-(Real.sin (2*x u/δ)/2)*v₁ u+Real.sin (x u/δ)*C.dy u))
    (hy : ∀ t ∈ J, 1/2 ≤ C.y t) (hvs : ∀ t ∈ J, |C.dy t/C.y t| ≤ ell)
    (hspeed : ∀ t ∈ J, |v₁ t| ≤ 2*ell ∧ |C.dy t| ≤ 2*ell)
    (hacc : ∀ t ∈ J, |w₁ t| ≤ L*ell^2 ∧ |C.ddy t| ≤ L*ell^2)
    {t : ℝ} (ht : t ∈ J) :
    C.height t ≤ (1-t)*C.height 0+t*C.height 1+((19+3*L)/2)*a*δ*ell^2*t*(1-t) := by
  have hforce (u) (hu : u ∈ J) :
      |C.domega u/C.y u-2*(C.omega u/C.y u)*(C.dy u/C.y u)| ≤ (19+3*L)*a*δ*ell^2 := by
    have hd := KKM.OscillatoryHullSplit.oscillatory_form_deriv (a := a) hδ.ne'
      (hx u hu) (hv u hu) (C.dy_deriv u hu)
    have heq := (C.omega_deriv u hu).unique (hd.congr_of_eventuallyEq (hform u hu))
    have hambound := oscillatory_derivative_bound (θ := x u/δ) ha hδ hδ₁ hell hL
      (Real.abs_cos_le_one (x u/δ)) (hspeed u hu).1 (hspeed u hu).2 (hacc u hu).1 (hacc u hu).2
    have hω : |C.domega u| ≤ (8+3*L/2)*a*δ*ell^2 := by
      rw [heq,show 2*x u/δ = 2*(x u/δ) by ring]
      exact hambound
    have hypos := C.y_pos u hu
    have hinv : 1/C.y u ≤ 2 := (div_le_iff₀ hypos).2 (by linarith only [hy u hu])
    have hdiv : |C.domega u/C.y u| ≤ 2*((8+3*L/2)*a*δ*ell^2) := by
      rw [abs_div,abs_of_pos hypos,div_eq_mul_inv,← one_div]
      exact (mul_le_mul hω hinv (by positivity) (by positivity)).trans_eq (mul_comm _ _)
    have hrem : |2*(C.omega u/C.y u)*(C.dy u/C.y u)| ≤ 3*a*δ*ell^2 := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have h := mul_le_mul (mul_le_mul_of_nonneg_left (C.amplitude u hu)
        (show (0 : ℝ) ≤ 2 by norm_num)) (hvs u hu) (abs_nonneg _) (by positivity)
      have hδ' := mul_le_mul_of_nonneg_left hδ₁ (show 0 ≤ 3*a*δ*ell^2 by positivity)
      linarith only [h,hδ']
    have hsum : |C.domega u/C.y u-2*(C.omega u/C.y u)*(C.dy u/C.y u)| ≤
        |C.domega u/C.y u|+|2*(C.omega u/C.y u)*(C.dy u/C.y u)| := by
      simpa only [sub_eq_add_neg,abs_neg] using
        abs_add_le (C.domega u/C.y u) (-(2*(C.omega u/C.y u)*(C.dy u/C.y u)))
    exact hsum.trans ((add_le_add hdiv hrem).trans_eq (by ring))
  have h := quadratic_height_defect C (show 0 ≤ (19+3*L)*a*δ*ell^2 by positivity) hforce ht
  exact h.trans_eq (by ring)

/-- Interpolate the uniform and quadratic bounds at every positive scale.
At length zero the quadratic bound already vanishes. -/
theorem min_cube_quadratic_le {δ ell q : ℝ} (hδ : 0 < δ) (hell : 0 ≤ ell)
    (hq : 0 ≤ q) (hq₂ : q ≤ 2) :
    min (δ^3) (δ*ell^2) ≤ δ^(3-q)*ell^q := by
  rcases hell.eq_or_lt with rfl | he
  · simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,min_le_iff]
    exact Or.inr (by positivity)
  rcases le_total δ ell with h | h
  · calc
      _ ≤ δ^3 := min_le_left _ _
      _ = δ^(3-q)*δ^q := by
        rw [← Real.rpow_add hδ,sub_add_cancel]
        exact (Real.rpow_natCast δ 3).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ.le h hq) (by positivity)
  · calc
      _ ≤ δ*ell^2 := min_le_right _ _
      _ = δ*(ell^(2-q)*ell^q) := by
        rw [← Real.rpow_add he,sub_add_cancel]
        exact congrArg (δ*·) (Real.rpow_natCast ell 2).symm
      _ ≤ δ*(δ^(2-q)*ell^q) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow he.le h (sub_nonneg.mpr hq₂))
          (Real.rpow_nonneg he.le _)) hδ.le
      _ = _ := by
        have hd : δ*δ^(2-q) = δ^(3-q) := calc
          _ = δ^(1 : ℝ)*δ^(2-q) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hδ,show 1+(2-q) = 3-q by ring]
        rw [← mul_assoc,hd]

variable {X : Type*} [MetricSpace X] {g : Interpolation X} {U : Set X}

def QuadraticChordDefect (g : Interpolation X) (U : Set X) (f : X → ℝ) (B : ℝ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ t : I, f (g.interp x y t) ≤
    (1-(t : ℝ))*f x+(t : ℝ)*f y+B*(t : ℝ)*(1-(t : ℝ))*dist x y^2

/-- The penalty preserves the quadratic bound and gives the uniform
bound. A single constant serves both estimates and all intermediate powers. -/
theorem penalized_power_defect {f V : X → ℝ} {a δ κ c L C q : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hκ : 0 < κ) (hc : 0 < c)
    (hq : 0 ≤ q) (hq₂ : q ≤ 2) (hC : 0 ≤ C)
    (hC₁ : 225/(256*κ*c) ≤ C) (hC₂ : L/4 ≤ C)
    (hf : LinearChordDefect g U f ((15/4)*a*δ^2)) (hshort : QuadraticChordDefect g U f (L*a*δ))
    (hpen : ChordPenalty g U V c) {x y : X} (hx : x ∈ U) (hy : y ∈ U) (t : I) :
    let G (u : X) := penalizedHeight (κ*a*δ) (f u) (V u)
    G (g.interp x y t) ≤ (1-(t : ℝ))*G x+(t : ℝ)*G y+C*a*δ^(3-q)*(dist x y)^q := by
  let μ := κ*a*δ
  let G (u : X) := penalizedHeight μ (f u) (V u)
  let z := g.interp x y t
  let I₀ := (1-(t : ℝ))*G x+(t : ℝ)*G y
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hlin := penalized_chord_defect hμ hc hf hpen hx hy t
  change G z ≤ I₀+((15/4)*a*δ^2)^2/(16*μ*c) at hlin
  have hnorm : ((15/4 : ℝ)*a*δ^2)^2/(16*μ*c) = (225/(256*κ*c))*a*δ^3 := by
    dsimp only [μ]
    field_simp [hκ.ne',ha.ne',hδ.ne',hc.ne']
    ring
  have h₁ : G z-I₀ ≤ (C*a)*(δ^3) := by
    have hb := mul_le_mul_of_nonneg_right hC₁ (show 0 ≤ a*δ^3 by positivity)
    rw [hnorm] at hlin
    linear_combination hlin + hb
  have h₀ : 0 ≤ (t : ℝ)*(1-(t : ℝ)) := mul_nonneg t.prop.1 (sub_nonneg.mpr t.prop.2)
  have ht : (t : ℝ)*(1-(t : ℝ)) ≤ 1/4 := by nlinarith only [sq_nonneg ((t : ℝ)-1/2)]
  have hp := mul_le_mul_of_nonneg_left (hpen x hx y hy t) hμ.le
  have hd := hshort x hx y hy t
  have hcost : 0 ≤ μ*c*((t : ℝ)*(1-(t : ℝ))*dist x y^2) := by positivity
  have h₂ : G z-I₀ ≤ (C*a)*(δ*dist x y^2) := by
    by_cases hL : 0 ≤ L
    · have hb := mul_le_mul_of_nonneg_right ht (show 0 ≤ L*a*δ*dist x y^2 by positivity)
      have hb' := mul_le_mul_of_nonneg_right hC₂ (show 0 ≤ a*δ*dist x y^2 by positivity)
      dsimp only [G,penalizedHeight,I₀,z]
      linarith only [hd,hp,hcost,hb,hb']
    · have hneg := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hL)
        (show 0 ≤ a*δ*((t : ℝ)*(1-(t : ℝ))*dist x y^2) by positivity)
      have hb : 0 ≤ (C*a)*(δ*dist x y^2) := by positivity
      dsimp only [G,penalizedHeight,I₀,z]
      linarith only [hd,hp,hcost,hneg,hb]
  have hmin : G z-I₀ ≤ (C*a)*min (δ^3) (δ*dist x y^2) := by
    rcases le_total (δ^3) (δ*dist x y^2) with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have h := hmin.trans (mul_le_mul_of_nonneg_left
    (min_cube_quadratic_le hδ dist_nonneg hq hq₂) (mul_nonneg hC ha.le))
  change G z ≤ I₀+C*a*δ^(3-q)*(dist x y)^q
  linarith only [h]

/-- Turn the power defect into point-to-set distance by the same exact
downward correction. -/
theorem sublevel_power_defect {f V : X → ℝ} {a δ κ c L C q T : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hκ : 0 < κ) (hc : 0 < c)
    (hq : 0 ≤ q) (hq₂ : q ≤ 2) (hC : 0 ≤ C)
    (hC₁ : 225/(256*κ*c) ≤ C) (hC₂ : L/4 ≤ C)
    (hf : LinearChordDefect g U f ((15/4)*a*δ^2)) (hshort : QuadraticChordDefect g U f (L*a*δ))
    (hpen : ChordPenalty g U V c) (hclosed : SegmentClosed g.interp U)
    (hcorrection : ∀ p ∈ U, ∃ w ∈ sublevel U (fun u => penalizedHeight (κ*a*δ) (f u) (V u)) T,
      dist p w ≤ max (penalizedHeight (κ*a*δ) (f p) (V p)-T) 0) :
    let A := sublevel U (fun u => penalizedHeight (κ*a*δ) (f u) (V u)) T
    ∀ x ∈ A, ∀ y ∈ A, ∀ t : I, infDist (g.interp x y t) A ≤ C*a*δ^(3-q)*(dist x y)^q := by
  let G (u : X) := penalizedHeight (κ*a*δ) (f u) (V u)
  let A := sublevel U G T
  change ∀ x ∈ A, ∀ y ∈ A, ∀ t : I, infDist (g.interp x y t) A ≤ _
  intro x hx y hy t
  obtain ⟨w,hw,he⟩ := hcorrection _ (hclosed x hx.1 y hy.1 t)
  have hd := penalized_power_defect ha hδ hκ hc hq hq₂ hC hC₁ hC₂
    hf hshort hpen hx.1 hy.1 t
  have hu := mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr t.prop.2)
  have hv := mul_le_mul_of_nonneg_left hy.2 t.prop.1
  change G (g.interp x y t) ≤ _ at hd
  have hbound : G (g.interp x y t)-T ≤ C*a*δ^(3-q)*(dist x y)^q := by
    linarith only [hd,hu,hv]
  exact (infDist_le_dist_of_mem hw).trans (he.trans (max_le hbound (by positivity)))

def stabilityExponent (q : ℝ) : ℝ := 1/(3-q)

def stabilityGapScale (q K D ε : ℝ) : ℝ :=
  K^(1-stabilityExponent q)*D^2*ε^(stabilityExponent q)

/-- The oscillation parameter has the required power and produces the
physical witness scale. -/
theorem stability_power_parameter {q K D ε : ℝ} (hq₂ : q ≤ 2) (hK : 0 < K)
    (hD : 0 < D) (hε : 0 < ε) (hεQ : ε ≤ K*D^(3-q)) :
    let r := (ε/(K*D^(3-q)))^(stabilityExponent q)
    0 < r ∧ r ≤ 1 ∧ r^(3-q) = ε/(K*D^(3-q)) ∧
      (K*D^3)*r = stabilityGapScale q K D ε := by
  dsimp only
  let p := 3-q
  let α := stabilityExponent q
  have hp : 0 < p := by dsimp [p]; linarith
  have hα : 0 < α := one_div_pos.mpr hp
  have hαp : α*p = 1 := by dsimp [α,stabilityExponent,p]; exact one_div_mul_cancel hp.ne'
  have hpp : p*α = 1 := (mul_comm _ _).trans hαp
  have hQ : 0 < K*D^p := mul_pos hK (Real.rpow_pos_of_pos hD p)
  have hx : 0 < ε/(K*D^p) := div_pos hε hQ
  change 0 < (ε/(K*D^p))^α ∧ (ε/(K*D^p))^α ≤ 1 ∧
    ((ε/(K*D^p))^α)^p = ε/(K*D^p) ∧
    (K*D^3)*(ε/(K*D^p))^α = K^(1-α)*D^2*ε^α
  refine ⟨Real.rpow_pos_of_pos hx _,Real.rpow_le_one hx.le ((div_le_one hQ).2 hεQ) hα.le,?_,?_⟩
  · rw [← Real.rpow_mul hx.le,hαp,Real.rpow_one]
  · have hDp : (D^p)^α = D := by rw [← Real.rpow_mul hD.le,hpp,Real.rpow_one]
    have hKp : K^(1-α)*K^α = K := by
      rw [← Real.rpow_add hK,sub_add_cancel,Real.rpow_one]
    rw [Real.div_rpow hε.le hQ.le,Real.mul_rpow hK.le (Real.rpow_nonneg hD.le _),hDp]
    calc
      _ = ((K^(1-α)*K^α)*D^3)*(ε^α/(K^α*D)) := by
        exact congrArg (fun x => (x*D^3)*(ε^α/(K^α*D))) hKp.symm
      _ = _ := by field_simp [(Real.rpow_pos_of_pos hK α).ne',hD.ne']; ring

/-- Exact scale conversion for a power defect. The error coefficient is
multiplied by (s^{1-q}) when lengths are multiplied by (s). -/
theorem stability_power_scale_budget {q s K D ρ R θ δ r ε a b L C : ℝ}
    (hs : 0 < s) (hK : 0 < K) (hD : 0 < D) (hρ : 0 < ρ) (hθ : 0 < θ)
    (hr₀ : 0 < r) (hε : 0 < ε) (hsq : s^2 = 2/K) (hR : R = ρ*D/s)
    (hr : r^(3-q) = ε/(K*D^(3-q))) (hδ : δ = θ*R*r)
    (hbudget : C*a*(θ*ρ)^(3-q)/2 ≤ 1) :
    s*(C*a*δ^(3-q)) ≤ ε*s^q ∧
    s*(b*a*δ*R^2/(2*L)) = (b*a*θ*ρ^3/(4*L))*(K*D^3)*r := by
  let p := 3-q
  have hDp : 0 < D^p := Real.rpow_pos_of_pos hD _
  have hsp : 0 < s^p := Real.rpow_pos_of_pos hs _
  have hθρ : 0 < θ*ρ := mul_pos hθ hρ
  have hδp : δ^p = (θ*ρ)^p*ε/(K*s^p) := by
    calc
      _ = ((θ*ρ)*D*r/s)^p := by
        rw [hδ,hR]
        congr 1
        ring
      _ = (θ*ρ)^p*D^p*r^p/s^p := by
        rw [Real.div_rpow (by positivity) hs.le,Real.mul_rpow (by positivity) hr₀.le,
          Real.mul_rpow hθρ.le hD.le]
      _ = _ := by
        change _ * _ * r^(3-q) / _ = _
        rw [hr]
        change (θ*ρ)^p*D^p*(ε/(K*D^p))/s^p = _
        field_simp [hK.ne',hDp.ne',hsp.ne']
        ring
  have hspq : K*s^p*s^q = 2*s := by
    calc
      _ = K*(s^p*s^q) := by ring
      _ = K*s^3 := by
        rw [← Real.rpow_add hs,show p+q = (3 : ℝ) by dsimp [p]; ring]
        exact congrArg (K*·) (Real.rpow_natCast s 3)
      _ = (K*s^2)*s := by ring
      _ = _ := by rw [hsq]; field_simp [hK.ne']
  have hratio : s/(K*s^p) = s^q/2 := by
    apply (div_eq_iff (mul_pos hK hsp).ne').2
    rw [show s^q/2*(K*s^p) = (K*s^p*s^q)/2 by ring,hspq]
    ring
  constructor
  · change s*(C*a*δ^p) ≤ _
    calc
      _ = (C*a*(θ*ρ)^p)*ε*(s/(K*s^p)) := by rw [hδp]; ring
      _ = (C*a*(θ*ρ)^p/2)*(ε*s^q) := by rw [hratio]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hbudget (by positivity)).trans_eq (one_mul _)
  · calc
      _ = (b*a*θ/(2*L))*(s*R^3)*r := by rw [hδ]; ring
      _ = _ := by rw [scale_cubic_gap hs hsq hR]; ring

/-- A single small scale factor suffices for all powers in the interval. -/
theorem uniform_power_budget {q thetaRho C a : ℝ} (hq₂ : q ≤ 2)
    (hpos : 0 < thetaRho) (hle : thetaRho ≤ 1) (hCa : 0 ≤ C*a)
    (hbudget : C*a*thetaRho/2 ≤ 1) :
    C*a*thetaRho^(3-q)/2 ≤ 1 := by
  have h := Real.rpow_le_rpow_of_exponent_ge hpos hle (show (1 : ℝ) ≤ 3-q by linarith)
  rw [Real.rpow_one] at h
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hCa) (by norm_num)).trans hbudget

/-- The three chord scales, including the convention at length zero. -/
theorem endpoint_chord_scales (δ ell : ℝ) :
    δ^(3-(0 : ℝ))*ell^(0 : ℝ) = δ^3 ∧
    δ^(3-(1 : ℝ))*ell^(1 : ℝ) = δ^2*ell ∧
    δ^(3-(2 : ℝ))*ell^(2 : ℝ) = δ*ell^2 := by
  refine ⟨?_,?_,?_⟩
  · rw [sub_zero,Real.rpow_zero,mul_one]
    exact Real.rpow_natCast δ 3
  · rw [Real.rpow_one,show (3 : ℝ)-1 = 2 by norm_num]
    exact congrArg (·*ell) (Real.rpow_natCast δ 2)
  · rw [show (3 : ℝ)-2 = 1 by norm_num,Real.rpow_one]
    exact congrArg (δ*·) (Real.rpow_natCast ell 2)

/-- Endpoint regressions for the three physical rates. -/
theorem stability_gap_endpoints (K D ε : ℝ) :
    stabilityGapScale 0 K D ε = K^(2/3 : ℝ)*D^2*ε^(1/3 : ℝ) ∧
    stabilityGapScale 1 K D ε = Real.sqrt K*D^2*Real.sqrt ε ∧
    stabilityGapScale 2 K D ε = D^2*ε := by
  constructor
  · unfold stabilityGapScale stabilityExponent
    rw [show 1-(1/(3-0) : ℝ) = 2/3 by norm_num,show (1/(3-0) : ℝ) = 1/3 by norm_num]
  constructor
  · unfold stabilityGapScale stabilityExponent
    rw [show 1-(1/(3-1) : ℝ) = 1/2 by norm_num,show (1/(3-1) : ℝ) = 1/2 by norm_num]
    simp only [Real.sqrt_eq_rpow]
  · unfold stabilityGapScale stabilityExponent
    norm_num

/-- Rounding the balanced depth up to an integer costs at most a numerical
factor. This applies to the sum of the replay and depth-approximation terms. -/
theorem optimize_stability_depth {sigma κ q : ℝ} (hsigma : 0 < sigma) (hκ : 0 < κ)
    (hsigmaκ : sigma ≤ κ) (hq : 0 ≤ q) (hq₂ : q ≤ 2) :
    ∃ k : ℕ, 1 ≤ k ∧
      sigma*(k : ℝ)^((2-q)/2)+κ/Real.sqrt (k : ℝ) ≤
        3*κ^(1-stabilityExponent q)*sigma^(stabilityExponent q) := by
  let r := (sigma/κ)^(stabilityExponent q)
  let v := (2-q)/2
  let Y := r^(-2 : ℝ)
  let k := ⌈Y⌉₊
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hq₂) (by norm_num)
  have hv₁ : v ≤ 1 := by dsimp [v]; linarith
  have hget := stability_power_parameter (D := 1) hq₂ hκ zero_lt_one hsigma
    (by simpa only [Real.one_rpow,mul_one] using hsigmaκ)
  have ⟨hr,hr₁,hrp,hrfactor⟩ :
      0 < r ∧ r ≤ 1 ∧ r^(3-q) = sigma/κ ∧
        κ*r = κ^(1-stabilityExponent q)*sigma^(stabilityExponent q) := by
    simpa only [r,Real.one_rpow,one_pow,mul_one,stabilityGapScale] using hget
  have hY : 1 ≤ Y := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr₁ (by norm_num)
  have hyp : 0 < Y := zero_lt_one.trans_le hY
  have hleft : Y ≤ (k : ℝ) := Nat.le_ceil Y
  have hright : (k : ℝ) ≤ 2*Y := by
    have h := Nat.ceil_lt_add_one hyp.le
    change (k : ℝ) < Y+1 at h
    linarith only [h,hY]
  have hkv : (k : ℝ)^v ≤ 2*Y^v := by
    calc
      _ ≤ (2*Y)^v := Real.rpow_le_rpow (Nat.cast_nonneg k) hright hv
      _ = (2 : ℝ)^v*Y^v := Real.mul_rpow (show (0 : ℝ) ≤ 2 by norm_num) hyp.le
      _ ≤ _ := by
        have h₂ := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hv₁
        rw [Real.rpow_one] at h₂
        exact mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg hyp.le v)
  have hsigmaY : sigma*Y^v = κ*r := by
    have hratio : κ*r^(3-q) = sigma := by rw [hrp]; field_simp [hκ.ne']
    calc
      _ = (κ*r^(3-q))*(r^(-2 : ℝ))^v := by rw [hratio]
      _ = κ*r := by
        rw [← Real.rpow_mul hr.le, mul_assoc, ← Real.rpow_add hr,
          show (3-q)+(-2)*v = 1 by dsimp [v]; ring,Real.rpow_one]
  have hrY : Real.sqrt Y = r⁻¹ := by
    dsimp only [Y]
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hr.le,show (-2 : ℝ)*(1/2) = -1 by norm_num,
      Real.rpow_neg_one]
  have hroot : κ/Real.sqrt (k : ℝ) ≤ κ*r := by
    have hsq := Real.sqrt_le_sqrt hleft
    rw [hrY] at hsq
    have h₁ : κ/Real.sqrt (k : ℝ) ≤ κ/r⁻¹ :=
      div_le_div_of_nonneg_left hκ.le (inv_pos.mpr hr) hsq
    exact h₁.trans_eq (by rw [div_inv_eq_mul])
  have hrep : sigma*(k : ℝ)^v ≤ 2*(κ*r) := by
    calc
      _ ≤ sigma*(2*Y^v) := mul_le_mul_of_nonneg_left hkv hsigma.le
      _ = 2*(κ*r) := by rw [← hsigmaY]; ring
  refine ⟨k,Nat.one_le_ceil_iff.mpr hyp,?_⟩
  change sigma*(k : ℝ)^v+κ/Real.sqrt (k : ℝ) ≤ _
  rw [mul_assoc, ← hrfactor]
  linarith only [hrep,hroot]

section PhysicalMetric

variable {Y : Type*} [original : MetricSpace Y]

/-- Transfer the normalized set witness to physical distances for any
power in the stated range. All normalized geometric inputs are explicit. -/
theorem power_stability_rescaled {g : Interpolation Y} {A : Set Y} {z : Y}
    {s K D ρ R θ δ ε a b L C D₁ q : ℝ}
    (hq₂ : q ≤ 2) (hs : 0 < s) (hK : 0 < K) (hD : 0 < D) (hρ : 0 < ρ) (hθ : 0 < θ)
    (hε : 0 < ε) (hεQ : ε ≤ K*D^(3-q))
    (hsq : s^2 = 2/K) (hR : R = ρ*D/s) (hρD : D₁*ρ ≤ 1)
    (hδ : δ = θ*R*(ε/(K*D^(3-q)))^(stabilityExponent q))
    (hbudget : C*a*(θ*ρ)^(3-q)/2 ≤ 1)
    (hAc : IsCompact A) (hA : A.Nonempty) (hdiam : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D₁*R)
    (hz : z ∈ hull g.interp A) (hgap : b*a*δ*R^2/(2*L) ≤ infDist z A)
    (hdef : ∀ x ∈ A, ∀ y ∈ A, ∀ t : I,
      infDist (g.interp x y t) A ≤ C*a*δ^(3-q)*(dist x y)^q) :
    letI : MetricSpace Y := depthRescaledMetric s hs
    let g' := @depthRescaledInterpolation Y original g s hs
    IsCompact A ∧ diam A ≤ D ∧ z ∈ hull g'.interp A ∧
      (b*a*θ*ρ^3/(4*L))*stabilityGapScale q K D ε ≤ infDist z A ∧
      ∀ x ∈ A, ∀ y ∈ A, ∀ t : I, infDist (g'.interp x y t) A ≤ ε*(dist x y)^q := by
  obtain ⟨hr₀,_,hr,hfactor⟩ := stability_power_parameter hq₂ hK hD hε hεQ
  obtain ⟨herr,hval⟩ := stability_power_scale_budget (b := b) (L := L)
    hs hK hD hρ hθ hr₀ hε hsq hR hr hδ hbudget
  have hd : ∀ x ∈ A, ∀ y ∈ A, @dist Y (depthRescaledMetric s hs).toDist x y ≤ D := by
    intro x hx y hy
    change s*dist x y ≤ D
    calc
      _ ≤ s*(D₁*R) := mul_le_mul_of_nonneg_left (hdiam x hx y hy) hs.le
      _ = (D₁*ρ)*D := by rw [hR]; field_simp [hs.ne']; ring
      _ ≤ D := (mul_le_mul_of_nonneg_right hρD hD.le).trans_eq (one_mul D)
  refine ⟨hAc,@diam_le_of_forall_dist_le Y (depthRescaledMetric s hs).toPseudoMetricSpace
    A D hD.le hd,hz,?_,?_⟩
  · rw [stability_infDist_rescaled hs hA]
    calc
      _ = s*(b*a*δ*R^2/(2*L)) := by rw [hval,mul_assoc (b*a*θ*ρ^3/(4*L)) (K*D^3),hfactor]
      _ ≤ _ := mul_le_mul_of_nonneg_left hgap hs.le
  · intro x hx y hy t
    change @infDist Y (depthRescaledMetric s hs).toPseudoMetricSpace (g.interp x y t) A ≤
      ε*(s*dist x y)^q
    rw [stability_infDist_rescaled hs hA,Real.mul_rpow hs.le dist_nonneg]
    calc
      _ ≤ s*(C*a*δ^(3-q)*(dist x y)^q) := mul_le_mul_of_nonneg_left (hdef x hx y hy t) hs.le
      _ = (s*(C*a*δ^(3-q)))*(dist x y)^q := by ring
      _ ≤ (ε*s^q)*(dist x y)^q := mul_le_mul_of_nonneg_right herr
        (Real.rpow_nonneg dist_nonneg _)
      _ = _ := by ring

end PhysicalMetric

end

end KKM.InterpolationPowerStability
