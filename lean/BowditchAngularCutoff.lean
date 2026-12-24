import BowditchCutoffIntegral
import BowditchCutoffQuotient

/-! Normalized angular smoothing and the finite Bowditch bound. -/

open Filter Metric Real Set MeasureTheory
open scoped Topology unitInterval ContDiff ENNReal NNReal

namespace KKM.BowditchAnderson

open BowditchVisual BowditchDistanceJets BowditchFinite BowditchLimit
  BowditchNormalNegative BowditchNegativeComparison InterpolationTreeClipping
open private step step_compare from BowditchVisual
open private integrable_ball_bound integral_norm_bound_of_support measurable_kernel_param from BowditchCutoffIntegral

noncomputable section

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {g : Interpolation X} {μ : Measure X}

private def angularCutoff (g : Interpolation X) (o u z : X) : ℝ :=
  if 1 ≤ dist o z then min 1 (max (2*dist (step g o z 1) u-1) 0) else 0

omit [MeasurableSpace X] [BorelSpace X] in
private theorem angularCutoff_range (o u z : X) :
    angularCutoff g o u z ∈ Icc (0:ℝ) 1 := by
  unfold angularCutoff
  split
  · exact ⟨le_min zero_le_one (le_max_right _ _),min_le_left _ _⟩
  · exact ⟨le_rfl,zero_le_one⟩

private theorem angularCutoff_measurable (hs : ConstantSpeed g) (hc : LowerSquareComparison g)
    (o u : X) : Measurable (angularCutoff g o u) := by
  classical
  let V := {z : X | 1 ≤ dist o z}
  have hV : MeasurableSet V := (isClosed_le continuous_const (continuous_const.dist continuous_id)).measurableSet
  have hstep : ContinuousOn (fun z => step g o z 1) V := by
    apply (LipschitzOnWith.continuousOn (K := 2))
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp z hz
    change 1 ≤ dist o p at hp
    change 1 ≤ dist o z at hz
    have h := step_compare hs hc (zero_lt_one.trans_le hp) (zero_lt_one.trans_le hz) zero_le_one hp hz
    rw [dist_self,zero_add,zero_add] at h
    have h₁ : (1:ℝ)/dist o p ≤ 1 := (div_le_one (zero_lt_one.trans_le hp)).mpr hp
    change _ ≤ 2*dist p z
    exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_right h₁ (dist_nonneg (x := p) (y := z))])
  have hdist : ContinuousOn (fun z => dist (step g o z 1) u) V :=
    continuous_dist.comp_continuousOn (hstep.prodMk continuousOn_const)
  have ha : ContinuousOn (fun z => 2*dist (step g o z 1) u-1) V :=
    (continuousOn_const.mul hdist).sub continuousOn_const
  have hb : ContinuousOn (fun z => max (2*dist (step g o z 1) u-1) 0) V :=
    continuous_max.comp_continuousOn (ha.prodMk continuousOn_const)
  have hcont : ContinuousOn (fun z => min 1 (max (2*dist (step g o z 1) u-1) 0)) V :=
    continuous_min.comp_continuousOn (continuousOn_const.prodMk hb)
  exact hcont.measurable_piecewise continuousOn_const hV

omit [MeasurableSpace X] [BorelSpace X] in
private theorem angularCutoff_diff (hs : ConstantSpeed g) (hcmp : CoshVertexUpper g)
    {o u p z : X} (hp : 2 ≤ dist o p) (hz : dist p z ≤ 1) :
    |angularCutoff g o u z-angularCutoff g o u p| ≤ 4*sinh 2*exp (2-dist o p) := by
  have hp' := one_le_two.trans hp
  have hz' : 1 ≤ dist o z := by
    have h := dist_triangle o z p
    rw [dist_comm z p] at h
    linarith only [h,hp,hz]
  rw [angularCutoff,angularCutoff,if_pos hz',if_pos hp']
  have h := abs_min_sub_min_le_max (1:ℝ) (max (2*dist (step g o z 1) u-1) 0)
    1 (max (2*dist (step g o p 1) u-1) 0)
  simp only [sub_self,abs_zero] at h
  apply h.trans (max_le (by positivity) ((abs_max_sub_max_le_abs _ _ _).trans ?_))
  rw [show 2*dist (step g o z 1) u-1-(2*dist (step g o p 1) u-1) =
    2*(dist (step g o z 1) u-dist (step g o p 1) u) by ring,
    abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have H := abs_dist_sub_le (step g o z 1) (step g o p 1) u
  rw [dist_comm (step g o z 1) (step g o p 1)] at H
  linarith only [H,unit_direction_oscillation hs hcmp hp hz]

private theorem kernelIntegral_order {φ ψ : X → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ)
    {p : X} (hfin : μ (closedBall p 2) ≠ ⊤) {B : ℝ} (hB : 0 ≤ B)
    (hbφ : ∀ z, |φ z| ≤ B) (hbψ : ∀ z, |ψ z| ≤ B)
    (hle : ∀ z ∈ closedBall p 1, φ z ≤ ψ z) :
    kernelIntegral μ φ p ≤ kernelIntegral μ ψ p := by
  have int (f : X → ℝ) (hfm : Measurable f) (hfb : ∀ z, |f z| ≤ B) :
      Integrable (fun z => distanceKernel p z * f z) μ := by
    apply (integral_norm_bound_of_support ((measurable_kernel_param p).mul hfm) hfin le_rfl
      hB ?_ ?_).1
    · intro z _
      rw [abs_mul,abs_of_nonneg (distanceKernel_nonneg _ _)]
      exact (mul_le_mul_of_nonneg_left (hfb z) (distanceKernel_nonneg _ _)).trans
        (mul_le_of_le_one_left hB (distanceKernel_le_one _ _))
    · intro z hz
      have h : 1 ≤ dist p z := by rw [dist_comm]; linarith only [not_le.mp (show ¬ dist z p ≤ (2:ℝ) from hz)]
      simp [distanceKernel_zero h]
  apply integral_mono (int _ hφ hbφ) (int _ hψ hbψ)
  intro z
  by_cases hz : z ∈ closedBall p 1
  · exact mul_le_mul_of_nonneg_left (hle z hz) (distanceKernel_nonneg _ _)
  · have h : 1 ≤ dist p z := by rw [dist_comm]; exact (not_le.mp hz).le
    simp [distanceKernel_zero h]

private theorem kernelIntegral_lower {a : ℝ}
    {p : X} (hfin : μ (closedBall p 2) ≠ ⊤) (hvol : a ≤ μ.real (closedBall p (1/2))) :
    (3/4:ℝ)^3*a ≤ kernelIntegral μ (fun _ => 1) p := by
  let c : ℝ := (3/4)^3
  let f := (closedBall p (1/2)).indicator fun _ => c
  have hhalf : μ (closedBall p (1/2)) ≠ ⊤ := ne_top_of_le_ne_top hfin
    (measure_mono (closedBall_subset_closedBall (by norm_num)))
  have hi : Integrable f μ := integrable_ball_bound p hhalf c
  have hk : Integrable (distanceKernel p) μ := by
    apply (integral_norm_bound_of_support (measurable_kernel_param p) hfin le_rfl
      (show 0 ≤ (1:ℝ) from zero_le_one) ?_ ?_).1
    · intro z _
      rw [abs_of_nonneg (distanceKernel_nonneg _ _)]
      exact distanceKernel_le_one _ _
    · intro z hz
      apply distanceKernel_zero
      rw [dist_comm]
      linarith only [not_le.mp (show ¬ dist z p ≤ (2:ℝ) from hz)]
  simp only [kernelIntegral,mul_one]
  calc
    c*a ≤ c*μ.real (closedBall p (1/2)) := mul_le_mul_of_nonneg_left hvol (by positivity)
    _ = ∫ z, f z ∂μ := by rw [integral_indicator_const _ isClosed_closedBall.measurableSet,smul_eq_mul,mul_comm]
    _ ≤ _ := integral_mono hi hk (by
      intro z
      by_cases hz : z ∈ closedBall p (1/2)
      · rw [show f z = c from indicator_of_mem hz _]
        exact distanceKernel_ge (dist_comm z p ▸ hz)
      · rw [show f z = 0 from indicator_of_not_mem hz _]
        exact distanceKernel_nonneg _ _)

private theorem kernelIntegral_sub_const (hfin : ∀ p, μ (closedBall p 2) ≠ ⊤)
    {φ : X → ℝ} (hφ : Measurable φ) (hφb : ∀ z, |φ z| ≤ 1) (c : ℝ) (p : X) :
    kernelIntegral μ (fun z => φ z-c) p =
      kernelIntegral μ φ p-c*kernelIntegral μ (fun _ => 1) p := by
  have int (f : X → ℝ) (hf : Measurable f) (hb : ∀ z, |f z| ≤ 1) :
      Integrable (fun z => distanceKernel p z * f z) μ := by
    apply (integral_norm_bound_of_support ((measurable_kernel_param p).mul hf) (hfin p)
      le_rfl (zero_le_one : (0:ℝ) ≤ 1) ?_ ?_).1
    · intro z _
      rw [abs_mul,abs_of_nonneg (distanceKernel_nonneg _ _)]
      exact (mul_le_mul_of_nonneg_left (hb _) (distanceKernel_nonneg _ _)).trans
        (mul_le_of_le_one_left zero_le_one (distanceKernel_le_one _ _))
    · intro z hz
      have h : 1 ≤ dist p z := by rw [dist_comm]; linarith only [not_le.mp (show ¬ dist z p ≤ (2:ℝ) from hz)]
      simp [distanceKernel_zero h]
  simp only [kernelIntegral]
  simp_rw [mul_sub, mul_comm (distanceKernel p _) c]
  rw [integral_sub (int _ hφ hφb) ((int (fun _ => 1) measurable_const
    (fun _ => by simp)).const_mul c |>.congr (Eventually.of_forall fun z => by simp)),
    integral_const_mul]
  simp

/-- First and second derivative bounds for the normalized kernel. -/
noncomputable def kernelJetBounds (K a B : ℝ) : ℝ × ℝ :=
  let D := B/((3/4:ℝ)^3*a)
  let J := 30+2*K
  let C₁ := 6*D+6*D^2
  (C₁, J*D+12*D*C₁+J*D^2)

noncomputable def angularConstant (K a B : ℝ) : ℝ :=
  max (kernelJetBounds K a B).1 (kernelJetBounds K a B).2 * (4*sinh 2*exp 2)

noncomputable def angularThreshold : ℝ := 2+8*sinh 2

set_option maxHeartbeats 1500000 in
/-- The smoothed cutoff uses only squared-distance Hessians and two
uniform volume bounds. The quotient is controlled by subtracting a fixed
evaluation-point value from its angular weight before differentiation. -/
theorem uniformAngularCutoff_of_ball_bounds (hs : ConstantSpeed g) (hc : LowerSquareComparison g)
    (hcmp : CoshVertexUpper g) {K : ℝ} (hK : 0 ≤ K) (hjets : SquaredChordComparison g K)
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hfin : ∀ p, μ (closedBall p 2) ≠ ⊤)
    (hlo : ∀ p, a ≤ μ.real (closedBall p (1/2)))
    (hup : ∀ p, μ.real (closedBall p 2) ≤ B) :
    0 ≤ angularConstant K a B ∧ 0 ≤ angularThreshold ∧
      UniformAngularCutoff g (angularConstant K a B) angularThreshold := by
  classical
  let c₀ : ℝ := (3/4)^3*a
  let J := (30+2*K)
  let A (p : X) := kernelIntegral μ (fun _ => 1) p
  let D := B/c₀
  let M₀ := 4*sinh 2*exp 2
  let C₁ := 6*D+6*D^2
  let C₂ := J*D+12*D*C₁+J*D^2
  let S := 2+8*sinh 2
  have hc₀ : 0 < c₀ := by positivity
  have hA (p : X) : c₀ ≤ A p := kernelIntegral_lower (hfin p) (hlo p)
  have hD : 0 ≤ D := div_nonneg hB hc₀.le
  have hJ : 0 ≤ J := by positivity
  have hsinh : 0 < sinh 2 := sinh_pos_iff.mpr (by norm_num)
  have hM₀ : 0 ≤ M₀ := by positivity
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  have hS : 2 ≤ S := by dsimp [S]; linarith only [hsinh]
  have hosc {o p z : X} (hp : S < dist p o) (hz : z ∈ closedBall p 1) :
      dist (step g o p 1) (step g o z 1) ≤ 1/4 := by
    have h₂ : 2 ≤ dist o p := by rw [dist_comm]; exact hS.trans hp.le
    have h := unit_direction_oscillation hs hcmp h₂ (by rwa [dist_comm])
    have he : 8*sinh 2 ≤ exp (dist o p-2) := by
      have hv := add_one_le_exp (dist o p-2)
      rw [dist_comm o p] at hv ⊢
      dsimp [S] at hp
      linarith only [hv,hp]
    have ht : 2*sinh 2*exp (2-dist o p) ≤ 1/4 := by
      rw [show 2-dist o p = -(dist o p-2) by ring,exp_neg]
      have hp := exp_pos (dist o p-2)
      apply (mul_le_mul_right hp).mp
      rw [mul_assoc,inv_mul_cancel₀ hp.ne',mul_one]
      linarith only [he]
    exact h.trans ht
  refine ⟨mul_nonneg (hC₁.trans (le_max_left _ _)) hM₀,
    (by norm_num : (0:ℝ) ≤ 2).trans hS,?_⟩
  intro o u _
  let φ := angularCutoff g o u
  let P (p : X) := kernelIntegral μ φ p
  let h (p : X) := P p/A p
  have hφ := angularCutoff_measurable hs hc o u
  have hbφ (z : X) : |φ z| ≤ 1 := by
    rw [abs_of_nonneg (angularCutoff_range o u z).1]
    exact (angularCutoff_range o u z).2
  have hb₁ (z : X) : |(1:ℝ)| ≤ 1 := by norm_num
  have hb₀ (z : X) : |(0:ℝ)| ≤ 1 := by norm_num
  have hApos (p : X) : 0 < A p := hc₀.trans_le (hA p)
  have hcont : Continuous h :=
    (continuous_kernelIntegral hfin hφ zero_le_one hbφ).div
      (continuous_kernelIntegral hfin measurable_const zero_le_one hb₁) (fun p => (hApos p).ne')
  refine ⟨h,hcont,?_,?_,?_,?_⟩
  · intro p
    apply (div_le_one (hApos p)).mpr
    exact kernelIntegral_order hφ measurable_const (hfin p) zero_le_one hbφ hb₁
      (fun z _ => (angularCutoff_range o u z).2)
  · intro x y t ht hpt
    let p := g.point x y t
    let φ₀ (z : X) := φ z-φ p
    let L := dist x y
    let m := M₀*exp (-dist p o)
    have hm : 0 ≤ m := by positivity
    have hφ₀ : Measurable φ₀ := hφ.sub measurable_const
    have hbφ₀ (z : X) : |φ₀ z| ≤ 1 := by
      have h₁ := angularCutoff_range (g := g) o u z
      have h₂ := angularCutoff_range (g := g) o u p
      change |angularCutoff g o u z-angularCutoff g o u p| ≤ 1
      exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.2],by linarith only [h₁.2,h₂.1]⟩
    have hloc (z : X) (hz : z ∈ closedBall p 1) : |φ₀ z| ≤ m := by
      have hp : 2 ≤ dist o p := by rw [dist_comm]; exact hS.trans hpt.le
      have H := angularCutoff_diff hs hcmp (u := u) hp (by rwa [dist_comm])
      convert H using 1
      dsimp [m,M₀]
      rw [mul_assoc,← exp_add,dist_comm p o,sub_eq_add_neg]
    let Q (s : ℝ) := kernelIntegral μ φ₀ (g.point x y s)
    let V (s : ℝ) := A (g.point x y s)
    let H (s : ℝ) := Q s/V s
    have hprod (s : ℝ) : H s = h (g.point x y s)-φ p := by
      dsimp [H,Q,V]
      rw [kernelIntegral_sub_const hfin hφ hbφ]
      change (P (g.point x y s)-φ p*A (g.point x y s))/A (g.point x y s) = _
      rw [sub_div,mul_div_cancel_right₀ _ (hApos _).ne']
    have hfun : (fun s => h (g.point x y s)) = fun s => H s+φ p := by
      funext s
      linarith only [hprod s]
    have hq : (∀ᶠ s in 𝓝 t, HasDerivAt Q (deriv Q s) s) ∧
        HasDerivAt (deriv Q) (deriv (deriv Q) t) t ∧
        |Q t| ≤ B*m ∧ |deriv Q t| ≤ 6*B*m*L ∧ |deriv (deriv Q) t| ≤ J*B*m*L^2 :=
      kernelIntegral_chord_jets hs hK hjets hfin hup hφ₀ zero_le_one hbφ₀ x y ht hm hloc
    have hv : (∀ᶠ s in 𝓝 t, HasDerivAt V (deriv V s) s) ∧
        HasDerivAt (deriv V) (deriv (deriv V) t) t ∧
        |V t| ≤ B ∧ |deriv V t| ≤ 6*B*L ∧ |deriv (deriv V) t| ≤ J*B*L^2 := by
      simpa [mul_one] using kernelIntegral_chord_jets hs hK hjets hfin hup measurable_const
        zero_le_one hb₁ x y ht zero_le_one (fun z _ => hb₁ z)
    obtain ⟨h₁,h₂,he₁,he₂⟩ := quotient_chord_jets (hApos p) hq.1 hv.1 hq.2.1 hv.2.1
    change (∀ᶠ s in 𝓝 t, HasDerivAt H (deriv H s) s) at h₁
    change HasDerivAt (deriv H) (deriv (deriv H) t) t at h₂
    change deriv H t * V t = deriv Q t-H t*deriv V t at he₁
    change deriv (deriv H) t * V t =
      deriv (deriv Q) t - 2*deriv H t*deriv V t - H t*deriv (deriv V) t at he₂
    have hVp : 0 < V t := hApos p
    have hV : c₀ ≤ V t := hA p
    have hDB : D*c₀ = B := div_mul_cancel₀ _ hc₀.ne'
    have hL : 0 ≤ L := dist_nonneg
    have hH : |H t| ≤ D*m := by
      change |Q t/V t| ≤ D*m
      rw [abs_div,abs_of_pos hVp]
      apply (div_le_iff₀ hVp).mpr
      have h := mul_le_mul_of_nonneg_left hV (show 0 ≤ D*m by positivity)
      rw [show D*m*c₀ = (D*c₀)*m by ring,hDB] at h
      exact hq.2.2.1.trans h
    have hH₁ : |deriv H t| ≤ C₁*m*L := by
      apply (mul_le_mul_right hc₀).mp
      calc
        _ ≤ |deriv H t| *V t := mul_le_mul_of_nonneg_left hV (abs_nonneg _)
        _ = |deriv Q t-H t*deriv V t| := by rw [← abs_of_pos hVp,← abs_mul,he₁]
        _ ≤ |deriv Q t|+|H t*deriv V t| := abs_sub _ _
        _ ≤ (C₁*m*L)*c₀ := by
          rw [abs_mul]
          have hmul := mul_le_mul hH hv.2.2.2.1 (abs_nonneg _) (by positivity : 0 ≤ D*m)
          have hpoly : C₁*m*L*c₀ = 6*B*m*L+(D*m)*(6*B*L) := by
            rw [show C₁*m*L*c₀ = (D*c₀)*(6+6*D)*m*L by dsimp [C₁]; ring,hDB]
            ring
          rw [hpoly]
          exact add_le_add hq.2.2.2.1 hmul
    have hH₂ : |deriv (deriv H) t| ≤ C₂*m*L^2 := by
      apply (mul_le_mul_right hc₀).mp
      calc
        _ ≤ |deriv (deriv H) t| *V t := mul_le_mul_of_nonneg_left hV (abs_nonneg _)
        _ = |deriv (deriv Q) t - 2*deriv H t*deriv V t - H t*deriv (deriv V) t| := by
          rw [← abs_of_pos hVp,← abs_mul,he₂]
        _ ≤ |deriv (deriv Q) t|+|2*deriv H t*deriv V t|+|H t*deriv (deriv V) t| :=
          (abs_sub _ _).trans (add_le_add_right (abs_sub _ _) _)
        _ ≤ (C₂*m*L^2)*c₀ := by
          rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num:(0:ℝ) ≤ 2)]
          have hmul₁ := mul_le_mul (mul_le_mul_of_nonneg_left hH₁ zero_le_two) hv.2.2.2.1
            (abs_nonneg _) (by positivity : 0 ≤ 2*(C₁*m*L))
          have hmul₂ := mul_le_mul hH hv.2.2.2.2 (abs_nonneg _) (by positivity : 0 ≤ D*m)
          have hpoly : C₂*m*L^2*c₀ = J*B*m*L^2+2*(C₁*m*L)*(6*B*L)+(D*m)*(J*B*L^2) := by
            rw [show C₂*m*L^2*c₀ = (D*c₀)*(J+12*C₁+J*D)*m*L^2 by dsimp [C₂]; ring,hDB]
            ring
          rw [hpoly]
          exact add_le_add (add_le_add hq.2.2.2.2 hmul₁) hmul₂
    refine ⟨deriv H,deriv (deriv H) t,?_,h₂,?_,?_⟩
    · rw [hfun]
      exact h₁.mono fun _ hh => hh.add_const _
    · apply hH₁.trans
      change C₁*m*L ≤ (max C₁ C₂*M₀)*exp (-dist p o)*L
      rw [show max C₁ C₂*M₀*exp (-dist p o) = max C₁ C₂*m by dsimp [m]; ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hm) hL
    · apply hH₂.trans
      change C₂*m*L^2 ≤ (max C₁ C₂*M₀)*exp (-dist p o)*L^2
      rw [show max C₁ C₂*M₀*exp (-dist p o) = max C₁ C₂*m by dsimp [m]; ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hm) (sq_nonneg L)
  · intro p hp hcore
    have hon (z : X) (hz : z ∈ closedBall p 1) : φ z = 0 := by
      have h₁ := hosc hp hz
      have h₂ := dist_triangle (step g o z 1) (step g o p 1) u
      rw [dist_comm (step g o z 1) (step g o p 1)] at h₂
      have h₃ : dist (step g o z 1) u ≤ 1/2 := by linarith only [h₁,h₂,hcore]
      unfold φ angularCutoff
      split <;> simp [max_eq_right (show 2*dist (step g o z 1) u-1 ≤ 0 by linarith only [h₃])]
    have hQ : P p = 0 := by
      have h₁ := kernelIntegral_order hφ measurable_const (hfin p) zero_le_one hbφ hb₀
          (fun z hz => le_of_eq (hon z hz))
      have h₂ := kernelIntegral_order measurable_const hφ (hfin p) zero_le_one hb₀ hbφ
          (fun z hz => le_of_eq (hon z hz).symm)
      simp [kernelIntegral] at h₁ h₂
      exact le_antisymm h₁ h₂
    simp [h,hQ]
  · intro p hp houter
    change S < dist p o at hp
    have hon (z : X) (hz : z ∈ closedBall p 1) : φ z = 1 := by
      have h₁ := hosc hp hz
      have h₂ := dist_triangle (step g o p 1) (step g o z 1) u
      have h₃ : 1 ≤ dist (step g o z 1) u := by linarith only [h₁,h₂,houter]
      have h₄ : 1 ≤ dist o z := by
        have h := dist_triangle o z p
        rw [dist_comm o p] at h
        linarith only [hp,hS,h,show dist z p ≤ 1 from hz]
      simp [φ,angularCutoff,h₄,min_eq_left (show 1 ≤ max (2*dist (step g o z 1) u-1) 0 from
        (by linarith only [h₃] : (1:ℝ) ≤ 2*dist (step g o z 1) u-1).trans (le_max_left _ _))]
    have hQ : P p = A p := le_antisymm
      (kernelIntegral_order hφ measurable_const (hfin p) zero_le_one hbφ hb₁
        (fun z hz => le_of_eq (hon z hz)))
      (kernelIntegral_order measurable_const hφ (hfin p) zero_le_one hb₁ hbφ
        (fun z hz => le_of_eq (hon z hz).symm))
    simp [h,hQ,(hApos p).ne']

open ManifoldLength CartanHadamardNormalAtlas

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [CompleteSpace X] [SimplyConnectedSpace X]
  (M : MetricAtlas ι E X) (hsm : SmoothTransitions M)
  (hg : ∀ i x, x ∈ (M.chart i).target → ContDiffAt ℝ 2 (M.metric i).g x)
  (hΓ : ∀ i x, x ∈ (M.chart i).target → ContDiffAt ℝ ∞ (M.metric i).Γ x)
  (hsec : OriginalAtMostNegOne M) (hd : ∀ x y, dist x y = M.pathLengthDistance x y)

local notation "g₀" => (constructedInterpolation M hsm hg hΓ (original_nonpositive_of_negOne M hsec) hd)
local notation "d" => Module.finrank ℝ E
local notation "μ₀" => (BowditchNormalAtlas.volumeNormalization E • (μH[d] : Measure X))

/-- Uniform bounds for the two kernel ball volumes. -/
noncomputable def halfBallBound (dim : ℕ) (unitVol : ℝ≥0∞) : ℝ≥0∞ :=
  unitVol * ENNReal.ofReal (1/2) ^ dim

noncomputable def normalBallBound (dim : ℕ) (K : ℝ) (unitVol : ℝ≥0∞) (r : ℝ) : ℝ≥0∞ :=
  (BowditchNormalAtlas.expFactor K r : ℝ≥0∞)^dim * (unitVol * ENNReal.ofReal r ^ dim)

noncomputable def atlasConeRadius (dim : ℕ) (K : ℝ) (unitVol : ℝ≥0∞) : ℝ :=
  coneRadius (angularConstant K (halfBallBound dim unitVol).toReal
    (normalBallBound dim K unitVol 2).toReal) angularThreshold

/-- The finite form of Bowditch Lemma 2.6 on a complete pinched normal atlas. -/
theorem bowditch26_of_pinched_atlas {K : ℝ} (hK : 0 ≤ K)
    (hpinch : OriginalSectionalBoundsOn (A := M) univ K) :
    let R := atlasConeRadius d K (volume (closedBall (0:E) 1))
    0 ≤ R ∧ Bowditch26 g₀ R := by
  let hn := original_nonpositive_of_negOne M hsec
  let unitVol : ℝ≥0∞ := volume (closedBall (0:E) 1)
  let a := unitVol * ENNReal.ofReal (1/2) ^ d
  let B := (BowditchNormalAtlas.expFactor K 2 : ℝ≥0∞)^d * (unitVol * ENNReal.ofReal 2 ^ d)
  have hω : unitVol ≠ ⊤ := ((isCompact_closedBall (0:E) 1).measure_lt_top (μ := volume)).ne
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
    (ENNReal.mul_ne_top hω (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
  have ha : 0 < a := ENNReal.mul_pos (measure_closedBall_pos (μ := volume) _ zero_lt_one).ne'
    (pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr (by norm_num)))
  have haf : a ≠ ⊤ := ENNReal.mul_ne_top hω (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hupper (p : X) : μ₀ (closedBall p 2) ≤ B :=
    (BowditchNormalAtlas.normalized_volume_closedBall_bounds M hsm hg hΓ hn hd hK
      (by norm_num) le_rfl hpinch p).2
  have hfin (p : X) : μ₀ (closedBall p 2) ≠ ⊤ := ne_top_of_le_ne_top hB (hupper p)
  have hhalf (p : X) : μ₀ (closedBall p (1/2)) ≠ ⊤ := ne_top_of_le_ne_top (hfin p)
    (measure_mono (closedBall_subset_closedBall (by norm_num)))
  have hlower (p : X) : a ≤ μ₀ (closedBall p (1/2)) :=
    (BowditchNormalAtlas.normalized_volume_closedBall_bounds M hsm hg hΓ hn hd hK
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 ≤ 2) hpinch p).1
  have hgeo := constructed_visual_geometry M hsm hg hΓ hn hd
  have hcmp := constructed_cosh_vertex_upper M hsm hg hΓ hsec hd
  have hjets := constructed_distance_jets M hsm hg hΓ hsec hd hK hpinch
  obtain ⟨hC,hS,hcut⟩ :=
    uniformAngularCutoff_of_ball_bounds hgeo.1 hgeo.2 hcmp hK hjets.2
      ((ENNReal.toReal_pos_iff).mpr ⟨ha,lt_top_iff_ne_top.mpr haf⟩) ENNReal.toReal_nonneg hfin
      (fun p => ENNReal.toReal_mono (hhalf p) (hlower p))
      (fun p => ENNReal.toReal_mono hB (hupper p))
  exact bowditch26_of_pinched_atlas_cutoff M hsm hg hΓ hsec hd hK hpinch hC hS hcut

/-- The centered finite linear volume estimate with Proposition 3.5
as the sole remaining geometric source statement. -/
theorem centered_finite_volume_le_of_bowditch35 (hdim : 0 < d) {K : ℝ} (hK : 0 ≤ K)
    (hpinch : OriginalSectionalBoundsOn (A := M) univ K)
    (bowditch35 : ∀ ζ : ℝ, 0 < ζ → ∃ V, V ≠ ⊤ ∧ Bowditch35 g₀ μ₀ ζ V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (o : X) (F : Finset X),
      μ₀ (closedHull (segment g₀) (insert o (F : Set X))) ≤ C*(F.card : ℝ≥0∞) := by
  obtain ⟨hR,h26⟩ := bowditch26_of_pinched_atlas M hsm hg hΓ hsec hd hK hpinch
  exact centered_finite_volume_le M hsm hg hΓ hsec hd hdim hK hpinch hR h26 bowditch35


/-- The cone-ball mixed estimate after discharging the finite chord cover. -/
theorem mixed_volume_le_of_bowditch35 (hdim : 0 < d) {K : ℝ} (hK : 0 ≤ K)
    (hpinch : OriginalSectionalBoundsOn (A := M) univ K)
    (bowditch35 : ∀ ζ : ℝ, 0 < ζ → ∃ V, V ≠ ⊤ ∧ Bowditch35 g₀ μ₀ ζ V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (o : X) {ι : Type*} (J : Finset ι) (F : ι → X ⊕ BasedRay o),
        let V := BowditchConeBall.constructedConeBoundary M hsm hg hΓ
          (original_nonpositive_of_negOne M hsec) hd o
        μ₀ (V.incl ⁻¹' closedHull (geometricSegment V)
          ((Sum.elim V.incl V.ideal ∘ F) '' (J : Set ι))) ≤ C*(J.card : ℝ≥0∞) := by
  obtain ⟨hR,h26⟩ := bowditch26_of_pinched_atlas M hsm hg hΓ hsec hd hK hpinch
  exact mixed_volume_le M hsm hg hΓ hsec hd hdim hK hpinch hR h26 bowditch35

end
end KKM.BowditchAnderson
