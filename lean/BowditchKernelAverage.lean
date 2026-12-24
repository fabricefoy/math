import BowditchAngularCutoff

/-! Normalized kernel estimates for a bounded weight with small local oscillation. -/

open Filter Metric Set Real MeasureTheory
open scoped Topology

namespace KKM.BowditchAnderson

open BowditchVisual BowditchDistanceJets InterpolationTreeClipping
open private integral_norm_bound_of_support measurable_kernel_param from BowditchCutoffIntegral
open private kernelIntegral_order kernelIntegral_lower from BowditchAngularCutoff

noncomputable section

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {g : Interpolation X} {μ : Measure X}

def kernelAverage (μ : Measure X) (φ : X → ℝ) (p : X) : ℝ :=
  kernelIntegral μ φ p / kernelIntegral μ (fun _ => 1) p

private theorem kernelIntegral_integrable (hfin : μ (closedBall p 2) ≠ ⊤)
    {φ : X → ℝ} (hφ : Measurable φ) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ z, |φ z| ≤ M) :
    Integrable (fun z => distanceKernel p z * φ z) μ := by
  apply (integral_norm_bound_of_support ((measurable_kernel_param p).mul hφ) hfin le_rfl
    hM ?_ ?_).1
  · intro z _
    rw [abs_mul,abs_of_nonneg (distanceKernel_nonneg _ _)]
    exact (mul_le_mul_of_nonneg_left (hb _) (distanceKernel_nonneg _ _)).trans
      (mul_le_of_le_one_left hM (distanceKernel_le_one _ _))
  · intro z hz
    have h : 1 ≤ dist p z := by rw [dist_comm]; linarith only [not_le.mp (show ¬ dist z p ≤ (2:ℝ) from hz)]
    simp [distanceKernel_zero h]

theorem kernelAverage_bounds {p : X} {a : ℝ} (ha : 0 < a)
    (hfin : μ (closedBall p 2) ≠ ⊤) (hlo : a ≤ μ.real (closedBall p (1/2)))
    {φ : X → ℝ} (hφ : Measurable φ) {M : ℝ} (hb : ∀ z, |φ z| ≤ M) {l u : ℝ}
    (hl : ∀ z ∈ closedBall p 1, l ≤ φ z) (hu : ∀ z ∈ closedBall p 1, φ z ≤ u) :
    l ≤ kernelAverage μ φ p ∧ kernelAverage μ φ p ≤ u := by
  have hA : 0 < kernelIntegral μ (fun _ => 1) p :=
    (by positivity : 0 < (3/4:ℝ)^3*a).trans_le (kernelIntegral_lower hfin hlo)
  have hk (c : ℝ) : kernelIntegral μ (fun _ => c) p = c*kernelIntegral μ (fun _ => 1) p := by
    simp only [kernelIntegral,mul_one,mul_comm (distanceKernel p _) c,integral_const_mul]
  constructor
  · apply (le_div_iff₀ hA).mpr
    rw [← hk]
    exact kernelIntegral_order measurable_const hφ hfin
      ((abs_nonneg l).trans (le_max_left _ _)) (fun _ => le_max_left _ _)
      (fun z => (hb z).trans (le_max_right _ _)) hl
  · apply (div_le_iff₀ hA).mpr
    rw [← hk]
    exact kernelIntegral_order hφ measurable_const hfin
      ((abs_nonneg u).trans (le_max_right _ _)) (fun z => (hb z).trans (le_max_left _ _))
      (fun _ => le_max_right _ _) hu

theorem continuous_kernelAverage {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (hfin : ∀ p, μ (closedBall p 2) ≠ ⊤) (hlo : ∀ p, a ≤ μ.real (closedBall p (1/2)))
    {φ : X → ℝ} (hφ : Measurable φ) (hb : ∀ z, |φ z| ≤ M) :
    Continuous (kernelAverage μ φ) :=
  (continuous_kernelIntegral hfin hφ hM hb).div
    (continuous_kernelIntegral hfin measurable_const zero_le_one (fun _ => by norm_num))
    (fun p => ((by positivity : 0 < (3/4:ℝ)^3*a).trans_le (kernelIntegral_lower (hfin p) (hlo p))).ne')

noncomputable def kernelAverageConstant (K a B : ℝ) : ℝ :=
  1+(kernelJetBounds K a B).1+(kernelJetBounds K a B).2

set_option maxHeartbeats 1000000 in
theorem kernelAverage_chord_jets (hs : ConstantSpeed g) {K : ℝ} (hK : 0 ≤ K)
    (hjets : SquaredChordComparison g K) {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hfin : ∀ p, μ (closedBall p 2) ≠ ⊤) (hlo : ∀ p, a ≤ μ.real (closedBall p (1/2)))
    (hup : ∀ p, μ.real (closedBall p 2) ≤ B) :
    let C := kernelAverageConstant K a B
    0 < C ∧
      ∀ {φ : X → ℝ}, Measurable φ → ∀ {M : ℝ}, 0 ≤ M → (∀ z, |φ z| ≤ M) →
      ∀ (x y : X) (t : ℝ), t ∈ Ioo (0:ℝ) 1 → ∀ {m : ℝ}, 0 ≤ m →
        (∀ z ∈ closedBall (g.point x y t) 1, |φ z-φ (g.point x y t)| ≤ m) →
        let f (s : ℝ) := kernelAverage μ φ (g.point x y s)
        ∃ df : ℝ → ℝ, ∃ ddf : ℝ,
          (∀ᶠ s in 𝓝 t, HasDerivAt f (df s) s) ∧ HasDerivAt df ddf t ∧
            |df t| ≤ C*m*dist x y ∧ |ddf| ≤ C*m*dist x y^2 := by
  let c₀ : ℝ := (3/4)^3*a
  let J := (30+2*K)
  let A (p : X) := kernelIntegral μ (fun _ => 1) p
  let D := B/c₀
  let C₁ := 6*D+6*D^2
  let C₂ := J*D+12*D*C₁+J*D^2
  have hc₀ : 0 < c₀ := by positivity
  have hA (p : X) : c₀ ≤ A p := kernelIntegral_lower (hfin p) (hlo p)
  have hApos (p : X) : 0 < A p := hc₀.trans_le (hA p)
  have hD : 0 ≤ D := div_nonneg hB hc₀.le
  have hJ : 0 ≤ J := by positivity
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  let C := 1+C₁+C₂
  have hC : 0 < C := by dsimp [C]; linarith only [hC₁,hC₂]
  refine ⟨hC,?_⟩
  intro φ hφ M hM hbφ x y t ht m hm hloc
  let p := g.point x y t
  let φ₀ (z : X) := φ z-φ p
  let L := dist x y
  have hφ₀ : Measurable φ₀ := hφ.sub measurable_const
  have hbφ₀ (z : X) : |φ₀ z| ≤ 2*M :=
    (abs_sub _ _).trans (by linarith only [hbφ z,hbφ p])
  have hb₁ (z : X) : |(1:ℝ)| ≤ 1 := by norm_num
  let Q (s : ℝ) := kernelIntegral μ φ₀ (g.point x y s)
  let V (s : ℝ) := A (g.point x y s)
  let H (s : ℝ) := Q s/V s
  have hprod (s : ℝ) : H s = kernelAverage μ φ (g.point x y s)-φ p := by
    let v := g.point x y s
    have hi := kernelIntegral_integrable (hfin v) hφ hM hbφ
    have hi₁ := kernelIntegral_integrable (hfin v) measurable_const zero_le_one hb₁
    change kernelIntegral μ φ₀ v / A v = kernelAverage μ φ v-φ p
    have he : kernelIntegral μ φ₀ v = kernelIntegral μ φ v-φ p*A v := by
      simp only [kernelIntegral,φ₀,mul_sub,A,mul_one]
      have hi' : Integrable (fun z => distanceKernel v z * φ p) μ := by
        simpa only [mul_one] using hi₁.mul_const (φ p)
      rw [integral_sub hi hi',integral_mul_const,mul_comm]
    rw [he,sub_div,mul_div_cancel_right₀ _ (hApos v).ne']
    rfl
  have hfun : (fun s => kernelAverage μ φ (g.point x y s)) = fun s => H s+φ p := by
    funext s
    linarith only [hprod s]
  have hq : (∀ᶠ s in 𝓝 t, HasDerivAt Q (deriv Q s) s) ∧
      HasDerivAt (deriv Q) (deriv (deriv Q) t) t ∧
      |Q t| ≤ B*m ∧ |deriv Q t| ≤ 6*B*m*L ∧ |deriv (deriv Q) t| ≤ J*B*m*L^2 :=
    kernelIntegral_chord_jets hs hK hjets hfin hup hφ₀ (by positivity) hbφ₀ x y ht hm hloc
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
      _ ≤ |deriv H t| * V t := mul_le_mul_of_nonneg_left hV (abs_nonneg _)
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
      _ ≤ |deriv (deriv H) t| * V t := mul_le_mul_of_nonneg_left hV (abs_nonneg _)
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
  · exact hH₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by dsimp [C]; linarith only [hC₂] : C₁ ≤ C) hm) hL)
  · exact hH₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by dsimp [C]; linarith only [hC₁] : C₂ ≤ C) hm) (sq_nonneg L))

end
end KKM.BowditchAnderson
