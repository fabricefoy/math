import BowditchAngularCutoff

/-! A volume estimate for tubes using only the sizes of metric balls. -/

open Filter Metric Set Real MeasureTheory
open scoped ENNReal Topology

namespace KKM.BowditchTubeVolume

open BowditchFinite

noncomputable section

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}

def lineRadius (γ : ℝ → X) (hγ : Isometry γ) (p : X) : ℝ :=
  dist (γ (projectionCoord γ hγ p)) p

omit [MeasurableSpace X] in
theorem lineRadius_nonneg (γ : ℝ → X) (hγ : Isometry γ) (p : X) :
    0 ≤ lineRadius γ hγ p := dist_nonneg

omit [MeasurableSpace X] in
theorem lineRadius_lipschitz (γ : ℝ → X) (hγ : Isometry γ) :
    LipschitzWith 1 (lineRadius γ hγ) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have hp := projection_min γ hγ p (projectionCoord γ hγ q)
  have hq := projection_min γ hγ q (projectionCoord γ hγ p)
  have hp' := (hp.trans (dist_triangle _ q p))
  have hq' := (hq.trans (dist_triangle _ p q))
  change lineRadius γ hγ p ≤ lineRadius γ hγ q+dist q p at hp'
  change lineRadius γ hγ q ≤ lineRadius γ hγ p+dist p q at hq'
  rw [dist_comm q p] at hp'
  rw [Real.dist_eq,NNReal.coe_one,one_mul]
  exact abs_le.mpr ⟨by linarith only [hq'],by linarith only [hp']⟩

def tube (γ : ℝ → X) (hγ : Isometry γ) (a b r : ℝ) : Set X :=
  {p | projectionCoord γ hγ p ∈ Icc a b ∧ lineRadius γ hγ p ≤ r}

omit [MeasurableSpace X] in
/-- A mesh of axial spacing r covers the tube by at most 1 + (b-a)/r balls
of radius 2r. No integration in line coordinates is needed. -/
theorem tube_ball_cover (γ : ℝ → X) (hγ : Isometry γ)
    {a b r : ℝ} (hab : a ≤ b) (hr : 0 < r) :
    ∃ n : ℕ, (n : ℝ) ≤ 1+(b-a)/r ∧
      tube γ hγ a b r ⊆ ⋃ k : Fin n, closedBall (γ (a+(k:ℕ)*r)) (2*r) := by
  let n := ⌊(b-a)/r⌋₊+1
  have hL : 0 ≤ (b-a)/r := div_nonneg (sub_nonneg.mpr hab) hr.le
  refine ⟨n,?_,?_⟩
  · have h := Nat.floor_le hL
    dsimp [n]
    push_cast
    linarith only [h]
  intro p hp
  obtain ⟨hπ,hd⟩ := hp
  let s := projectionCoord γ hγ p
  let v := (s-a)/r
  have hs : a ≤ s ∧ s ≤ b := hπ
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hs.1) hr.le
  have hn : ⌊v⌋₊ < n := by
    apply Nat.lt_succ_of_le
    exact Nat.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hs.2 _) hr.le)
  let j : Fin n := ⟨⌊v⌋₊,hn⟩
  apply mem_iUnion.mpr
  refine ⟨j,?_⟩
  have hl := (le_div_iff₀ hr).mp (Nat.floor_le hv)
  have hu := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one v)
  have he : dist s (a+(j:ℕ)*r) ≤ r := by
    rw [Real.dist_eq,abs_of_nonneg (by dsimp [j]; linarith only [hl])]
    dsimp [j]
    rw [add_mul,one_mul] at hu
    linarith only [hu]
  have htri := dist_triangle p (γ s) (γ (a+(j:ℕ)*r))
  rw [hγ.dist_eq,dist_comm p (γ s)] at htri
  change dist (γ s) p ≤ r at hd
  exact htri.trans (by linarith only [hd,he])

theorem tube_measure_le (γ : ℝ → X) (hγ : Isometry γ)
    {d : ℕ} {A R : ℝ} (hA : 0 ≤ A)
    (hball : ∀ (p : X) (t : ℝ), 0 < t → t ≤ 2*R →
      μ (closedBall p t) ≤ ENNReal.ofReal (A*t^d))
    {a b r : ℝ} (hab : a ≤ b) (hr : 0 < r) (hrR : r ≤ R) (hd : 1 ≤ d) :
    μ (tube γ hγ a b r) ≤ ENNReal.ofReal ((A*2^d)*(b-a+2*r)*r^(d-1)) := by
  obtain ⟨n,hn,hcover⟩ := tube_ball_cover γ hγ hab hr
  have hc : 0 ≤ A*(2*r)^d := by positivity
  calc
    _ ≤ ∑ k : Fin n, μ (closedBall (γ (a+(k:ℕ)*r)) (2*r)) :=
      (measure_mono hcover).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _k : Fin n, ENNReal.ofReal (A*(2*r)^d) := by
      exact Finset.sum_le_sum fun _ _ => hball _ _ (by positivity) (by linarith)
    _ = ENNReal.ofReal ((n:ℝ)*(A*(2*r)^d)) := by
      simp [ENNReal.ofReal_mul (Nat.cast_nonneg n),nsmul_eq_mul,ENNReal.ofReal_natCast]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply (mul_le_mul_of_nonneg_right hn hc).trans
      have hd' : d = d-1+1 := by omega
      have hp : r^d = r^(d-1)*r := by nth_rw 1 [hd']; rw [pow_succ]
      rw [mul_pow,hp]
      calc
        _ = (A*2^d)*(b-a+r)*r^(d-1) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith only [hr]) (by positivity)) (by positivity)

/-- A countable family of tubes over unit intervals with geometrically
decaying radii has a finite volume bound when d is at least two. -/
theorem sum_unit_tube_measure_le (γ : ℝ → X) (hγ : Isometry γ)
    {d : ℕ} (hd : 2 ≤ d) {A : ℝ} (hA : 0 ≤ A)
    (hball : ∀ (p : X) (t : ℝ), 0 < t → t ≤ 2 →
      μ (closedBall p t) ≤ ENNReal.ofReal (A*t^d))
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (a : ℕ → ℝ) :
    μ (⋃ n : ℕ, tube γ hγ (a n) (a n+1) (q^n)) ≤
      ENNReal.ofReal (3*A*2^d) * (1-ENNReal.ofReal q)⁻¹ := by
  have h qn : μ (tube γ hγ (a qn) (a qn+1) (q^qn)) ≤
      ENNReal.ofReal (3*A*2^d) * (ENNReal.ofReal q)^qn := by
    have h₀ : 0 < q^qn := pow_pos hq _
    have h₁ : q^qn ≤ 1 := pow_le_one₀ hq.le hq₁.le
    have H := tube_measure_le (μ := μ) γ hγ hA (R := 1)
      (by simpa using hball) (by linarith : a qn ≤ a qn+1) h₀ h₁ (by omega : 1 ≤ d)
    have hpow : (q^qn)^(d-1) ≤ q^qn := by
      calc
        _ ≤ (q^qn)^1 := pow_le_pow_of_le_one h₀.le h₁ (by omega : 1 ≤ d-1)
        _ = _ := pow_one _
    refine H.trans ?_
    rw [← ENNReal.ofReal_pow hq.le,← ENNReal.ofReal_mul (by positivity : 0 ≤ 3*A*2^d)]
    apply ENNReal.ofReal_le_ofReal
    rw [show 3*A*2^d*(q^qn) = (A*2^d)*3*(q^qn) by ring]
    apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [h₁] :
      a qn+1-a qn+2*q^qn ≤ 3) (by positivity)) hpow (by positivity) (by positivity)
  calc
    _ ≤ ∑' n : ℕ, μ (tube γ hγ (a n) (a n+1) (q^n)) := measure_iUnion_le _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (3*A*2^d) * (ENNReal.ofReal q)^n := ENNReal.tsum_le_tsum h
    _ = _ := by rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]

theorem unit_tube_series_ne_top {A q : ℝ} {d : ℕ} (hq : q < 1) :
    ENNReal.ofReal (3*A*2^d) * (1-ENNReal.ofReal q)⁻¹ ≠ ⊤ := by
  apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  apply ENNReal.inv_ne_top.mpr
  exact ne_of_gt (tsub_pos_of_lt (by simpa using
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1)).mpr hq))

end
end KKM.BowditchTubeVolume
