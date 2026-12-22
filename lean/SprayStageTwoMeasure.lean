import SprayStageTwoEncoding
import SpraySecondStageThicknessAnisotropic

open Filter Metric Set MeasureTheory
open scoped Topology NNReal ENNReal MeasureTheory

namespace KKM.SprayChordDefect

open ShortGeodesicChart SprayProjectiveReparametrization
open SpraySecondStageThickness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]

private theorem cube_eq : Cube = unitCube := by
  ext z
  simp only [Cube,unitCube,Set.mem_Icc, Set.mem_pi, Set.mem_univ, true_implies, Pi.le_def,
    Pi.zero_apply,Pi.one_apply]
  exact ⟨fun h i => ⟨h.1 i,h.2 i⟩, fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩

/-- A shrinking acceleration estimate of degree k gives the shape-uniform
r^(3+k) upper bound for actual second-stage Hausdorff measure. -/
theorem eventually_stage_two_measure_le {A : E × E → E} (g : ShortExponential A 0)
    (hA : A 0 = 0) {ρ : ℝ} (hρ : 0 < ρ) {K B : ℝ≥0}
    (hK : LipschitzOnWith K (spray A) (ball 0 ρ)) (k : ℕ)
    (hB : ∀ s ∈ Ioc 0 ρ,
      LipschitzOnWith (B * (Real.toNNReal s)^k) A (closedBall 0 s)) :
    ∃ D > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ v : Fin 3 → E, (∀ i, ‖v i‖ ≤ r) →
      μH[3] (shortStage g (range v) 2) ≤ ENNReal.ofReal (D*r^(3+k)) := by
  obtain ⟨C,hC,henc⟩ := eventually_stage_two_encoded g hA hρ hK k hB
  have hCp : 0 < (C : ℝ) := by exact_mod_cast zero_lt_one.trans_le hC
  let D : ℝ := 125 * 81 * 392 * (4+C)^2 * C
  have hnear : ∀ᶠ r : ℝ in 𝓝[>] 0, r ≤ 1 :=
    nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  filter_upwards [henc,self_mem_nhdsWithin,hnear] with r henc hpos hr' v hv
  have hr : 0 < r := hpos
  obtain ⟨Decode,hD,f,hf,hcover⟩ := henc v hv
  let U := (4+(C : ℝ))*r
  let V := (C : ℝ)*r^(k+1)
  have hV : 0 < V := by dsimp [V]; positivity
  have hVU : V ≤ U := by
    have hk : r^k ≤ 1 := pow_le_one₀ hr.le hr'
    dsimp [V,U]
    rw [pow_succ]
    calc
      _ ≤ (C : ℝ) * (1*r) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk hr.le) hCp.le
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_right (by linarith) hr.le
  have hμ (a : (Fin 3 × Fin 3) × (Fin 3 × Fin 3)) :
      μH[3] (Decode '' (f a '' Cube)) ≤ (125 : ℝ≥0∞) * ENNReal.ofReal (392*U^2*V) := by
    have hcover := hausdorffMeasure_anisotropic (f a) hV hVU
      (fun x hx y hy => ?_) (fun x hx y hy => ?_)
    · have hm := hD.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 3) (f a '' Cube)
      have hpow : (↑(5 : ℝ≥0) : ℝ≥0∞) ^ (3 : ℝ) = 125 := by
        rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ENNReal.rpow_natCast]
        norm_num
      rw [hpow] at hm
      exact hm.trans (mul_le_mul_left' (by simpa only [cube_eq] using hcover) _)
    · have h := (hf a).1.dist_le_mul x (cube_eq.symm ▸ hx) y (cube_eq.symm ▸ hy)
      rw [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ hr.le] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by dsimp [U]; nlinarith) dist_nonneg)
    · have h := (hf a).2.dist_le_mul x (cube_eq.symm ▸ hx) y (cube_eq.symm ▸ hy)
      simpa only [NNReal.coe_mul,NNReal.coe_pow,Real.coe_toNNReal _ hr.le,V] using h
  calc
    _ ≤ μH[3] (⋃ a, Decode '' (f a '' Cube)) := measure_mono hcover
    _ ≤ ∑' a, μH[3] (Decode '' (f a '' Cube)) := measure_iUnion_le _
    _ ≤ ∑' _ : (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
        (125 : ℝ≥0∞) * ENNReal.ofReal (392*U^2*V) :=
      ENNReal.tsum_le_tsum hμ
    _ = ENNReal.ofReal (D*r^(3+k)) := by
      simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
        Fintype.card_fin,nsmul_eq_mul]
      have hcoeff : ((3*3*(3*3) : ℕ) : ℝ≥0∞) * 125 = 10125 := by norm_num
      rw [← mul_assoc,hcoeff, ← ENNReal.ofReal_ofNat 10125, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      dsimp [D,U,V]
      rw [pow_add r 3 k,pow_succ r k]
      ring

/-- Proposition 8's uniform upper bound, in centered coordinates. -/
theorem spray_stage_two_measure_le [ProperSpace E] {A : E × E → E}
    (g : ShortExponential A 0)
    (hhom : ∀ (x v : E) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hsmooth : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v)) :
    ∃ D > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ v : Fin 3 → E, (∀ i, ‖v i‖ ≤ r) →
      μH[3] (shortStage g (range v) 2) ≤ ENNReal.ofReal (D*r^4) := by
  obtain ⟨ρ,hρ,K,B,hA,hK,hB⟩ := spray_acceleration_bounds hhom hsmooth
  exact eventually_stage_two_measure_le g hA hρ hK 1 hB

/-- Proposition 9's uniform upper bound in affine normal coordinates. -/
theorem affine_stage_two_measure_le {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) 0)
    (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0) :
    ∃ D > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ v : Fin 3 → E, (∀ i, ‖v i‖ ≤ r) →
      μH[3] (shortStage g (range v) 2) ≤ ENNReal.ofReal (D*r^5) := by
  obtain ⟨ρ,hρ,K,B,hA,hK,hB⟩ := affine_acceleration_bounds hΓ hzero
  exact eventually_stage_two_measure_le g hA hρ hK 2 hB

#print axioms spray_stage_two_measure_le
#print axioms affine_stage_two_measure_le

end KKM.SprayChordDefect
