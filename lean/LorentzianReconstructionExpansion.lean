import LorentzianElevenRates

open Filter Matrix
open scoped Topology

namespace KKM.LorentzianElevenEvents

open LorentzianSixPlane LorentzianAnchoredSchur
open private compress_add compress_smul select_norm from LorentzianElevenEvents

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedSpace

/-- A normalized Gram expansion through cubic order yields the
first-order expansion of the actual selected curvature estimate. -/
theorem reconstruction_of_gram_expansion
    (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : IsUnit A) (G : ℝ → Matrix Event Event ℝ)
    (K₀ K₁ : Matrix Event Event ℝ) (c₀ c₁ : Coefficients)
    (h₀ : select (compress reference K₀) = readings reference c₀)
    (h₁ : select (compress reference K₁) = readings reference c₁)
    {D : ℝ} (hD : 0 ≤ D)
    (hG : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ‖G r-flatGram A reference-r^2 • (K₀+r • K₁)‖ ≤ D*r^4) :
    ∃ B ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0, ‖reconstruct r (G r)-(c₀+r • c₁)‖ ≤ B*r^2 := by
  obtain ⟨ρ,hρ,L,hL,hstable⟩ := stable_design
  let η := ‖A⁻¹‖
  let α := 2*η*(1+‖reference‖)
  let β := (1+‖reference‖)*(1+‖referenceᵀ‖)
  let K := ‖K₀‖+‖K₁‖+D
  let Q := ‖c₀‖+‖c₁‖
  let B := 2*‖(design reference)⁻¹‖
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hα : 0 ≤ α := by dsimp [α,η]; positivity
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hsmall : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), η*(K*r^2) ≤ 1/2 ∧ α*(K*r^2) < ρ := by
    have he : ContinuousAt (fun r : ℝ => η*(K*r^2)) 0 := by fun_prop
    have hh : ContinuousAt (fun r : ℝ => α*(K*r^2)) 0 := by fun_prop
    exact (he.eventually (Iic_mem_nhds (by simp))).and
      (hh.eventually (Iio_mem_nhds (by simpa using hρ)))
  refine ⟨B*(β*(D+2*η*K^2)+L*(α*K)*Q),by dsimp [B,η,Q]; positivity,?_⟩
  filter_upwards [hG,nhdsWithin_le_nhds hsmall,self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hg hs hr hr₁
  change 0 < r at hr
  have h₂ : 0 ≤ r^2 := sq_nonneg r
  have h₄ : r^4 ≤ r^2 := by
    have H : r^2 ≤ 1 := pow_le_one₀ hr.le hr₁
    nlinarith only [mul_le_mul_of_nonneg_left H h₂]
  let e := r^2*‖K₀+r • K₁‖+D*r^4
  have he : e ≤ K*r^2 := by
    have hK' : ‖K₀+r • K₁‖ ≤ ‖K₀‖+‖K₁‖ := by
      refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
      rw [norm_smul,Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_left (norm_nonneg _) hr₁
    dsimp only [e,K]
    nlinarith only [mul_le_mul_of_nonneg_left hK' h₂,mul_le_mul_of_nonneg_left h₄ hD]
  have hη : η*e ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left he (norm_nonneg A⁻¹)).trans hs.1
  obtain ⟨_,hcoord,hschur⟩ := anchored_schur_of_expansion hA reference hg hη
  have hEx : ‖anchorCoordinates (G r)-reference‖ ≤ α*(K*r^2) :=
    hcoord.trans (mul_le_mul_of_nonneg_left he hα)
  have hcpos := (hEx.trans_lt hs.2)
  obtain ⟨hLip,hu,hB⟩ := hstable (anchorCoordinates (G r)) reference hcpos
    (by simpa only [sub_self,norm_zero] using hρ)
  have hread (a : ℝ) :
      select (compress reference (K₀+a • K₁)) = readings reference (c₀+a • c₁) := by
    rw [compress_add,compress_smul]
    have hh : select (compress reference K₀+a • compress reference K₁) =
        select (compress reference K₀)+a • select (compress reference K₁) := rfl
    rw [hh,h₀,h₁,← design_mulVec,← design_mulVec,← design_mulVec,
      Matrix.mulVec_add,Matrix.mulVec_smul]
  have herr : ‖select (schur (G r))-r^2 • readings reference (c₀+r • c₁)‖ ≤
      β*(D+2*η*K^2)*r^4 := by
    rw [← hread]
    have hq : select (schur (G r))-r^2 • select (compress reference (K₀+r • K₁)) =
        select (schur (G r)-r^2 • compress reference (K₀+r • K₁)) := rfl
    rw [hq]
    apply (select_norm _).trans (hschur.trans ?_)
    have he₀ : 0 ≤ e := by dsimp only [e]; positivity
    have hsq : e^2 ≤ K^2*r^4 := by
      have hn := pow_le_pow_left₀ he₀ he 2
      nlinarith only [hn]
    dsimp only [β,η]
    calc
      _ ≤ (1+‖reference‖)*(1+‖referenceᵀ‖)*(D*r^4+2*‖A⁻¹‖*(K^2*r^4)) := by gcongr
      _ = _ := by ring
  have hC : ‖c₀+r • c₁‖ ≤ Q := by
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_left (norm_nonneg _) hr₁
  have hh := reconstruction_bound_of_readings hr hu hB hL.le hLip hEx herr
  have hdiv : (β*(D+2*η*K^2)*r^4)/r^2 = β*(D+2*η*K^2)*r^2 := by
    field_simp [hr.ne']
    ring
  rw [hdiv] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left hC (by positivity)) _) (by positivity)).trans_eq
    (by ring))

end KKM.LorentzianElevenEvents

#print axioms KKM.LorentzianElevenEvents.reconstruction_of_gram_expansion
