import InterpolationTreeDirectional
import Mathlib.Data.Nat.Log

/-! Numerical estimates for the sampling induction in the depth manuscript. -/

namespace KKM.InterpolationTreeClipping.Depth

noncomputable section

def constant (K D : ℝ) : ℝ := 16*(1+K*D^2)
def coefficient (K D k : ℝ) : ℝ := constant K D/(D*Real.sqrt k)
def radius (D k : ℝ) : ℝ := 2*D/Real.sqrt k

def schedule : ℕ → ℕ
  | 0 => 0
  | k+1 => schedule k+Nat.clog 2 (k^2)

theorem constant_ge {K D : ℝ} (hK : 0 ≤ K) : 16 ≤ constant K D := by
  unfold constant
  linarith [mul_nonneg hK (sq_nonneg D)]

theorem coefficient_pos {K D k : ℝ} (hK : 0 ≤ K) (hD : 0 < D) (hk : 0 < k) :
    0 < coefficient K D k :=
  div_pos ((by norm_num : (0:ℝ) < 16).trans_le (constant_ge hK)) (mul_pos hD (Real.sqrt_pos.2 hk))

theorem radius_pos {D k : ℝ} (hD : 0 < D) (hk : 0 < k) : 0 < radius D k := by
  unfold radius
  positivity

theorem base_bound {K D k W : ℝ} (hK : 0 ≤ K) (hD : 0 < D) (hk : 0 < k)
    (hsmall : k ≤ (constant K D)^2) (hW : D^2 ≤ W) :
    D ≤ coefficient K D k*W := by
  have hb : 0 ≤ constant K D := (by norm_num : (0:ℝ) ≤ 16).trans (constant_ge hK)
  have hs : Real.sqrt k ≤ constant K D := by
    apply le_of_sq_le_sq _ hb
    simpa only [Real.sq_sqrt hk.le] using hsmall
  have hd := mul_pos hD (Real.sqrt_pos.2 hk)
  have he : D ≤ coefficient K D k*D^2 := by
    unfold coefficient
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    have hm := mul_le_mul_of_nonneg_left hs (sq_nonneg D)
    linarith only [hm]
  exact he.trans (mul_le_mul_of_nonneg_left hW (coefficient_pos hK hD hk).le)

theorem near_bound {K D k W : ℝ} (hK : 0 ≤ K) (hD : 0 < D) (hk : 1 ≤ k)
    (hW : D^2 ≤ W) : radius D k ≤ coefficient K D (k+1)*W := by
  have hk' : 0 < k := zero_lt_one.trans_le hk
  have hu := Real.sqrt_pos.2 hk'
  have hv := Real.sqrt_pos.2 (show 0 < k+1 by linarith)
  have hs : Real.sqrt (k+1) ≤ 2*Real.sqrt k := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by linarith : 0 ≤ k+1),Real.sq_sqrt hk'.le]
    linarith
  have hb : 4 ≤ constant K D := (by norm_num : (4:ℝ) ≤ 16).trans (constant_ge hK)
  have he : radius D k ≤ coefficient K D (k+1)*D^2 := by
    unfold radius coefficient
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hu (mul_pos hD hv)]
    have h₁ := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*D^2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hb (show 0 ≤ D^2*Real.sqrt k by positivity)
    linarith only [h₁,h₂]
  exact he.trans (mul_le_mul_of_nonneg_left hW (coefficient_pos hK hD (by linarith)).le)

theorem step_ratio {k : ℝ} (hk : 0 < k) :
    1-Real.sqrt k/Real.sqrt (k+1) ≤ 1/(2*k) := by
  let u := Real.sqrt k
  let v := Real.sqrt (k+1)
  have hu : 0 < u := Real.sqrt_pos.2 hk
  have hv : 0 < v := Real.sqrt_pos.2 (by linarith)
  have hu₂ : u^2 = k := Real.sq_sqrt hk.le
  have hv₂ : v^2 = k+1 := Real.sq_sqrt (by linarith)
  have huv : u ≤ v := Real.sqrt_le_sqrt (by linarith)
  have hd := mul_pos hv (add_pos hv hu)
  have he : 1-u/v = 1/(v*(v+u)) := by
    calc
      _ = (v-u)/v := by field_simp
      _ = (1/(v+u))/v := by
        congr 1
        apply (eq_div_iff (add_pos hv hu).ne').2
        nlinarith only [hu₂,hv₂]
      _ = _ := by rw [div_div,mul_comm (v+u) v]
  change 1-u/v ≤ _
  rw [he]
  apply (div_le_div_iff₀ hd (by positivity)).2
  have h := mul_le_mul_of_nonneg_right huv hu.le
  nlinarith only [hu₂,hv₂,h]

/-- The active sampling step with the manuscript's constants. -/
theorem step_bound {K D k V mass W : ℝ}
    (hK : 0 ≤ K) (hD : 0 < D) (hk : 1 ≤ k)
    (hlarge : (constant K D)^2 < k+1)
    (hV : 0 ≤ V) (hmass : 0 ≤ mass) (hW : D^2 ≤ W) (hW' : W ≤ 2*D^2)
    (hMoment : (1-mass)*(radius D k)^2 ≤ V) :
    let δ := radius D k
    let a := K*δ^2/3
    coefficient K D k*(W-V/(1+a)-mass*D^2)+(5*K/3)*δ*V+δ/k
      ≤ coefficient K D (k+1)*W := by
  dsimp only
  let δ := radius D k
  let a := K*δ^2/3
  let B := constant K D
  let b := coefficient K D k
  let b' := coefficient K D (k+1)
  have hk' : 0 < k := zero_lt_one.trans_le hk
  have hδ : 0 < δ := radius_pos hD hk'
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hB : 16 ≤ B := constant_ge hK
  have hB' : 0 < B := (by norm_num : (0:ℝ) < 16).trans_le hB
  have hb : 0 < b := coefficient_pos hK hD hk'
  have hq : 0 ≤ K*D^2 := mul_nonneg hK (sq_nonneg D)
  have hU : 0 < Real.sqrt k := Real.sqrt_pos.2 hk'
  have hU' : 0 < Real.sqrt (k+1) := Real.sqrt_pos.2 (by linarith)
  have hk₂ : 2 ≤ k := by
    have h := mul_nonneg (sub_nonneg.mpr hB) (show 0 ≤ B+16 by linarith)
    change B^2 < k+1 at hlarge
    nlinarith only [h,hlarge]
  have hkK : 4*K*D^2 ≤ k := by
    change B^2 < k+1 at hlarge
    dsimp only [B,constant] at hlarge
    nlinarith only [hlarge,hq,sq_nonneg (K*D^2)]
  have hδ₂ : δ^2 = 4*D^2/k := by
    dsimp [δ,radius]
    rw [div_pow,Real.sq_sqrt hk'.le]
    ring
  have ha' : a ≤ 1/3 := by
    dsimp only [a]
    rw [hδ₂]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 3)).2
    have hm : K*(4*D^2/k) = (4*K*D^2)/k := by ring
    rw [hm]
    linarith only [(div_le_one hk').2 hkK]
  have hc : (5*K/3)*δ ≤ b/4 := by
    dsimp only [δ,radius,b,coefficient]
    change (5*K/3)*(2*D/Real.sqrt k) ≤ B/(D*Real.sqrt k)/4
    have hh : (40/3)*K*D^2 ≤ B := by dsimp only [B,constant]; linarith only [hq]
    calc
      _ = ((40/3)*K*D^2)/(D*Real.sqrt k*4) := by field_simp ; ring
      _ ≤ _ := by rw [div_div]; exact div_le_div_of_nonneg_right hh (by positivity)
  have hratio : (3/4:ℝ)*V ≤ V/(1+a) := by
    apply (le_div_iff₀ (show 0 < 1+a by linarith)).2
    nlinarith only [mul_le_mul_of_nonneg_left ha' hV]
  have herr : δ/k = b*(2*D^2/(B*k)) := by
    dsimp only [b,coefficient,δ,radius]
    change 2*D/Real.sqrt k/k = B/(D*Real.sqrt k)*(2*D^2/(B*k))
    field_simp [hU.ne',hB'.ne',hD.ne',hk'.ne'] ; ring
  have hdrop₁ : 2*D^2/k ≤ V/2+mass*D^2 := by
    rw [hδ₂] at hMoment
    have hm : (1-mass)*(4*D^2/k) = ((1-mass)*(4*D^2))/k := by ring
    rw [hm,div_le_iff₀ hk'] at hMoment
    apply (div_le_iff₀ hk').2
    have hx := mul_nonneg (sub_nonneg.mpr hk₂) (mul_nonneg hmass (sq_nonneg D))
    linarith only [hMoment,hx]
  have hdrop₂ : 2*D^2/(B*k) ≤ D^2/k := by
    rw [div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ hk'.le
    apply (div_le_iff₀ hB').2
    nlinarith only [mul_nonneg (show 0 ≤ B-2 by linarith) (sq_nonneg D)]
  have hlast : b*(W-D^2/k) ≤ b'*W := by
    have hcoef : b' = b*(Real.sqrt k/Real.sqrt (k+1)) := by
      dsimp only [b',b,coefficient]
      field_simp [hU.ne',hU'.ne',hD.ne'] ; ring
    have hW₀ : 0 ≤ W := (sq_nonneg D).trans hW
    have hh := mul_le_mul_of_nonneg_right (step_ratio hk') hW₀
    have hhalf := mul_le_mul_of_nonneg_left hW' (show 0 ≤ 1/(2*k) by positivity)
    have hh' : (1/(2*k))* (2*D^2) = D^2/k := by ring
    rw [hh'] at hhalf
    rw [hcoef,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hb.le
    linarith only [hh,hhalf]
  change b*(W-V/(1+a)-mass*D^2)+(5*K/3)*δ*V+δ/k ≤ b'*W
  calc
    _ ≤ b*(W-V/2-mass*D^2+2*D^2/(B*k)) := by
      rw [herr]
      have h₁ := mul_le_mul_of_nonneg_left hratio hb.le
      have h₂ := mul_le_mul_of_nonneg_right hc hV
      linarith only [h₁,h₂]
    _ ≤ b*(W-D^2/k) := by
      apply mul_le_mul_of_nonneg_left _ hb.le
      rw [show 2*D^2/k = 2*(D^2/k) by ring] at hdrop₁
      linarith only [hdrop₁,hdrop₂]
    _ ≤ _ := hlast

end
end KKM.InterpolationTreeClipping.Depth

#print axioms KKM.InterpolationTreeClipping.Depth.step_bound
