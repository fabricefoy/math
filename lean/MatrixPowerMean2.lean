import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Exact two-point formulas for the real two-by-two matrix power means. -/

open Set Matrix
open scoped Topology Matrix

namespace KKM.MatrixPowerMean2

noncomputable section

/-- The logarithm of the scalar power mean from `1` to `exp u`. -/
def logMean (s t u : ℝ) : ℝ :=
  if s = 0 then t*u else Real.log (1-t+t*Real.exp (s*u))/s

def scalarMean (s t x : ℝ) : ℝ := Real.exp (logMean s t (Real.log x))

def longitude (s t p q : ℝ) : ℝ := (logMean s t p - logMean s t q)/2
def logRadius (s t p q : ℝ) : ℝ := (logMean s t p + logMean s t q)/2

private theorem affine_exp_pos (s u : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    0 < 1-t+t*Real.exp (s*u) := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · simp [← h]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos h (Real.exp_pos _))

@[simp] theorem logMean_zero_weight (s u : ℝ) : logMean s 0 u = 0 := by
  by_cases h : s=0 <;> simp [logMean,h]

@[simp] theorem logMean_one_weight (s u : ℝ) : logMean s 1 u = u := by
  by_cases h : s=0
  · simp [logMean,h]
  · simp [logMean,h, mul_comm s u, mul_div_cancel_right₀ _ h]

@[simp] theorem logMean_zero_argument (s t : ℝ) : logMean s t 0 = 0 := by
  have h : 1-t+t*Real.exp (s*0) = 1 := by simp
  by_cases hs : s=0 <;> simp [logMean,hs,h]

theorem scalarMean_power {x s t : ℝ} (hx : 0 < x) (hs : s ≠ 0)
    (ht : t ∈ Icc (0:ℝ) 1) :
    scalarMean s t x = ((1-t)+t*x^s)^(1/s : ℝ) := by
  rw [Real.rpow_def_of_pos hx]
  rw [Real.rpow_def_of_pos]
  · simp [scalarMean, logMean, hs, div_eq_inv_mul, mul_comm]
  · simpa [mul_comm] using affine_exp_pos s (Real.log x) ht

theorem scalarMean_geometric (x t : ℝ) (hx : 0 < x) : scalarMean 0 t x = x^t := by
  rw [Real.rpow_def_of_pos hx]
  simp [scalarMean,logMean,mul_comm]

private theorem logMean_hasDerivAt (s u : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (logMean s t) (t*Real.exp (s*u)/(1-t+t*Real.exp (s*u))) u := by
  by_cases hs : s=0
  · subst s
    change HasDerivAt (fun x => logMean 0 t x) _ u
    simpa only [logMean,if_pos rfl,zero_mul,Real.exp_zero,mul_one,sub_add_cancel,div_one,id_eq]
      using (hasDerivAt_id u).const_mul t
  · have hex := ((hasDerivAt_id u).const_mul s).exp
    have ha := ((hex.const_mul t).const_add (1-t))
    have hh := (ha.log (affine_exp_pos s u ht).ne').div_const s
    have he : (t*(Real.exp (s*u)*(s*1)))/(1-t+t*Real.exp (s*u))/s =
        t*Real.exp (s*u)/(1-t+t*Real.exp (s*u)) := by
      field_simp [hs,(affine_exp_pos s u ht).ne']
      ring
    change HasDerivAt (fun x => logMean s t x) _ u
    simpa only [logMean,if_neg hs,id_eq,he] using hh

private theorem derivative_bounds (s u : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ t*Real.exp (s*u)/(1-t+t*Real.exp (s*u)) ∧
      t*Real.exp (s*u)/(1-t+t*Real.exp (s*u)) ≤ 1 := by
  have h := affine_exp_pos s u ht
  constructor
  · exact div_nonneg (mul_nonneg ht.1 (Real.exp_pos _).le) h.le
  · apply (div_le_iff₀ h).2
    linarith [ht.2]

private theorem logMean_mono (s : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Monotone (logMean s t) := by
  apply monotone_of_deriv_nonneg (fun u => (logMean_hasDerivAt s u ht).differentiableAt)
  intro u
  rw [(logMean_hasDerivAt s u ht).deriv]
  exact (derivative_bounds s u ht).1

private theorem logMean_sub_mono (s : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Monotone (fun u => u-logMean s t u) := by
  have hd (u : ℝ) := (hasDerivAt_id u).sub (logMean_hasDerivAt s u ht)
  apply monotone_of_deriv_nonneg (fun u => (hd u).differentiableAt)
  intro u
  rw [(hd u).deriv]
  exact sub_nonneg.mpr (derivative_bounds s u ht).2

private theorem logMean_continuousOn (s u : ℝ) :
    ContinuousOn (fun t => logMean s t u) (Icc (0:ℝ) 1) := by
  by_cases hs : s=0
  · simpa [logMean,hs] using
      ((continuous_id.mul continuous_const).continuousOn :
        ContinuousOn (fun t : ℝ => t*u) (Icc (0:ℝ) 1))
  · have h : Continuous (fun t : ℝ => 1-t+t*Real.exp (s*u)) := by fun_prop
    have hlog := Real.continuousOn_log.comp h.continuousOn
      (fun t ht => (affine_exp_pos s u ht).ne')
    simpa [logMean, hs] using hlog.div_const s

/-- Every longitude between the endpoints occurs, and every output
longitude lies between them. This also covers the collapsed interval. -/
theorem longitude_image (s p q : ℝ) :
    (fun t => longitude s t p q) '' Icc (0:ℝ) 1 = uIcc 0 ((p-q)/2) := by
  apply le_antisymm
  · rintro _ ⟨t,ht,rfl⟩
    have h (u v : ℝ) (huv : u ≤ v) :
        logMean s t u ≤ logMean s t v ∧ logMean s t v-logMean s t u ≤ v-u :=
      ⟨logMean_mono s ht huv, by
        have hm := logMean_sub_mono s ht huv
        change u-logMean s t u ≤ v-logMean s t v at hm
        linarith only [hm]⟩
    rcases le_total q p with hqp | hpq
    · rw [uIcc_of_le (by linarith : (0:ℝ) ≤ (p-q)/2)]
      exact ⟨by unfold longitude; linarith [(h q p hqp).1],
        by unfold longitude; linarith [(h q p hqp).2]⟩
    · rw [uIcc_of_ge (by linarith : (p-q)/2 ≤ (0:ℝ))]
      exact ⟨by unfold longitude; linarith [(h p q hpq).2],
        by unfold longitude; linarith [(h p q hpq).1]⟩
  · have hc : ContinuousOn (fun t => longitude s t p q) (Icc (0:ℝ) 1) :=
      ((logMean_continuousOn s p).sub (logMean_continuousOn s q)).div_const 2
    have hh := intermediate_value_uIcc (a := (0:ℝ)) (b := 1) (f := fun t => longitude s t p q)
      (by simpa [uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] using hc)
    simpa [longitude, uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] using hh

private theorem monotone_image_uIcc {f : ℝ → ℝ} (hc : Continuous f) (hm : Monotone f)
    (a b : ℝ) : f '' uIcc a b = uIcc (f a) (f b) :=
  le_antisymm hm.image_uIcc_subset (intermediate_value_uIcc hc.continuousOn)

theorem proportional_scalar_image (s p : ℝ) :
    (fun t => logMean s t p) '' Icc (0:ℝ) 1 = uIcc 0 p := by
  have h := congrArg (fun B : Set ℝ => (fun x : ℝ => 2*x) '' B) (longitude_image s p 0)
  dsimp only at h
  rw [Set.image_image] at h
  have he : (fun t => 2*longitude s t p 0) = fun t => logMean s t p := by
    funext t
    simp [longitude]
    ring
  rw [he] at h
  rw [h]
  have hc : Continuous (fun x : ℝ => 2*x) := by fun_prop
  have hm : Monotone (fun x : ℝ => 2*x) := fun a b h => by dsimp; linarith
  rw [monotone_image_uIcc hc hm,sub_zero,mul_zero,show (2:ℝ)*(p/2)=p by ring]

def heightValue (s r : ℝ) : ℝ :=
  if s = 0 then Real.log r else Real.exp (-s * Real.log r)

/-- The height graph over the full normalized chord, in the curvature
`-1` longitude. The base is nonconstant when `p ≠ q`. -/
def heightProfile (s d p q τ : ℝ) : ℝ :=
  if s = 0 then Real.log d + τ * ((p+q)/(p-q))
  else
    let a := Real.exp (s*p) - 1
    let b := Real.exp (s*q) - 1
    Real.exp (-s*Real.log d) * ((a*Real.exp (-s*τ)-b*Real.exp (s*τ))/(a-b))

theorem heightProfile_eq_actual (s d p q : ℝ) (hd : 0 < d) (hpq : p ≠ q)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    heightProfile s d p q (longitude s t p q) =
      heightValue s (d * Real.exp (logRadius s t p q)) := by
  unfold heightValue
  rw [show Real.log (d * Real.exp (logRadius s t p q)) =
    Real.log d + logRadius s t p q from by
      rw [Real.log_mul hd.ne' (Real.exp_pos _).ne', Real.log_exp]]
  by_cases hs : s=0
  · simp [heightProfile,hs,longitude,logRadius,logMean]
    field_simp [sub_ne_zero.mpr hpq]
    ring
  · have he (u : ℝ) :
        Real.exp (s*logMean s t u) = 1-t+t*Real.exp (s*u) := by
      rw [logMean,if_neg hs,show s*(Real.log (1-t+t*Real.exp (s*u))/s) =
        Real.log (1-t+t*Real.exp (s*u)) by field_simp [hs],Real.exp_log (affine_exp_pos s u ht)]
    let a := Real.exp (s*p)-1
    let b := Real.exp (s*q)-1
    let r := logRadius s t p q
    let τ := longitude s t p q
    have hne : a-b ≠ 0 := by
      intro hh
      have hb : Real.exp (s*p) = Real.exp (s*q) := by dsimp [a,b] at hh; linarith
      exact hpq (mul_left_cancel₀ hs (Real.exp_injective hb))
    have hp : Real.exp (s*r)*Real.exp (s*τ) = 1+t*a := by
      rw [← Real.exp_add,show s*r+s*τ = s*logMean s t p by dsimp [r,τ,longitude,logRadius]; ring,he]
      dsimp [a]; ring
    have hq : Real.exp (s*r)*Real.exp (-s*τ) = 1+t*b := by
      rw [← Real.exp_add,show s*r + -s*τ = s*logMean s t q by dsimp [r,τ,longitude,logRadius]; ring,he]
      dsimp [b]; ring
    have hE : Real.exp (s*r)*Real.exp (-s*r) = 1 := by rw [← Real.exp_add, neg_mul,add_neg_cancel,Real.exp_zero]
    have hmul : Real.exp (s*r)*(a*Real.exp (-s*τ)-b*Real.exp (s*τ)) =
        Real.exp (s*r)*(Real.exp (-s*r)*(a-b)) := by
      calc
        _ = a*(Real.exp (s*r)*Real.exp (-s*τ))-b*(Real.exp (s*r)*Real.exp (s*τ)) := by ring
        _ = a-b := by rw [hp,hq]; ring
        _ = _ := by rw [← mul_assoc,hE,one_mul]
    have heq := mul_left_cancel₀ (Real.exp_pos (s*r)).ne' hmul
    unfold heightProfile
    rw [if_neg hs,if_neg hs]
    change Real.exp (-s*Real.log d) * ((a*Real.exp (-s*τ)-b*Real.exp (s*τ))/(a-b)) =
      Real.exp (-s*(Real.log d + r))
    rw [heq, mul_div_cancel_right₀ _ hne, ← Real.exp_add]
    congr 1
    ring

/-- The height equation also includes the zero-power logarithmic case. -/
theorem heightProfile_ode (s d p q τ : ℝ) :
    deriv (deriv (heightProfile s d p q)) τ = s^2 * heightProfile s d p q τ := by
  by_cases hs : s=0
  · subst s
    have h (x : ℝ) : HasDerivAt (heightProfile 0 d p q) ((p+q)/(p-q)) x := by
      change HasDerivAt (fun z => heightProfile 0 d p q z) _ x
      simpa only [heightProfile,if_pos rfl,id_eq,one_mul] using
        (((hasDerivAt_id x).mul_const ((p+q)/(p-q))).const_add (Real.log d))
    rw [show deriv (heightProfile 0 d p q) = fun _ => (p+q)/(p-q) from funext fun x => (h x).deriv]
    simp
  · let a := Real.exp (s*p)-1
    let b := Real.exp (s*q)-1
    let D := Real.exp (-s*Real.log d)
    have hp (x : ℝ) := ((hasDerivAt_id x).const_mul s).exp
    have hn (x : ℝ) := ((hasDerivAt_id x).const_mul (-s)).exp
    have h₁ (x : ℝ) : HasDerivAt (heightProfile s d p q)
        (D*((a*(-s*Real.exp (-s*x))-b*(s*Real.exp (s*x)))/(a-b))) x := by
      change HasDerivAt (fun z => heightProfile s d p q z) _ x
      convert (((((hn x).const_mul a).sub ((hp x).const_mul b)).div_const (a-b)).const_mul D) using 1 <;>
        simp [heightProfile,hs,a,b,D]; ring
    rw [show deriv (heightProfile s d p q) =
      (fun x => D*((a*(-s*Real.exp (-s*x))-b*(s*Real.exp (s*x)))/(a-b))) from
        funext fun x => (h₁ x).deriv]
    have hh := ((((((hn τ).const_mul (-s)).const_mul a).sub (((hp τ).const_mul s).const_mul b)).div_const
      (a-b)).const_mul D).deriv
    simp only [id_eq] at hh
    rw [hh]
    simp only [heightProfile,if_neg hs]
    dsimp [a,b,D]
    ring


abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℝ

def congr (G A : Mat₂) : Mat₂ := G * A * Gᴴ

private theorem congr_mul (G H A : Mat₂) : congr G (congr H A) = congr (G*H) A := by
  simp only [congr,conjTranspose_mul,Matrix.mul_assoc]

private theorem congr_add (G A B : Mat₂) : congr G (A+B) = congr G A + congr G B := by
  simp [congr,Matrix.mul_add, Matrix.add_mul]

private theorem congr_smul (G A : Mat₂) (r : ℝ) : congr G (r • A) = r • congr G A := by
  simp [congr,Matrix.mul_smul,Matrix.smul_mul]

private theorem congr_combination (G A B : Mat₂) (r t : ℝ) :
    congr G (r • A + t • B) = r • congr G A + t • congr G B := by
  rw [congr_add,congr_smul,congr_smul]

private theorem congr_injective (G : Mat₂) (hG : G.det ≠ 0) : Function.Injective (congr G) := by
  intro A B h
  have hh := congrArg (congr G⁻¹) h
  rw [congr_mul,congr_mul,Matrix.nonsing_inv_mul _ hG.isUnit] at hh
  simpa [congr] using hh

private theorem congr_det (G A : Mat₂) : (congr G A).det = G.det^2 * A.det := by
  simp [congr,Matrix.det_mul,Matrix.det_conjTranspose]
  ring

private theorem congr_posDef {A G : Mat₂} (hA : A.PosDef) (hG : G.det ≠ 0) :
    (congr G A).PosDef :=
  hA.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det G).mpr hG.isUnit))

private theorem congr_inv (G A : Mat₂) : (congr G A)⁻¹ = congr Gᴴ⁻¹ A⁻¹ := by
  simp only [congr,Matrix.mul_inv_rev,conjTranspose_nonsing_inv,conjTranspose_conjTranspose,
    Matrix.mul_assoc]

private theorem diagonal_inverse (x : Fin 2 → ℝ) (hx : ∀ i, x i ≠ 0) :
    (diagonal x)⁻¹ = diagonal (fun i => (x i)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  rw [diagonal_mul_diagonal, ← diagonal_one]
  apply congrArg (diagonal : (Fin 2 → ℝ) → Mat₂)
  funext i
  exact inv_mul_cancel₀ (hx i)

def root {X : Mat₂} (hX : X.PosDef) : Mat₂ := hX.posSemidef.sqrt

private theorem root_hermitian {X : Mat₂} (hX : X.PosDef) : (root hX)ᴴ = root hX :=
  hX.posSemidef.posSemidef_sqrt.1

private theorem root_det_ne {X : Mat₂} (hX : X.PosDef) : (root hX).det ≠ 0 := by
  intro h
  have he := congrArg Matrix.det hX.posSemidef.sqrt_mul_self
  change (root hX * root hX).det = X.det at he
  rw [Matrix.det_mul,h,zero_mul] at he
  exact hX.det_pos.ne' he.symm

def whitened {X : Mat₂} (hX : X.PosDef) (Y : Mat₂) : Mat₂ := congr (root hX)⁻¹ Y

theorem whitened_posDef {X Y : Mat₂} (hX : X.PosDef) (hY : Y.PosDef) :
    (whitened hX Y).PosDef := by
  have hI := Matrix.isUnit_nonsing_inv_iff.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (root_det_ne hX).isUnit)
  exact congr_posDef hY ((Matrix.isUnit_iff_isUnit_det _).mp hI).ne_zero

/-- The positive relative matrix in the usual power-mean formula. -/
theorem whitened_eq {X : Mat₂} (hX : X.PosDef) (Y : Mat₂) :
    whitened hX Y = (root hX)⁻¹ * Y * (root hX)⁻¹ := by
  rw [whitened,congr,conjTranspose_nonsing_inv,root_hermitian]

/-- Spectral functional calculus in the positive relative matrix,
followed by congruence with the positive square root of the first input. -/
def powerMean {X Y : Mat₂} (hX : X.PosDef) (hY : Y.PosDef) (s t : ℝ) : Mat₂ :=
  let h := (whitened_posDef hX hY).isHermitian
  congr (root hX) (congr (h.eigenvectorUnitary : Mat₂)
    (diagonal (fun i => scalarMean s t (h.eigenvalues i))))

structure Frame (X Y : Mat₂) where
  G : Mat₂
  eigenvalues : Fin 2 → ℝ
  det_ne : G.det ≠ 0
  positive : ∀ i, 0 < eigenvalues i
  first_eq : X = congr G 1
  second_eq : Y = congr G (diagonal eigenvalues)

/-- One simultaneous congruence frame for both endpoints and every weight. -/
theorem exists_frame {X Y : Mat₂} (hX : X.PosDef) (hY : Y.PosDef) :
    ∃ F : Frame X Y, ∀ s t, powerMean hX hY s t =
      congr F.G (diagonal (fun i => scalarMean s t (F.eigenvalues i))) := by
  let hD := whitened_posDef hX hY
  let U : Mat₂ := hD.isHermitian.eigenvectorUnitary
  let S := root hX
  have hUU : U * Uᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff.mp hD.isHermitian.eigenvectorUnitary.2)
  have hU : U.det ≠ 0 := Matrix.det_ne_zero_of_right_inverse hUU
  have hS : S.det ≠ 0 := root_det_ne hX
  have h1 : congr (S*U) 1 = X := by
    rw [← congr_mul, show congr U 1 = 1 by simpa only [congr,mul_one] using hUU]
    rw [congr,mul_one,show Sᴴ = S from root_hermitian hX]
    exact hX.posSemidef.sqrt_mul_self
  have h2 : congr (S*U) (diagonal hD.isHermitian.eigenvalues) = Y := by
    have he : whitened hX Y = congr U (diagonal hD.isHermitian.eigenvalues) := by
      simpa [congr,U,Function.comp_def] using hD.isHermitian.spectral_theorem
    rw [← congr_mul,← he,whitened,congr_mul,Matrix.mul_nonsing_inv _ hS.isUnit]
    simp [congr]
  refine ⟨⟨S*U, hD.isHermitian.eigenvalues, ?_, hD.eigenvalues_pos, h1.symm,h2.symm⟩,?_⟩
  · rw [Matrix.det_mul]
    exact mul_ne_zero hS hU
  · intro s t
    exact congr_mul S U _

/-- The function `x ↦ x^s` in the same positive spectral calculus.
The zeroth parameter in the mean uses the weighted geometric mean. -/
def relativePower {X Y : Mat₂} (hX : X.PosDef) (hY : Y.PosDef) (t : ℝ) : Mat₂ :=
  let h := (whitened_posDef hX hY).isHermitian
  congr (root hX) (congr (h.eigenvectorUnitary : Mat₂)
    (diagonal (fun i => (h.eigenvalues i)^t)))

theorem powerMean_zero {X Y : Mat₂} (hX : X.PosDef) (hY : Y.PosDef) (t : ℝ) :
    powerMean hX hY 0 t = relativePower hX hY t := by
  simp only [powerMean,relativePower]
  simp only [scalarMean_geometric _ _ ((whitened_posDef hX hY).eigenvalues_pos _)]

private theorem diagonal_combination (x : Fin 2 → ℝ) (a b : ℝ) :
    a • (1 : Mat₂) + b • diagonal x = diagonal (fun i => a + b*x i) := by
  rw [← diagonal_one,← diagonal_smul,← diagonal_smul,diagonal_add]
  apply congrArg (diagonal : (Fin 2 → ℝ) → Mat₂)
  funext i
  simp

theorem powerMean_one {X Y : Mat₂} (hX : X.PosDef) (hY : Y.PosDef)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    powerMean hX hY 1 t = (1-t) • X + t • Y := by
  obtain ⟨F,h⟩ := exists_frame hX hY
  simp only [h,F.first_eq,F.second_eq,← congr_combination]
  have he (i : Fin 2) : scalarMean 1 t (F.eigenvalues i) = (1-t)+t*F.eigenvalues i := by
    simpa using scalarMean_power (F.positive i) (by norm_num : (1:ℝ) ≠ 0) ht
  simp only [diagonal_combination,he]

theorem powerMean_neg_one {X Y : Mat₂} (hX : X.PosDef) (hY : Y.PosDef)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    powerMean hX hY (-1) t = ((1-t) • X⁻¹ + t • Y⁻¹)⁻¹ := by
  obtain ⟨F,h⟩ := exists_frame hX hY
  simp only [h,F.first_eq,F.second_eq,congr_inv,← congr_combination,
    show (F.Gᴴ⁻¹)ᴴ⁻¹ = F.G by
      rw [conjTranspose_nonsing_inv,conjTranspose_conjTranspose, Matrix.nonsing_inv_nonsing_inv _ F.det_ne.isUnit]]
  have hf (i : Fin 2) : ((1-t)+t*(F.eigenvalues i)⁻¹) ≠ 0 := by
    rcases eq_or_lt_of_le ht.1 with ht0 | ht0
    · simp [← ht0]
    · exact (add_pos_of_nonneg_of_pos (sub_nonneg.2 ht.2) (mul_pos ht0 (inv_pos.2 (F.positive i)))).ne'
  have he (i : Fin 2) : scalarMean (-1) t (F.eigenvalues i) = ((1-t)+t*(F.eigenvalues i)⁻¹)⁻¹ := by
    simpa [Real.rpow_neg_one] using scalarMean_power (F.positive i) (by norm_num : (-1:ℝ) ≠ 0) ht
  rw [inv_one, diagonal_inverse F.eigenvalues (fun i => (F.positive i).ne'), diagonal_combination,
    diagonal_inverse _ hf]
  simp only [he]

theorem powerMean_proportional {X Y : Mat₂} (hX : X.PosDef) (hY : Y.PosDef)
    (s t : ℝ) {ρ : ℝ} (he : Y = ρ • X) : powerMean hX hY s t = scalarMean s t ρ • X := by
  obtain ⟨F,h⟩ := exists_frame hX hY
  have hh : diagonal F.eigenvalues = ρ • (1 : Mat₂) :=
    congr_injective F.G F.det_ne
      (by rw [← F.second_eq,congr_smul,← F.first_eq,he])
  have hr (i : Fin 2) : F.eigenvalues i = ρ := by
    simpa using congrArg (fun M : Mat₂ => M i i) hh
  simp only [h,F.first_eq,← congr_smul]
  rw [← diagonal_one,← diagonal_smul]
  apply congrArg (congr F.G ∘ diagonal)
  funext i
  simp [hr]


/-- The radial coordinate and the projection onto the positive
determinant-one hyperboloid. -/
def radius (A : Mat₂) : ℝ := Real.sqrt A.det
def normalize (A : Mat₂) : Mat₂ := (radius A)⁻¹ • A

/-- In the positive determinant hyperboloid the segment is the
radial projection of the Euclidean segment between positive lifts. -/
def hyperbolicSegment (X Y : Mat₂) : Set Mat₂ := normalize '' segment ℝ X Y

private theorem radius_congr_exp (G : Mat₂) (u : Fin 2 → ℝ) :
    radius (congr G (diagonal (fun i => Real.exp (u i)))) =
      |G.det| * Real.exp ((u 0+u 1)/2) := by
  have hh : (congr G (diagonal (fun i => Real.exp (u i)))).det =
      (|G.det| * Real.exp ((u 0+u 1)/2))^2 := by
    rw [congr_det,det_diagonal,Fin.prod_univ_two,mul_pow,sq_abs,← Real.exp_add,
      pow_two (Real.exp _),← Real.exp_add]
    ring_nf
  rw [radius,hh,Real.sqrt_sq (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]

def unitLine (G : Mat₂) (τ : ℝ) : Mat₂ :=
  |G.det|⁻¹ • congr G (diagonal ![Real.exp τ, Real.exp (-τ)])

private theorem normalize_congr_exp (G : Mat₂) (hG : G.det ≠ 0) (u : Fin 2 → ℝ) :
    normalize (congr G (diagonal (fun i => Real.exp (u i)))) =
      unitLine G ((u 0-u 1)/2) := by
  rw [normalize,radius_congr_exp,unitLine,← congr_smul,← congr_smul,
    ← diagonal_smul,← diagonal_smul]
  apply congrArg (congr G ∘ diagonal)
  funext i
  have ha : |G.det| ≠ 0 := abs_ne_zero.2 hG
  fin_cases i
  · change (|G.det| * Real.exp ((u 0+u 1)/2))⁻¹ * Real.exp (u 0) =
      |G.det|⁻¹ * Real.exp ((u 0-u 1)/2)
    field_simp [ha,Real.exp_ne_zero]
    rw [show Real.exp (u 0) = Real.exp ((u 0-u 1)/2)*Real.exp ((u 0+u 1)/2) by
      rw [← Real.exp_add]; congr 1; ring]
    ring
  · change (|G.det| * Real.exp ((u 0+u 1)/2))⁻¹ * Real.exp (u 1) =
      |G.det|⁻¹ * Real.exp (-((u 0-u 1)/2))
    field_simp [ha,Real.exp_ne_zero]
    rw [show Real.exp (u 1) = Real.exp ((u 1-u 0)/2)*Real.exp ((u 0+u 1)/2) by
      rw [← Real.exp_add]; congr 1; ring]
    ring

/-- The normalized trace and determinant radius in a single frame for
every power and weight. -/
theorem frame_coordinates {X Y : Mat₂} (hX : X.PosDef) (hY : Y.PosDef) :
    ∃ F : Frame X Y, ∀ s t,
      let p := Real.log (F.eigenvalues 0)
      let q := Real.log (F.eigenvalues 1)
      normalize (powerMean hX hY s t) = unitLine F.G (longitude s t p q) ∧
      radius (powerMean hX hY s t) = |F.G.det| * Real.exp (logRadius s t p q) := by
  obtain ⟨F,hF⟩ := exists_frame hX hY
  refine ⟨F, fun s t => ?_⟩
  simp only [hF,scalarMean,longitude,logRadius]
  exact ⟨normalize_congr_exp _ F.det_ne _,radius_congr_exp _ _⟩

theorem powerMean_posDef {X Y : Mat₂} (hX : X.PosDef) (hY : Y.PosDef) (s t : ℝ) :
    (powerMean hX hY s t).PosDef := by
  obtain ⟨F,hF⟩ := exists_frame hX hY
  rw [hF]
  exact congr_posDef (Matrix.posDef_diagonal_iff.mpr (fun i => Real.exp_pos _)) F.det_ne

/-- The entire hyperbolic segment is traced for every real power,
including the geometric mean. -/
theorem normalize_powerMean_image {X Y : Mat₂} (hX : X.PosDef) (hY : Y.PosDef) (s : ℝ) :
    (fun t => normalize (powerMean hX hY s t)) '' Icc (0:ℝ) 1 = hyperbolicSegment X Y := by
  obtain ⟨F,hF⟩ := frame_coordinates hX hY
  have he (k : ℝ) :
      (fun t => normalize (powerMean hX hY k t)) '' Icc (0:ℝ) 1 =
        unitLine F.G '' uIcc 0 ((Real.log (F.eigenvalues 0) - Real.log (F.eigenvalues 1))/2) := by
    simp only [funext fun t => (hF k t).1]
    rw [← longitude_image k, Set.image_image]
  rw [he s,← he 1,hyperbolicSegment,segment_eq_image ℝ X Y,Set.image_image]
  apply Set.image_congr
  intro t ht
  exact congrArg normalize (powerMean_one hX hY ht)

/-- For proportional inputs the base trace is constant and the original
curve is the complete positive scalar interval between the endpoints. -/
theorem proportional_trace {X Y : Mat₂} (hX : X.PosDef) (hY : Y.PosDef) (s : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (he : Y = ρ • X) :
    (fun t => powerMean hX hY s t) '' Icc (0:ℝ) 1 = (fun r : ℝ => r • X) '' uIcc 1 ρ := by
  have h : (fun t => powerMean hX hY s t) =
      (fun r : ℝ => r • X) ∘ Real.exp ∘ (fun t => logMean s t (Real.log ρ)) :=
    funext fun t => powerMean_proportional hX hY s t he
  calc
    _ = (fun r : ℝ => r • X) '' (Real.exp '' ((fun t => logMean s t (Real.log ρ)) '' Icc (0:ℝ) 1)) := by
      simp only [h,Set.image_image,Function.comp_def]
    _ = _ := by rw [proportional_scalar_image,monotone_image_uIcc Real.continuous_exp Real.exp_monotone,
      Real.exp_zero,Real.exp_log hρ]

theorem normalize_pos_smul {A : Mat₂} (hA : A.PosDef) {r : ℝ} (hr : 0 < r) :
    normalize (r • A) = normalize A := by
  have he : radius (r • A) = r*radius A := by
    rw [radius,Matrix.det_smul,Fintype.card_fin,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr.le]
    rfl
  rw [normalize,normalize,he,smul_smul]
  congr 1
  have hne : radius A ≠ 0 := (Real.sqrt_pos.2 hA.det_pos).ne'
  field_simp [hr.ne',hne]

theorem normalize_powerMean_proportional {X Y : Mat₂} (hX : X.PosDef) (hY : Y.PosDef)
    (s t : ℝ) {ρ : ℝ} (he : Y = ρ • X) :
    normalize (powerMean hX hY s t) = normalize X := by
  rw [powerMean_proportional hX hY s t he]
  exact normalize_pos_smul hX (Real.exp_pos _)

/-- Height evaluated on the actual matrix mean, with both powers of the
determinant and the logarithmic branch in the same statement. -/
theorem powerMean_height {X Y : Mat₂} (hX : X.PosDef) (hY : Y.PosDef) :
    ∃ F : Frame X Y, ∀ s t, t ∈ Icc (0:ℝ) 1 → F.eigenvalues 0 ≠ F.eigenvalues 1 →
      let p := Real.log (F.eigenvalues 0)
      let q := Real.log (F.eigenvalues 1)
      let H := heightProfile s |F.G.det| p q
      heightValue s (radius (powerMean hX hY s t)) = H (longitude s t p q) ∧
        ∀ τ, deriv (deriv H) τ = s^2 * H τ := by
  obtain ⟨F,hF⟩ := frame_coordinates hX hY
  refine ⟨F, fun s t ht hne => ?_⟩
  have hlog : Real.log (F.eigenvalues 0) ≠ Real.log (F.eigenvalues 1) := by
    intro h
    apply hne
    simpa [Real.exp_log (F.positive _)] using congrArg Real.exp h
  exact ⟨(hF s t).2 ▸ (heightProfile_eq_actual s |F.G.det| _ _
    (abs_pos.2 F.det_ne) hlog ht).symm, heightProfile_ode s |F.G.det| _ _⟩

theorem heightValue_power (s r : ℝ) (hs : s ≠ 0) (hr : 0 < r) :
    heightValue s r = r^(-s) := by
  rw [heightValue,if_neg hs,Real.rpow_def_of_pos hr,mul_comm]


theorem heightValue_det_nonzero {A : Mat₂} (hA : A.PosDef) {s : ℝ} (hs : s ≠ 0) :
    heightValue s (radius A) = A.det^(-s/2 : ℝ) := by
  rw [heightValue_power s (radius A) hs (Real.sqrt_pos.2 hA.det_pos), radius, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hA.det_pos.le]
  congr 1
  ring

theorem heightValue_det_zero {A : Mat₂} (hA : A.PosDef) :
    heightValue 0 (radius A) = Real.log A.det/2 := by
  simpa [heightValue,radius] using Real.log_sqrt hA.det_pos.le

private theorem det_scaled_congr (G A : Mat₂) (hG : G.det ≠ 0) :
    (|G.det|⁻¹ • congr G A).det = A.det := by
  rw [Matrix.det_smul,Fintype.card_fin,congr_det,← sq_abs G.det]
  field_simp [abs_ne_zero.2 hG]

/-- The coordinate line lies on the positive determinant-one sheet. -/
theorem unitLine_posDef_det (G : Mat₂) (hG : G.det ≠ 0) (τ : ℝ) :
    (unitLine G τ).PosDef ∧ (unitLine G τ).det = 1 := by
  constructor
  · rw [unitLine,←congr_smul,←diagonal_smul]
    refine congr_posDef (.diagonal ?_) hG
    intro i
    change 0 < |G.det|⁻¹ * (![Real.exp τ,Real.exp (-τ)] : Fin 2 → ℝ) i
    refine mul_pos (inv_pos.2 (abs_pos.2 hG)) ?_
    fin_cases i <;> exact Real.exp_pos _
  · rw [unitLine,det_scaled_congr G _ hG,det_diagonal,Fin.prod_univ_two]
    change Real.exp τ*Real.exp (-τ) = 1
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]

/-- Polarization of the determinant on the unit hyperboloid gives
`cosh (u-v)`, fixing the curvature `-1` arclength normalization. -/
theorem unitLine_hyperbolic_pairing (G : Mat₂) (hG : G.det ≠ 0) (u v : ℝ) :
    ((unitLine G u + unitLine G v).det - (unitLine G u).det - (unitLine G v).det)/2 =
      (Real.exp (u-v)+Real.exp (v-u))/2 := by
  rw [(unitLine_posDef_det G hG u).2, (unitLine_posDef_det G hG v).2]
  rw [unitLine,unitLine,← smul_add,← congr_add,diagonal_add,det_scaled_congr G _ hG,
    det_diagonal,Fin.prod_univ_two]
  change ((Real.exp u+Real.exp v)*(Real.exp (-u)+Real.exp (-v))-1-1)/2 =
    (Real.exp (u-v)+Real.exp (v-u))/2
  rw [add_mul,mul_add,mul_add,←Real.exp_add,←Real.exp_add,←Real.exp_add,←Real.exp_add,
    add_neg_cancel,add_neg_cancel,Real.exp_zero]
  simp only [sub_eq_add_neg]
  ring

end
end KKM.MatrixPowerMean2

#print axioms KKM.MatrixPowerMean2.normalize_powerMean_image
#print axioms KKM.MatrixPowerMean2.powerMean_height
#print axioms KKM.MatrixPowerMean2.proportional_trace
