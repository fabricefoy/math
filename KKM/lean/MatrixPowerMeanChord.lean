import MatrixPowerMeanWeights
import Mathlib.Analysis.SpecialFunctions.Arsinh
import HullStageDescent

/-! The jointly continuous interpolation in determinant and height
coordinates agrees as a trace with the actual matrix power means. -/

open Set Matrix
open scoped Matrix unitInterval

namespace KKM.MatrixPowerMeanChord

noncomputable section

open MatrixPowerMean2 MatrixPowerMeanWeights

abbrev Point := Mat₂ × ℝ

def coordinates (s : ℝ) (A : Mat₂) : Point := (normalize A,heightValue s (radius A))

/-- Hyperbolic length, recovered from the polarized determinant on the
positive unit sheet. -/
theorem continuous_det₂ : Continuous (Matrix.det : Mat₂ → ℝ) := by
  change Continuous (fun A : Mat₂ => A.det)
  simp only [Matrix.det_fin_two]
  exact ((continuous_apply_apply 0 0).mul (continuous_apply_apply 1 1)).sub
    ((continuous_apply_apply 0 1).mul (continuous_apply_apply 1 0))

def chordLength (P Q : Mat₂) : ℝ := 2*Real.arsinh (Real.sqrt (((P+Q).det-4)/4))

theorem chordLength_nonneg (P Q : Mat₂) : 0 ≤ chordLength P Q :=
  mul_nonneg (by norm_num) (Real.arsinh_nonneg_iff.mpr (Real.sqrt_nonneg _))

theorem chordLength_unitLine (G : Mat₂) (hG : G.det ≠ 0) (l : ℝ) :
    chordLength (unitLine G 0) (unitLine G l) = |l| := by
  have hp := unitLine_hyperbolic_pairing G hG 0 l
  rw [(unitLine_posDef_det G hG 0).2, (unitLine_posDef_det G hG l).2] at hp
  simp only [zero_sub,sub_zero] at hp
  have he : ((unitLine G 0+unitLine G l).det-4)/4 = Real.sinh (|l|/2)^2 := by
    have hc := Real.cosh_two_mul (|l|/2)
    rw [show 2*(|l|/2)=|l| by ring, Real.cosh_abs, Real.cosh_sq] at hc
    rw [Real.cosh_eq] at hc
    linarith [hp,hc]
  rw [chordLength,he,Real.sqrt_sq (Real.sinh_nonneg_iff.mpr (by positivity)),
    Real.arsinh_sinh]
  ring

theorem chordLength_pos_of_ne {P Q : Mat₂} (hP : P.PosDef) (hQ : Q.PosDef)
    (hp : P.det = 1) (hq : Q.det = 1) (hne : P ≠ Q) : 0 < chordLength P Q := by
  obtain ⟨F,hF⟩ := frame_coordinates hP hQ
  have hleft := (hF 1 0).1
  have hright := (hF 1 1).1
  rw [powerMean_one hP hQ (left_mem_Icc.mpr zero_le_one)] at hleft
  rw [powerMean_one hP hQ (right_mem_Icc.mpr zero_le_one)] at hright
  have hl : P = unitLine F.G 0 := by simpa [MatrixPowerMean2.normalize,radius,hp,longitude] using hleft
  let l := (Real.log (F.eigenvalues 0)-Real.log (F.eigenvalues 1))/2
  have hr : Q = unitLine F.G l := by simpa [MatrixPowerMean2.normalize,radius,hq,longitude,l] using hright
  rw [congrArg₂ chordLength hl hr,chordLength_unitLine F.G F.det_ne]
  apply abs_pos.mpr
  intro he
  exact hne (hl.trans (by simpa [he] using hr.symm))

def baseChord (P Q : Mat₂) (t : ℝ) : Mat₂ :=
  weight (chordLength P Q) (1-t) • P + weight (chordLength P Q) t • Q

def heightChord (s d a b t : ℝ) : ℝ :=
  weight (|s| *d) (1-t)*a+weight (|s| *d) t*b

def chord (s : ℝ) (p q : Point) (t : I) : Point :=
  (baseChord p.1 q.1 t, heightChord s (chordLength p.1 q.1) p.2 q.2 t)

theorem continuous_chord (s : ℝ) (t : I) :
    Continuous (fun pq : Point × Point => chord s pq.1 pq.2 t) := by
  have hd : Continuous (fun pq : Point × Point => chordLength pq.1.1 pq.2.1) := by
    unfold chordLength
    apply continuous_const.mul (Real.continuous_arsinh.comp (Real.continuous_sqrt.comp _))
    exact ((continuous_det₂.comp (continuous_fst.fst.add continuous_snd.fst)).sub
      continuous_const).div_const _
  have hs : Continuous (fun pq : Point × Point => |s| * chordLength pq.1.1 pq.2.1) :=
    continuous_const.mul hd
  exact (((continuous_weight (1-(t:ℝ))).comp hd).smul continuous_fst.fst |>.add
      (((continuous_weight t).comp hd).smul continuous_snd.fst)).prodMk
    (((continuous_weight (1-(t:ℝ))).comp hs).mul continuous_fst.snd |>.add
      (((continuous_weight t).comp hs).mul continuous_snd.snd))

theorem baseChord_unitLine (G : Mat₂) (hG : G.det ≠ 0) (l t : ℝ) :
    baseChord (unitLine G 0) (unitLine G l) t = unitLine G (l*t) := by
  rw [baseChord,chordLength_unitLine G hG,weight_abs,weight_abs]
  have he := exp_interpolate l t
  have hn := exp_interpolate (-l) t
  rw [weight_neg,weight_neg] at hn
  let D : ℝ → Mat₂ := fun x => diagonal ![Real.exp x,Real.exp (-x)]
  have ee : weight l (1-t) • D 0 + weight l t • D l = D (l*t) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D,Matrix.diagonal_apply,smul_eq_mul,he,hn,neg_mul]
  have hl (a b : ℝ) (A B : Mat₂) :
      MatrixPowerMean2.congr G (a • A+b • B) =
        a • MatrixPowerMean2.congr G A+b • MatrixPowerMean2.congr G B := by
    simp [MatrixPowerMean2.congr, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  change weight l (1-t) • (|G.det|⁻¹ • MatrixPowerMean2.congr G (D 0)) +
    weight l t • (|G.det|⁻¹ • MatrixPowerMean2.congr G (D l)) =
      |G.det|⁻¹ • MatrixPowerMean2.congr G (D (l*t))
  rw [smul_comm (weight l (1-t)), smul_comm (weight l t), ← smul_add, ← hl, ee]

theorem heightProfile_interpolate (s d p q t : ℝ) :
    let l := (p-q)/2
    heightChord s |l| (heightProfile s d p q 0) (heightProfile s d p q l) t =
      heightProfile s d p q (l*t) := by
  dsimp only
  let l := (p-q)/2
  change heightChord s |l| _ _ t = _
  by_cases hs : s = 0
  · simp [heightChord, heightProfile,hs]
    ring
  · have hp := exp_interpolate (s*l) t
    have hn := exp_interpolate (-(s*l)) t
    rw [weight_neg,weight_neg] at hn
    simp only [heightChord, heightProfile, if_neg hs, mul_zero, Real.exp_zero, mul_one,
      ← abs_mul, weight_abs]
    change _ = _
    rw [show -s*(l*t) = -(s*l)*t by ring, show s*(l*t) = s*l*t by ring, ←hp, ←hn]
    simp only [neg_mul]
    ring

private theorem heightValue_radius_exp (s d x : ℝ) (hd : 0 < d) :
    heightValue s (d*Real.exp x) =
      if s=0 then Real.log d+x else Real.exp (-s*(Real.log d+x)) := by
  simp [heightValue,Real.log_mul hd.ne' (Real.exp_ne_zero _)]

private theorem constant_base_height_image (s d p : ℝ) (hd : 0 < d) :
    (fun w => heightValue s (d*Real.exp (logMean s w p))) '' Icc (0:ℝ) 1 =
      uIcc (heightValue s d) (heightValue s (d*Real.exp p)) := by
  let f := fun z => heightValue s (d*Real.exp z)
  have he : (fun w => f (logMean s w p)) '' Icc (0:ℝ) 1 =
      f '' ((fun w => logMean s w p) '' Icc (0:ℝ) 1) := by rw [Set.image_image]
  change (fun w => f (logMean s w p)) '' Icc (0:ℝ) 1 = _
  rw [he, proportional_scalar_image]
  have h0 : f 0 = heightValue s d := by simp [f]
  change f '' uIcc 0 p = uIcc _ (f p)
  rw [← h0]
  have hf (x : ℝ) : f x = if s=0 then Real.log d+x else Real.exp (-s*(Real.log d+x)) :=
    heightValue_radius_exp s d x hd
  have hc : Continuous f := by
    rw [funext hf]
    by_cases hz : s=0 <;> simp only [hz,if_pos,if_false] <;> fun_prop
  apply Subset.antisymm _ (intermediate_value_uIcc hc.continuousOn)
  by_cases hs : s ≤ 0
  · apply Monotone.image_uIcc_subset
    intro a b hab
    rw [hf,hf]
    split_ifs
    · exact add_le_add_left hab _
    · exact Real.exp_monotone (mul_le_mul_of_nonneg_left (add_le_add_left hab _) (by linarith))
  · apply Antitone.image_uIcc_subset
    intro a b hab
    rw [hf,hf,if_neg (by linarith : s ≠ 0),if_neg (by linarith : s ≠ 0)]
    exact Real.exp_monotone (mul_le_mul_of_nonpos_left (add_le_add_left hab _) (by linarith))

private theorem affine_height_image (a b : ℝ) :
    (fun t : I => (1-(t:ℝ))*a+t*b) '' univ = uIcc a b := by
  rw [← segment_eq_uIcc,segment_eq_image ℝ a b]
  ext z
  simp only [mem_image,mem_univ,true_and,smul_eq_mul]
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t,t.2,rfl⟩
  · intro hz
    obtain ⟨t,ht,rfl⟩ := hz
    exact ⟨⟨t,ht⟩,rfl⟩

/-- A change of interpolation parameter preserves the entire matrix
power-mean trace, including proportional endpoints. -/
theorem chord_image_eq_powerMean {A B : Mat₂} (hA : A.PosDef) (hB : B.PosDef) (s : ℝ) :
    range (chord s (coordinates s A) (coordinates s B)) =
      (fun w => coordinates s (powerMean hA hB s w)) '' Icc (0:ℝ) 1 := by
  obtain ⟨F,hF⟩ := frame_coordinates hA hB
  let p := Real.log (F.eigenvalues 0)
  let q := Real.log (F.eigenvalues 1)
  let l := (p-q)/2
  let d := |F.G.det|
  have hd : 0 < d := abs_pos.mpr F.det_ne
  have h0 := hF 1 0
  have h1 := hF 1 1
  rw [powerMean_one hA hB (left_mem_Icc.mpr zero_le_one)] at h0
  rw [powerMean_one hA hB (right_mem_Icc.mpr zero_le_one)] at h1
  have ha : coordinates s A = (unitLine F.G 0,heightValue s d) := by
    have h := show (1-(0:ℝ)) • A + (0:ℝ) • B = A by simp
    rw [h] at h0
    exact Prod.ext (by simpa [longitude] using h0.1) (by simpa [logRadius, d] using congrArg (heightValue s) h0.2)
  have hb : coordinates s B = (unitLine F.G l,heightValue s (d*Real.exp ((p+q)/2))) := by
    have h := show (1-(1:ℝ)) • A + (1:ℝ) • B = B by simp
    rw [h] at h1
    exact Prod.ext (by simpa [longitude,l,p,q] using h1.1)
      (by simpa [logRadius,d,p,q] using congrArg (heightValue s) h1.2)
  by_cases h : p = q
  · have hl : l = 0 := by simp [l,h]
    rw [ha,hb,hl]
    let u := unitLine F.G 0
    let a := heightValue s d
    let b := heightValue s (d*Real.exp p)
    have hsum : (p+q)/2 = p := by rw [← h]; ring
    have he : (chord s (u,a) (u,b)) = fun t : I => (u,(1-(t:ℝ))*a+t*b) := by
      funext t
      simp [chord, baseChord_unitLine F.G F.det_ne, heightChord, u,
        chordLength_unitLine F.G F.det_ne]
    rw [hsum,he]
    change range ((fun y => (u,y)) ∘ (fun t : I => (1-(t:ℝ))*a+t*b)) = _
    rw [Set.range_comp]
    have heRange : range (fun t : I => (1-(t:ℝ))*a+t*b) = uIcc a b := by
      rw [← image_univ]
      exact affine_height_image a b
    rw [heRange]
    have hh (w : ℝ) : coordinates s (powerMean hA hB s w) =
        (u, heightValue s (d*Real.exp (logMean s w p))) := by
      have hlong : longitude s w p q=0 := by simp [longitude,h]
      have hr : logRadius s w p q=logMean s w p := by rw [← h]; simp [logRadius]
      exact Prod.ext (by simpa only [coordinates,u,← hlong] using (hF s w).1)
        (by simpa only [coordinates,d,← hr] using congrArg (heightValue s) (hF s w).2)
    simp_rw [hh]
    have hcomp : (fun w => (u,heightValue s (d*Real.exp (logMean s w p)))) '' Icc (0:ℝ) 1 =
        (fun y => (u,y)) '' ((fun w => heightValue s (d*Real.exp (logMean s w p))) ''
          Icc (0:ℝ) 1) := by rw [Set.image_image]
    rw [hcomp,constant_base_height_image s d p hd]

  · let H := heightProfile s d p q
    have hH (w : ℝ) (hw : w ∈ Icc (0:ℝ) 1) :
        coordinates s (powerMean hA hB s w) = (unitLine F.G (longitude s w p q), H (longitude s w p q)) := by
      exact Prod.ext (hF s w).1
        (by rw [show H (longitude s w p q) = _ from heightProfile_eq_actual s d p q hd h hw]
            exact congrArg (heightValue s) (hF s w).2)
    have hleft : heightValue s d = H 0 := by
      simpa [longitude,logRadius,H] using
        (heightProfile_eq_actual s d p q hd h (left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))).symm
    have hright : heightValue s (d*Real.exp ((p+q)/2)) = H l := by
      simpa [longitude,logRadius, H, l] using
        (heightProfile_eq_actual s d p q hd h (right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))).symm
    rw [ha,hb,hleft,hright]
    have hc (t : I) : chord s (unitLine F.G 0,H 0) (unitLine F.G l,H l) t =
        (unitLine F.G (l*t),H (l*t)) :=
      Prod.ext (baseChord_unitLine F.G F.det_ne l t)
        (by simpa [chord,chordLength_unitLine F.G F.det_ne,H,l] using heightProfile_interpolate s d p q t)
    rw [Set.image_congr hH]
    refine Set.ext fun z => ?_
    simp only [mem_range,mem_image,hc]
    have hl : (fun t : I => l*(t:ℝ)) '' univ = uIcc 0 l := by
      rw [← segment_eq_uIcc,segment_eq_image ℝ 0 l]
      simp only [smul_eq_mul,mul_zero,zero_add]
      ext z
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨t,rfl⟩
        exact ⟨t,t.2,mul_comm _ _⟩
      · rintro ⟨t,ht,rfl⟩
        exact ⟨⟨t,ht⟩,mul_comm _ _⟩
    constructor
    · rintro ⟨t,rfl⟩
      have ht : l*(t:ℝ) ∈ (fun w => longitude s w p q) '' Icc (0:ℝ) 1 := by
        rw [longitude_image,← hl]
        exact ⟨t,mem_univ _,rfl⟩
      obtain ⟨w,hw,hw'⟩ := ht
      change longitude s w p q = l*(t:ℝ) at hw'
      exact ⟨w,hw,by rw [hw']⟩
    · rintro ⟨w,hw,rfl⟩
      have ht : longitude s w p q ∈ (fun t : I => l*(t:ℝ)) '' univ := by
        rw [hl,← longitude_image s]
        exact ⟨w,hw,rfl⟩
      obtain ⟨t,_,ht⟩ := ht
      change l*(t:ℝ) = longitude s w p q at ht
      exact ⟨t,by rw [ht]⟩

end
end KKM.MatrixPowerMeanChord
