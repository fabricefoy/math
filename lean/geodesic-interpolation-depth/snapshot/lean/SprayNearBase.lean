import SprayOffCenterDonor

/-! A vertical variance bound for the horizontal triangle near its base. -/

namespace KKM.SprayNearBase

open SprayExtremeRotation (Plane bend vertex)
open SprayAuxiliaryIntervals (chord)
open SprayAuxiliaryOverlap (speedSq scalarProfile auxProfile)
open SprayOffCenterDonor (verticalAt mixedAt traceAt)

noncomputable section

def defect (a b : ℝ) : ℝ := b^2/2-auxProfile a b

private theorem split_data (a b : ℝ) :
    (scalarProfile a b-b^2/2)^2+defect a b^2 = b^2*defect a b ∧
      (b*(a-b))^2 = 2*speedSq a b*defect a b ∧
      0 ≤ defect a b ∧ defect a b ≤ b^2 := by
  by_cases hs : a^2+b^2 = 0
  · have ha : a=0 := by nlinarith only [hs,sq_nonneg b]
    have hb : b=0 := by nlinarith only [hs,sq_nonneg a]
    norm_num [ha,hb,defect,auxProfile,scalarProfile,speedSq]
  have hs' : 0 < a^2+b^2 := lt_of_le_of_ne (by positivity) (Ne.symm hs)
  have hd : defect a b = b^2*(a-b)^2/(2*(a^2+b^2)) := by
    unfold defect auxProfile speedSq
    field_simp [hs]
    ring
  refine ⟨?_,?_,by rw [hd]; positivity,?_⟩
  · unfold defect scalarProfile auxProfile speedSq
    field_simp [hs]
    ring
  · rw [hd]
    unfold speedSq
    field_simp [hs]
    ring
  · rw [hd]
    apply (div_le_iff₀ (by positivity : 0 < 2*(a^2+b^2))).2
    nlinarith only [mul_nonneg (sq_nonneg b) (sq_nonneg (a+b))]

private theorem weighted_square {ι : Type*} (s : Finset ι) (w v e : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hv : ∀ i ∈ s, 0 ≤ v i)
    (hz : ∀ i ∈ s, v i = 0 → e i = 0) :
    (∑ i ∈ s, w i*e i)^2 ≤
      (∑ i ∈ s, w i*v i)*(∑ i ∈ s, w i*(e i)^2/v i) := by
  let f i := √(w i*v i)
  let g i := √(w i)*(e i/√(v i))
  have ha : (∑ i ∈ s, f i*g i) = ∑ i ∈ s, w i*e i := by
    apply Finset.sum_congr rfl
    intro i hi
    by_cases he : v i = 0
    · simp [f,g,he,hz i hi he]
    · have hp : 0 < v i := lt_of_le_of_ne (hv i hi) (Ne.symm he)
      dsimp [f,g]
      rw [Real.sqrt_mul (hw i hi)]
      field_simp [(Real.sqrt_pos.2 hp).ne']
      linear_combination e i * √(v i) * (Real.sq_sqrt (hw i hi))
  have hb : (∑ i ∈ s, (f i)^2) = ∑ i ∈ s, w i*v i := by
    exact Finset.sum_congr rfl fun i hi => Real.sq_sqrt (mul_nonneg (hw i hi) (hv i hi))
  have hc : (∑ i ∈ s, (g i)^2) = ∑ i ∈ s, w i*(e i)^2/v i := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [g]
    rw [mul_pow,div_pow,Real.sq_sqrt (hw i hi),Real.sq_sqrt (hv i hi),mul_div_assoc]
  simpa only [ha,hb,hc] using Finset.sum_mul_sq_le_sq_mul_sq s f g

theorem weighted_tube {ι : Type*} (s : Finset ι) (w a b : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    let Y := ∑ i ∈ s, w i*(b i)^2
    let W := ∑ i ∈ s, w i*scalarProfile (a i) (b i)
    let F := ∑ i ∈ s, w i*auxProfile (a i) (b i)
    (W-Y/2)^2+(Y/2-F)^2 ≤ Y*(Y/2-F) := by
  let v i := (b i)^2
  let p i := scalarProfile (a i) (b i)-v i/2
  let q i := defect (a i) (b i)
  have hp := weighted_square s w v p hw (fun i _ => sq_nonneg (b i))
    (fun i _ h => by
      have he : b i=0 := pow_eq_zero h
      simp [p,v,he,scalarProfile])
  have hq := weighted_square s w v q hw (fun i _ => sq_nonneg (b i))
    (fun i _ h => by
      have he : b i=0 := pow_eq_zero h
      simp [q,he,defect,auxProfile])
  have hl : (∑ i ∈ s, w i*(p i)^2/v i)+(∑ i ∈ s, w i*(q i)^2/v i) =
      ∑ i ∈ s, w i*q i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : v i=0
    · have he : b i=0 := pow_eq_zero h
      simp [he,q,defect,auxProfile,h]
    · calc
        _ = w i*((p i)^2+(q i)^2)/v i := by ring
        _ = w i*q i := by
          rw [(split_data (a i) (b i)).1]
          field_simp [h]
          dsimp [q,v]
          ring
  have hcomb := add_le_add hp hq
  rw [← mul_add,hl] at hcomb
  dsimp [p,q,v,defect] at hcomb
  simpa only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_div, ← mul_div_assoc] using hcomb

theorem weighted_defect_lower {ι : Type*} (s : Finset ι) (w a b : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i*(b i*(a i-b i)))^2 ≤
      2*(∑ i ∈ s, w i*speedSq (a i) (b i))*(∑ i ∈ s, w i*defect (a i) (b i)) := by
  let v i := speedSq (a i) (b i)
  let e i := b i*(a i-b i)
  have he := weighted_square s w v e hw (fun i _ => by dsimp [v,speedSq]; positivity)
    (fun i _ hz => by
      have h : a i ^ 2 + b i ^ 2 = 0 := hz
      have h' : b i=0 := by nlinarith only [h,sq_nonneg (a i)]
      simp [e,h'])
  have hid : (∑ i ∈ s, w i*(e i)^2/v i) = 2*(∑ i ∈ s, w i*defect (a i) (b i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : v i=0
    · have h' : a i ^ 2+b i ^ 2=0 := h
      have hz : b i=0 := by nlinarith only [h',sq_nonneg (a i)]
      simp [h,hz,defect,auxProfile]
    · change w i*(b i*(a i-b i))^2/v i = _
      rw [(split_data (a i) (b i)).2.1]
      change w i*(2*v i*defect (a i) (b i))/v i = _
      field_simp [h]
      ring
  rw [hid] at he
  dsimp [v,e] at he
  simpa only [mul_left_comm, mul_assoc] using he

def cap (p : Plane) : ℝ := (verticalAt p.2-mixedAt p.1 p.2)/2

private theorem scalar_bend (a b : ℝ) : (bend (a,b)).2 = auxProfile a b-a*b/2 := by
  by_cases hs : a^2+b^2=0
  · have ha : a=0 := by nlinarith only [hs,sq_nonneg b]
    have hb : b=0 := by nlinarith only [hs,sq_nonneg a]
    norm_num [ha,hb,bend,SprayAffineRetarget.harmonicSin,auxProfile,speedSq]
  · unfold bend SprayAffineRetarget.harmonicSin auxProfile speedSq
    dsimp
    field_simp [hs]
    ring

private theorem defect_horizontal (a : ℝ) : defect a 0=0 := by
  simp [defect,auxProfile]

private theorem defect_diagonal (a : ℝ) : defect a a=0 := by
  have h := (split_data a a).2.1
  by_cases ha : a=0
  · simp [ha,defect_horizontal]
  · have hp : 0 < 2*speedSq a a := by unfold speedSq; positivity
    have hz : 2*speedSq a a*defect a a=0 := by simpa using h.symm
    exact (mul_eq_zero.mp hz).resolve_left hp.ne'

theorem cap_chord (p q : Plane × Plane) (t : ℝ) :
    let out := chord bend p q t
    cap out.1-out.2.2 =
      (1-t)*(cap p.1-p.2.2)+t*(cap q.1-q.2.2)+
        t*(1-t)*defect (q.1.1-p.1.1) (q.1.2-p.1.2) := by
  change cap ((1-t)*p.1.1+t*q.1.1,(1-t)*p.1.2+t*q.1.2) -
    ((1-t)*p.2.2+t*q.2.2+t*(1-t)*(bend (q.1.1-p.1.1,q.1.2-p.1.2)).2) = _
  rw [scalar_bend]
  unfold cap verticalAt mixedAt defect
  ring

abbrev Lift := Plane × Plane

private def left : Lift := (vertex 0,0)
private def right : Lift := (vertex 1,0)
private def apex : Lift := (vertex 2,0)
private def edge (t : ℝ) : Lift := chord bend left right t
private def foot : Lift := edge (3/8)
private def matchLift (y : ℝ) : Lift := chord bend foot apex (8*y)
private def baseLift (x y : ℝ) : Lift := edge ((2*x-2*y+1/4+1)/2)

def donor (x y : ℝ) : Lift := chord bend (matchLift y) (baseLift x y) (1/2)

private theorem edge_proj (t : ℝ) : (edge t).1 = (2*t-1,0) := by
  ext <;> norm_num [edge,chord,left,right,vertex,Prod.smul_mk,smul_eq_mul]
  ring

private theorem edge_cap (t : ℝ) : cap (edge t).1-(edge t).2.2=0 := by
  rw [edge,cap_chord]
  norm_num [left,right,vertex,cap,verticalAt,mixedAt,defect_horizontal]

private theorem match_proj (y : ℝ) : (matchLift y).1 = (2*y-1/4,2*y) := by
  simp only [matchLift,chord,foot]
  rw [edge_proj]
  ext <;> norm_num [apex,vertex,Matrix.cons_val_two,Prod.smul_mk,smul_eq_mul] <;> ring

private theorem match_cap (y : ℝ) : cap (matchLift y).1-(matchLift y).2.2=0 := by
  rw [matchLift,cap_chord,show cap foot.1-foot.2.2=0 from edge_cap _]
  have h := edge_proj (3/8)
  norm_num [foot] at h
  norm_num [apex,vertex,Matrix.cons_val_two,cap,verticalAt,mixedAt,h,foot,defect_diagonal]

private theorem base_proj (x y : ℝ) : (baseLift x y).1 = (2*x-2*y+1/4,0) := by
  rw [baseLift,edge_proj]
  congr 1
  ring

theorem donor_cap (x y : ℝ) :
    (donor x y).1 = (x,y) ∧ 0 ≤ cap (x,y)-(donor x y).2.2 ∧
      cap (x,y)-(donor x y).2.2 ≤ y^2 := by
  have hp : (donor x y).1 = (x,y) := by
    simp only [donor,chord,match_proj,base_proj]
    ext <;> norm_num [Prod.smul_mk,smul_eq_mul] <;> ring
  have hh : cap (x,y)-(donor x y).2.2 =
      (1/4)*defect (2*x-4*y+1/2) (-2*y) := by
    rw [← hp,donor,cap_chord,match_cap,show cap (baseLift x y).1-(baseLift x y).2.2=0 from edge_cap _,
      match_proj,base_proj]
    norm_num
    congr 1
    ring
  rw [hh]
  have hs := (split_data (2*x-4*y+1/2) (-2*y)).2.2
  exact ⟨hp,mul_nonneg (by norm_num) hs.1,by nlinarith only [hs.2]⟩

/-- The fractions and split lengths of the finite donor are uniform in the base strip. -/
theorem donor_strip {x y : ℝ} (hx : |x| ≤ 1/8) (hy : 0 ≤ y) (hy' : y ≤ 1/32) :
    8*y ∈ Set.Icc (0 : ℝ) 1 ∧ (2*x-2*y+1/4+1)/2 ∈ Set.Icc (0 : ℝ) 1 ∧
      (1/4 : ℝ) ≤ (apex.1).2-foot.1.2 ∧
      (1/8 : ℝ) ≤ (baseLift x y).1.1-(matchLift y).1.1 := by
  have hx' := abs_le.mp hx
  rw [base_proj,match_proj,show foot.1 = (-1/4,0) by
    norm_num [foot,edge_proj]]
  refine ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,?_,by linarith⟩
  norm_num [apex,vertex,Matrix.cons_val_two]

/-- A lower floor for the gap to the quadratic cap on the same strip.
The cap is therefore strict at positive height. -/
theorem strip_defect_lower {x y D : ℝ} (hx : |x| ≤ 1/8) (hy : 0 ≤ y) (hy' : y ≤ 1/32)
    (hD : 0 ≤ D)
    (h : (mixedAt x y-verticalAt y)^2 ≤ 2*traceAt x y*D) :
    y^2/256 ≤ D := by
  have hs : (3/32 : ℝ) ≤ x+1/4-y := by linarith only [(abs_le.mp hx).1,hy']
  have hprod := mul_le_mul_of_nonneg_left hs hy
  have hsq := pow_le_pow_left₀ (show 0 ≤ y*(3/32) by positivity) hprod 2
  have hV : traceAt x y ≤ 1 := by
    unfold traceAt
    nlinarith only [hy,sq_nonneg x,sq_nonneg y]
  have hmul := mul_le_mul_of_nonneg_right hV hD
  have hC : mixedAt x y-verticalAt y = -(y*(x+1/4-y)) := by
    unfold mixedAt verticalAt
    ring
  rw [hC,neg_sq] at h
  nlinarith only [h,hsq,hmul,sq_nonneg y]

theorem strip_upper_radius {x y A B W F : ℝ} (hy : 0 ≤ y)
    (hA : A=traceAt x y/8-W) (hB : B=F-mixedAt x y/2)
    (hN : 0 ≤ verticalAt y/2-F) (hD : verticalAt y/2-F ≤ y^2)
    (htube : (W-verticalAt y/2)^2+(verticalAt y/2-F)^2 ≤
      verticalAt y*(verticalAt y/2-F)) :
    (A-(traceAt x y/8-verticalAt y/2))^2 +(B-cap (x,y))^2 ≤ (y*√y/2)^2 := by
  have hY : verticalAt y ≤ y/4 := by unfold verticalAt; linarith only [sq_nonneg y]
  have hD' := mul_le_mul_of_nonneg_right hY hN
  have hD'' := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ y/4)
  have ha : A-(traceAt x y/8-verticalAt y/2)=-(W-verticalAt y/2) := by linarith only [hA]
  have hb : B-cap (x,y)=-(verticalAt y/2-F) := by unfold cap; dsimp; linarith only [hB]
  rw [ha,hb,neg_sq,neg_sq,div_pow,mul_pow,Real.sq_sqrt hy]
  nlinarith only [htube,hD',hD'']

/-- Convert a vertical variance bound into the compatibility scale.
The error bound on each normal is measured from a reference normal field. -/
theorem strip_compatibility {F : Type*} [SeminormedAddCommGroup F]
    (zp zm rp rm : F) {y yp ym d K L : ℝ}
    (hyp : 0 ≤ yp) (hym : 0 ≤ ym) (hymean : yp+ym=2*y)
    (hspread : ‖rp-rm‖ ≤ 2*K*d)
    (hp : ‖zp-rp‖ ≤ yp*√yp/2) (hm : ‖zm-rm‖ ≤ ym*√ym/2)
    (hd : y*√(2*y) ≤ 2*(L-K)*d) :
    ‖zp-zm‖ ≤ 2*L*d := by
  have hP := Real.sqrt_le_sqrt (show yp ≤ 2*y by linarith only [hymean,hym])
  have hM := Real.sqrt_le_sqrt (show ym ≤ 2*y by linarith only [hymean,hyp])
  have ht := norm_add_le (zp-rp) (rp-rm)
  have ht' := norm_add_le ((zp-rp)+(rp-rm)) (rm-zm)
  rw [norm_sub_rev rm zm] at ht'
  rw [show (zp-rp)+(rp-rm)+(rm-zm) = zp-zm by abel] at ht'
  have hcalc : yp*√(2*y)/2+ym*√(2*y)/2 = y*√(2*y) := by
    linarith only [congrArg (· * √(2*y)) hymean]
  linarith only [ht,ht',hspread,hp,hm,hd,hcalc,
    mul_le_mul_of_nonneg_left hP hyp,mul_le_mul_of_nonneg_left hM hym]

end
end KKM.SprayNearBase

#print axioms KKM.SprayNearBase.weighted_tube
#print axioms KKM.SprayNearBase.weighted_defect_lower
#print axioms KKM.SprayNearBase.cap_chord
#print axioms KKM.SprayNearBase.donor_cap
#print axioms KKM.SprayNearBase.donor_strip
#print axioms KKM.SprayNearBase.strip_defect_lower
#print axioms KKM.SprayNearBase.strip_upper_radius
#print axioms KKM.SprayNearBase.strip_compatibility
