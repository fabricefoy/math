import SprayExtremeRotation

/-! Directed edge transport for the two extreme rotation replays. -/

namespace KKM.SprayPinnedDonor

open SprayExtremeRotation
open SprayAffineRetarget (harmonicCos harmonicSin)
open SprayAuxiliaryIntervals (chord)

noncomputable section

/-- Use x, x+t p, x+p and x-r p as the target, donor and two boundary projections.
These are the two signed bounds obtained from the forward and return chords. -/
theorem signed_roof_bounds {X V A B P t r : ℝ} (ht : 0 ≤ t) (hr : 0 < r)
    (hforward : (1-t)*X+t*B+t*(1-t)*P ≤ V)
    (hreturn : (1-t/(r+t))*V+(t/(r+t))*A+
      (t/(r+t))*(1-t/(r+t))*((r+t)^2*P) ≤ X) :
    t*(B-X+(1-t)*P) ≤ V-X ∧
    V-X ≤ (t/r)*(X-A)-t*(r+t)*P := by
  have hn : 0 < r+t := by linarith
  have he : (1-t/(r+t)) = r/(r+t) := by
    field_simp [hn.ne']
  have hq : (t/(r+t))*(r/(r+t))*((r+t)^2*P) = t*r*P := by
    field_simp [hn.ne']; ring
  rw [he, hq] at hreturn
  have hu := mul_le_mul_of_nonneg_right hreturn hn.le
  have hV : r/(r+t)*V*(r+t)=r*V := by field_simp [hn.ne']
  have hA : t/(r+t)*A*(r+t)=t*A := by field_simp [hn.ne']
  rw [add_mul,add_mul,hV,hA] at hu
  constructor
  · linarith only [hforward]
  · have hdiv : (t/r)*(X-A)*r=t*(X-A) := by field_simp [hr.ne']
    have hw : (V-X)*r ≤ ((t/r)*(X-A)-t*(r+t)*P)*r := by
      simp only [sub_mul,hdiv]
      linarith only [hu]
    exact le_of_mul_le_mul_right hw hr

def returnValue (V A P t r : ℝ) : ℝ :=
  V+t/(r+t)*(A-V)+t*r*P

theorem return_value_eq_chord {V A P t r : ℝ} (h : r+t ≠ 0) :
    returnValue V A P t r =
      (1-t/(r+t))*V+t/(r+t)*A+
        (t/(r+t))*(1-t/(r+t))*((r+t)^2*P) := by
  unfold returnValue
  field_simp [h]
  ring

/-- The exact auxiliary difference between the two returned donors uses only
the two edge coordinates and the two selected donor coordinates. -/
theorem return_pair_aux (Vp Vm Ap Am Pp Pm tp tm rp rm : ℝ) :
    returnValue Vp Ap Pp tp rp-returnValue Vm Am Pm tm rm =
      Vp-Vm+tp/(rp+tp)*(Ap-Vp)-tm/(rm+tm)*(Am-Vm)+tp*rp*Pp-tm*rm*Pm := by
  unfold returnValue
  ring

/-- Returning a scalar upper donor loses precisely a fraction of the
slack in the signed upper estimate. -/
theorem return_loss {X V A P t r : ℝ} (ht : 0 ≤ t) (hr : 0 < r) :
    X-returnValue V A P t r =
      (r/(r+t))*((t/r)*(X-A)-t*(r+t)*P-(V-X)) := by
  have hn : r+t ≠ 0 := by linarith
  unfold returnValue
  field_simp [hn,hr.ne']
  ring

def center : Plane := (0,1/12)

def forwardDirection (positive : Bool) : Plane :=
  (if positive then 1/3 else -1/3,-1/12)

def forwardEdge (positive : Bool) : Plane × Plane :=
  chord bend (vertex 0,0) (vertex 1,0) (if positive then 2/3 else 1/3)

def backwardEdge (positive : Bool) : Plane × Plane :=
  chord bend (vertex 2,0) (vertex (if positive then 0 else 1),0) (1/3)

theorem center_rays (positive : Bool) :
    (forwardEdge positive).1 = center+forwardDirection positive ∧
    (backwardEdge positive).1 = center-forwardDirection positive ∧
    (forwardEdge positive).2.2 = 0 := by
  cases positive <;> norm_num [forwardEdge,backwardEdge,forwardDirection,center,
    chord,vertex,Matrix.cons_val_two,bend,harmonicSin,Prod.smul_mk,smul_eq_mul]

theorem center_ray_scalars :
    (bend (forwardDirection true)).2 = 5/408 ∧
    (bend (forwardDirection false)).2 = -5/408 ∧
    (backwardEdge true).2.2 = -5/204 ∧
    (backwardEdge false).2.2 = 5/204 := by
  norm_num [forwardDirection,backwardEdge,chord,vertex,Matrix.cons_val_two,bend,
    harmonicSin,Prod.smul_mk,smul_eq_mul]

/-- Both inverse similarities have the same first-order edge fraction. -/
theorem center_donor_derivatives (positive : Bool) :
    HasDerivAt (fun s => donor positive s center)
      ((47/49 : ℝ) • forwardDirection positive) 0 := by
  obtain ⟨hp,hm⟩ := donor_drift_at_barycenter
  cases positive
  · convert hm using 1; norm_num [center,forwardDirection,Prod.smul_mk,smul_eq_mul]
  · convert hp using 1; norm_num [center,forwardDirection,Prod.smul_mk,smul_eq_mul]

def scalarReturnJet (positive : Bool) (z : Plane) : ℝ :=
  (47/49)*((backwardEdge positive).2.2-z.2+(bend (forwardDirection positive)).2)

def scalarReplayJet (positive : Bool) (z : Plane) : ℝ :=
  -2*z.2-4*rate positive*z.1+(weightedEdge positive center).2

/-- At the barycenter the straight rays have equal boundary lengths. Their
scalar roof bounds involve only the roof value and the two signed constants. -/
theorem center_signed_roof_bounds (positive : Bool) {H V t : ℝ} (ht : 0 ≤ t)
    (hfor : (1-t)*H+t*(forwardEdge positive).2.2+
      t*(1-t)*(bend (forwardDirection positive)).2 ≤ V)
    (hback : (1-t/(1+t))*V+(t/(1+t))*(backwardEdge positive).2.2+
      (t/(1+t))*(1-t/(1+t))*((1+t)^2*(bend (forwardDirection positive)).2) ≤ H) :
    let p : ℝ := if positive then 5/408 else -5/408
    t*(-H+(1-t)*p) ≤ V-H ∧ V-H ≤ t*(H+(1-t)*p) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := center_ray_scalars
  have h := signed_roof_bounds ht (by norm_num : (0:ℝ)<1) hfor hback
  rw [(center_rays positive).2.2] at h
  cases positive <;> norm_num [h₁,h₂,h₃,h₄] at h ⊢ <;>
    exact ⟨h.1,by linarith only [h.2]⟩

/-- The two profile components are controlled by the vertical second
moment and the mixed second moment, including a zero displacement. -/
theorem bend_moment_bounds (x y : ℝ) :
    (x^2+y^2)/8-y^2 ≤ (bend (x,y)).1 ∧
    (bend (x,y)).1 ≤ (x^2+y^2)/8 ∧
    |(bend (x,y)).2+x*y/2| ≤ y^2/2 := by
  by_cases hz : x^2+y^2=0
  · have hx : x=0 := by nlinarith [sq_nonneg y]
    have hy : y=0 := by nlinarith [sq_nonneg x]
    subst x
    subst y
    norm_num [bend,harmonicCos,harmonicSin]
  have hpos : 0 < x^2+y^2 := lt_of_le_of_ne (by positivity) (Ne.symm hz)
  have ha : (bend (x,y)).1 = (x^2+y^2)/8-x^2*y^2/(x^2+y^2) := by
    unfold bend harmonicCos
    dsimp
    field_simp [hz]
    ring
  have hb : (bend (x,y)).2+x*y/2 = x*y/(x^2+y^2)*y^2 := by
    unfold bend harmonicSin
    dsimp
    field_simp [hz]
    ring
  have hA : x^2*y^2/(x^2+y^2) ≤ y^2 := (div_le_iff₀ hpos).2 (by nlinarith [sq_nonneg (y^2)])
  have hB : |x*y| ≤ (x^2+y^2)/2 := by
    rw [abs_mul]
    nlinarith only [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
  have hD : |x*y|/(x^2+y^2) ≤ 1/2 :=
    (div_le_iff₀ hpos).2 (by linarith only [hB])
  have hAn : 0 ≤ x^2*y^2/(x^2+y^2) := by positivity
  refine ⟨by linarith only [ha,hA],by linarith only [ha,hAn],?_⟩
  rw [hb,abs_mul,abs_div,abs_of_pos hpos,abs_of_nonneg (sq_nonneg y)]
  nlinarith only [mul_le_mul_of_nonneg_right hD (sq_nonneg y)]

theorem weighted_bend_moment_bounds {ι : Type*} (I : Finset ι) (w x y : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) :
    let A := ∑ i ∈ I, w i*(bend (x i,y i)).1
    let B := ∑ i ∈ I, w i*(bend (x i,y i)).2
    let V := ∑ i ∈ I, w i*(x i^2+y i^2)
    let Y := ∑ i ∈ I, w i*y i^2
    let C := ∑ i ∈ I, w i*(x i*y i)
    V/8-Y ≤ A ∧ A ≤ V/8 ∧ |B+C/2| ≤ Y/2 := by
  dsimp
  have h₁ := Finset.sum_le_sum
    (fun i hi => mul_le_mul_of_nonneg_left (bend_moment_bounds (x i) (y i)).1 (hw i hi))
  have h₂ := Finset.sum_le_sum
    (fun i hi => mul_le_mul_of_nonneg_left (bend_moment_bounds (x i) (y i)).2.1 (hw i hi))
  have hsum : ∑ i ∈ I, w i*(bend (x i,y i)).2+(∑ i ∈ I, w i*(x i*y i))/2 =
      ∑ i ∈ I, w i*((bend (x i,y i)).2+x i*y i/2) := by
    simp only [mul_add,Finset.sum_add_distrib,mul_div_assoc,Finset.sum_div]
  simp only [mul_sub, ← mul_div_assoc, Finset.sum_sub_distrib, ← Finset.sum_div] at h₁ h₂
  refine ⟨h₁,h₂,?_⟩
  rw [hsum]
  calc
    _ ≤ ∑ i ∈ I, |w i*((bend (x i,y i)).2+x i*y i/2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ I, w i*(y i^2/2) := Finset.sum_le_sum (fun i hi => by
      rw [abs_mul,abs_of_nonneg (hw i hi)]
      exact mul_le_mul_of_nonneg_left (bend_moment_bounds (x i) (y i)).2.2 (hw i hi))
    _ = _ := by simp only [mul_div_assoc,Finset.sum_div]

/-- The barycenter moment cap separates the two one-sided roof signs,
already at the level of the finite ray inequalities. -/
theorem center_roof_sign {H Vp Vm t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/4)
    (hH : H ≤ 1/144)
    (hp : t*(-H+(1-t)*(5/408)) ≤ Vp-H)
    (hm : Vm-H ≤ t*(H-(1-t)*(5/408))) :
    t/500 ≤ Vp-H ∧ Vm-H ≤ -t/500 := by
  have hsep : 1/500 ≤ (1-t)*(5/408)-H := by linarith only [ht',hH]
  have h := mul_le_mul_of_nonneg_left hsep ht.le
  constructor <;> linarith only [h,hp,hm]

theorem center_edge_coefficient : (weightedEdge true center).2 = 235/6664 := by
  obtain ⟨hp₀,hp₁,hp₂,_,_,_⟩ := edge_scalar_values
  norm_num [weightedEdge,barycentric,center,Fin.sum_univ_three,Matrix.cons_val_two,
    Prod.smul_mk,smul_eq_mul,hp₀,hp₁,hp₂]

theorem positive_return_margin {z : Plane} (hA : 41/576 ≤ z.1) (hB : 16/7395 ≤ z.2) :
    1/600 ≤ scalarReturnJet true z-scalarReplayJet true z := by
  obtain ⟨h₁,_,h₃,_⟩ := center_ray_scalars
  unfold scalarReturnJet scalarReplayJet
  norm_num [rate,h₁,h₃,center_edge_coefficient]
  linarith only [hA,hB]

theorem negative_return_coefficient (z : Plane) :
    scalarReturnJet false z-scalarReplayJet false z =
      (51/49)*z.2-(32/49)*z.1+235/4998 := by
  obtain ⟨_,h₂,_,h₄⟩ := center_ray_scalars
  have he : (weightedEdge true center).2+(weightedEdge false center).2=0 := by
    simpa [center] using scalar_edge_sum center
  rw [center_edge_coefficient] at he
  unfold scalarReturnJet scalarReplayJet
  norm_num [rate,h₂,h₄]
  linarith only [he]

/-- A nonnegative three-direction moment witness. It satisfies all three
barycenter moments and the side-fan scalar floor, but its negative-sign
return coefficient is negative. It has no recipe assumption. -/
theorem negative_moment_control :
    let w : Fin 3 → ℝ := ![1/2628,1/5256,23/36]
    let x : Fin 3 → ℝ := ![1,-12,1]
    let y : Fin 3 → ℝ := ![6,1,0]
    let A := ∑ i, w i*(bend (x i,y i)).1
    let B := ∑ i, w i*(bend (x i,y i)).2
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i*x i^2)=2/3 ∧ (∑ i, w i*y i^2)=1/72 ∧
      (∑ i, w i*(x i*y i))=0 ∧ 16/7395 ≤ B ∧
      (51/49)*B-(32/49)*A+235/4998 = -472673/80442810 := by
  dsimp
  have hw : ∀ i : Fin 3, 0 ≤ (![1/2628,1/5256,23/36] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num [Matrix.cons_val_two]
  norm_num [hw,Fin.sum_univ_three,Matrix.cons_val_two,bend,harmonicCos,harmonicSin]

/-- With equal rotation amplitudes the signed edge terms cancel and the
auxiliary term involves only the difference between the two donors. -/
theorem paired_return_jet (zp zm : Plane) :
    (scalarReturnJet true zp-scalarReplayJet true zp)+
      (scalarReturnJet false zm-scalarReplayJet false zm) =
      (51/49)*(zp.2+zm.2)+(32/49)*(zp.1-zm.1) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := center_ray_scalars
  have hsum : (weightedEdge true center).2+(weightedEdge false center).2=0 := by
    simpa [center] using scalar_edge_sum center
  unfold scalarReturnJet scalarReplayJet
  norm_num [rate,h₁,h₂,h₃,h₄]
  linarith only [hsum]

/-- A positive scalar floor and small auxiliary separation give a strict
margin in the paired return coefficient. -/
theorem paired_return_margin {zp zm : Plane} {δ : ℝ}
    (hp : δ ≤ zp.2) (hm : δ ≤ zm.2) (ha : |zp.1-zm.1| ≤ δ) :
    10*δ/7 ≤
      (scalarReturnJet true zp-scalarReplayJet true zp)+
        (scalarReturnJet false zm-scalarReplayJet false zm) := by
  rw [paired_return_jet]
  linarith only [hp,hm,(abs_le.mp ha).1]

/-- Unequal amplitudes consume a controlled part of a positive common margin. -/
theorem balanced_gain {sp sm jp jm A m : ℝ}
    (hpair : 2*m ≤ jp+jm)
    (himb : |sp-sm| * |jp-jm| ≤ m*(sp+sm))
    (hscale : 0 ≤ sp+sm)
    (hactual : sp*jp+sm*jm ≤ A) :
    m*(sp+sm)/2 ≤ A := by
  have hprod : -(m*(sp+sm)) ≤ (sp-sm)*(jp-jm) := by
    apply le_trans (neg_le_neg himb)
    rw [← abs_mul]
    exact neg_abs_le _
  have hsum := mul_le_mul_of_nonneg_left hpair hscale
  nlinarith only [hprod,hsum,hactual]

/-- A larger positive amplitude can use its own individual margin. -/
theorem positive_dominant_gain {sp sm jp jm m : ℝ}
    (hsm : 0 ≤ sm) (horder : sm ≤ sp) (hplus : m ≤ jp) (hpair : 2*m ≤ jp+jm) :
    m*(sp+sm) ≤ sp*jp+sm*jm := by
  have h₁ := mul_le_mul_of_nonneg_right hplus (sub_nonneg.mpr horder)
  have h₂ := mul_le_mul_of_nonneg_right hpair hsm
  nlinarith only [h₁,h₂]

theorem fixed_ratio_obstruction {L K J C m κ d sp sm D : ℝ}
    (hJ : 0 < J) (hm : 0 < m) (hκ : 0 < κ) (hd : 0 < d) (hC : 0 ≤ C)
    (hL : C*J < (L-K)*m)
    (hbudget : m*(sp+sm) ≤ κ*d^2)
    (hgap : 2*L*d+((L-K)/J)*(κ*d^2) ≤ D)
    (hchange : D ≤ 2*L*d+C*(sp+sm)) : False := by
  have hc : C/m < (L-K)/J := (div_lt_div_iff₀ hm hJ).2 hL
  have hscale : C*(sp+sm) ≤ (C/m)*(κ*d^2) := by
    calc
      _ = (C/m)*(m*(sp+sm)) := by field_simp [hm.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbudget (div_nonneg hC hm.le)
  have hlt := mul_lt_mul_of_pos_right hc (mul_pos hκ (sq_pos_of_pos hd))
  linarith only [hscale,hgap,hchange,hlt]

end

end KKM.SprayPinnedDonor

#print axioms KKM.SprayPinnedDonor.signed_roof_bounds
#print axioms KKM.SprayPinnedDonor.return_value_eq_chord
#print axioms KKM.SprayPinnedDonor.return_pair_aux
#print axioms KKM.SprayPinnedDonor.return_loss
#print axioms KKM.SprayPinnedDonor.center_rays
#print axioms KKM.SprayPinnedDonor.center_ray_scalars
#print axioms KKM.SprayPinnedDonor.center_donor_derivatives
#print axioms KKM.SprayPinnedDonor.paired_return_jet
#print axioms KKM.SprayPinnedDonor.paired_return_margin
#print axioms KKM.SprayPinnedDonor.balanced_gain
#print axioms KKM.SprayPinnedDonor.fixed_ratio_obstruction
#print axioms KKM.SprayPinnedDonor.center_signed_roof_bounds
#print axioms KKM.SprayPinnedDonor.bend_moment_bounds
#print axioms KKM.SprayPinnedDonor.weighted_bend_moment_bounds
#print axioms KKM.SprayPinnedDonor.center_roof_sign
#print axioms KKM.SprayPinnedDonor.positive_return_margin
#print axioms KKM.SprayPinnedDonor.negative_moment_control
#print axioms KKM.SprayPinnedDonor.negative_return_coefficient
#print axioms KKM.SprayPinnedDonor.positive_dominant_gain
