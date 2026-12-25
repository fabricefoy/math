import SprayNegativeDonor

/-! Off-barycenter donor certificates for the horizontal two-component spray. -/

open scoped unitInterval

namespace KKM.SprayOffCenterDonor

open SprayExtremeRotation (Plane bend vertex rate weightedEdge)
open SprayAuxiliaryIntervals (chord)
open SprayAuxiliaryOverlap (speedSq scalarProfile auxProfile)
open SprayRecipeCovariance (directionY directionXY direction_moments covariance_disk)

noncomputable section

def traceAt (x y : ℝ) : ℝ := 1-4*y-x^2+y/4-y^2
def verticalAt (y : ℝ) : ℝ := y/4-y^2
def mixedAt (x y : ℝ) : ℝ := -x*y

/-- Covariance of the three projected generators about their prescribed mean. -/
theorem vertex_moments (x y : ℝ) :
    let b := SprayExtremeRotation.barycentric (x,y)
    let dx := fun i => (vertex i).1-x
    let dy := fun i => (vertex i).2-y
    (∑ i, b i*(dx i^2+dy i^2)) = traceAt x y ∧
      (∑ i, b i*dy i^2) = verticalAt y ∧
      (∑ i, b i*(dx i*dy i)) = mixedAt x y := by
  dsimp
  norm_num [Fin.sum_univ_three,SprayExtremeRotation.barycentric,vertex,Matrix.cons_val_two,
    traceAt,verticalAt,mixedAt]
  exact ⟨by ring,by ring,by ring⟩

private theorem bend_parts (x y : ℝ) :
    (bend (x,y)).1 = speedSq x y/8-scalarProfile x y ∧
      (bend (x,y)).2 = auxProfile x y-x*y/2 := by
  by_cases h : speedSq x y=0
  · have hs : x^2+y^2=0 := h
    have hx : x=0 := by nlinarith [sq_nonneg y]
    have hy : y=0 := by nlinarith [sq_nonneg x]
    subst x
    subst y
    norm_num [bend,SprayAffineRetarget.harmonicCos,SprayAffineRetarget.harmonicSin,
      speedSq,scalarProfile,auxProfile]
  · simp only [speedSq] at h
    simp only [bend,SprayAffineRetarget.harmonicCos,SprayAffineRetarget.harmonicSin,
      speedSq,scalarProfile,auxProfile]
    constructor <;> field_simp [h] <;> ring

/-- The same covariance calculation works at every nondegenerate root,
including with a nonzero mixed second moment. -/
theorem weighted_covariance {ι : Type*} (indices : Finset ι) (w x y : ι → ℝ)
    {V Y C : ℝ} (hpos : 0 < V) (hw : ∀ i ∈ indices, 0 ≤ w i)
    (hV : (∑ i ∈ indices, w i*speedSq (x i) (y i))=V)
    (hY : (∑ i ∈ indices, w i*y i^2)=Y)
    (hC : (∑ i ∈ indices, w i*(x i*y i))=C) :
    let A := ∑ i ∈ indices, w i*(bend (x i,y i)).1
    let B := ∑ i ∈ indices, w i*(bend (x i,y i)).2
    let W := ∑ i ∈ indices, w i*scalarProfile (x i) (y i)
    A = V/8-W ∧ W ≤ Y ∧ (B+C/2-Y*C/V)^2 ≤ (Y-Y^2/V-W)*(W-C^2/V) := by
  let wt i := w i*speedSq (x i) (y i)
  let P i := directionY (x i) (y i)
  let Q i := directionXY (x i) (y i)
  let W := ∑ i ∈ indices, w i*scalarProfile (x i) (y i)
  let B := ∑ i ∈ indices, w i*(bend (x i,y i)).2
  have hm i := direction_moments (x i) (y i)
  have hw' i (hi : i∈indices) : 0 ≤ wt i := mul_nonneg (hw i hi) (by unfold speedSq; positivity)
  have hY' : ∑ i ∈ indices, wt i*P i = Y := by
    rw [← hY]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [wt,P]
    rw [mul_assoc,(hm i).2.1]
  have hC' : ∑ i ∈ indices, wt i*Q i = C := by
    rw [← hC]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [wt,Q]
    rw [mul_assoc,(hm i).2.2.1]
  have hW' : ∑ i ∈ indices, wt i*Q i*Q i = W := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp [wt,Q]
    convert congrArg (w i * ·) (hm i).2.2.2.1 using 1; ring
  have hB' : ∑ i ∈ indices, wt i*P i*Q i = B+C/2 := by
    have he : (∑ i ∈ indices, wt i*P i*Q i) = ∑ i ∈ indices, w i*auxProfile (x i) (y i) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [wt,P,Q]
      convert congrArg (w i * ·) (hm i).2.2.2.2 using 1; ring
    rw [he]
    unfold B
    simp only [fun i => (bend_parts (x i) (y i)).2,mul_sub,← mul_div_assoc,
      ← Finset.sum_div,Finset.sum_sub_distrib,hC]
    ring
  have hA : ∑ i ∈ indices, w i*(bend (x i,y i)).1 = V/8-W := by
    simp only [fun i => (bend_parts (x i) (y i)).1,mul_sub,← mul_div_assoc,
      ← Finset.sum_div,Finset.sum_sub_distrib,hV,W]
  obtain ⟨hU,_,hD⟩ := covariance_disk indices wt P Q hpos
    hw' (fun i _ => (hm i).1) hV hY' hC' hB' hW'
  exact ⟨hA, by linarith only [hU,show 0 ≤ Y^2/V by positivity], hD⟩

abbrev Lift := Plane × Plane

private def left : Lift := ((-1,0),0)
private def right : Lift := ((1,0),0)
private def apex : Lift := ((0,1/4),0)
private def third : I := ⟨1/3,by norm_num,by norm_num⟩
private def half : I := ⟨1/2,by norm_num,by norm_num⟩
private def join (s : I) (p q : Lift) : Lift := chord bend p q s
private def base (s : I) : Lift := join s left right
private def leftEdge (s : I) : Lift := join s left apex
private def rightEdge (s : I) : Lift := join s right apex

private def midSpoke : Lift := join half apex (base ⟨13/36,by norm_num,by norm_num⟩)
private def leftSpoke : Lift := join third apex (base ⟨3/8,by norm_num,by norm_num⟩)
private def midLeft : Lift := join half leftSpoke midSpoke
private def midRight : Lift := join third midSpoke (base ⟨35/36,by norm_num,by norm_num⟩)

def middleDonor : Lift := join third midLeft midRight

private def highLeft : Lift := join third
  (rightEdge ⟨71/72,by norm_num,by norm_num⟩) (rightEdge ⟨31/36,by norm_num,by norm_num⟩)
private def highRight : Lift := join half
  (leftEdge ⟨2/9,by norm_num,by norm_num⟩) (base ⟨7/9,by norm_num,by norm_num⟩)

def upperDonor : Lift := join third highLeft highRight

theorem middle_donor :
    middleDonor.1 = (0,1/8) ∧ middleDonor.2.2 = 91989709/14193802800 ∧
      (4/625 : ℝ) < middleDonor.2.2 := by
  norm_num [middleDonor,midLeft,midRight,leftSpoke,midSpoke,base,third,half,
    join,chord,left,right,apex,bend,SprayAffineRetarget.harmonicSin,
    Prod.smul_mk,smul_eq_mul]

theorem upper_donor :
    upperDonor.1 = (0,1/6) ∧ upperDonor.2.2 = 149960/32575689 ∧
      (23/5000 : ℝ) < upperDonor.2.2 := by
  norm_num [upperDonor,highLeft,highRight,leftEdge,rightEdge,base,third,half,
    join,chord,left,right,apex,bend,SprayAffineRetarget.harmonicSin,
    Prod.smul_mk,smul_eq_mul]

private def splitSq (p q : Lift) : ℝ := (p.1.1-q.1.1)^2+(p.1.2-q.1.2)^2

theorem donors_split_lengths :
    ∀ d ∈ [splitSq left right, splitSq apex (base ⟨13/36,by norm_num,by norm_num⟩),
      splitSq apex (base ⟨3/8,by norm_num,by norm_num⟩), splitSq leftSpoke midSpoke,
      splitSq midSpoke (base ⟨35/36,by norm_num,by norm_num⟩), splitSq midLeft midRight,
      splitSq left apex, splitSq right apex,
      splitSq (rightEdge ⟨71/72,by norm_num,by norm_num⟩) (rightEdge ⟨31/36,by norm_num,by norm_num⟩),
      splitSq (leftEdge ⟨2/9,by norm_num,by norm_num⟩) (base ⟨7/9,by norm_num,by norm_num⟩),
      splitSq highLeft highRight], (1/576 : ℝ) ≤ d := by
  intro d hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [splitSq,highLeft,highRight,midLeft,midRight,leftSpoke,midSpoke,base,
      leftEdge,rightEdge,third,half,join,chord,left,right,apex,Prod.smul_mk,smul_eq_mul]

def axisProjection (y : ℝ) : Plane := (0,y)
def axisDrift (positive : Bool) (y : ℝ) : Plane :=
  ((if positive then 1 else -1)*(15+8*y)/49,y-8/49)

theorem axis_donor_derivative (positive : Bool) (y : ℝ) :
    HasDerivAt (fun s => SprayExtremeRotation.donor positive s (axisProjection y))
      (axisDrift positive y) 0 := by
  convert SprayExtremeRotation.donor_derivative positive (axisProjection y) using 1
  cases positive <;> simp [axisProjection,axisDrift,rate,SprayExtremeRotation.translation] <;> ring

def edgeFraction (y : ℝ) : ℝ := 4*(8-2*y)/47

def axisEdge (positive : Bool) (y : ℝ) (h : edgeFraction y ∈ Set.Icc (0 : ℝ) 1) : Lift :=
  join ⟨edgeFraction y,h⟩ (if positive then left else right) apex

theorem edge_fraction_mem {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) (1/4)) :
    edgeFraction y ∈ Set.Icc (0 : ℝ) 1 := by
  constructor <;> dsimp [edgeFraction] <;> linarith only [hy.1,hy.2]

theorem axis_ray (positive : Bool) (y : ℝ) (h : edgeFraction y ∈ Set.Icc (0 : ℝ) 1) :
    (axisEdge positive y h).1 = axisProjection y-(49/47 : ℝ) • axisDrift positive y := by
  cases positive <;> ext <;> norm_num [axisEdge,axisProjection,axisDrift,edgeFraction,
    join,chord,left,right,apex,Prod.smul_mk,smul_eq_mul] <;> ring

private theorem axis_edge_jet (positive : Bool) (y : ℝ) :
    (weightedEdge positive (axisProjection y)).2 =
      (if positive then 1 else -1)*((120/833)*((1-4*y)/2)-(15/392)*(4*y)) := by
  obtain ⟨hp₀,hp₁,hp₂,hm₀,hm₁,hm₂⟩ := SprayExtremeRotation.edge_scalar_values
  cases positive <;> norm_num [weightedEdge,axisProjection,Fin.sum_univ_three,
    SprayExtremeRotation.barycentric,Matrix.cons_val_two,Prod.smul_mk,smul_eq_mul,
    hp₀,hp₁,hp₂,hm₀,hm₁,hm₂] <;> ring

def axisConstant (positive : Bool) (y : ℝ) : ℝ :=
    (47/49)*edgeFraction y*(1-edgeFraction y)*(if positive then -15/136 else 15/136) +
      (49/47)*(bend (axisDrift positive y)).2-(weightedEdge positive (axisProjection y)).2

def axisMargin (positive : Bool) (y A B : ℝ) : ℝ :=
    (51/49)*B+4*rate positive*A+axisConstant positive y

theorem axis_return_comparison (positive : Bool) (y A B : ℝ)
    (h : edgeFraction y ∈ Set.Icc (0 : ℝ) 1) :
    axisMargin positive y A B =
      (47/49)*((axisEdge positive y h).2.2-B)+(49/47)*(bend (axisDrift positive y)).2 -
        (-2*B-4*rate positive*A+(weightedEdge positive (axisProjection y)).2) := by
  have he : (axisEdge positive y h).2.2 =
      edgeFraction y*(1-edgeFraction y)*(if positive then -15/136 else 15/136) := by
    cases positive <;> norm_num [axisEdge,join,chord,left,right,apex,bend,
      SprayAffineRetarget.harmonicSin,Prod.smul_mk,smul_eq_mul]
  rw [he]
  unfold axisMargin axisConstant
  ring

private theorem axis_energy {U B W b w : ℝ}
    (hB : b ≤ B) (hb : 0 ≤ b) (hU : 2*w ≤ U) (htest : w*(U-w) < b^2)
    (hdisk : B^2 ≤ (U-W)*W) : w ≤ W := by
  by_contra! hlt
  have hp := mul_nonneg (sub_nonneg.mpr hlt.le) (show 0 ≤ U-w-W by linarith only [hU,hlt])
  have hq := mul_nonneg (sub_nonneg.mpr hB) (show 0 ≤ B+b by linarith only [hB,hb])
  nlinarith only [hp,hq,htest,hdisk]

theorem axis_donor_margins_middle (positive : Bool) (A B W : ℝ)
    (hB : 4/625 ≤ B) (hW : W ≤ verticalAt (1/8)) (hA : A = traceAt 0 (1/8)/8-W)
    (hdisk : B^2 ≤ (verticalAt (1/8)-verticalAt (1/8)^2/traceAt 0 (1/8)-W)*W) :
    (1/2000 : ℝ) < axisMargin positive (1/8) A B := by
  have he := axis_energy hB (by norm_num) (w := 7/2000) (by
    norm_num [verticalAt,traceAt]) (by norm_num [verticalAt,traceAt]) hdisk
  cases positive <;> norm_num [axisMargin,axisConstant,axisDrift,edgeFraction,
    traceAt,verticalAt,rate,bend,SprayAffineRetarget.harmonicSin,
    axis_edge_jet,Prod.smul_mk,smul_eq_mul] at hW hA ⊢ <;>
    linarith only [hB,hW,hA,he]

theorem axis_donor_margins_upper (positive : Bool) (A B W : ℝ)
    (hB : 23/5000 ≤ B) (hW : W ≤ verticalAt (1/6)) (hA : A = traceAt 0 (1/6)/8-W)
    (hdisk : B^2 ≤ (verticalAt (1/6)-verticalAt (1/6)^2/traceAt 0 (1/6)-W)*W) :
    (1/2000 : ℝ) < axisMargin positive (1/6) A B := by
  have he := axis_energy hB (by norm_num) (w := 17/10000) (by
    norm_num [verticalAt,traceAt]) (by norm_num [verticalAt,traceAt]) hdisk
  cases positive <;> norm_num [axisMargin,axisConstant,axisDrift,edgeFraction,
    traceAt,verticalAt,rate,bend,SprayAffineRetarget.harmonicSin,
    axis_edge_jet,Prod.smul_mk,smul_eq_mul] at hW hA ⊢ <;>
    linarith only [hB,hW,hA,he]

/-- This is an interior obstruction to a uniform individual-positive
return estimate. It covers the entire moment slab, including upper donors. -/
theorem negative_return_near_base (A B : ℝ)
    (hA : traceAt 0 (1/1000)/8-verticalAt (1/1000) ≤ A)
    (hB : B ≤ verticalAt (1/1000)/2) :
    axisMargin false (1/1000) A B < -(9/10000 : ℝ) := by
  norm_num [axisMargin,axisConstant,axisDrift,edgeFraction,traceAt,
    verticalAt,rate,bend,SprayAffineRetarget.harmonicSin,
    axis_edge_jet,Prod.smul_mk,smul_eq_mul] at hA hB ⊢
  linarith only [hA,hB]

end
end KKM.SprayOffCenterDonor

#print axioms KKM.SprayOffCenterDonor.vertex_moments
#print axioms KKM.SprayOffCenterDonor.weighted_covariance
#print axioms KKM.SprayOffCenterDonor.middle_donor
#print axioms KKM.SprayOffCenterDonor.upper_donor
#print axioms KKM.SprayOffCenterDonor.donors_split_lengths
#print axioms KKM.SprayOffCenterDonor.axis_donor_derivative
#print axioms KKM.SprayOffCenterDonor.edge_fraction_mem
#print axioms KKM.SprayOffCenterDonor.axis_ray
#print axioms KKM.SprayOffCenterDonor.axis_return_comparison
#print axioms KKM.SprayOffCenterDonor.axis_donor_margins_middle
#print axioms KKM.SprayOffCenterDonor.axis_donor_margins_upper
#print axioms KKM.SprayOffCenterDonor.negative_return_near_base
