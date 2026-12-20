import SprayPinnedDonor
import SprayRecipeCovariance

/-! Finite donors for the negative extreme rotation. -/

open scoped unitInterval

namespace KKM.SprayNegativeDonor

open SprayExtremeRotation (Plane bend)
open SprayPinnedDonor (center scalarReturnJet scalarReplayJet negative_return_coefficient)
open SprayAuxiliaryIntervals (chord)

noncomputable section

abbrev Lift := Plane × Plane

private def left : Lift := ((-1,0),0)
private def right : Lift := ((1,0),0)
private def apex : Lift := ((0,1/4),0)
private def join (s : I) (p q : Lift) : Lift := chord bend p q s
private def base (s : I) : Lift := join s left right

private def third : I := ⟨1/3,by norm_num,by norm_num⟩
private def twoThirds : I := ⟨2/3,by norm_num,by norm_num⟩
private def half : I := ⟨1/2,by norm_num,by norm_num⟩

private def spoke : Lift := join twoThirds apex (base ⟨3/8,by norm_num,by norm_num⟩)
private def highSpoke : Lift := join third apex spoke
private def leftBranch : Lift := join half highSpoke (base ⟨7/18,by norm_num,by norm_num⟩)
private def secondSpoke : Lift := join half apex (base ⟨5/12,by norm_num,by norm_num⟩)
private def innerBranch : Lift := join twoThirds secondSpoke spoke
private def outerBranch : Lift := join half spoke right
private def rightBranch : Lift := join half innerBranch outerBranch

/-- A finite recipe from the three original generators, in corrected normal coordinates. -/
def highDonor : Lift := join half leftBranch rightBranch

theorem high_donor_value :
    highDonor = (center,(17828057903/227952766080,475844639/75984255360)) := by
  norm_num [highDonor,rightBranch,outerBranch,innerBranch,secondSpoke,leftBranch,
    highSpoke,spoke,base,third,twoThirds,half,join,chord,left,right,apex,center,
    bend,SprayAffineRetarget.harmonicCos,SprayAffineRetarget.harmonicSin,
    Prod.smul_mk,smul_eq_mul]

theorem high_donor_floor : 31/5000 < highDonor.2.2 := by
  rw [high_donor_value]
  norm_num

private def splitSq (p q : Lift) : ℝ := (p.1.1-q.1.1)^2+(p.1.2-q.1.2)^2

/-- The generators of each split are separated in projection. Repeated
occurrences of the same branch have the same positive split lengths. -/
theorem high_donor_splits :
    ∀ d ∈ [splitSq left right,
      splitSq apex (base ⟨3/8,by norm_num,by norm_num⟩),splitSq apex spoke,
      splitSq highSpoke (base ⟨7/18,by norm_num,by norm_num⟩),
      splitSq apex (base ⟨5/12,by norm_num,by norm_num⟩),
      splitSq secondSpoke spoke,splitSq spoke right,splitSq innerBranch outerBranch,
      splitSq leftBranch rightBranch], 1/144 ≤ d := by
  intro d hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [splitSq,rightBranch,outerBranch,innerBranch,secondSpoke,leftBranch,
      highSpoke,spoke,base,third,twoThirds,half,join,chord,left,right,apex,
      Prod.smul_mk,smul_eq_mul]

private def controlFoot : Lift := base ⟨23/48,by norm_num,by norm_num⟩
private def controlSpoke : Lift := join ⟨25/73,by norm_num,by norm_num⟩ controlFoot apex

/-- The earlier negative moment control is itself a finite recipe. -/
def lowDonor : Lift := join ⟨73/75,by norm_num,by norm_num⟩ right controlSpoke

theorem low_donor_value : lowDonor = (center,(261157/3090240,71/32190)) := by
  norm_num [lowDonor, controlSpoke,controlFoot,base,join,chord,left,right,apex,center,
    bend,SprayAffineRetarget.harmonicCos,SprayAffineRetarget.harmonicSin,
    Prod.smul_mk,smul_eq_mul]

theorem low_donor_splits :
    ∀ d ∈ [splitSq left right,splitSq controlFoot apex,splitSq right controlSpoke],
      1/144 ≤ d := by
  intro d hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl <;>
    norm_num [splitSq,controlSpoke,controlFoot,base,join,chord,left,right,apex,
      Prod.smul_mk,smul_eq_mul]

theorem low_donor_negative :
    16/7395 < lowDonor.2.2 ∧
    scalarReturnJet false lowDonor.2 - scalarReplayJet false lowDonor.2 = -472673/80442810 := by
  rw [negative_return_coefficient,low_donor_value]
  norm_num

/-- The disk forces more vertical energy once the actual high donor
supplies the stronger scalar floor. -/
theorem vertical_energy {B W : ℝ} (hB : 31/5000 ≤ B)
    (hdisk : B^2 ≤ W*(2/147-W)+1/10000000) : 39/10000 ≤ W := by
  by_contra! hlt
  have hmono := mul_nonneg (sub_nonneg.mpr hlt.le)
    (show 0 ≤ 2/147-(39/10000)-W by linarith only [hlt])
  have hBsq : (31/5000 : ℝ)^2 ≤ B^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hB) (show 0 ≤ B+31/5000 by linarith only [hB])]
  nlinarith only [hBsq,hmono,hdisk]

theorem negative_margin_of_disk (z : Plane) {W : ℝ} (hB : 31/5000 ≤ z.2)
    (hA : |z.1-(49/576-W)| ≤ 1/100000)
    (hdisk : z.2^2 ≤ W*(2/147-W)+1/10000000) :
    1/2500 ≤ scalarReturnJet false z - scalarReplayJet false z := by
  rw [negative_return_coefficient]
  have h := vertical_energy hB hdisk
  linarith only [h,hB,(abs_le.mp hA).2]

open SprayAuxiliaryOverlap (speedSq scalarProfile auxProfile)
open SprayRecipeCovariance (directionY directionXY direction_moments covariance_disk)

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

/-- The flattened list of splits of a barycenter recipe satisfies the
negative-return estimate once its corrected scalar clears the certified floor. -/
theorem weighted_negative_margin {ι : Type*} (indices : Finset ι) (w x y : ι → ℝ)
    (hw : ∀ i ∈ indices, 0 ≤ w i)
    (hV : (∑ i ∈ indices, w i*speedSq (x i) (y i))=49/72)
    (hY : (∑ i ∈ indices, w i*y i^2)=1/72)
    (hC : (∑ i ∈ indices, w i*(x i*y i))=0)
    (hB : 31/5000 ≤ ∑ i ∈ indices, w i*(bend (x i,y i)).2) :
    let Z : Plane := (∑ i ∈ indices, w i*(bend (x i,y i)).1,∑ i ∈ indices, w i*(bend (x i,y i)).2)
    1/2500 ≤ scalarReturnJet false Z-scalarReplayJet false Z := by
  let wt i := w i*speedSq (x i) (y i)
  let P i := directionY (x i) (y i)
  let Q i := directionXY (x i) (y i)
  let W := ∑ i ∈ indices, w i*scalarProfile (x i) (y i)
  let B := ∑ i ∈ indices, w i*(bend (x i,y i)).2
  have hm i := direction_moments (x i) (y i)
  have hw' i (hi : i∈indices) : 0 ≤ wt i := mul_nonneg (hw i hi) (by unfold speedSq; positivity)
  have hY' : ∑ i ∈ indices, wt i*P i = 1/72 := by
    rw [← hY]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [wt,P]
    rw [mul_assoc,(hm i).2.1]
  have hC' : ∑ i ∈ indices, wt i*Q i = 0 := by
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
  have hB' : ∑ i ∈ indices, wt i*P i*Q i = B := by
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
  have hA : ∑ i ∈ indices, w i*(bend (x i,y i)).1 = 49/576-W := by
    simp only [fun i => (bend_parts (x i) (y i)).1,mul_sub,← mul_div_assoc,
      ← Finset.sum_div,Finset.sum_sub_distrib,hV,W]
    ring
  obtain ⟨_,_,hD⟩ := covariance_disk indices wt P Q (by norm_num : (0 : ℝ)<49/72)
    hw' (fun i _ => (hm i).1) hV hY' hC' hB' hW'
  norm_num at hD
  apply negative_margin_of_disk _ hB
  · rw [hA,sub_self,abs_zero]
    norm_num
  · have he : B^2 ≤ W*(2/147-W) := by convert hD using 1; ring
    exact he.trans (le_add_of_nonneg_right (by norm_num))

/-- Each sign contributes its own margin, for arbitrary nonnegative amplitudes. -/
theorem independent_gain {sp sm jp jm m : ℝ} (hsp : 0 ≤ sp) (hsm : 0 ≤ sm)
    (hp : m ≤ jp) (hm : m ≤ jm) : m*(sp+sm) ≤ sp*jp+sm*jm := by
  linarith only [mul_le_mul_of_nonneg_left hp hsp,mul_le_mul_of_nonneg_left hm hsm]

end

end KKM.SprayNegativeDonor

#print axioms KKM.SprayNegativeDonor.high_donor_value
#print axioms KKM.SprayNegativeDonor.high_donor_floor
#print axioms KKM.SprayNegativeDonor.high_donor_splits
#print axioms KKM.SprayNegativeDonor.low_donor_value
#print axioms KKM.SprayNegativeDonor.low_donor_negative
#print axioms KKM.SprayNegativeDonor.vertical_energy
#print axioms KKM.SprayNegativeDonor.negative_margin_of_disk
#print axioms KKM.SprayNegativeDonor.independent_gain
#print axioms KKM.SprayNegativeDonor.weighted_negative_margin
#print axioms KKM.SprayNegativeDonor.low_donor_splits
