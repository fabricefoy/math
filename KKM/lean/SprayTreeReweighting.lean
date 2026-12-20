import SprayUpperPair
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Coincident lifts of distinct finite trees can separate under a common tilt. -/

namespace KKM.SprayTreeReweighting

open SprayAuxiliaryIntervals (chord)
open SprayExtremeRotation (Plane bend vertex)
open SprayAuxiliaryOverlap (scalarProfile speedSq)
open SprayOffCenterDonor (traceAt)
open SprayUpperPair (aux_chord refAux auxError)
open Filter
open scoped Topology

noncomputable section

abbrev Lift := Plane × Plane

def apexFraction (e : ℝ) : ℝ := (1+e)/(8+e)
def baseFraction (e : ℝ) : ℝ := 8/(16+e)

private def left : Lift := (vertex 0,0)
private def right : Lift := (vertex 1,0)
private def apex : Lift := (vertex 2,0)
private def base (x : ℝ) : Lift := chord bend left right ((1+x)/2)
private def spoke (e f : ℝ) : Lift := chord bend (base f) apex (apexFraction e)

def branch (e f δ : ℝ) : Lift :=
  chord bend (spoke e f) (base (-(7/8)*f+δ)) (baseFraction e)

def symLift (e f δ : ℝ) : Lift := chord bend (branch e f δ) (branch e (-f) δ) (1/2)

def mix : ℝ := 19625/29944

def leftTree (e δ : ℝ) : Lift := symLift e (1/4) δ
def rightTree (e δ : ℝ) : Lift := chord bend (symLift e 0 δ) (symLift e (1/2) δ) mix

theorem mix_valid : 0 < mix ∧ mix < 1 := by norm_num [mix]

private theorem base_proj (x : ℝ) : (base x).1 = (x,0) := by
  ext <;> norm_num [base,chord,left,right,vertex,Prod.smul_mk,smul_eq_mul]
  ring

private theorem spoke_proj (e f : ℝ) :
    (spoke e f).1 = ((1-apexFraction e)*f,apexFraction e/4) := by
  simp only [spoke,chord,base_proj]
  ext <;> norm_num [apex,vertex,Matrix.cons_val_two,Prod.smul_mk,smul_eq_mul]
  ring

private theorem affine_proj {e : ℝ} (he : 8+e ≠ 0) (he' : 16+e ≠ 0) :
    (1-baseFraction e)*(1-apexFraction e)=baseFraction e*(7/8) := by
  unfold baseFraction apexFraction
  field_simp [he,he']
  ring

theorem branch_proj {e : ℝ} (he : 8+e ≠ 0) (he' : 16+e ≠ 0) (f δ : ℝ) :
    (branch e f δ).1 = (baseFraction e*δ,(1-baseFraction e)*apexFraction e/4) := by
  simp only [branch,chord,spoke_proj,base_proj]
  apply Prod.ext
  · change (1-baseFraction e)*((1-apexFraction e)*f)+baseFraction e*(-(7/8)*f+δ)=_
    rw [← mul_assoc,affine_proj he he']
    ring
  · dsimp [Prod.smul_mk,smul_eq_mul]
    ring


def aux (p : Lift) : ℝ := p.2.1-traceAt p.1.1 p.1.2/8

private theorem aux_split (p q : Lift) (t : ℝ) :
    aux (chord bend p q t) =
      (1-t)*aux p+t*aux q-t*(1-t)*scalarProfile (q.1.1-p.1.1) (q.1.2-p.1.2) := by
  have ha := aux_chord p q t
  change (chord bend p q t).2.1 - refAux (chord bend p q t).1 =
    (1-t)*(p.2.1-refAux p.1)+t*(q.2.1-refAux q.1)+
    t*(1-t)*auxError (q.1.1-p.1.1) (q.1.2-p.1.2) at ha
  unfold refAux auxError at ha
  have hv :
      SprayOffCenterDonor.verticalAt (chord bend p q t).1.2 =
      (1-t)*SprayOffCenterDonor.verticalAt p.1.2+t*SprayOffCenterDonor.verticalAt q.1.2+
        t*(1-t)*(q.1.2-p.1.2)^2 := by
    change SprayOffCenterDonor.verticalAt ((1-t)*p.1.2+t*q.1.2) = _
    unfold SprayOffCenterDonor.verticalAt
    ring
  unfold aux
  linarith only [ha,hv]

private theorem base_aux (f : ℝ) : aux (base f) = 0 := by
  rw [base,aux_split]
  norm_num [aux,traceAt,left,right,vertex,scalarProfile]

private theorem spoke_aux (e f : ℝ) :
    aux (spoke e f) =
      -(apexFraction e*(1-apexFraction e)*scalarProfile (-f) (1/4)) := by
  rw [spoke,aux_split,base_aux,base_proj]
  norm_num [aux,traceAt,apex,vertex,Matrix.cons_val_two]

def splitSum (f e : ℝ) : ℝ :=
  let t := apexFraction e
  let b := baseFraction e
  (1-b)*t*(1-t)*scalarProfile f (1/4)+
    (1-b)*b*scalarProfile ((15/8-t)*f) (t/4)

private theorem scalar_sign (x y : ℝ) :
    scalarProfile (-x) y=scalarProfile x y ∧ scalarProfile x (-y)=scalarProfile x y := by
  simp [scalarProfile,speedSq]

theorem branch_aux (e f : ℝ) : aux (branch e f 0) = -splitSum f e := by
  rw [branch,aux_split,spoke_aux,base_aux,base_proj,spoke_proj]
  simp only [Prod.fst,Prod.snd,sub_zero,(scalar_sign f (1/4)).1,mul_zero,add_zero]
  rw [show -(7/8)*f-(1-apexFraction e)*f=-((15/8-apexFraction e)*f) by ring]
  rw [show 0-apexFraction e/4 = -(apexFraction e/4) by ring]
  simp only [(scalar_sign _ _).1,(scalar_sign _ _).2]
  unfold splitSum
  ring

private theorem splitSum_even (f e : ℝ) : splitSum (-f) e=splitSum f e := by
  dsimp [splitSum]
  rw [mul_neg,(scalar_sign f (1/4)).1,(scalar_sign _ _).1]

theorem sym_aux {e : ℝ} (he : 8+e ≠ 0) (he' : 16+e ≠ 0) (f : ℝ) :
    aux (symLift e f 0) = -splitSum f e := by
  rw [symLift,aux_split,branch_aux,branch_aux,splitSum_even,
    branch_proj he he',branch_proj he he']
  norm_num [scalarProfile]
  ring

theorem splitSum_zero (e : ℝ) : splitSum 0 e=0 := by simp [splitSum, scalarProfile]

private theorem flip_aux_preserved (f e : ℝ) :
    (branch e (-f) 0).2.2= -(branch e f 0).2.2 := by
  unfold branch spoke base chord left right apex vertex bend
  simp [Prod.smul_mk,smul_eq_mul,SprayAffineRetarget.harmonicSin,Matrix.cons_val_two]
  ring_nf

private theorem sym_scalar {e : ℝ} (he : 8+e ≠ 0) (he' : 16+e ≠ 0) (f : ℝ) :
    (symLift e f 0).2.2=0 := by
  unfold symLift
  change (1-(1:ℝ)/2)*(branch e f 0).2.2+(1/2)*(branch e (-f) 0).2.2+
    ((1/2)*(1-1/2))*(bend ((branch e (-f) 0).1-(branch e f 0).1)).2=0
  rw [flip_aux_preserved,branch_proj he he',branch_proj he he',sub_self]
  norm_num [bend,SprayAffineRetarget.harmonicSin]

private theorem sym_proj {e : ℝ} (he : 8+e ≠ 0) (he' : 16+e ≠ 0) (f δ : ℝ) :
    (symLift e f δ).1=(baseFraction e*δ,(1-baseFraction e)*apexFraction e/4) := by
  simp only [symLift,chord,branch_proj he he']
  ext <;> simp only [Prod.smul_mk,Prod.fst_add,Prod.snd_add,smul_eq_mul] <;> ring

theorem project_both {e : ℝ} (he : 8+e ≠ 0) (he' : 16+e ≠ 0) (δ : ℝ) :
    let p : Plane := (baseFraction e*δ,(1-baseFraction e)*apexFraction e/4)
    (leftTree e δ).1=p ∧ (rightTree e δ).1=p := by
  refine ⟨sym_proj he he' _ _,?_⟩
  simp only [rightTree,chord,sym_proj he he']
  ext <;> simp only [Prod.smul_mk,Prod.fst_add,Prod.snd_add,smul_eq_mul] <;> ring


def discrepancy (e : ℝ) : ℝ := splitSum (1/4) e - mix*splitSum (1/2) e

theorem difference {e : ℝ} (he : 8+e ≠ 0) (he' : 16+e ≠ 0) :
    (rightTree e 0).2.1-(leftTree e 0).2.1=discrepancy e ∧
      (leftTree e 0).2.2=0 ∧ (rightTree e 0).2.2=0 := by
  have hr : aux (rightTree e 0)=-mix*splitSum (1/2) e := by
    rw [rightTree,aux_split,sym_aux he he',sym_aux he he',splitSum_zero,
      sym_proj he he',sym_proj he he']
    norm_num [scalarProfile]
  have hl := sym_aux he he' (1/4)
  have h := project_both he he' 0
  change aux (leftTree e 0)=_ at hl
  change (leftTree e 0).1=_ ∧ (rightTree e 0).1=_ at h
  constructor
  · unfold discrepancy
    unfold aux at hr hl
    rw [h.2] at hr
    rw [h.1] at hl
    linarith only [hr,hl]
  · refine ⟨sym_scalar he he' _,?_⟩
    unfold rightTree
    change (1-mix)*(symLift e 0 0).2.2+mix*(symLift e (1/2) 0).2.2+
      (mix*(1-mix))*(bend ((symLift e (1/2) 0).1-(symLift e 0 0).1)).2=0
    simp only [sym_scalar he he',sym_proj he he',sub_self]
    norm_num [bend,SprayAffineRetarget.harmonicSin]

theorem coincident : leftTree 0 0 = rightTree 0 0 := by
  have h := difference (e:=0) (by norm_num) (by norm_num)
  have hp := project_both (e:=0) (by norm_num) (by norm_num) 0
  have hd : discrepancy 0=0 := by
    norm_num [discrepancy,splitSum,mix,apexFraction,baseFraction,scalarProfile,speedSq]
  apply Prod.ext
  · exact hp.1.trans hp.2.symm
  · apply Prod.ext
    · linarith only [h.1,hd]
    · exact h.2.1.trans h.2.2.symm

private theorem dt : HasDerivAt apexFraction (7/64) 0 := by
  convert (((hasDerivAt_id (0:ℝ)).const_add 1).div
    ((hasDerivAt_id (0:ℝ)).const_add 8) (by norm_num [id])) using 1
  norm_num [id]

private theorem db : HasDerivAt baseFraction (-1/32) 0 := by
  convert ((hasDerivAt_const (0:ℝ) (c:= (8:ℝ))).div
    ((hasDerivAt_id (0:ℝ)).const_add 16) (by norm_num [id])) using 1
  norm_num [id]

private theorem split_derivative (f : ℝ) :
    let x := (7/4)*f
    let y : ℝ := 1/32
    let dx := -(7/64)*f
    let dy : ℝ := 7/256
    let den := x^2+y^2
    let dp := ((2*x*dx*y^2+x^2*(2*y*dy))*den-x^2*y^2*(2*x*dx+2*y*dy))/den^2
    HasDerivAt (splitSum f) ((91/2048)*scalarProfile f (1/4)+dp/4) 0 := by
  let x e := (15/8-apexFraction e)*f
  let y e := apexFraction e/4
  have hx : HasDerivAt x (-(7/64)*f) 0 := dt.const_sub _ |>.mul_const f
  have hy : HasDerivAt y (7/256) 0 := by convert dt.div_const 4 using 1; norm_num
  have hx0 : x 0=(7/4)*f := by norm_num [x,apexFraction]
  have hy0 : y 0=1/32 := by norm_num [y,apexFraction]
  have hn : x 0 ^ 2+y 0^2 ≠ 0 := by rw [hx0,hy0]; positivity
  have hP := ((hx.pow 2).mul (hy.pow 2)).div ((hx.pow 2).add (hy.pow 2)) hn
  have h := ((((db.const_sub 1).mul dt).mul (dt.const_sub 1)).mul_const
      (scalarProfile f (1/4))).add (((db.const_sub 1).mul db).mul hP)
  dsimp only
  convert h using 1
  rw [hx0,hy0]
  norm_num [apexFraction,baseFraction]
  ring

theorem discrepancy_derivative : HasDerivAt discrepancy (288204525/3793461149696) 0 := by
  have h := (split_derivative (1/4)).sub ((split_derivative (1/2)).const_mul mix)
  norm_num [mix,scalarProfile,speedSq] at h
  exact h

theorem reweight_fractions {e : ℝ} (he : -1 < e) :
    apexFraction e=((1/8)*(1+e))/((7/8)+(1/8)*(1+e)) ∧
      baseFraction e=1/(((7/8)+(1/8)*(1+e))+1) := by
  have h1 : 8+e ≠ 0 := by linarith only [he]
  have h2 : 16+e ≠ 0 := by linarith only [he]
  rw [show (7:ℝ)/8+(1/8)*(1+e)=(8+e)/8 by ring,
    show (8+e)/8+1=(16+e)/8 by ring]
  unfold apexFraction baseFraction
  constructor <;> field_simp [h1,h2]

theorem arbitrarily_small_tilts_separate :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), discrepancy e ≠ 0 := by

  exact discrepancy_derivative.eventually_ne (c:=0) (by norm_num)

private theorem branch_aux_shift (e f δ : ℝ) :
    let t := apexFraction e
    let b := baseFraction e
    aux (branch e f δ) =
      -((1-b)*t*(1-t)*scalarProfile f (1/4))-
       (1-b)*b*scalarProfile (δ-(15/8-t)*f) (t/4) := by
  dsimp only
  rw [branch,aux_split,spoke_aux,base_aux,base_proj,spoke_proj]
  simp only [Prod.fst,Prod.snd,sub_zero,(scalar_sign f (1/4)).1,mul_zero,add_zero]
  rw [show -(7/8)*f+δ-(1-apexFraction e)*f=δ-(15/8-apexFraction e)*f by ring,
    show 0-apexFraction e/4= -(apexFraction e/4) by ring,(scalar_sign _ _).2]
  ring

private theorem branch_aux_continuous (e f : ℝ) (ht : apexFraction e ≠ 0) :
    ContinuousAt (fun δ => aux (branch e f δ)) 0 := by
  simp only [branch_aux_shift,scalarProfile,speedSq]
  fun_prop (disch := positivity)

private theorem sym_aux_continuous {e : ℝ} (he : 8+e ≠ 0) (he' : 16+e ≠ 0)
    (ht : apexFraction e ≠ 0) (f : ℝ) :
    ContinuousAt (fun δ => aux (symLift e f δ)) 0 := by
  have heq (δ : ℝ) : aux (symLift e f δ) =
      (1-(1:ℝ)/2)*aux (branch e f δ)+(1/2)*aux (branch e (-f) δ) := by
    rw [symLift,aux_split,branch_proj he he',branch_proj he he']
    simp [scalarProfile]
  simp only [heq]
  exact ((branch_aux_continuous e f ht).const_mul _).add
    ((branch_aux_continuous e (-f) ht).const_mul _)

theorem right_aux_continuous {e : ℝ} (he : 8+e ≠ 0) (he' : 16+e ≠ 0)
    (ht : apexFraction e ≠ 0) : ContinuousAt (fun δ => aux (rightTree e δ)) 0 := by
  have heq (δ : ℝ) : aux (rightTree e δ) =
      (1-mix)*aux (symLift e 0 δ)+mix*aux (symLift e (1/2) δ) := by
    rw [rightTree,aux_split,sym_proj he he',sym_proj he he']
    simp [scalarProfile]
  simp only [heq]
  exact ((sym_aux_continuous he he' ht 0).const_mul _).add
    ((sym_aux_continuous he he' ht (1/2)).const_mul _)

theorem ratio_diverges {e : ℝ} (he : 8+e ≠ 0) (he' : 16+e ≠ 0)
    (ht : apexFraction e ≠ 0) (hd : discrepancy e ≠ 0) (M : ℝ) :
    ∀ᶠ δ in 𝓝 (0:ℝ), M*|baseFraction e*δ| <
      |aux (rightTree e δ)-aux (leftTree e 0)| := by
  have h := project_both he he' 0
  have hdif : aux (rightTree e 0)-aux (leftTree e 0)=discrepancy e := by
    unfold aux
    rw [h.1,h.2]
    linarith only [(difference he he').1]
  have hc : ContinuousAt (fun δ : ℝ => M*|baseFraction e*δ|) 0 := by fun_prop
  have hc₀ : ContinuousAt (fun _ : ℝ => aux (leftTree e 0)) 0 := continuousAt_const
  have hc' := (((right_aux_continuous he he' ht).sub hc₀).abs).sub hc
  have hp : 0 < |aux (rightTree e 0)-aux (leftTree e 0)|-M*|baseFraction e*0| := by
    rw [hdif]
    simpa using abs_pos.mpr hd
  have hh := hc'.tendsto.eventually_const_lt hp
  filter_upwards [hh] with δ hδ
  linarith only [hδ]

theorem pretilt_projection (δ : ℝ) :
    (leftTree 0 0).1=(0,1/64) ∧ (rightTree 0 δ).1=(δ/2,1/64) := by
  have hl := (project_both (e:=0) (by norm_num) (by norm_num) 0).1
  have hr := (project_both (e:=0) (by norm_num) (by norm_num) δ).2
  rw [hl,hr]
  norm_num [baseFraction,apexFraction]
  ring

end
end KKM.SprayTreeReweighting

#print axioms KKM.SprayTreeReweighting.project_both
#print axioms KKM.SprayTreeReweighting.difference
#print axioms KKM.SprayTreeReweighting.coincident
#print axioms KKM.SprayTreeReweighting.discrepancy_derivative
#print axioms KKM.SprayTreeReweighting.reweight_fractions
#print axioms KKM.SprayTreeReweighting.arbitrarily_small_tilts_separate
#print axioms KKM.SprayTreeReweighting.ratio_diverges
#print axioms KKM.SprayTreeReweighting.pretilt_projection
