import SpraySmallSeparation
import Mathlib.Topology.Algebra.Polynomial

/-! Exact scalar slices obtained by moving the foot of the matching fan. -/

namespace KKM.SprayUpperPair

open SprayAuxiliaryOverlap (auxProfile scalarProfile speedSq)
open SprayNearBase (defect cap)
open SprayExtremeRotation (Plane vertex bend)
open SprayAuxiliaryIntervals (chord)
open SprayOffCenterDonor (traceAt verticalAt)
open Filter
open scoped Topology

noncomputable section

def auxError (a b : ℝ) : ℝ := b^2/2-scalarProfile a b

def refAux (p : Plane) : ℝ := traceAt p.1 p.2/8-verticalAt p.2/2

private theorem aux_bend (a b : ℝ) :
    (bend (a,b)).1 = speedSq a b/8-scalarProfile a b := by
  by_cases h : a^2+b^2=0
  · have ha : a=0 := by nlinarith only [h,sq_nonneg b]
    have hb : b=0 := by nlinarith only [h,sq_nonneg a]
    simp [ha,hb,bend,SprayAffineRetarget.harmonicCos,scalarProfile,speedSq]
  · unfold bend SprayAffineRetarget.harmonicCos scalarProfile speedSq
    dsimp
    field_simp [h]
    ring

theorem aux_chord (p q : Plane × Plane) (t : ℝ) :
    let z := chord bend p q t
    z.2.1-refAux z.1 =
      (1-t)*(p.2.1-refAux p.1)+t*(q.2.1-refAux q.1)+
      t*(1-t)*auxError (q.1.1-p.1.1) (q.1.2-p.1.2) := by
  change (1-t)*p.2.1+t*q.2.1+
    t*(1-t)*(bend (q.1.1-p.1.1,q.1.2-p.1.2)).1 -
    refAux ((1-t)*p.1.1+t*q.1.1,(1-t)*p.1.2+t*q.1.2) = _
  rw [aux_bend]
  unfold refAux traceAt verticalAt auxError speedSq
  ring

abbrev Lift := Plane × Plane

private def left : Lift := (vertex 0,0)
private def right : Lift := (vertex 1,0)
private def apex : Lift := (vertex 2,0)
private def base (x : ℝ) : Lift := chord bend left right ((x+1)/2)

def spanX (y v : ℝ) : ℝ := 2*(1-8*y)*(1/4+v)

private def spoke (y v : ℝ) : Lift :=
  chord bend (base (-1/4-v)) apex (8*y)

/-- Move the original matching foot by v and use an opposite base point
to keep the final projection exactly at (0,y). -/
def lift (y v : ℝ) : Lift :=
  chord bend (spoke y v) (base (spanX y v/2)) (1/2)

private theorem base_proj (x : ℝ) : (base x).1 = (x,0) := by
  ext <;> norm_num [base,chord,left,right,vertex,Prod.smul_mk,smul_eq_mul]
  ring

private theorem base_cap (x : ℝ) : cap (base x).1-(base x).2.2=0 := by
  rw [base,SprayNearBase.cap_chord]
  norm_num [left,right,vertex,cap,verticalAt,SprayOffCenterDonor.mixedAt,defect,auxProfile]

private theorem base_aux (x : ℝ) : (base x).2.1-refAux (base x).1=0 := by
  rw [base,aux_chord]
  norm_num [left,right,vertex,refAux,traceAt,verticalAt,auxError,scalarProfile,speedSq]

private theorem spoke_proj (y v : ℝ) : (spoke y v).1 = (-spanX y v/2,2*y) := by
  simp only [spoke,chord,base_proj]
  ext <;> norm_num [apex,vertex,Matrix.cons_val_two,spanX,Prod.smul_mk,smul_eq_mul] <;> ring

theorem lift_projection (y v : ℝ) : (lift y v).1 = (0,y) := by
  simp only [lift,chord,base_proj,spoke_proj]
  ext <;> norm_num [Prod.smul_mk,smul_eq_mul] <;> ring

theorem lift_defect (y v : ℝ) :
    cap (0,y)-(lift y v).2.2 =
      4*y*(1-8*y)*defect (1/4+v) (1/4)+
        defect (spanX y v) (-2*y)/4 := by
  rw [← lift_projection y v,lift,SprayNearBase.cap_chord,base_cap,spoke,
    SprayNearBase.cap_chord,base_cap,base_proj]
  have h := spoke_proj y v
  unfold spoke at h
  rw [h,base_proj]
  norm_num [apex,vertex,Matrix.cons_val_two,cap,verticalAt,SprayOffCenterDonor.mixedAt]
  congr 1 <;> ring_nf

theorem lift_aux (y v : ℝ) :
    (lift y v).2.1-refAux (0,y) =
      4*y*(1-8*y)*auxError (1/4+v) (1/4)+
        auxError (spanX y v) (-2*y)/4 := by
  rw [← lift_projection y v,lift,aux_chord,base_aux,spoke,aux_chord,base_aux,base_proj]
  have h := spoke_proj y v
  unfold spoke at h
  rw [h,base_proj]
  norm_num [apex,vertex,Matrix.cons_val_two,refAux,traceAt,verticalAt]
  congr 1 <;> ring_nf

theorem admissible_parameters {s σ : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/16) (hσ : |σ| ≤ 1) :
    8*s^2 ∈ Set.Icc (0:ℝ) 1 ∧ |-1/4-σ*s| ≤ 1 ∧
      |spanX (s^2) (σ*s)/2| ≤ 1 ∧ 1/4 ≤ spanX (s^2) (σ*s) := by
  have hs2 : s^2 ≤ (1:ℝ)/256 := by
    have h := pow_le_pow_left₀ hs hs' 2
    norm_num at h
    exact h
  have hv : |σ*s| ≤ 1/16 := by
    rw [abs_mul,abs_of_nonneg hs]
    nlinarith only [mul_le_mul_of_nonneg_right hσ hs,hs']
  have hv' := abs_le.mp hv
  have ha : 3/16 ≤ (1:ℝ)/4+σ*s := by linarith only [hv'.1]
  have hb : (1:ℝ)/4+σ*s ≤ 5/16 := by linarith only [hv'.2]
  have hc : (31:ℝ)/32 ≤ 1-8*s^2 := by linarith only [hs2]
  have hd : 1-8*s^2 ≤ 1 := by linarith only [sq_nonneg s]
  have hplus := mul_le_mul_of_nonneg_right hd (show 0 ≤ 1/4+σ*s by linarith only [ha])
  have hminus := mul_le_mul_of_nonneg_right hc (show 0 ≤ 1/4+σ*s by linarith only [ha])
  refine ⟨⟨by positivity, by linarith only [hs2]⟩,abs_le.mpr ⟨?_,?_⟩,
    abs_le.mpr ⟨?_,?_⟩,?_⟩
  all_goals dsimp [spanX]
  all_goals linarith only [hv'.1,hv'.2,hplus,hminus,ha,hb]

def splitD (a b : ℝ) : ℝ := (a-b)^2/(2*speedSq a b)
def splitA (a b : ℝ) : ℝ := (b^2-a^2)/(2*speedSq a b)

theorem split_factor (a b : ℝ) (h : speedSq a b ≠ 0) :
    defect a b = b^2*splitD a b ∧ auxError a b = b^2*splitA a b := by
  unfold defect auxError splitD splitA scalarProfile auxProfile
  constructor <;> field_simp [h] <;> unfold speedSq <;> ring

def scaledD (σ s : ℝ) : ℝ :=
  σ^2*(1-8*s^2)/(8*speedSq (1/4+σ*s) (1/4))+
    splitD (spanX (s^2) (σ*s)) (-2*s^2)

def scaledA (σ s : ℝ) : ℝ :=
  -σ*(1-8*s^2)*(1/2+σ*s)/(8*speedSq (1/4+σ*s) (1/4))+
    s*splitA (spanX (s^2) (σ*s)) (-2*s^2)

theorem scaled_slice (σ s : ℝ) (hs : s ≠ 0) :
    cap (0,s^2)-(lift (s^2) (σ*s)).2.2=s^4*scaledD σ s ∧
      (lift (s^2) (σ*s)).2.1-refAux (0,s^2)=s^3*scaledA σ s := by
  have h₁ : speedSq (1/4+σ*s) (1/4) ≠ 0 := by
    unfold speedSq
    positivity
  have h₂ : speedSq (spanX (s^2) (σ*s)) (-2*s^2) ≠ 0 := by
    unfold speedSq
    positivity
  have h := split_factor _ _ h₁
  have h' := split_factor _ _ h₂
  constructor
  · rw [lift_defect,h.1,h'.1]
    unfold scaledD splitD
    ring
  · rw [lift_aux,h.2,h'.2]
    unfold scaledA splitA
    ring

theorem scaled_limit (σ : ℝ) :
    Tendsto (scaledD σ) (𝓝 0) (𝓝 (σ^2+1/2)) ∧
      Tendsto (scaledA σ) (𝓝 0) (𝓝 (-σ/2)) := by
  have hD : ContinuousAt (scaledD σ) 0 := by
    unfold scaledD splitD speedSq spanX
    fun_prop (disch := norm_num)
  have hA : ContinuousAt (scaledA σ) 0 := by
    unfold scaledA splitA speedSq spanX
    fun_prop (disch := norm_num)
  have hD0 : scaledD σ 0=σ^2+1/2 := by norm_num [scaledD,splitD,speedSq,spanX]
  have hA0 : scaledA σ 0= -σ/2 := by norm_num [scaledA,splitA,speedSq,spanX]; ring
  exact ⟨hD0 ▸ hD.tendsto,hA0 ▸ hA.tendsto⟩

/-- The common scalar level is attained by vertical interpolation. -/
theorem scalar_equalization {low high target : ℝ} (hl : low < target) (hh : target < high) :
    let t := (target-low)/(high-low)
    0 < t ∧ t < 1 ∧ (1-t)*low+t*high=target := by
  have hn : 0 < high-low := by linarith only [hl,hh]
  refine ⟨div_pos (by linarith only [hl]) hn,(div_lt_one hn).2 (by linarith only [hh]),?_⟩
  dsimp only
  field_simp [hn.ne']
  ring

def sliceWeight (σ s : ℝ) : ℝ := (1-scaledD 0 s)/(scaledD σ s-scaledD 0 s)

def sliceAux (σ s : ℝ) : ℝ :=
  (1-sliceWeight σ s)*scaledA 0 s + sliceWeight σ s*scaledA σ s

def sliceLift (σ s : ℝ) : Lift :=
  chord bend (lift (s^2) 0) (lift (s^2) (σ*s)) (sliceWeight σ s)

theorem slice_values (σ s : ℝ) (hs : s ≠ 0)
    (hl : scaledD 0 s < 1) (hh : 1 < scaledD σ s) :
    0 < sliceWeight σ s ∧ sliceWeight σ s < 1 ∧
      (sliceLift σ s).1 = (0,s^2) ∧ cap (0,s^2)-(sliceLift σ s).2.2=s^4 ∧
      (sliceLift σ s).2.1-refAux (0,s^2)=s^3*sliceAux σ s := by
  have ⟨ht,ht',he⟩ := scalar_equalization hl hh
  change 0 < sliceWeight σ s at ht
  change sliceWeight σ s < 1 at ht'
  change (1-sliceWeight σ s)*scaledD 0 s+sliceWeight σ s*scaledD σ s=1 at he
  have hp : (sliceLift σ s).1 = (0,s^2) := by
    simp only [sliceLift,chord,lift_projection]
    ext <;> simp [Prod.smul_mk,smul_eq_mul]
    ring
  have hd := scaled_slice 0 s hs
  simp only [zero_mul] at hd
  have hd' := scaled_slice σ s hs
  refine ⟨ht,ht',hp,?_,?_⟩
  · rw [← hp,sliceLift,SprayNearBase.cap_chord,lift_projection,lift_projection,
      hd.1,hd'.1]
    simp only [sub_self,defect,auxProfile,zero_pow (by norm_num : (2:ℕ) ≠ 0),
      zero_mul,zero_div,sub_zero,add_zero]
    linear_combination s^4*he
  · rw [← hp,sliceLift,aux_chord,lift_projection,lift_projection,hd.2,hd'.2]
    simp [auxError,scalarProfile,sliceAux]
    ring

theorem slice_limits (σ : ℝ) (hσ : σ^2=1) :
    Tendsto (sliceAux σ) (𝓝 0) (𝓝 (-σ/4)) := by
  obtain ⟨hd,ha⟩ := scaled_limit σ
  obtain ⟨hd0,ha0⟩ := scaled_limit 0
  norm_num at hd0 ha0
  rw [hσ] at hd
  have hc : Tendsto (fun _ : ℝ => (1:ℝ)) (𝓝 0) (𝓝 1) := tendsto_const_nhds
  have h := (hc.sub hd0).div (hd.sub hd0) (by norm_num :
    (1+1/2 : ℝ)-1/2 ≠ 0)
  have hw : Tendsto (sliceWeight σ) (𝓝 0) (𝓝 (1/2)) := by
    norm_num at h
    exact h
  have H := ((hc.sub hw).mul ha0).add (hw.mul ha)
  have he : (1-(1:ℝ)/2)*0+(1/2)*(-σ/2) = -σ/4 := by ring
  rw [he] at H
  exact H

theorem eventual_slice_gap :
    ∀ᶠ s in 𝓝 (0:ℝ), (1/4 : ℝ) < sliceAux (-1) s - sliceAux 1 s := by
  have h := (slice_limits (-1) (by norm_num)).sub (slice_limits 1 (by norm_num))
  exact h.eventually_const_lt (by norm_num)

theorem eventual_equal_slice :
    ∀ᶠ s in 𝓝 (0:ℝ), 0 < s →
      (sliceLift (-1) s).1 = (0,s^2) ∧ (sliceLift 1 s).1 = (0,s^2) ∧
      cap (0,s^2)-(sliceLift (-1) s).2.2=s^4 ∧
      cap (0,s^2)-(sliceLift 1 s).2.2=s^4 ∧ scaledD 0 s < 3/4 ∧
      s^3/4 < (sliceLift (-1) s).2.1-(sliceLift 1 s).2.1 := by
  have h0 := (scaled_limit 0).1.eventually_lt_const (show (0:ℝ)^2+1/2 < 3/4 by norm_num)
  have hm := (scaled_limit (-1)).1.eventually_const_lt (show 1 < (-1:ℝ)^2+1/2 by norm_num)
  have hp := (scaled_limit 1).1.eventually_const_lt (show 1 < (1:ℝ)^2+1/2 by norm_num)
  filter_upwards [h0,hm,hp,eventual_slice_gap] with s hlow hminus hplus hgap hs
  have hl : scaledD 0 s < 1 := hlow.trans (by norm_num)
  obtain ⟨_,_,hmP,hmD,hmA⟩ := slice_values (-1) s hs.ne' hl hminus
  obtain ⟨_,_,hpP,hpD,hpA⟩ := slice_values 1 s hs.ne' hl hplus
  have ht := mul_lt_mul_of_pos_left hgap (show 0 < s^3 by positivity)
  refine ⟨hmP,hpP,hmD,hpD,hlow,?_⟩
  linarith only [ht,hmA,hpA]


theorem slice_width {a b m gap η : ℝ}
    (hgap : 0 < gap) (hη : 0 < η) (hle : η ≤ gap) :
    let t := η/gap
    0 < t ∧ t ≤ 1 ∧
      ((1-t)*m+t*b)-((1-t)*m+t*a) = (η/gap)*(b-a) := by
  dsimp only
  exact ⟨div_pos hη hgap, (div_le_one hgap).2 hle, by ring⟩

theorem slice_width_lower {s gap η a b : ℝ}
    (hs : 0 < s) (hgap : 0 < gap) (hcap : gap ≤ s^4)
    (hη : 0 < η) (hsep : s^3/4 < b-a) :
    η/(4*s) < (η/gap)*(b-a) := by
  calc
    _ = (η/s^4)*(s^3/4) := by field_simp [hs.ne']; ring
    _ < (η/s^4)*(b-a) := mul_lt_mul_of_pos_left hsep (by positivity)
    _ ≤ (η/gap)*(b-a) := by
      apply mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hη.le hgap hcap)
      exact le_of_lt (lt_trans (by positivity) hsep)

end
end KKM.SprayUpperPair

#print axioms KKM.SprayUpperPair.lift_projection
#print axioms KKM.SprayUpperPair.admissible_parameters
#print axioms KKM.SprayUpperPair.scaled_slice
#print axioms KKM.SprayUpperPair.scaled_limit
#print axioms KKM.SprayUpperPair.scalar_equalization
#print axioms KKM.SprayUpperPair.slice_values
#print axioms KKM.SprayUpperPair.eventual_equal_slice
#print axioms KKM.SprayUpperPair.slice_width
#print axioms KKM.SprayUpperPair.slice_width_lower
