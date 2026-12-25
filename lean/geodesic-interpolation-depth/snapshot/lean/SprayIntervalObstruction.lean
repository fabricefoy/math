import SpraySmallSeparation
import SprayUpperPair

/-! A local obstruction using the exact two normal profiles. -/

namespace KKM.SprayIntervalObstruction

open SprayNearBase (defect)
open SprayUpperPair (auxError)
open SprayAuxiliaryOverlap (auxProfile scalarProfile speedSq)

noncomputable section

theorem profile_bounds (x v : ℝ) :
    |auxError x v| ≤ v^2/2 ∧ 0 ≤ defect x v ∧ defect x v ≤ v^2 := by
  by_cases h : speedSq x v=0
  · have hs : x^2+v^2=0 := h
    have hx : x=0 := by nlinarith only [hs,sq_nonneg v]
    have hv : v=0 := by nlinarith only [hs,sq_nonneg x]
    simp [hx,hv,auxError,defect,scalarProfile,auxProfile,speedSq]
  have hp : 0 < speedSq x v := by
    exact lt_of_le_of_ne (by unfold speedSq; positivity) (Ne.symm h)
  have hW₀ : 0 ≤ scalarProfile x v := by unfold scalarProfile; positivity
  have hW₁ : scalarProfile x v ≤ v^2 := by
    apply (div_le_iff₀ hp).2
    unfold speedSq
    nlinarith only [sq_nonneg (v^2)]
  have hs : -(speedSq x v)/2 ≤ x*v ∧ x*v ≤ speedSq x v/2 := by
    unfold speedSq
    constructor <;> nlinarith only [sq_nonneg (x+v),sq_nonneg (x-v)]
  have hf : auxProfile x v = (x*v)*(v^2)/speedSq x v := by unfold auxProfile; ring
  have hF₀ : -(v^2/2) ≤ auxProfile x v := by
    rw [hf,le_div_iff₀ hp]
    nlinarith only [mul_le_mul_of_nonneg_right hs.1 (sq_nonneg v)]
  have hF₁ : auxProfile x v ≤ v^2/2 := by
    rw [hf,div_le_iff₀ hp]
    nlinarith only [mul_le_mul_of_nonneg_right hs.2 (sq_nonneg v)]
  refine ⟨abs_le.mpr ⟨?_,?_⟩,?_,?_⟩ <;> simp only [auxError,defect] <;>
    linarith only [hW₀,hW₁,hF₀,hF₁]

def upper (R g x v a : ℝ) : ℝ :=
  -g+R^2*x^2-(R^2+4)*v^2-(a-4*R*x)^2

private theorem upper_difference (R g x₀ x₁ v₀ v₁ a₀ a₁ t α : ℝ) :
    let w := t*(1-t)
    let avg := fun p q : ℝ => (1-t)*p+t*q
    upper R g (avg x₀ x₁) (avg v₀ v₁) (avg a₀ a₁+w*α)-
      avg (upper R g x₀ v₀ a₀) (upper R g x₁ v₁ a₁) =
        w*((a₁-a₀-4*R*(x₁-x₀))^2-R^2*(x₁-x₀)^2+
          (R^2+4)*(v₁-v₀)^2-2*(avg a₀ a₁-4*R*avg x₀ x₁)*α-w*α^2) := by
  dsimp [upper]
  ring

private theorem quadratic_budget {R dx dv da q w α : ℝ}
    (h : (dx=0 ∧ dv=0) ∨ da^2 ≤ R^2*(dx^2+dv^2))
    (hq : |q| ≤ 1) (hv : dv^2 ≤ 1) (hw' : w ≤ 1)
    (hα : |α| ≤ dv^2/2) :
    0 ≤ (da-4*R*dx)^2-R^2*dx^2+(R^2+4)*dv^2-2*q*α-w*α^2 := by
  have hp : 0 ≤ (da-4*R*dx)^2-R^2*dx^2+R^2*dv^2 := by
    rcases h with ⟨rfl,rfl⟩|h
    · simpa using sq_nonneg da
    · nlinarith only [h,sq_nonneg (da-2*R*dx),sq_nonneg (R*dx)]
  have ha : |α| ≤ 1 := by linarith only [hα,hv]
  have ha' : α^2 ≤ |α| := by
    nlinarith only [mul_nonneg (abs_nonneg α) (sub_nonneg.mpr ha),sq_abs α]
  have hn : q*α ≤ |α| := by
    calc
      _ ≤ |q*α| := le_abs_self _
      _ = |q| * |α| := abs_mul _ _
      _ ≤ 1 * |α| := mul_le_mul_of_nonneg_right hq (abs_nonneg α)
      _ = _ := one_mul _
  have hh := mul_le_mul_of_nonneg_right hw' (sq_nonneg α)
  linarith only [hp,ha',hn,hh,hα,sq_nonneg dv]

/-- Upper boundary is preserved under a join with both actual bends.
Vertical joins need no bound on the auxiliary displacement. -/
theorem upper_closed {R g x₀ x₁ v₀ v₁ a₀ a₁ b₀ b₁ t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hr : (x₁=x₀ ∧ v₁=v₀) ∨
      (a₁-a₀)^2 ≤ R^2*((x₁-x₀)^2+(v₁-v₀)^2))
    (hv : (v₁-v₀)^2 ≤ 1)
    (hq₀ : |a₀-4*R*x₀| ≤ 1) (hq₁ : |a₁-4*R*x₁| ≤ 1)
    (hb₀ : b₀ ≤ upper R g x₀ v₀ a₀) (hb₁ : b₁ ≤ upper R g x₁ v₁ a₁) :
    let w := t*(1-t)
    let avg := fun p q : ℝ => (1-t)*p+t*q
    avg b₀ b₁-w*defect (x₁-x₀) (v₁-v₀) ≤
      upper R g (avg x₀ x₁) (avg v₀ v₁)
        (avg a₀ a₁+w*auxError (x₁-x₀) (v₁-v₀)) := by
  let w := t*(1-t)
  let avg := fun p q : ℝ => (1-t)*p+t*q
  let α := auxError (x₁-x₀) (v₁-v₀)
  have hw : 0 ≤ w := mul_nonneg ht (sub_nonneg.mpr ht')
  have hw' : w ≤ 1 := by dsimp [w]; nlinarith only [sq_nonneg t,ht']
  have hq : |avg a₀ a₁-4*R*avg x₀ x₁| ≤ 1 := by
    have he : avg a₀ a₁-4*R*avg x₀ x₁=(1-t)*(a₀-4*R*x₀)+t*(a₁-4*R*x₁) := by
      dsimp [avg]
      ring
    rw [he]
    have h := abs_add_le ((1-t)*(a₀-4*R*x₀)) (t*(a₁-4*R*x₁))
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht'),abs_of_nonneg ht] at h
    linarith only [h,mul_le_mul_of_nonneg_left hq₀ (sub_nonneg.mpr ht'),
      mul_le_mul_of_nonneg_left hq₁ ht]
  have hr' : (x₁-x₀=0 ∧ v₁-v₀=0) ∨
      (a₁-a₀)^2 ≤ R^2*((x₁-x₀)^2+(v₁-v₀)^2) := by
    simpa only [sub_eq_zero] using hr
  have hp := profile_bounds (x₁-x₀) (v₁-v₀)
  have h := quadratic_budget hr' hq hv hw' hp.1
  have h' := mul_nonneg hw h
  have he := upper_difference R g x₀ x₁ v₀ v₁ a₀ a₁ t α
  change _ - _ = w*_ at he
  rw [← he] at h'
  change avg b₀ b₁-w*defect (x₁-x₀) (v₁-v₀) ≤
    upper R g (avg x₀ x₁) (avg v₀ v₁) (avg a₀ a₁+w*α)
  have hD : 0 ≤ t*(1-t)*defect (x₁-x₀) (v₁-v₀) := mul_nonneg hw hp.2.1
  dsimp [avg,w] at h' ⊢
  linarith only [h',hD,mul_le_mul_of_nonneg_left hb₀ (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left hb₁ ht]

theorem band_closed {A g x v a b x' v' a' b' t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : |a|+v^2 ≤ A) (ha' : |a'|+v'^2 ≤ A)
    (hb : -3*g+v^2 ≤ b) (hb' : -3*g+v'^2 ≤ b') :
    let w := t*(1-t)
    let h := (1-t)*v+t*v'
    |(1-t)*a+t*a'+w*auxError (x'-x) (v'-v)|+h^2 ≤ A ∧
      -3*g+h^2 ≤ (1-t)*b+t*b'-w*defect (x'-x) (v'-v) := by
  dsimp only
  have hw := mul_nonneg ht (sub_nonneg.mpr ht')
  have hp := profile_bounds (x'-x) (v'-v)
  have he : ((1-t)*v+t*v')^2+(t*(1-t))*(v'-v)^2=(1-t)*v^2+t*v'^2 := by ring
  have h := (abs_add_le ((1-t)*a+t*a') (t*(1-t)*auxError (x'-x) (v'-v))).trans
    (add_le_add_right (abs_add_le ((1-t)*a) (t*a')) _)
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht'),abs_of_nonneg ht,
    abs_of_nonneg hw] at h
  have hh := mul_le_mul_of_nonneg_left hp.1 hw
  have hN := mul_nonneg hw (sq_nonneg (v'-v))
  constructor
  · linarith only [h,he,hh,hN,mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht'),
      mul_le_mul_of_nonneg_left ha' ht]
  · linarith only [he,mul_le_mul_of_nonneg_left hp.2.2 hw,
      mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht'),mul_le_mul_of_nonneg_left hb' ht]

abbrev Point := (ℝ × ℝ) × (ℝ × ℝ)

def inPatch (R g A r : ℝ) (p : Point) : Prop :=
  |p.1.1| ≤ r ∧ |p.1.2| ≤ r ∧ |p.2.1|+p.1.2^2 ≤ A ∧
  -3*g+p.1.2^2 ≤ p.2.2 ∧ p.2.2 ≤ upper R g p.1.1 p.1.2 p.2.1

def patchJoin (p q : Point) (t : ℝ) : Point :=
  SprayAuxiliaryIntervals.chord
    (fun w : ℝ × ℝ => (auxError w.1 w.2,-defect w.1 w.2)) p q t

private theorem abs_average {t u v r : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : |u| ≤ r) (hv : |v| ≤ r) :
    |(1-t)*u+t*v| ≤ r := by
  have h := abs_add_le ((1-t)*u) (t*v)
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht'),abs_of_nonneg ht] at h
  linarith only [h,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left hv ht]

theorem patch_closed {R g A r t : ℝ} (p q : Point)
    (hr : r ≤ 1/2) (hR : 0 ≤ R) (hbox : A+4*R*r ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hp : inPatch R g A r p) (hq : inPatch R g A r q)
    (hjoin : p.1=q.1 ∨ (q.2.1-p.2.1)^2 ≤
      R^2*((q.1.1-p.1.1)^2+(q.1.2-p.1.2)^2)) :
    inPatch R g A r (patchJoin p q t) := by
  obtain ⟨hpX,hpV,hpa,hpb,hpG⟩ := hp
  obtain ⟨hqX,hqV,hqa,hqb,hqG⟩ := hq
  have bound : ∀ {x v a : ℝ}, |x| ≤ r → |a|+v^2 ≤ A → |a-4*R*x| ≤ 1 := by
    intro x v a hx ha
    have h := abs_sub a (4*R*x)
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*R)] at h
    linarith only [h,ha,hbox,sq_nonneg v,mul_le_mul_of_nonneg_left hx
      (by positivity : 0 ≤ 4*R)]
  have hv : |q.1.2-p.1.2| ≤ 1 := by
    linarith only [abs_sub q.1.2 p.1.2,hpV,hqV,hr]
  have hv' : (q.1.2-p.1.2)^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hv 2
  have hj : (q.1.1=p.1.1 ∧ q.1.2=p.1.2) ∨
      (q.2.1-p.2.1)^2 ≤ R^2*((q.1.1-p.1.1)^2+(q.1.2-p.1.2)^2) := by
    rcases hjoin with e|h
    · exact Or.inl ⟨congrArg Prod.fst e.symm,congrArg Prod.snd e.symm⟩
    · exact Or.inr h
  obtain ⟨ha,hb⟩ := band_closed ht ht' hpa hqa hpb hqb
    (x:=p.1.1) (x':=q.1.1)
  have hG := upper_closed ht ht' hj hv' (bound hpX hpa) (bound hqX hqa) hpG hqG
  simp only [inPatch,patchJoin,SprayAuxiliaryIntervals.chord,Prod.smul_mk,Prod.fst_add,
    Prod.snd_add,Prod.fst_sub,Prod.snd_sub,smul_eq_mul,mul_neg,← sub_eq_add_neg]
  exact ⟨abs_average ht ht' hpX hqX,abs_average ht ht' hpV hqV,ha,hb,hG⟩


theorem tube_budget {y₀ a D Y : ℝ} (hy : 0 < y₀) (hy' : y₀ ≤ 1/64)
    (ha : a^2 ≤ y₀^3/256) (hD₀ : y₀^2/4 ≤ D) (hD₁ : D ≤ 3*y₀^2/2)
    (hY : y₀/8 ≤ Y) :
    a^2+D^2 ≤ Y*D := by
  have hD := show 0 ≤ D by nlinarith only [hD₀,sq_nonneg y₀]
  have h : y₀/16 ≤ Y-D := by
    nlinarith only [hY,hD₁,mul_le_mul_of_nonneg_left hy' hy.le]
  have h₁ := mul_le_mul_of_nonneg_right h hD
  have h₂ := mul_le_mul_of_nonneg_left hD₀ (show 0 ≤ y₀/16 by positivity)
  nlinarith only [h₁,h₂,ha,show 0 ≤ y₀^3 by positivity]

theorem roof_unique (R g x v a : ℝ) :
    upper R g x v a ≤ upper R g x v (4*R*x) ∧
      (upper R g x v a=upper R g x v (4*R*x) ↔ a=4*R*x) := by
  constructor
  · unfold upper
    nlinarith only [sq_nonneg (a-4*R*x)]
  · constructor
    · intro h
      unfold upper at h
      nlinarith only [h,sq_nonneg (a-4*R*x)]
    · rintro rfl
      rfl

theorem roof_in_band {R g A x v : ℝ} (hg : 0 ≤ g) (ha : |4*R*x| ≤ A/2)
    (hv : v^2 ≤ A/2) (hc : (R^2+4)*v^2 ≤ g/8) (hv' : v^2 ≤ g/8) :
    |4*R*x|+v^2 ≤ A ∧ -3*g+v^2 ≤ upper R g x v (4*R*x) := by
  refine ⟨by linarith only [ha,hv],?_⟩
  unfold upper
  nlinarith only [hg,hc,hv',mul_nonneg (sq_nonneg R) (sq_nonneg x)]


theorem contact_gain (R g d : ℝ) :
    (upper R g d 0 (4*R*d)+upper R g (-d) 0 (4*R*(-d)))/2-
      upper R g 0 0 0 = R^2*d^2 := by unfold upper; ring

theorem excess_lower {R L K d jump : ℝ} (hR : R=1+L+K)
    (hd : 0 < d) (hj : 8*R*d-2*K*d ≤ jump) :
    6*R*d ≤ max 0 (jump-2*L*d) := by
  have h := le_max_right 0 (jump-2*L*d)
  have he : 8*R*d-2*K*d-2*L*d=6*R*d+2*d := by rw [hR]; ring
  linarith only [hj,h,he,hd]

theorem beats_every_quadratic {R d E c : ℝ} (hd : 0 < d) (hsmall : c*d < 6*R)
    (hE : 6*R*d ≤ E) : c*d^2 < E := by
  have h := mul_lt_mul_of_pos_right hsmall hd
  nlinarith only [h,hE]

end
end KKM.SprayIntervalObstruction

#print axioms KKM.SprayIntervalObstruction.profile_bounds
#print axioms KKM.SprayIntervalObstruction.upper_closed
#print axioms KKM.SprayIntervalObstruction.band_closed
#print axioms KKM.SprayIntervalObstruction.tube_budget
#print axioms KKM.SprayIntervalObstruction.roof_unique
#print axioms KKM.SprayIntervalObstruction.contact_gain
#print axioms KKM.SprayIntervalObstruction.excess_lower
#print axioms KKM.SprayIntervalObstruction.roof_in_band
#print axioms KKM.SprayIntervalObstruction.beats_every_quadratic
#print axioms KKM.SprayIntervalObstruction.patch_closed
