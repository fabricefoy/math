import ChenTeoDiskFibers
import ChenTeoCollapsedOrbit

open ChenTeo.RodChart
open ChenTeo.CollapsedOrbit
open ChenTeo.DiskFibers

local instance : Fact (0 < circumference) := ⟨mul_pos (by norm_num [circumference]) Real.pi_pos⟩

namespace ChenTeo.FiberCompatibility
noncomputable section

private theorem angle_injective : Function.Injective (AddCircle.toCircle (T := circumference)) := by
  have h : circumference ≠ 0 := ne_of_gt (show 0 < circumference from Fact.out)
  intro a b hab
  apply (AddCircle.homeomorphCircle h).injective
  simpa only [AddCircle.homeomorphCircle_apply] using hab

theorem fiber_iff (p q : CutOrbit) :
    ChenTeo.DiskFibers.fiber p.val.2.1 p.val.2.2.1 q.val.2.1 q.val.2.2.1
      p.val.1.toCircle p.val.2.2.2.toCircle q.val.1.toCircle q.val.2.2.2.toCircle ↔
      related p q := by
  unfold ChenTeo.DiskFibers.fiber related
  change (_ ∧ _ ∧ (_ → _) ∧ (_ → _) ∧ (_ → _)) ↔
    (p.val.2.1 = q.val.2.1 ∧ p.val.2.2.1 = q.val.2.2.1 ∧
      ((p.val.2.1 ≠ -1 ∧ p.val.2.1 ≠ -(65/72) ∧ p.val.2.2.1 ≠ -1) → p.val.1 = q.val.1) ∧
      ((p.val.2.1 ≠ -(65/72) ∧ p.val.2.2.1 ≠ -(39/25)) → p.val.2.2.2 = q.val.2.2.2) ∧
      ((p.val.2.1 = -(65/72) ∧ p.val.2.2.1 ≠ -(39/25) ∧ p.val.2.2.1 ≠ -1) →
        p.val.1 + p.val.2.2.2 = q.val.1 + q.val.2.2.2))
  simp only [← AddCircle.toCircle_add, angle_injective.eq_iff]

def in01 (p : CutOrbit) : Prop := p.val.2.1 < -(65/72 : ℝ) ∧ p.val.2.2.1 < -1
def in21 (p : CutOrbit) : Prop := -1 < p.val.2.1 ∧ p.val.2.2.1 < -1
def in23 (p : CutOrbit) : Prop := -1 < p.val.2.1 ∧ -(39/25 : ℝ) < p.val.2.2.1

def polar01 (p : CutOrbit) := chart01 p.val.2.1 p.val.2.2.1 p.val.1.toCircle p.val.2.2.2.toCircle
def polar21 (p : CutOrbit) := chart21 p.val.2.1 p.val.2.2.1 p.val.1.toCircle p.val.2.2.2.toCircle
def polar23 (p : CutOrbit) := chart23 p.val.2.1 p.val.2.2.1 p.val.1.toCircle p.val.2.2.2.toCircle

theorem polar01_eq_iff {p q : CutOrbit} (hp : in01 p) (hq : in01 q) :
    polar01 p = polar01 q ↔ related p q := by
  exact (fiber01 p.property.1.1.1 hp.1 p.property.1.2.1 hp.2
    q.property.1.1.1 hq.1 q.property.1.2.1 hq.2).trans (fiber_iff p q)

theorem polar21_eq_iff {p q : CutOrbit} (hp : in21 p) (hq : in21 q) :
    polar21 p = polar21 q ↔ related p q := by
  exact (fiber21 hp.1 p.property.1.1.2 p.property.1.2.1 hp.2
    hq.1 q.property.1.1.2 q.property.1.2.1 hq.2).trans (fiber_iff p q)

theorem polar23_eq_iff {p q : CutOrbit} (hp : in23 p) (hq : in23 q) :
    polar23 p = polar23 q ↔ related p q := by
  exact (fiber23 hp.1 p.property.1.1.2 hp.2 p.property.1.2.2
    hq.1 q.property.1.1.2 hq.2 q.property.1.2.2).trans (fiber_iff p q)

theorem polar01_project {p q : CutOrbit} (hp : in01 p) (hq : in01 q) :
    polar01 p = polar01 q ↔ project p = project q :=
  (polar01_eq_iff hp hq).trans (project_eq_iff p q).symm

theorem polar21_project {p q : CutOrbit} (hp : in21 p) (hq : in21 q) :
    polar21 p = polar21 q ↔ project p = project q :=
  (polar21_eq_iff hp hq).trans (project_eq_iff p q).symm

theorem polar23_project {p q : CutOrbit} (hp : in23 p) (hq : in23 q) :
    polar23 p = polar23 q ↔ project p = project q :=
  (polar23_eq_iff hp hq).trans (project_eq_iff p q).symm

theorem overlap01_21 {p q : CutOrbit} (hp : in01 p) (hq : in01 q)
    (hp' : in21 p) (hq' : in21 q) : polar01 p = polar01 q ↔ polar21 p = polar21 q :=
  (polar01_eq_iff hp hq).trans (polar21_eq_iff hp' hq').symm

theorem overlap01_23 {p q : CutOrbit} (hp : in01 p) (hq : in01 q)
    (hp' : in23 p) (hq' : in23 q) : polar01 p = polar01 q ↔ polar23 p = polar23 q :=
  (polar01_eq_iff hp hq).trans (polar23_eq_iff hp' hq').symm

theorem overlap21_23 {p q : CutOrbit} (hp : in21 p) (hq : in21 q)
    (hp' : in23 p) (hq' : in23 q) : polar21 p = polar21 q ↔ polar23 p = polar23 q :=
  (polar21_eq_iff hp hq).trans (polar23_eq_iff hp' hq').symm

theorem rectangles_cover (p : CutOrbit) : in01 p ∨ in21 p ∨ in23 p := by
  have hx := p.property.1.1
  have hy := p.property.1.2
  have hg := p.property.2
  change 0 < p.val.2.1 - p.val.2.2.1 at hg
  unfold in01 in21 in23
  rcases lt_or_eq_of_le hx.2 with h | h
  · by_cases k : p.val.2.2.1 < -1
    · exact Or.inl ⟨h,k⟩
    · right; right
      exact ⟨by linarith, by linarith⟩
  · right
    by_cases k : p.val.2.2.1 < -1
    · exact Or.inl ⟨by linarith,k⟩
    · exact Or.inr ⟨by linarith,by linarith⟩

#print axioms fiber_iff
#print axioms polar01_eq_iff
#print axioms polar21_eq_iff
#print axioms polar23_eq_iff
#print axioms polar01_project
#print axioms polar21_project
#print axioms polar23_project
#print axioms overlap01_21
#print axioms overlap01_23
#print axioms overlap21_23
#print axioms rectangles_cover

end
end ChenTeo.FiberCompatibility
