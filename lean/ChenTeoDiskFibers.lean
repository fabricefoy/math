import ChenTeoDiskTransitions
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

open scoped Topology
namespace ChenTeo.DiskFibers
noncomputable section

def disk (r : ℝ) (u : Circle) : ℂ := (r : ℂ) * (u : ℂ)

theorem disk_eq {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (u v : Circle) :
    disk r u = disk s v ↔ r = s ∧ (r ≠ 0 → u = v) := by
  constructor
  · intro he
    have hn := congrArg norm he
    have hrs : r = s := by
      simpa [disk, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr, abs_of_nonneg hs, Circle.norm_coe] using hn
    refine ⟨hrs, ?_⟩
    intro hr'
    apply Subtype.ext
    apply mul_left_cancel₀ (show (r : ℂ) ≠ 0 by exact_mod_cast hr')
    simpa only [disk, ← hrs] using he
  · rintro ⟨rfl, hu⟩
    by_cases hr' : r = 0
    · simp [disk, hr']
    · rw [hu hr']

def blow (r s : ℝ) (u v : Circle) : ℂ × ℂ := (disk r u, disk s v)
theorem blow_eq {r s r' s' : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hr' : 0 ≤ r') (hs' : 0 ≤ s') (u v u' v' : Circle) :
    blow r s u v = blow r' s' u' v' ↔
      r = r' ∧ s = s' ∧ (r ≠ 0 → u = u') ∧ (s ≠ 0 → v = v') := by
  simp only [blow, Prod.mk.injEq, disk_eq hr hr', disk_eq hs hs']
  tauto

def chart01 (x y : ℝ) (u v : Circle) :=
  blow (Real.sqrt (x+1)) (Real.sqrt (y+39/25)) u v
def chart21 (x y : ℝ) (u v : Circle) :=
  blow (Real.sqrt (-(65/72)-x)) (Real.sqrt (y+39/25)) u (u*v)
def chart23 (x y : ℝ) (u v : Circle) :=
  blow (Real.sqrt (-(65/72)-x)) (Real.sqrt (-1-y)) v⁻¹ (u*v)

def fiber (x y x' y' : ℝ) (u v u' v' : Circle) : Prop :=
  x=x' ∧ y=y' ∧
    ((x ≠ -1 ∧ x ≠ -(65/72) ∧ y ≠ -1) → u=u') ∧
    ((x ≠ -(65/72) ∧ y ≠ -(39/25)) → v=v') ∧
    ((x = -(65/72) ∧ y ≠ -(39/25) ∧ y ≠ -1) → u*v=u'*v')

private theorem sqrt_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt a = Real.sqrt b ↔ a = b := by
  constructor
  · intro h
    have := congrArg (fun t : ℝ => t^2) h
    simpa [Real.sq_sqrt ha, Real.sq_sqrt hb] using this
  · rintro rfl
    rfl

private theorem sqrt_ne {a : ℝ} (ha : 0 ≤ a) : Real.sqrt a ≠ 0 ↔ a ≠ 0 := by
  simp [Real.sqrt_eq_zero', ha]

private theorem blow_sqrt_eq {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (u v u' v' : Circle) :
    blow (Real.sqrt a) (Real.sqrt b) u v = blow (Real.sqrt c) (Real.sqrt d) u' v' ↔
      a=c ∧ b=d ∧ (a≠0 → u=u') ∧ (b≠0 → v=v') := by
  rw [blow_eq (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), sqrt_eq ha hc, sqrt_eq hb hd,
    sqrt_ne ha, sqrt_ne hb]

theorem chart01_eq {x y x' y' : ℝ} {u v u' v' : Circle}
    (hx : -1 ≤ x) (hy : -(39/25 : ℝ) ≤ y)
    (hx' : -1 ≤ x') (hy' : -(39/25 : ℝ) ≤ y') :
    chart01 x y u v = chart01 x' y' u' v' ↔
      x=x' ∧ y=y' ∧ (x≠ -1 → u=u') ∧ (y≠ -(39/25 : ℝ) → v=v') := by
  have h (a : ℝ) : a+1 ≠ 0 ↔ a ≠ -1 := by constructor <;> intro hh he <;> apply hh <;> linarith
  have k (a : ℝ) : a+39/25 ≠ 0 ↔ a ≠ -(39/25 : ℝ) := by
    constructor <;> intro hh he <;> apply hh <;> linarith
  unfold chart01
  rw [blow_sqrt_eq (by linarith) (by linarith) (by linarith) (by linarith),
    h, k]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨by linarith, by linarith, h₃,h₄⟩
  · rintro ⟨rfl,rfl,h₃,h₄⟩
    exact ⟨rfl,rfl,h₃,h₄⟩

theorem chart21_eq {x y x' y' : ℝ} {u v u' v' : Circle}
    (hx : x ≤ -(65/72 : ℝ)) (hy : -(39/25 : ℝ) ≤ y)
    (hx' : x' ≤ -(65/72 : ℝ)) (hy' : -(39/25 : ℝ) ≤ y') :
    chart21 x y u v = chart21 x' y' u' v' ↔
      x=x' ∧ y=y' ∧ (x≠ -(65/72 : ℝ) → u=u') ∧
        (y≠ -(39/25 : ℝ) → u*v=u'*v') := by
  have h (a : ℝ) : -(65/72 : ℝ)-a ≠ 0 ↔ a ≠ -(65/72 : ℝ) := by
    constructor <;> intro hh he <;> apply hh <;> linarith
  have k (a : ℝ) : a+39/25 ≠ 0 ↔ a ≠ -(39/25 : ℝ) := by
    constructor <;> intro hh he <;> apply hh <;> linarith
  unfold chart21
  rw [blow_sqrt_eq (by linarith) (by linarith) (by linarith) (by linarith), h, k]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨by linarith, by linarith, h₃,h₄⟩
  · rintro ⟨rfl,rfl,h₃,h₄⟩
    exact ⟨rfl,rfl,h₃,h₄⟩

theorem chart23_eq {x y x' y' : ℝ} {u v u' v' : Circle}
    (hx : x ≤ -(65/72 : ℝ)) (hy : y ≤ -1)
    (hx' : x' ≤ -(65/72 : ℝ)) (hy' : y' ≤ -1) :
    chart23 x y u v = chart23 x' y' u' v' ↔
      x=x' ∧ y=y' ∧ (x≠ -(65/72 : ℝ) → v=v') ∧
        (y≠ -1 → u*v=u'*v') := by
  have h (a : ℝ) : -(65/72 : ℝ)-a ≠ 0 ↔ a ≠ -(65/72 : ℝ) := by
    constructor <;> intro hh he <;> apply hh <;> linarith
  have k (a : ℝ) : -1-a ≠ 0 ↔ a ≠ -1 := by
    constructor <;> intro hh he <;> apply hh <;> linarith
  unfold chart23
  rw [blow_sqrt_eq (by linarith) (by linarith) (by linarith) (by linarith), h, k]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨by linarith, by linarith, fun hh => inv_injective (h₃ hh),h₄⟩
  · rintro ⟨rfl,rfl,h₃,h₄⟩
    exact ⟨rfl,rfl,fun hh => congrArg Inv.inv (h₃ hh),h₄⟩

theorem fiber01 {x y x' y' : ℝ} {u v u' v' : Circle}
    (hx : -1 ≤ x) (hx₁ : x < -(65/72 : ℝ)) (hy : -(39/25 : ℝ) ≤ y) (hy₁ : y < -1)
    (hx' : -1 ≤ x') (hx₁' : x' < -(65/72 : ℝ))
    (hy' : -(39/25 : ℝ) ≤ y') (hy₁' : y' < -1) :
    chart01 x y u v = chart01 x' y' u' v' ↔ fiber x y x' y' u v u' v' := by
  rw [chart01_eq hx hy hx' hy']
  unfold fiber
  simp [hx₁.ne, hy₁.ne, show x ≠ -(65/72 : ℝ) from hx₁.ne]

theorem fiber21 {x y x' y' : ℝ} {u v u' v' : Circle}
    (hx : -1 < x) (hx₁ : x ≤ -(65/72 : ℝ)) (hy : -(39/25 : ℝ) ≤ y) (hy₁ : y < -1)
    (hx' : -1 < x') (hx₁' : x' ≤ -(65/72 : ℝ))
    (hy' : -(39/25 : ℝ) ≤ y') (hy₁' : y' < -1) :
    chart21 x y u v = chart21 x' y' u' v' ↔ fiber x y x' y' u v u' v' := by
  rw [chart21_eq hx₁ hy hx₁' hy']
  by_cases he : x = x'
  swap
  · simp [fiber, he]
  subst x'
  by_cases hf : y = y'
  swap
  · simp [fiber, hf]
  subst y'
  unfold fiber
  by_cases h : x = -(65/72 : ℝ)
  · by_cases k : y = -(39/25 : ℝ)
    · simp [h,k]
    · simp [h,k,hy₁.ne] <;> norm_num
  · by_cases k : y = -(39/25 : ℝ)
    · simp [h,k,show x ≠ -1 from hx.ne'] <;> norm_num
    · simp [h,k,hy₁.ne,show x ≠ -1 from hx.ne']
      intro hu
      subst u'
      simp

theorem fiber23 {x y x' y' : ℝ} {u v u' v' : Circle}
    (hx : -1 < x) (hx₁ : x ≤ -(65/72 : ℝ)) (hy : -(39/25 : ℝ) < y) (hy₁ : y ≤ -1)
    (hx' : -1 < x') (hx₁' : x' ≤ -(65/72 : ℝ))
    (hy' : -(39/25 : ℝ) < y') (hy₁' : y' ≤ -1) :
    chart23 x y u v = chart23 x' y' u' v' ↔ fiber x y x' y' u v u' v' := by
  rw [chart23_eq hx₁ hy₁ hx₁' hy₁']
  by_cases he : x = x'
  swap
  · simp [fiber, he]
  subst x'
  by_cases hf : y = y'
  swap
  · simp [fiber, hf]
  subst y'
  unfold fiber
  by_cases h : x = -(65/72 : ℝ)
  · by_cases k : y = -1
    · simp [h,k]
    · simp [h,k,hy.ne'] <;> norm_num
  · by_cases k : y = -1
    · simp [h,k,show x ≠ -1 from hx.ne'] <;> norm_num
    · simp [h,k,hy.ne',show x ≠ -1 from hx.ne']
      constructor
      · rintro ⟨hv,hu⟩
        exact ⟨mul_right_cancel (hu.trans (by rw [hv])),hv⟩
      · rintro ⟨hu,hv⟩
        exact ⟨hv,congrArg₂ (· * ·) hu hv⟩

#print axioms disk_eq
#print axioms fiber01
#print axioms fiber21
#print axioms fiber23
end
end ChenTeo.DiskFibers
