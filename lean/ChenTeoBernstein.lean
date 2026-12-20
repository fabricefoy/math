import BernsteinMidpoint
import Mathlib.Logic.Equiv.Fin.Basic

namespace ChenTeo

structure Bernstein where
  degrees : Nat × Nat × Nat
  coefficients : Array Int

namespace Bernstein

def degree (p : Bernstein) (a : Fin 3) : ℕ :=
  ![p.degrees.1, p.degrees.2.1, p.degrees.2.2] a

def gridSize (p : Bernstein) : ℕ :=
  (p.degrees.1+1) * ((p.degrees.2.1+1) * (p.degrees.2.2+1))

def Grid (p : Bernstein) :=
  Fin (p.degrees.1+1) × Fin (p.degrees.2.1+1) × Fin (p.degrees.2.2+1)

def flat (p : Bernstein) : p.Grid ≃ Fin p.gridSize :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

def entry (p : Bernstein) (i j k : ℕ) : ℤ :=
  p.coefficients[(i * (p.degrees.2.1 + 1) + j) * (p.degrees.2.2 + 1) + k]?.getD 0

theorem flat_val (p : Bernstein) (g : p.Grid) :
    (p.flat g).val =
      (g.1.val * (p.degrees.2.1 + 1) + g.2.1.val) * (p.degrees.2.2 + 1) + g.2.2.val := by
  change g.2.2.val + (p.degrees.2.2 + 1) * g.2.1.val +
    ((p.degrees.2.1 + 1) * (p.degrees.2.2 + 1)) * g.1.val = _
  ring

def gridOf (p : Bernstein) (v : Fin 3 → ℕ) (h : ∀ a, v a ≤ p.degree a) : p.Grid :=
  (⟨v 0, Nat.lt_succ_of_le (h 0)⟩, ⟨v 1, Nat.lt_succ_of_le (h 1)⟩, ⟨v 2, Nat.lt_succ_of_le (h 2)⟩)

def Grid.indices {p : Bernstein} (g : p.Grid) : Fin 3 → ℕ :=
  ![g.1.val, g.2.1.val, g.2.2.val]

def axisOf (axis : ℕ) : Fin 3 := ⟨axis % 3, Nat.mod_lt _ (by decide)⟩

def generate (p : Bernstein) (f : p.Grid → ℤ) : Bernstein :=
  ⟨p.degrees, Array.ofFn fun i : Fin p.gridSize => f (p.flat.symm i)⟩

theorem entry_generate (p : Bernstein) (f : p.Grid → ℤ) (g : p.Grid) :
    (p.generate f).entry g.1 g.2.1 g.2.2 = f g := by
  rw [entry, generate, ← p.flat_val g]
  rw [getElem?_pos _ _ (by simp)]
  simp

def coefficientsAt (p : Bernstein) (v : Fin 3 → ℕ) : ℤ :=
  p.entry (v 0) (v 1) (v 2)

/-- A midpoint child. Adjacent row additions clear all denominators.
The final factor clears the same power of two for every entry of the child. -/
def childCoefficient (p : Bernstein) (a : Fin 3) (right : Bool) (g : p.Grid) : ℤ :=
    let v := g.indices
    let k := v a
    let depth := if right then p.degree a - k else k
    let base := if right then k else 0
    BernsteinMidpoint.addRow depth (fun i => p.coefficientsAt (Function.update v a i)) base *
      2 ^ (p.degree a - depth)

def child (p : Bernstein) (a : Fin 3) (right : Bool) : Bernstein :=
  p.generate (childCoefficient p a right)

def split (p : Bernstein) (axis : ℕ) : Bernstein × Bernstein :=
  (p.child (axisOf axis) false, p.child (axisOf axis) true)

/-- A valid coefficient array must have every entry of the degree box. -/
def oneSign (p : Bernstein) : Bool :=
  (p.coefficients.size == p.gridSize) &&
    (p.coefficients.all (0 < ·) || p.coefficients.all (· < 0))

end Bernstein

def verify (fuel axis : Nat) (polys : Array Bernstein) : Bool :=
  polys.any Bernstein.oneSign ||
    match fuel with
    | 0 => false
    | n + 1 =>
      let children := polys.map (·.split axis)
      verify n (axis + 1) (children.map Prod.fst) &&
        verify n (axis + 1) (children.map Prod.snd)

/-- With a nonzero pivot, the pivot minors characterize proportionality. -/
theorem proportional_of_pivot_minors {ι : Type*} (p d : ι → ℝ) (pivot : ι)
    (hp : d pivot ≠ 0) (h : ∀ i, p i * d pivot - p pivot * d i = 0) :
    ∃ c : ℝ, ∀ i, p i = c * d i := by
  refine ⟨p pivot / d pivot, fun i => ?_⟩
  rw [div_mul_eq_mul_div]
  exact (eq_div_iff hp).mpr (sub_eq_zero.mp (h i))

/-- Scaling by a largest coordinate gives a projective chart in the unit cube. -/
theorem exists_dominant_coordinate {n : ℕ} (x : Fin n → ℝ) (hn : ∃ i, x i ≠ 0) :
    ∃ i, x i ≠ 0 ∧ ∀ j, |x j / x i| ≤ 1 := by
  obtain ⟨k, hk⟩ := hn
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_max_image Finset.univ (fun j => |x j|) ⟨k, Finset.mem_univ k⟩
  have himax (j : Fin n) : |x j| ≤ |x i| := hi j (Finset.mem_univ j)
  have hpos : 0 < |x i| := (abs_pos.mpr hk).trans_le (himax k)
  exact ⟨i, abs_pos.mp hpos, fun j => by
    rw [abs_div, div_le_iff₀ hpos, one_mul]
    exact himax j⟩

end ChenTeo
