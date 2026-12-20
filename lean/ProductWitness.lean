import Std

namespace KKM.ProductWitness

def first (x y z : Int) : Int := x + y + z
def second (x y z : Int) : Int := x - y - z
def third (x y z : Int) : Int := -x + y - z
def fourth (x y z : Int) : Int := -x - y + z

/-- Necessary constraints for the convex hull of the selected square corners.
    Coordinates are scaled so each corner coordinate is plus or minus unit. -/
def horizontalBounds (a b c d : Bool) (x y unit : Int) : Prop :=
  (c = false → d = false → x = unit) ∧
  (a = false → b = false → x = -unit) ∧
  (b = false → d = false → y = unit) ∧
  (a = false → c = false → y = -unit) ∧
  (d = false → 0 ≤ x + y) ∧
  (c = false → 0 ≤ x - y) ∧
  (b = false → 0 ≤ -x + y) ∧
  (a = false → 0 ≤ -x - y)

def labelCount (a b c d : Bool) : Nat :=
  a.toNat + b.toNat + c.toNat + d.toNat

/-- The interval hull of one or two heights preserves a common sign.
    For three or four heights, the hull consists of the selected heights. -/
def verticalBounds (a b c d : Bool) (z unit : Int) : Prop :=
  (b = false → c = false → unit ≤ z) ∧
  (a = false → d = false → z ≤ -unit) ∧
  (3 ≤ labelCount a b c d →
    ((a = true ∨ d = true) ∧ unit ≤ z) ∨
    ((b = true ∨ c = true) ∧ z ≤ -unit))

theorem covering_margin {a b c d : Bool} {x y z unit : Int}
    (nonempty : a = true ∨ b = true ∨ c = true ∨ d = true)
    (horizontal : horizontalBounds a b c d x y unit)
    (vertical : verticalBounds a b c d z unit) :
    (a = true ∧ unit ≤ first x y z) ∨
    (b = true ∧ unit ≤ second x y z) ∨
    (c = true ∧ unit ≤ third x y z) ∨
    (d = true ∧ unit ≤ fourth x y z) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [horizontalBounds, verticalBounds, labelCount, first, second, third, fourth] <;>
    omega

theorem no_open_intersection (x y z : Int) :
    ¬ (0 < first x y z ∧ 0 < second x y z ∧
      0 < third x y z ∧ 0 < fourth x y z) := by
  simp only [first, second, third, fourth]
  omega

theorem no_closed_intersection (x y z threshold : Int) (positive : 0 < threshold) :
    ¬ (threshold ≤ first x y z ∧ threshold ≤ second x y z ∧
      threshold ≤ third x y z ∧ threshold ≤ fourth x y z) := by
  simp only [first, second, third, fourth]
  omega

#print axioms covering_margin
#print axioms no_open_intersection
#print axioms no_closed_intersection

end KKM.ProductWitness
