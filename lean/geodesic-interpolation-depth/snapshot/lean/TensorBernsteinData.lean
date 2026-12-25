/-! Integer arithmetic for replaying tensor Bernstein certificates. -/

namespace KKM.TensorBernstein

abbrev Tensor (α : Type) : List Nat → Type
  | [] => α
  | n :: ns => Vector (Tensor α ns) (n+1)

def zip {α β γ : Type} (f : α → β → γ) : {ds : List Nat} →
    Tensor α ds → Tensor β ds → Tensor γ ds
  | [], a, b => f a b
  | _ :: _, a, b => Vector.ofFn fun j => zip f a[j] b[j]

def map {α β : Type} (f : α → β) : {ds : List Nat} → Tensor α ds → Tensor β ds
  | [], a => f a
  | _ :: _, a => a.map (map f)

def every {α : Type} (p : α → Bool) : {ds : List Nat} → Tensor α ds → Bool
  | [], a => p a
  | _ :: _, a => a.toArray.all (every p)

/-- Adjacent summation with division rounded toward negative infinity. -/
def mean (a b : Int) : Int := (a+b)/2

def mid {ds : List Nat} : Tensor Int ds → Tensor Int ds → Tensor Int ds := zip mean

def clampIndex (n j : Nat) : Fin (n+1) := ⟨min j n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

def stepRow {n : Nat} {ds : List Nat}
    (a : Vector (Tensor Int ds) (n+1)) : Vector (Tensor Int ds) (n+1) :=
  Vector.ofFn fun j => mid a[j] a[clampIndex n (j+1)]

def rows {n : Nat} {ds : List Nat} (a : Vector (Tensor Int ds) (n+1)) :
    Nat → List (Vector (Tensor Int ds) (n+1))
  | 0 => [a]
  | k + 1 => a :: rows (stepRow a) k

def outerChild {n : Nat} {ds : List Nat} (right : Bool)
    (a : Vector (Tensor Int ds) (n+1)) : Vector (Tensor Int ds) (n+1) :=
  let table := rows a n
  Vector.ofFn fun j =>
    if right then (table[n-j.val]?.getD a)[j]
    else (table[j.val]?.getD a)[0]

def child (axis : Nat) (right : Bool) : {ds : List Nat} → Tensor Int ds → Tensor Int ds
  | [], a => a
  | _ :: _, a => match axis with
    | 0 => outerChild right a
    | k+1 => a.map (child k right)

def endpoint (n : Nat) (r : Bool) : Fin (n+1) :=
  if r then ⟨n, Nat.lt_succ_self n⟩ else 0

def faceDegrees (axis : Nat) : List Nat → List Nat
  | [] => []
  | n :: ns => match axis with
    | 0 => 0 :: ns
    | a+1 => n :: faceDegrees a ns

def face (axis : Nat) (r : Bool) : {ds : List Nat} → Tensor Int ds → Tensor Int (faceDegrees axis ds)
  | [], a => cast (by cases axis <;> rfl) a
  | n :: _, a => match axis with
    | 0 => Vector.ofFn fun _ => a[endpoint n r]
    | k+1 => a.map (face k r)

def dominated (axis : Nat) (r : Bool) : {ds : List Nat} → Tensor Int ds → Bool
  | [], _ => true
  | n :: _, a => match axis with
    | 0 => a.toArray.all fun b => every id (zip (fun u v : Int => decide (u ≤ v)) a[endpoint n r] b)
    | k+1 => a.toArray.all (dominated k r)

/-- Replay a prefix certificate. Zero is a positive leaf, 1–7 are split
axes, and 8–21 are the two endpoint choices for each of the seven axes. -/
def verify : Nat → {ds : List Nat} → Tensor Int ds → List Nat → Option (List Nat)
  | 0, _, _, _ => none
  | _+1, _, _, [] => none
  | fuel+1, _, a, k :: ks =>
    if k = 0 then
      if every (fun c : Int => 0 < c) a then some ks else none
    else if k ≤ 7 then do
      let tail ← verify fuel (child (k-1) false a) ks
      verify fuel (child (k-1) true a) tail
    else
      let right := decide (15 ≤ k)
      let axis := if right then k-15 else k-8
      if dominated axis right a then verify fuel (face axis right a) ks else none

end KKM.TensorBernstein
