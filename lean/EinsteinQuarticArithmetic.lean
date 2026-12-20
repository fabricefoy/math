import Lean

/-! Integer arithmetic for the quartic range certificate. -/
namespace KKM.EinsteinQuarticArithmetic

abbrev I := Fin 4
abbrev Tensor := I → I → I → I → Int
abbrev SparseRow := List (Fin 100 × Int)

def flat (m n b d : I) : Fin 256 :=
  ⟨64*m.val + 16*n.val + 4*b.val + d.val, by omega⟩
def applyFlat {K : Type} (A : I → I → I → I → K) (i : Fin 256) : K :=
  A (Fin.ofNat' 4 (i.val / 64)) (Fin.ofNat' 4 (i.val / 16))
    (Fin.ofNat' 4 (i.val / 4)) (Fin.ofNat' 4 i.val)
def pack (A : Tensor) : Array Int :=
  Array.ofFn fun r : Fin 256 => applyFlat A r

def readPacked (data : Array Int) (m n b d : I) : Int :=
  data[(flat m n b d).val]!

structure PackedJet where
  metric : Array Int
  connection : Array Int
  curvature : Array Int
  deriving Inhabited

def lowerFast (A B : PackedJet) : Tensor :=
  let a := readPacked A.metric
  let c := readPacked A.connection
  let h := readPacked B.connection
  let r := readPacked B.curvature
  let side (m n a' b c' d k : I) :=
    (c n c' a' k - 2 * a n a' c' k) * h m k b d +
      (c m c' a' k - 2 * a m a' c' k) * h n k b d
  let sum4 (f : I → Int) := f 0 + f 1 + f 2 + f 3
  fun m n b d => sum4 fun x =>
    sum4 (side m n x b x d) - sum4 (side m n b x x d) -
      sum4 (fun k => c m k n x * r k b x d + c m k n b * r x k x d +
        c m k n x * r x b k d + c m k n d * r x b x k)

def qtable (A B : PackedJet) : Array Int :=
  let AB := lowerFast A B
  let BA := lowerFast B A
  pack (fun m n b d => AB m n b d + BA m n b d)

def pairChecked (prediction : Array SparseRow) (rows : Array Nat)
    (basis : Array PackedJet) (i j : Fin 100) : Bool :=
  let q := qtable basis[i.val]! basis[j.val]!
  (List.finRange 256).all fun r =>
    2 * q[r.val]! == (prediction[r.val]!.map fun p => p.2 * (q[rows[p.1.val]!]!)).sum

def pairsChecked (prediction : Array SparseRow) (rows : Array Nat)
    (basis : Array PackedJet) : Bool :=
  (List.finRange 100).all fun i =>
    (List.finRange 100).all (pairChecked prediction rows basis i)

end KKM.EinsteinQuarticArithmetic
