import LorentzianElevenEvents
import Mathlib.Data.ZMod.Basic

/-! Exact rank of the scalar-augmented ten-event observation derivative. -/

open Matrix
open scoped BigOperators

namespace KKM.LorentzianTenEvents

open LorentzianSixPlane LorentzianElevenEvents

abbrev Observations := Fin 46 → ℝ
abbrev Variables := Fin 56 → ℝ

/-- The chronological witness obtained by dropping the last pair sum. -/
private def eventsData : Array (Array ℤ) :=
  #[#[0,0,0,0], #[100,0,0,0], #[200,1,0,0], #[300,1,0,0], #[400,0,1,0],
    #[500,0,1,0], #[600,1,1,0], #[800,0,0,1], #[900,0,0,1], #[1000,1,0,1]]

def events : Fin 10 → Fin 4 → ℤ := fun i j => (eventsData[i.val]!)[j.val]!

theorem chronology (i j : Fin 10) (h : i < j) :
    let d := events j-events i
    0 < d 0 ∧ (d 1)^2+(d 2)^2+(d 3)^2 < (d 0)^2 := by
  revert i j
  native_decide

private def intervalPairsData : Array (Fin 10 × Fin 10) :=
  #[(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9),
    (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (2,3),
    (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (3,4), (3,5), (3,6),
    (3,7), (3,8), (3,9), (4,5), (4,6), (4,7), (4,8), (4,9), (5,6),
    (5,7), (5,8), (5,9), (6,7), (6,8), (6,9), (7,8), (7,9), (8,9)]

def intervalPairs : Fin 45 → Fin 10 × Fin 10 := fun i => intervalPairsData[i.val]!

def sign (k : Fin 4) : ℤ := if k = 0 then -1 else 1

def positionIndex (j : Fin 9) (k : Fin 4) : Fin 56 :=
  ⟨4*j.val+k.val, by omega⟩

def curvatureIndex (i : Fin 20) : Fin 56 := ⟨36+i.val, by omega⟩

private def slotLo : Fin 6 → Fin 4 := ![0,0,0,1,1,2]
private def slotHi : Fin 6 → Fin 4 := ![1,2,3,2,3,3]

private def w (i j : Fin 10) (p : Fin 6) : ℤ :=
  events i (slotLo p)*events j (slotHi p) - events i (slotHi p)*events j (slotLo p)

private def rowPairData : Array (Fin 6 × Fin 6) :=
  #[(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (1,1), (1,2), (1,3), (1,4),
    (1,5), (2,2), (2,4), (2,5), (3,3), (3,4), (3,5), (4,4), (4,5), (5,5)]

private def rowPair : Fin 20 → Fin 6 × Fin 6 := fun i => rowPairData[i.val]!

private def curvatureEntry (i j : Fin 10) (k : Fin 20) : ℤ :=
  let p := rowPair k
  let base := (if p.1 = p.2 then 1 else 2)*w i j p.1*w i j p.2
  base + (if k = 9 then 2 else if k = 5 then -2 else 0)*w i j 2*w i j 3

/-- Scalar uses the contraction of g(R(a,b)b,a) with the two inverse
metric factors. This is minus the contraction in the alternating slot order. -/
def scalarEntry (k : Fin 20) : ℤ :=
  let p := rowPair k
  if p.1 = p.2 then -2*sign (slotLo p.1)*sign (slotHi p.1) else 0

/-- The first 45 rows differentiate three times the normalized signed
intervals. The last row differentiates scalar curvature. -/
def derivativeEntries : Matrix (Fin 46) (Fin 56) ℤ := of fun i k =>
  if hi : i.val < 45 then
    let (u,v) := intervalPairs ⟨i.val,hi⟩
    if hk : k.val < 36 then
      let a : Fin 4 := ⟨k.val % 4, by omega⟩
      6*sign a*(events v a-events u a)*
        ((if k.val/4+1 = v.val then 1 else 0)-(if k.val/4+1 = u.val then 1 else 0))
    else
      curvatureEntry u v ⟨k.val-36, by omega⟩
  else
    if hk : k.val < 36 then 0 else scalarEntry ⟨k.val-36, by omega⟩

private def minorColumnsData : Array (Fin 56) :=
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 32, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 47, 48, 50, 51, 53, 55]

private def minorColumns : Fin 46 → Fin 56 := fun i => minorColumnsData[i.val]!

-- Entries of a modular inverse in row order. Its product is verified below.
private def inverseEntries : Array ℕ :=
  (("486 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0"
      ++ " " ++ "673 673 336 0 0 0 841 990 656 336 673 0 0 0 168 673 168 841 0 0 0 168 841 0 0 0 0 841 168 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0"
      ++ " " ++ "502 0 0 839 2 0 841 168 0 0 0 170 1007 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 670 0 840 169 0 0 337 672 0 0 0 0 0 0 0 0"
      ++ " " ++ "167 0 0 0 0 0 841 355 0 0 0 0 0 0 168 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 841 0 0 0"
      ++ " " ++ "37 0 486 0 0 0 523 918 168 0 523 0 0 0 486 37 486 0 0 0 0 486 523 0 0 0 0 523 486 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0"
      ++ " " ++ "337 841 336 0 0 0 673 971 303 0 673 0 0 0 336 337 336 0 0 0 0 336 673 0 0 0 0 673 336 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0"
      ++ " " ++ "331 165 2 161 6 674 508 333 168 676 1007 343 331 335 333 676 0 0 174 1003 0 333 676 0 331 678 0 676 333 0 335 335 840 0 169 674 337 0 672 0 0 0 0 0 0 0"
      ++ " " ++ "339 841 335 0 0 0 506 857 842 0 674 0 0 0 335 339 335 0 0 0 0 503 674 0 0 0 0 674 335 0 0 0 0 0 0 0 0 0 0 0 0 0 0 841 0 0"
      ++ " " ++ "560 523 972 0 0 0 523 918 168 486 37 0 0 0 486 37 486 0 0 0 0 486 523 0 0 0 0 523 486 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0"
      ++ " " ++ "506 505 840 0 0 0 505 952 959 504 1 0 0 0 504 1 504 0 0 0 0 504 505 0 0 0 0 505 504 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0"
      ++ " " ++ "498 502 506 832 176 842 340 501 168 507 335 513 329 167 333 676 0 0 174 835 0 333 676 0 499 678 0 676 333 0 837 167 671 169 169 842 674 672 672 0 0 0 0 0 0 0"
      ++ " " ++ "845 506 502 0 0 0 170 371 1 503 339 0 0 0 503 339 167 0 0 0 0 503 506 0 0 0 0 842 335 0 0 0 0 0 0 0 0 0 0 0 0 0 673 673 168 0"
      ++ " " ++ "264 0 0 264 745 0 523 486 0 0 0 745 264 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 190 0 412 597 0 0 74 935 0 0 0 0 0 0 0 0"
      ++ " " ++ "675 508 670 844 671 503 502 936 438 333 339 334 1 674 339 1007 672 0 162 6 841 339 670 0 678 331 0 670 339 0 332 506 840 338 840 335 337 335 337 0 0 0 0 0 0 0"
      ++ " " ++ "664 0 0 496 345 0 337 672 0 0 0 345 664 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 325 0 333 676 0 0 339 670 0 0 0 0 0 0 0 0"
      ++ " " ++ "928 535 140 530 480 840 542 207 503 812 867 143 865 1 805 875 338 865 166 338 505 164 3 842 2 335 672 4 670 335 864 841 503 674 0 336 0 0 0 0 0 0 206 841 336 84"
      ++ " " ++ "787 0 0 787 222 0 523 486 0 0 0 222 787 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 190 0 412 597 0 0 74 935 0 0 0 0 0 0 0 0"
      ++ " " ++ "676 4 165 508 839 671 334 917 85 669 3 838 674 506 507 671 840 673 162 174 673 507 502 0 510 331 168 502 507 0 332 506 840 338 840 335 337 335 337 0 0 0 0 0 0 0"
      ++ " " ++ "999 0 0 999 851 0 169 840 0 0 0 10 999 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 154 0 164 845 0 0 676 333 0 0 0 0 0 0 0 0"
      ++ " " ++ "928 535 140 698 312 840 542 562 503 812 867 143 865 1 805 875 338 865 166 338 505 164 3 842 2 335 672 4 670 335 864 841 0 0 0 336 503 674 0 0 0 0 712 841 336 84"
      ++ " " ++ "787 0 0 264 259 486 37 395 168 0 0 745 750 523 486 37 486 0 523 486 0 486 523 0 486 523 0 523 486 0 190 0 412 597 0 0 74 935 0 0 0 0 0 0 0 0"
      ++ " " ++ "339 676 670 3 335 671 166 898 741 333 339 334 337 338 675 335 1008 0 667 342 0 675 334 0 5 1004 0 334 675 0 332 506 840 338 840 335 337 335 337 0 0 0 0 0 0 0"
      ++ " " ++ "658 333 339 993 688 169 845 1005 168 676 670 688 658 672 333 676 0 0 343 666 0 333 676 0 1003 6 0 676 333 0 660 503 164 676 169 674 676 670 672 0 0 0 0 0 0 0"
      ++ " " ++ "918 529 818 686 492 672 885 723 1008 818 189 155 853 1 125 883 1 865 178 326 505 158 9 842 999 347 672 347 327 335 864 841 0 0 0 336 0 0 0 503 674 0 543 1 1008 84"
      ++ " " ++ "486 0 0 0 0 0 486 577 0 0 0 0 0 0 523 486 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0"
      ++ " " ++ "336 841 0 0 0 0 168 374 538 0 0 0 0 0 673 336 0 0 0 0 0 168 0 841 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0"
      ++ " " ++ "335 0 0 0 0 0 167 487 0 0 0 0 0 0 674 335 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0"
      ++ " " ++ "0 0 0 0 0 0 0 54 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0"
      ++ " " ++ "337 337 504 0 0 0 673 523 353 336 673 0 0 0 336 673 0 673 0 0 0 336 0 673 0 0 0 673 168 168 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0"
      ++ " " ++ "0 0 0 0 0 0 0 0 654 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0"
      ++ " " ++ "213 213 796 0 0 0 0 0 0 796 213 0 0 0 0 0 0 213 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0"
      ++ " " ++ "213 611 398 611 398 0 0 0 0 398 611 398 611 0 0 0 0 0 398 611 0 0 0 0 611 398 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0"
      ++ " " ++ "213 611 398 0 0 0 611 398 0 398 611 0 0 0 398 611 0 0 0 0 0 398 611 0 0 0 0 611 398 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0"
      ++ " " ++ "671 222 227 338 111 560 0 0 0 227 333 671 898 449 0 0 0 893 671 898 449 0 0 0 338 111 560 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0"
      ++ " " ++ "106 666 792 0 0 0 338 111 560 792 777 0 0 0 671 898 449 328 0 0 0 671 898 449 0 0 0 338 111 560 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0"
      ++ " " ++ "444 222 787 444 79 486 787 708 523 787 222 42 444 523 745 787 486 0 79 930 0 708 301 0 444 565 0 787 222 0 0 0 0 523 486 0 486 0 523 523 486 0 0 0 0 0"
      ++ " " ++ "213 0 0 213 796 0 0 0 0 0 0 796 213 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 213 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0"
      ++ " " ++ "213 0 0 611 398 0 611 398 0 0 0 398 611 0 398 611 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 398 611 0 0 611 398 0 0 0 0 0 0 0 0"
      ++ " " ++ "782 782 787 111 449 449 0 0 0 227 222 449 0 560 0 0 0 0 227 782 0 0 0 0 222 787 0 0 0 0 338 560 0 0 0 449 0 0 0 0 0 0 0 0 0 0"
      ++ " " ++ "217 1004 565 893 153 972 449 74 486 5 444 639 333 37 597 898 523 0 42 967 0 972 37 0 444 565 0 0 0 0 0 0 560 935 523 0 412 111 486 37 972 0 0 0 0 0"
      ++ " " ++ "213 0 0 0 0 0 213 796 0 0 0 0 0 0 796 213 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 213 0 0 0"
      ++ " " ++ "217 1004 565 0 0 0 333 227 449 5 444 0 0 0 227 222 560 0 0 0 0 5 1004 0 0 0 0 444 565 0 0 0 0 0 0 0 0 0 0 0 0 0 338 560 449 0"
      ++ " " ++ "1007 1008 1005 998 6 5 0 0 0 1007 8 10 1005 1003 0 0 0 12 13 999 1006 0 0 0 997 8 4 0 0 0 2 1008 0 0 0 2 0 0 0 0 0 0 0 0 0 0"
      ++ " " ++ "4 7 995 493 7 509 499 3 507 997 20 11 1003 1004 5 1007 1006 26 517 1000 501 511 1004 503 997 8 4 1003 4 2 0 0 504 1 504 0 1 1007 1 504 1 504 0 0 0 0"
      ++ " " ++ "26 31 969 0 0 0 986 14 9 971 48 0 0 0 22 997 999 56 0 0 0 25 991 1002 0 0 0 985 16 8 0 0 0 0 0 0 0 0 0 0 0 0 2 1008 2 0"
      ++ " " ++ "615 183 840 224 790 1004 236 782 1000 836 157 786 217 6 774 225 10 145 996 10 3 984 18 7 12 1001 1005 24 993 1001 211 1 0 0 0 1007 0 0 0 0 0 0 211 1 1007 504").splitOn " ").map (fun s => s.toNat?.getD 0) |>.toArray

private def minor : Matrix (Fin 46) (Fin 46) ℤ :=
  derivativeEntries.submatrix id minorColumns

private def inverseInt (inv : Array ℕ) (i j : Fin 46) : ℤ := inv[46*i.val+j.val]!

private def inverseCertificate : Matrix (Fin 46) (Fin 46) (ZMod 1009) :=
  of fun i j => inverseInt inverseEntries i j

private def cache (A : Matrix (Fin 46) (Fin 46) ℤ) : Array (Array ℤ) :=
  Array.ofFn fun i => Array.ofFn fun j => A i j

private def cacheEntry (A : Array (Array ℤ)) (i j : Fin 46) : ℤ := (A[i.val]!)[j.val]!

private theorem cache_entry (A : Matrix (Fin 46) (Fin 46) ℤ) (i j : Fin 46) :
    cacheEntry (cache A) i j = A i j := by
  simp [cacheEntry,cache,getElem!_pos,Array.getElem_ofFn,i.isLt,j.isLt]

private def productEntry (A : Array (Array ℤ)) (inv : Array ℕ) (i j : Fin 46) : ℤ :=
  ∑ k, cacheEntry A i k*inverseInt inv k j

private def checkInverse (A : Array (Array ℤ)) (inv : Array ℕ) : Bool :=
  (List.finRange 46).all fun i => (List.finRange 46).all fun j =>
    decide (productEntry A inv i j % 1009 = if i = j then 1 else 0)

private theorem checkInverse_passes : checkInverse (cache minor) inverseEntries = true := by
  native_decide

private theorem modular_inverse :
    minor.map (Int.castRingHom (ZMod 1009)) * inverseCertificate = 1 := by
  apply Matrix.ext
  intro i j
  have h := checkInverse_passes
  unfold checkInverse at h
  simp only [List.all_eq_true,decide_eq_true_eq] at h
  have hentry : productEntry (cache minor) inverseEntries i j % 1009 =
      if i = j then 1 else 0 := h i (List.mem_finRange i) j (List.mem_finRange j)
  have he := congrArg (fun z : ℤ => (z : ZMod 1009)) hentry
  dsimp only at he
  have hm : ((productEntry (cache minor) inverseEntries i j % (1009 : ℤ) : ℤ) : ZMod 1009) =
      (productEntry (cache minor) inverseEntries i j : ZMod 1009) :=
    ZMod.intCast_mod _ 1009
  have he := hm.symm.trans he
  simpa only [Matrix.mul_apply,Matrix.map_apply,Int.coe_castRingHom,Matrix.one_apply,
    inverseCertificate,of_apply,productEntry,cache_entry,Int.cast_sum,Int.cast_mul,apply_ite,
    Int.cast_one,Int.cast_zero] using he

private theorem det_ne_zero_of_modular_inverse {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (C : Matrix n n (ZMod 1009))
    (hC : A.map (Int.castRingHom (ZMod 1009)) * C = 1) : A.det ≠ 0 := by
  intro h
  have ht := congrArg Matrix.det hC
  rw [Matrix.det_mul] at ht
  change (((Int.castRingHom (ZMod 1009)).mapMatrix A).det)*C.det = _ at ht
  rw [← RingHom.map_det,h,map_zero,zero_mul,Matrix.det_one] at ht
  exact (show (0 : ZMod 1009) ≠ 1 by decide) ht

private theorem minor_det_nonzero : minor.det ≠ 0 :=
  det_ne_zero_of_modular_inverse minor inverseCertificate modular_inverse

private theorem real_det_unit {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (h : A.det ≠ 0) :
    IsUnit (A.map (Int.castRingHom ℝ)).det := by
  change IsUnit (((Int.castRingHom ℝ).mapMatrix A).det)
  rw [← RingHom.map_det,Int.coe_castRingHom,isUnit_iff_ne_zero,Int.cast_ne_zero]
  exact h

noncomputable def augmentedDerivative : Variables →L[ℝ] Observations :=
  LinearMap.toContinuousLinearMap ((derivativeEntries.map (Int.castRingHom ℝ)).mulVecLin)

private theorem surjective_of_minor {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (A : Matrix n m ℝ) (select : n → m) (hcol : Function.Injective select)
    (hdet : IsUnit (A.submatrix id select).det) :
    Function.Surjective A.mulVec := by
  classical
  let M := A.submatrix id select
  intro y
  let z := M⁻¹ *ᵥ y
  let q : m → ℝ := fun k => if h : ∃ i, select i = k then z h.choose else 0
  refine ⟨q,?_⟩
  change A *ᵥ q = y
  have hq (i : n) : q (select i) = z i := by
    have h : ∃ j, select j = select i := ⟨i,rfl⟩
    rw [show q (select i) = z h.choose from dif_pos h, hcol h.choose_spec]
  have he : A *ᵥ q = M *ᵥ z := by
    funext i
    simp only [Matrix.mulVec,dotProduct]
    calc
      _ = ∑ k ∈ Finset.univ.image select, A i k*q k := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro k _ hk
        have h : ¬ ∃ j, select j = k := by simpa using hk
        simp [q,h]
      _ = _ := by
        rw [Finset.sum_image (s := Finset.univ) (g := select) (f := fun k => A i k*q k)
          (fun _ _ _ _ h => hcol h)]
        exact Finset.sum_congr rfl fun j _ => by rw [hq]; rfl
  rw [he,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv M hdet,Matrix.one_mulVec]

theorem augmentedDerivative_surjective : Function.Surjective augmentedDerivative := by
  have hcol : Function.Injective minorColumns := by
    have h : ∀ i j : Fin 46, minorColumns i = minorColumns j → i = j := by native_decide
    exact h
  let A := derivativeEntries.map (Int.castRingHom ℝ)
  have hM : A.submatrix id minorColumns = minor.map (Int.castRingHom ℝ) := by
    apply Matrix.ext
    intro i j
    rfl
  have hunit : IsUnit (A.submatrix id minorColumns).det := by
    rw [hM]
    exact real_det_unit minor minor_det_nonzero
  exact surjective_of_minor A minorColumns hcol hunit

theorem rank_augmentedDerivative :
    Module.finrank ℝ (LinearMap.range (augmentedDerivative : Variables →ₗ[ℝ] Observations)) = 46 := by
  have h : LinearMap.range (augmentedDerivative : Variables →ₗ[ℝ] Observations) = ⊤ :=
    LinearMap.range_eq_top.mpr augmentedDerivative_surjective
  rw [h,finrank_top,Module.finrank_fin_fun]

def realEvent (i : Fin 10) : V := fun k => events i k

noncomputable def positionPart (z : Variables) (i : Fin 10) (k : Fin 4) : ℝ :=
  if h : i.val = 0 then 0 else z (positionIndex ⟨i.val-1, by omega⟩ k)

noncomputable def coefficientPart (z : Variables) : Coefficients :=
  fun i => z (curvatureIndex i)

private theorem positionPart_sum (z : Variables) (i : Fin 10) (k : Fin 4) :
    (∑ j : Fin 9, if j.val+1 = i.val then z (positionIndex j k) else 0) = positionPart z i k := by
  by_cases h : i.val = 0
  · simp [positionPart,h]
  · let j : Fin 9 := ⟨i.val-1,by omega⟩
    have h' (l : Fin 9) : l.val+1 = i.val ↔ l = j := by
      rw [← Fin.val_inj]
      change l.val+1 = i.val ↔ l.val = i.val-1
      omega
    simp [positionPart,h,h',j]

private theorem wedge_intCast (i j : Fin 10) (p : Fin 6) :
    (w i j p : ℝ) = wedge (realEvent i) (realEvent j) p := by
  simp only [w,realEvent,wedge,Int.cast_sub,Int.cast_mul]
  rfl

set_option maxRecDepth 4096 in
private theorem tensor_slot_reading (c : Coefficients) (u : Fin 6 → ℝ) :
    (∑ k : Fin 20,
      ((if (rows k).1 = (rows k).2 then 1 else 2)*u (rows k).1*u (rows k).2 +
        (if k = 9 then 2 else if k = 5 then -2 else 0)*u 2*u 3)*c k) =
      ∑ p : Fin 6, u p * ∑ q : Fin 6, coefficients c p q*u q := by
  simp only [rows,coefficients,Fin.sum_univ_succ,Matrix.cons_val_zero,
    Matrix.cons_val_succ,Finset.univ_unique,Fin.default_eq_zero,Finset.sum_singleton]
  norm_num [Fin.ext_iff,Fin.val_succ,Fin.reduceEq,Fin.coe_ofNat_eq_mod,Fin.val_natCast]
  simp only [
    show (2 : Fin 5).succ = (3 : Fin 6) by rfl,
    show (2 : Fin 4).succ.succ = (4 : Fin 6) by rfl,
    show (2 : Fin 3).succ.succ.succ = (5 : Fin 6) by rfl,
    show (2 : Fin 19).succ = (3 : Fin 20) by rfl,
    show (2 : Fin 18).succ.succ = (4 : Fin 20) by rfl,
    show (2 : Fin 17).succ.succ.succ = (5 : Fin 20) by rfl,
    show (2 : Fin 16).succ.succ.succ.succ = (6 : Fin 20) by rfl,
    show (2 : Fin 15).succ.succ.succ.succ.succ = (7 : Fin 20) by rfl,
    show (2 : Fin 14).succ.succ.succ.succ.succ.succ = (8 : Fin 20) by rfl,
    show (2 : Fin 13).succ.succ.succ.succ.succ.succ.succ = (9 : Fin 20) by rfl,
    show (2 : Fin 12).succ.succ.succ.succ.succ.succ.succ.succ = (10 : Fin 20) by rfl,
    show (2 : Fin 11).succ.succ.succ.succ.succ.succ.succ.succ.succ = (11 : Fin 20) by rfl,
    show (2 : Fin 10).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ = (12 : Fin 20) by rfl,
    show (2 : Fin 9).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ = (13 : Fin 20) by rfl,
    show (2 : Fin 8).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ = (14 : Fin 20) by rfl,
    show (2 : Fin 7).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ = (15 : Fin 20) by rfl,
    show (2 : Fin 6).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ = (16 : Fin 20) by rfl,
    show (2 : Fin 5).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ = (17 : Fin 20) by rfl,
    show (2 : Fin 4).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ = (18 : Fin 20) by rfl,
    show (2 : Fin 3).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ = (19 : Fin 20) by rfl]
  simp only [show (3 : Fin 6).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ = (17 : Fin 20) by rfl,
    show (4 : Fin 6).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ = (18 : Fin 20) by rfl,
    show (5 : Fin 6).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ = (19 : Fin 20) by rfl]
  ring

set_option maxRecDepth 4096 in
private theorem curvatureEntry_sum (i j : Fin 10) (c : Coefficients) :
    (∑ k : Fin 20, (curvatureEntry i j k : ℝ)*c k) =
      tensor c (realEvent i) (realEvent j) (realEvent i) (realEvent j) := by
  have hr (k : Fin 20) : rowPair k = rows k := by fin_cases k <;> decide
  let u := wedge (realEvent i) (realEvent j)
  change _ = ∑ p : Fin 6, u p * ∑ q : Fin 6, coefficients c p q*u q
  rw [← tensor_slot_reading]
  apply Finset.sum_congr rfl
  intro k _
  unfold curvatureEntry
  rw [hr]
  have cast1 : (Int.cast (if (rows k).1 = (rows k).2 then 1 else 2) : ℝ) =
      if (rows k).1 = (rows k).2 then 1 else 2 := by split <;> norm_cast
  have cast2 : (Int.cast (if k = 9 then 2 else if k = 5 then -2 else 0) : ℝ) =
      if k = 9 then 2 else if k = 5 then -2 else 0 := by split_ifs <;> norm_cast
  simp only [Int.cast_add,Int.cast_mul,cast1,cast2,wedge_intCast,u]

/-- The interval rows in coordinate form, with the position part and the
curvature variation in the sign convention of the interval expansion. -/
theorem augmentedDerivative_interval (z : Variables) (i : Fin 45) :
    let (a,b) := intervalPairs i
    augmentedDerivative z i.castSucc =
      (∑ k : Fin 4, 6*(sign k : ℝ)*(realEvent b k-realEvent a k)*
        (positionPart z b k-positionPart z a k)) +
      tensor (coefficientPart z) (realEvent a) (realEvent b) (realEvent a) (realEvent b) := by
  let a := (intervalPairs i).1
  let b := (intervalPairs i).2
  change (∑ k : Fin 56, (derivativeEntries i.castSucc k : ℝ)*z k) = _
  rw [Fin.sum_univ_add (a := 36) (b := 20)]
  have hr : (i.castSucc : ℕ) < 45 := i.isLt
  have h₁ (k : Fin 20) :
      derivativeEntries i.castSucc (k.natAdd 36) = curvatureEntry a b k := by
    have hk : ¬ ((k.natAdd 36 : Fin 56) : ℕ) < 36 := by rw [Fin.coe_natAdd]; omega
    simp only [derivativeEntries,Matrix.of_apply,dif_pos hr,dif_neg hk]
    change curvatureEntry a b ⟨36+k.val-36, by omega⟩ = curvatureEntry a b k
    congr 1
    apply Fin.ext
    simp
  simp only [h₁]
  change (∑ k : Fin 36, (derivativeEntries i.castSucc (k.castAdd 20) : ℝ)*z (k.castAdd 20)) +
      (∑ k : Fin 20, (curvatureEntry a b k : ℝ)*coefficientPart z k) = _
  rw [curvatureEntry_sum]
  congr 1
  let f := fun k : Fin 36 => (derivativeEntries i.castSucc (k.castAdd 20) : ℝ)*z (k.castAdd 20)
  let weight := fun k : Fin 4 => 6*(sign k : ℝ)*(realEvent b k-realEvent a k)
  let g := fun (p : Fin 9 × Fin 4) => weight p.2 *
    ((if p.1.val+1 = b.val then z (positionIndex p.1 p.2) else 0) -
      (if p.1.val+1 = a.val then z (positionIndex p.1 p.2) else 0))
  have he : (∑ k, f k) = ∑ p, g p := by
    symm
    apply Fintype.sum_equiv finProdFinEquiv g f
    rintro ⟨p,k⟩
    have hix : ((finProdFinEquiv (p,k)).castAdd 20 : Fin 56) = positionIndex p k := by
      apply Fin.ext
      change k.val+4*p.val = 4*p.val+k.val
      omega
    simp only [f,g,hix,derivativeEntries,Matrix.of_apply,dif_pos hr]
    have hk : ((positionIndex p k : Fin 56) : ℕ) < 36 := by change 4*p.val+k.val < 36; omega
    rw [dif_pos hk]
    have hm : (⟨(positionIndex p k).val % 4, by omega⟩ : Fin 4) = k := by
      apply Fin.ext
      change (4*p.val+k.val)%4 = k.val
      omega
    have hd : (positionIndex p k).val / 4 + 1 = p.val + 1 := by
      change (4*p.val+k.val)/4+1 = _
      omega
    rw [hm,hd]
    change weight k * ((if p.val+1 = b.val then z (positionIndex p k) else 0) -
      (if p.val+1 = a.val then z (positionIndex p k) else 0)) =
      ((6*sign k*(events b k-events a k)*
        ((if p.val+1 = b.val then 1 else 0)-(if p.val+1 = a.val then 1 else 0)) : ℤ) : ℝ)
        * z (positionIndex p k)
    unfold weight realEvent
    split_ifs <;> push_cast <;> ring

  rw [he]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp only [g,← Finset.mul_sum, Finset.sum_sub_distrib,positionPart_sum,weight]
  rfl


end KKM.LorentzianTenEvents
