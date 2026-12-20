import LorentzianTenEventAmbiguity
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Order.Interval.Set.Infinite

/-! The certified minor is nonzero on an open dense set of marked configurations. -/

open Filter Matrix Set
open scoped Topology BigOperators Polynomial

namespace KKM.LorentzianTenEvents

open LorentzianSixPlane LorentzianElevenEvents
open private rowPair curvatureEntry wedge_intCast tensor_slot_reading
  minorColumns minor minor_det_nonzero real_det_unit surjective_of_minor
  positionPart_sum from LorentzianTenEventRank

/-- The nine free positions, with a tenth event marked at the origin. -/
abbrev Positions (A : Type*) := Fin 9 → Fin 4 → A

def eventPosition {A : Type*} [Zero A] (X : Positions A) : Fin 10 → Fin 4 → A :=
  Fin.cases 0 X

@[simp] theorem eventPosition_zero {A : Type*} [Zero A] (X : Positions A) :
    eventPosition X 0 = 0 := rfl

def witnessPositions : Positions ℝ := fun i => realEvent i.succ

theorem eventPosition_witness : eventPosition witnessPositions = realEvent := by
  funext i
  refine Fin.cases ?_ (fun j => rfl) i
  have h : ∀ k : Fin 4, events 0 k = 0 := by native_decide
  funext j
  change 0 = (events 0 j : ℝ)
  rw [h,Int.cast_zero]

private def bivector {A : Type*} [CommRing A] (a b : Fin 4 → A) (i : Fin 6) : A :=
  a (lo i) * b (hi i) - a (hi i) * b (lo i)

private def tensorEntry {A : Type*} [CommRing A] (u : Fin 6 → A) (k : Fin 20) : A :=
  (if (rows k).1 = (rows k).2 then 1 else 2) * u (rows k).1 * u (rows k).2 +
    (if k = 9 then 2 else if k = 5 then -2 else 0) * u 2 * u 3

/-- The scalar-augmented derivative matrix, evaluated over a real or
polynomial coefficient ring. Rows agree with the original integer certificate. -/
noncomputable def derivativeMatrix {A : Type*} [CommRing A] (X : Positions A) :
    Matrix (Fin 46) (Fin 56) A := of fun i k =>
  if hi : i.val < 45 then
    let (u,v) := intervalPairs ⟨i.val,hi⟩
    if hk : k.val < 36 then
      let a : Fin 4 := ⟨k.val % 4, by omega⟩
      6 * (sign a : A) * (eventPosition X v a - eventPosition X u a) *
        ((if k.val/4+1 = v.val then 1 else 0) - (if k.val/4+1 = u.val then 1 else 0))
    else
      tensorEntry (bivector (eventPosition X u) (eventPosition X v)) ⟨k.val-36, by omega⟩
  else
    if hk : k.val < 36 then 0 else (scalarEntry ⟨k.val-36, by omega⟩ : A)

private theorem curvatureEntry_witness (i j : Fin 10) (k : Fin 20) :
    tensorEntry (bivector (realEvent i) (realEvent j)) k = (curvatureEntry i j k : ℝ) := by
  have hp : rowPair k = rows k := by fin_cases k <;> decide
  have cast1 : (Int.cast (if (rows k).1 = (rows k).2 then 1 else 2) : ℝ) =
      if (rows k).1 = (rows k).2 then 1 else 2 := by split <;> norm_cast
  have cast2 : (Int.cast (if k = 9 then 2 else if k = 5 then -2 else 0) : ℝ) =
      if k = 9 then 2 else if k = 5 then -2 else 0 := by split_ifs <;> norm_cast
  simp only [curvatureEntry,hp,Int.cast_add,Int.cast_mul,cast1,cast2,wedge_intCast,
    tensorEntry,bivector,wedge]

theorem derivativeMatrix_witness :
    derivativeMatrix witnessPositions = derivativeEntries.map (Int.castRingHom ℝ) := by
  ext i k
  simp only [derivativeMatrix,derivativeEntries,Matrix.map_apply,Matrix.of_apply,eventPosition_witness]
  by_cases hi : i.val < 45
  · simp only [dif_pos hi]
    by_cases hk : k.val < 36
    · simp only [dif_pos hk,realEvent,Int.coe_castRingHom,Int.cast_mul,Int.cast_sub,Int.cast_ofNat]
      split_ifs <;> norm_num
    · simp only [dif_neg hk]
      exact curvatureEntry_witness _ _ _
  · simp only [dif_neg hi]
    by_cases hk : k.val < 36 <;> simp [hk]

noncomputable def augmentedDerivativeAt (X : Positions ℝ) : Variables →L[ℝ] Observations :=
  LinearMap.toContinuousLinearMap (derivativeMatrix X).mulVecLin

theorem augmentedDerivativeAt_witness :
    augmentedDerivativeAt witnessPositions = augmentedDerivative := by
  unfold augmentedDerivativeAt augmentedDerivative
  rw [derivativeMatrix_witness]

private theorem map_derivativeMatrix {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (X : Positions A) :
    (derivativeMatrix X).map f = derivativeMatrix (fun i j => f (X i j)) := by
  have he (i : Fin 10) (j : Fin 4) :
      f (eventPosition X i j) = eventPosition (fun a b => f (X a b)) i j := by
    refine Fin.cases ?_ (fun k => rfl) i
    simp [eventPosition]
  ext i k
  simp only [Matrix.map_apply,derivativeMatrix,Matrix.of_apply]
  by_cases hi : i.val < 45
  · simp only [dif_pos hi]
    by_cases hk : k.val < 36
    · simp only [dif_pos hk,map_mul,map_sub,map_intCast,map_ofNat,he]
      split_ifs <;> simp
    · simp only [dif_neg hk,tensorEntry,bivector,map_add,map_mul,map_sub,he]
      split_ifs <;> simp only [map_zero,map_one,map_ofNat,map_neg,zero_mul,add_zero,one_mul]
  · simp only [dif_neg hi]
    by_cases hk : k.val < 36 <;> simp [hk]

/-- The same square minor as in the exact modular certificate. -/
noncomputable def configurationMinor (X : Positions ℝ) : ℝ :=
  ((derivativeMatrix X).submatrix id minorColumns).det

theorem configurationMinor_witness : configurationMinor witnessPositions ≠ 0 := by
  rw [configurationMinor,derivativeMatrix_witness]
  have h : (derivativeEntries.map (Int.castRingHom ℝ)).submatrix id minorColumns =
      minor.map (Int.castRingHom ℝ) := rfl
  rw [h]
  exact (real_det_unit minor minor_det_nonzero).ne_zero

/-- The collapsed configuration fails the minor test. -/
theorem configurationMinor_zero : configurationMinor (0 : Positions ℝ) = 0 := by
  apply Matrix.det_eq_zero_of_row_eq_zero (0 : Fin 46)
  intro j
  have hz (i : Fin 10) (k : Fin 4) : eventPosition (0 : Positions ℝ) i k = 0 :=
    Fin.cases rfl (fun _ => rfl) i
  have h0 : (0 : Fin 46).val < 45 := by decide
  change derivativeMatrix 0 0 (minorColumns j) = 0
  simp only [derivativeMatrix,Matrix.of_apply,dif_pos h0]
  split
  · simp [hz]
  · simp [bivector,tensorEntry,hz]

theorem derivativeAt_surjective {X : Positions ℝ} (h : configurationMinor X ≠ 0) :
    Function.Surjective (augmentedDerivativeAt X) := by
  have hcol : Function.Injective minorColumns := by
    have h : ∀ i j : Fin 46, minorColumns i = minorColumns j → i = j := by native_decide
    exact h
  exact surjective_of_minor (derivativeMatrix X) minorColumns hcol (isUnit_iff_ne_zero.mpr h)

private theorem continuous_eventCoordinate (i : Fin 10) (j : Fin 4) :
    Continuous (fun X : Positions ℝ => eventPosition X i j) := by
  refine Fin.cases ?_ (fun i => (continuous_apply j).comp (continuous_apply i)) i
  exact continuous_const

private theorem continuous_bivector (a b : Fin 10) (k : Fin 6) :
    Continuous (fun X : Positions ℝ => bivector (eventPosition X a) (eventPosition X b) k) :=
  ((continuous_eventCoordinate _ _).mul (continuous_eventCoordinate _ _)).sub
    ((continuous_eventCoordinate _ _).mul (continuous_eventCoordinate _ _))

private theorem continuous_configurationMinor : Continuous configurationMinor := by
  unfold configurationMinor
  simp only [Matrix.det_apply',Matrix.submatrix_apply,id_eq]
  refine continuous_finset_sum _ fun s _ => continuous_const.mul
    (continuous_finset_prod _ fun i _ => ?_)
  simp only [derivativeMatrix,Matrix.of_apply]
  by_cases hi : (s i).val < 45
  · simp only [dif_pos hi]
    by_cases hk : (minorColumns i).val < 36
    · simp only [dif_pos hk]
      exact ((continuous_const.mul ((continuous_eventCoordinate _ _).sub
        (continuous_eventCoordinate _ _))).mul continuous_const)
    · simp only [dif_neg hk,tensorEntry]
      exact (((continuous_const.mul (continuous_bivector _ _ _)).mul
        (continuous_bivector _ _ _)).add
        ((continuous_const.mul (continuous_bivector _ _ _)).mul (continuous_bivector _ _ _)))
  · simp only [dif_neg hi]
    exact continuous_const

private theorem minor_along_line (A B : Positions ℝ) :
    ∃ p : ℝ[X], ∀ t : ℝ, p.eval t = configurationMinor (A + t • (B-A)) := by
  let Y : Positions ℝ[X] := fun i j => Polynomial.C (A i j) + Polynomial.X * Polynomial.C (B i j - A i j)
  refine ⟨((derivativeMatrix Y).submatrix id minorColumns).det, fun t => ?_⟩
  change Polynomial.evalRingHom t _ = _
  rw [RingHom.map_det]
  have h : ((Polynomial.evalRingHom t).mapMatrix ((derivativeMatrix Y).submatrix id minorColumns)) =
      (derivativeMatrix (fun i j => (Polynomial.evalRingHom t) (Y i j))).submatrix id minorColumns := by
    rw [← map_derivativeMatrix]
    rfl
  rw [h]
  have he : (fun i j => (Polynomial.evalRingHom t) (Y i j)) = A + t • (B-A) := by
    funext i j
    simp [Y,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [he]
  rfl

theorem isOpen_fullRankMinor : IsOpen {X : Positions ℝ | configurationMinor X ≠ 0} :=
  isOpen_ne.preimage continuous_configurationMinor

theorem dense_fullRankMinor : Dense {X : Positions ℝ | configurationMinor X ≠ 0} := by
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨A,hA⟩ := hne
  obtain ⟨p,hp⟩ := minor_along_line A witnessPositions
  have hp₁ : p.eval 1 ≠ 0 := by
    rw [hp,one_smul,add_sub_cancel]
    exact configurationMinor_witness
  have hp₀ : p ≠ 0 := fun H => hp₁ (by simp [H])
  have hline : Continuous (fun t : ℝ => A+t • (witnessPositions-A)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hzero : (fun t : ℝ => A+t • (witnessPositions-A)) 0 ∈ U := by simpa using hA
  obtain ⟨e,he,hball⟩ := Metric.mem_nhds_iff.mp
    (hline.continuousAt.tendsto.eventually (hU.mem_nhds hzero))
  have hex : ∃ t ∈ Ioo (0 : ℝ) e, p.eval t ≠ 0 := by
    by_contra! hh
    exact (Set.Ioo_infinite he) ((Polynomial.finite_setOf_isRoot hp₀).subset fun t ht => hh t ht)
  obtain ⟨t,ht,hn⟩ := hex
  have hm : t ∈ Metric.ball (0 : ℝ) e := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos ht.1]
    exact ht.2
  refine ⟨A+t • (witnessPositions-A), hball hm, ?_⟩
  change configurationMinor (A+t • (witnessPositions-A)) ≠ 0
  rwa [← hp t]

theorem augmentedDerivativeAt_interval (X : Positions ℝ) (z : Variables) (i : Fin 45) :
    let (a,b) := intervalPairs i
    augmentedDerivativeAt X z i.castSucc =
      (∑ k : Fin 4, 6*(sign k : ℝ)*(eventPosition X b k-eventPosition X a k)*
        (positionPart z b k-positionPart z a k)) +
      tensor (coefficientPart z) (eventPosition X a) (eventPosition X b) (eventPosition X a) (eventPosition X b) := by
  let a := (intervalPairs i).1
  let b := (intervalPairs i).2
  change (∑ k : Fin 56, (derivativeMatrix X i.castSucc k)*z k) = _
  rw [Fin.sum_univ_add (a := 36) (b := 20)]
  have hr : (i.castSucc : ℕ) < 45 := i.isLt
  have h₁ (k : Fin 20) :
      derivativeMatrix X i.castSucc (k.natAdd 36) = tensorEntry (bivector (eventPosition X a) (eventPosition X b)) k := by
    have hk : ¬ ((k.natAdd 36 : Fin 56) : ℕ) < 36 := by rw [Fin.coe_natAdd]; omega
    simp only [derivativeMatrix,Matrix.of_apply,dif_pos hr,dif_neg hk]
    change tensorEntry (bivector (eventPosition X a) (eventPosition X b)) ⟨36+k.val-36, by omega⟩ =
      tensorEntry (bivector (eventPosition X a) (eventPosition X b)) k
    congr 1
    apply Fin.ext
    simp
  simp only [h₁]
  change (∑ k : Fin 36, (derivativeMatrix X i.castSucc (k.castAdd 20) : ℝ)*z (k.castAdd 20)) +
      (∑ k : Fin 20, tensorEntry (bivector (eventPosition X a) (eventPosition X b)) k*coefficientPart z k) = _
  have hc : (∑ k : Fin 20, tensorEntry (bivector (eventPosition X a) (eventPosition X b)) k *
      coefficientPart z k) = tensor (coefficientPart z) (eventPosition X a) (eventPosition X b)
        (eventPosition X a) (eventPosition X b) :=
    tensor_slot_reading (coefficientPart z) (bivector (eventPosition X a) (eventPosition X b))
  rw [hc]
  congr 1
  let f := fun k : Fin 36 => (derivativeMatrix X i.castSucc (k.castAdd 20) : ℝ)*z (k.castAdd 20)
  let weight := fun k : Fin 4 => 6*(sign k : ℝ)*(eventPosition X b k-eventPosition X a k)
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
    simp only [f,g,hix,derivativeMatrix,Matrix.of_apply,dif_pos hr]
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
      (weight k * ((if p.val+1 = b.val then 1 else 0) -
       (if p.val+1 = a.val then 1 else 0))) * z (positionIndex p k)
    split_ifs <;> ring

  rw [he]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp only [g,← Finset.mul_sum, Finset.sum_sub_distrib,positionPart_sum,weight]
  rfl


theorem augmentedDerivativeAt_scalar (X : Positions ℝ) (z : Variables) :
    augmentedDerivativeAt X z scalarIndex = scalarCurvature (coefficientPart z) := by
  have he (k : Fin 56) : derivativeMatrix X scalarIndex k =
      (derivativeEntries scalarIndex k : ℝ) := by
    have hn : ¬ scalarIndex.val < 45 := by decide
    simp only [derivativeMatrix,derivativeEntries,Matrix.of_apply,dif_neg hn]
    split_ifs <;> simp
  change (∑ k, derivativeMatrix X scalarIndex k * z k) = _
  simp only [he]
  exact augmentedDerivative_scalar z

/-- Strict timelike ordering in the flat metric of the normalized positions. -/
def Chronological (X : Positions ℝ) : Prop :=
  ∀ i j : Fin 10, i < j →
    let d := eventPosition X j-eventPosition X i
    0 < d 0 ∧ (d 1)^2+(d 2)^2+(d 3)^2 < (d 0)^2

theorem chronological_witness : Chronological witnessPositions := by
  intro i j hij
  simp only [eventPosition_witness, Pi.sub_apply, realEvent]
  have h := chronology i j hij
  exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩

theorem isOpen_chronological : IsOpen {X : Positions ℝ | Chronological X} := by
  apply isOpen_iff_mem_nhds.mpr
  intro X hX
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : i < j
  · have hc (k : Fin 4) : Continuous (fun Y : Positions ℝ =>
        eventPosition Y j k - eventPosition Y i k) :=
      (continuous_eventCoordinate j k).sub (continuous_eventCoordinate i k)
    have hS := (((hc 1).pow 2).add ((hc 2).pow 2)).add ((hc 3).pow 2)
    have hX' := hX i j h
    have ht := continuousAt_const.eventually_lt (hc 0).continuousAt hX'.1
    have hs := hS.continuousAt.eventually_lt ((hc 0).pow 2).continuousAt hX'.2
    exact (ht.and hs).mono fun _ hz _ => hz
  · exact Filter.Eventually.of_forall fun _ hl => (h hl).elim

abbrev ChronologicalPositions := {X : Positions ℝ // Chronological X}

/-- The certified minor is nonzero on an open dense subset of strictly
chronological configurations with the origin fixed. -/
theorem chronological_open_dense :
    IsOpen {X : ChronologicalPositions | configurationMinor X.val ≠ 0} ∧
      Dense {X : ChronologicalPositions | configurationMinor X.val ≠ 0} :=
  ⟨isOpen_fullRankMinor.preimage continuous_subtype_val,
    dense_fullRankMinor.preimage isOpen_chronological.isOpenMap_subtype_val⟩

end KKM.LorentzianTenEvents
