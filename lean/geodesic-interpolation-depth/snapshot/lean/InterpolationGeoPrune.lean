import InterpolationGeoRoot

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false

open Finset
namespace Witness

open KKM.InterpolationTreeClipping KKM.InterpolationTreeClipping.Oracle
open ReplayFlow JoinInstruction
open scoped unitInterval
variable {N : ℕ} {L : Finset (Fin N)}

namespace Tape
variable {M : Type} [MetricSpace M] {D : Tape N L} {g : Interpolation M} {z : Fin N → M}

variable {out : Fin N} {w : Fin N → ℝ}

lemma Balance.root (h : D.Balance out w) (hw : ∀ i, 0 ≤ w i) : 0 < w out := by
  rw [h out,if_pos rfl]
  exact add_pos_of_pos_of_nonneg one_pos
    (sum_nonneg fun i _ => mul_nonneg (hw _) (D.kernel_nn _ _))

lemma Balance.edge (h : D.Balance out w) (hw : ∀ i, 0 ≤ w i)
    (i : L) (hi : 0 < w i.val) (v : Fin N) (hk : 0 < D.kernel i v) : 0 < w v := by
  rw [h v]
  refine add_pos_of_nonneg_of_pos (by split <;> norm_num) ?_
  exact (mul_pos hi hk).trans_le (single_le_sum (f := fun j : ↥L => w j.val*D.kernel j v)
    (fun j _ => mul_nonneg (hw _) (D.kernel_nn j _)) (mem_univ i))

/-- The support uses the induced chronological order. A branch of zero
fraction can be redirected to the other parent without changing the kernel. -/
structure Trim (D : Tape N L) (out : Fin N) (w : Fin N → ℝ) where
  K : ℕ
  L' : Finset (Fin K)
  tape : Tape K L'
  idV : Fin K → Fin N
  mono : StrictMono idV
  root : Fin K
  same : idV root = out
  inside : ∀ i, 0 < w (idV i)
  live : ∀ i, i ∈ L' ↔ idV i ∈ L
  covers : ∀ v, 0 < w v → ∃ i, idV i = v
  label : ∀ i : ↥L', ∃ j : ↥L, idV i.val = j.val ∧
    (tape.op i).fraction = (D.op j).fraction ∧
    (idV (tape.op i).left = (D.op j).left ∨ (D.op j).fraction = 1) ∧
    (idV (tape.op i).right = (D.op j).right ∨ (D.op j).fraction = 0)
  flow : tape.Balance root (w ∘ idV)

theorem compress (D : Tape N L) (h : D.Balance out w) (hw : ∀ i, 0 ≤ w i) :
    Nonempty (D.Trim out w) := by
  let S := univ.filter (fun v => 0 < w v)
  let e := S.orderIsoOfFin rfl
  let F := fun i => (e i).val
  have mem (v) : v ∈ S ↔ 0 < w v := by simp [S]
  have pos (i) : 0 < w (F i) := (mem _).mp (e i).property
  have onto (v) (hv : 0 < w v) : ∃ i, F i = v :=
    ⟨e.symm ⟨v,(mem _).mpr hv⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  have mono : StrictMono F := fun _ _ hij => e.strictMono hij
  obtain ⟨o,ho⟩ := onto out (h.root hw)
  let L' := univ.filter fun i => F i ∈ L
  have live' (i) : i ∈ L' ↔ F i ∈ L := by simp [L']
  let raw := fun i : ↥L' => (⟨F i.val,(live' _).mp i.property⟩ : L)
  have pick (i : ↥L') :
      ∃ x y, i.val < x ∧ i.val < y ∧
      (F x = (D.op (raw i)).left ∨ (D.op (raw i)).fraction = 1) ∧
      (F y = (D.op (raw i)).right ∨ (D.op (raw i)).fraction = 0) := by
    let j := raw i
    have aL : F i.val < (D.op j).left := D.left j
    have aR : F i.val < (D.op j).right := D.right j
    have posL (hne : (D.op j).fraction ≠ 1) : ∃ k, F k = (D.op j).left := by
      apply onto
      apply h.edge hw j (pos i.val)
      have h1 : ((D.op j).fraction:ℝ) < 1 := lt_of_le_of_ne (D.op j).fraction.property.2
        (fun he => hne (Subtype.ext he))
      unfold kernel mean Program.mix
      simp only [ite_true,mul_one]
      exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg (D.op j).fraction.property.1
        (by split <;> norm_num))
    have posR (hne : (D.op j).fraction ≠ 0) : ∃ k, F k = (D.op j).right := by
      apply onto
      apply h.edge hw j (pos i.val)
      have h1 : 0 < ((D.op j).fraction:ℝ) := lt_of_le_of_ne (D.op j).fraction.property.1
        (fun he => hne (Subtype.ext he.symm))
      unfold kernel mean Program.mix
      simp only [ite_true,mul_one]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (D.op j).fraction.property.2)
        (by split <;> norm_num)) h1
    by_cases h1 : (D.op j).fraction = 1
    · obtain ⟨k,hk⟩ := posR (by rw [h1]; exact one_ne_zero)
      have ht := mono.lt_iff_lt.mp (aR.trans_eq hk.symm)
      exact ⟨k,k,ht,ht,.inr h1,.inl hk⟩
    obtain ⟨l,hl⟩ := posL h1
    have hl' := mono.lt_iff_lt.mp (aL.trans_eq hl.symm)
    by_cases h0 : (D.op j).fraction = 0
    · exact ⟨l,l,hl',hl',.inl hl,.inr h0⟩
    obtain ⟨r,hr⟩ := posR h0
    exact ⟨l,r,hl',mono.lt_iff_lt.mp (aR.trans_eq hr.symm),.inl hl,.inl hr⟩
  choose x y hx hy qx qy using pick
  let U : Tape S.card L' := ⟨fun i => ⟨x i,y i,(D.op (raw i)).fraction⟩,hx,hy⟩
  refine ⟨⟨_,_,U,F,mono,o,ho,pos,live',onto,fun i => ⟨raw i,rfl,rfl,qx i,qy i⟩,?_⟩⟩
  intro v
  change w (F v) = _
  rw [h (F v),←ho]
  simp only [mono.injective.eq_iff]
  congr 1
  symm
  rw [← sum_filter_of_ne (s := univ) (p := fun j : ↥L => 0 < w j.val)
    (f := fun j => w j.val * D.kernel j (F v)) (by
      intro j _ hn; dsimp only at hn; exact lt_of_le_of_ne (hw _) (fun k => hn (by rw [← k,zero_mul])))]
  apply sum_bij (fun i _ => raw i)
  · intro i _
    exact mem_filter.mpr ⟨mem_univ _,pos i.val⟩
  · intro i _ j _ eq
    exact Subtype.ext (mono.injective (congrArg (fun z : ↥L => z.val) eq))
  · intro j hj
    obtain ⟨i,hi⟩ := onto _ (mem_filter.mp hj).2
    exact ⟨⟨i,(live' _).mpr (by rw [hi]; exact j.property)⟩,mem_univ _,Subtype.ext hi⟩
  intro i _
  have hL := qx i
  have hR := qy i
  change w (F i.val)*Program.mix (D.op (raw i)).fraction
      (if x i=v then 1 else 0) (if y i=v then 1 else 0) = _
  simp only [← show F (x i) = F v ↔ x i = v from mono.injective.eq_iff,← show F (y i) = F v ↔ y i = v from mono.injective.eq_iff]
  rcases hL with hL|hL <;> rcases hR with hR|hR <;>
    simp [kernel,mean,Program.mix,hL,hR,show (raw i).val = F i.val by rfl]
  exact (zero_ne_one (hR.symm.trans hL)).elim

end Tape
end Witness
end Excursion
