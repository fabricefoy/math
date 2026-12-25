import InterpolationPrefixDisk

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion.Graph
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Finset Block
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}
variable (A : Graph G E)

variable (H : Level (G := G))

lemma contact_zero (z : A.Team) (h : A.sameGate z) : A.gap H z = 0 := by
  obtain ⟨v,l,r⟩ := h
  simp [gap,leftPos,rightPos,A.last_live _ _ _ l,A.last_live _ _ _ r,act,funext_iff]

lemma earlier (n : ℕ) (x : A.Team) {i j : ℕ} (h : i ≤ j) :
    ((A.law n).observe i x).left <+: ((A.law n).observe j x).left ∧
    ((A.law n).observe i x).right <+: ((A.law n).observe j x).right := by
  induction h with
  | refl => simp
  | step _ ih =>
    rw [ticks]
    unfold Law.push
    split
    · exact ⟨ih.1.trans ⟨_,rfl⟩,ih.2⟩
    exact ⟨ih.1,ih.2.trans ⟨_,rfl⟩⟩

/-- Sum the signed uncentred moves first. Only the two launch marks are
omitted, and the remaining centering terms use the complete word costs. -/
theorem late_contact {r : ℝ} (hr : 0 < r) (cut : H.rho/√H.ell ≤ r/8)
    (x : A.Team) (hg : H.good x.root) (hl : x.left.length = H.n) (ht : x.right.length = H.n)
    (small : ¬ A.oversize H x) (drift : ¬ A.offCenter H r x)
    {j k : ℕ} (hj : j ≤ 2*H.n) (hk : k ≤ j)
    (meet : A.sameGate ((A.law H.n).observe j x)) :
    (A.law H.n).lateDisk (A.data H).mark k r x := by
  let P := A.law H.n
  let S := A.data H
  let z := fun i => P.observe i x
  let read := fun i => P.readAt (z i) x
  let raw := fun i a => S.mark a (z i) (read i)
  let masked := fun i a => P.masked i (S.mark a) (z i) (read i)
  obtain ⟨v,vl,vr⟩ := (show A.sameGate (z j) from meet)
  unfold active at vl
  unfold other at vr
  rw [show (z j).root = x.root from (seen P x j).1] at vl vr
  have eq : ∑ i ∈ range j, raw i = 0 := by
    have step (i : ℕ) (hi : i ∈ range j) : raw i = A.gap H (z (i+1)) - A.gap H (z i) := by
      have h := mem_range.mp hi
      obtain ⟨l,w⟩ := exposed P x hl ht (i+1) (by change _ ≤ 2*H.n; omega)
      obtain ⟨a,b⟩ := A.earlier H.n x (show i+1 ≤ j from h)
      have lv := A.live_prefix x.root a (by rw [vl]; simp)
      have rv := A.live_prefix x.root b (by rw [vr]; simp)
      simp only [z,ticks] at l w lv rv ⊢
      exact A.raw_step H x _ _ hg (seen P x i).1 lv rv small l w
    rw [sum_congr rfl step,sum_range_sub (fun i => A.gap H (z i)), A.contact_zero H (z j) meet]
    simp [z,Law.observe,Law.expose,Law.start,gap,leftPos,rightPos,act,funext_iff]
  have cent : (∑ i ∈ range j, S.cost (z i).root (P.front (z i)) / normFactor H) ≤ r/2 := by
    rw [← sum_div,scan_sum P S.cost x,div_le_iff₀ (factor_pos H)]
    obtain ⟨l,w⟩ := exposed P x hl ht j hj
    refine (add_le_add (prefix_cost S.cost (A.cost_nn H) x.root l)
      (prefix_cost S.cost (A.cost_nn H) x.root w)).trans ?_
    exact (le_of_not_gt drift).trans_eq (by unfold normFactor; ring)
  have masks : (∑ i ∈ range j, if i < 2 then H.rho/√H.ell else 0) ≤ 2*(r/8) := by
    rw [← sum_filter]
    apply le_trans (b := ∑ _i ∈ range 2, r/8)
    · exact (sum_le_sum fun _ _ => cut).trans (sum_le_sum_of_subset_of_nonneg
        (fun _ hi => mem_range.mpr (mem_filter.mp hi).2) (fun _ _ _ => by positivity))
    simp
  have bound : size (∑ i ∈ range j, masked i - ∑ i ∈ range j, raw i) ≤ r := by
    rw [← sum_sub_distrib]
    refine (size_sum _ _).trans ((sum_le_sum fun i _ => A.correction H (z i)
      (by rw [show (z i).root = x.root from (seen P x i).1]; exact hg) (read i) i).trans ?_)
    dsimp only
    rw [sum_add_distrib]
    exact (add_le_add masks cent).trans (by linarith)
  rw [eq,sub_zero] at bound
  exact ⟨j,hj,hk,(sqrt_le_iff.mp bound).2⟩

end Excursion.Graph
