import InterpolationTreeSampling
import Mathlib.Analysis.Convex.Topology

/-! Exact grouping of a finite real-weighted law into equal-weight blocks. -/

open Set
open scoped BigOperators InnerProductSpace unitInterval

namespace KKM.InterpolationTreeClipping

namespace FiniteSampling

noncomputable section

/-- A block records its positions separately, so labels can repeat. -/
abbrev Block (ι : Type*) (N : ℕ) := Fin N → ι

def blockMean {ι A : Type*} [AddCommMonoid A] [Module ℝ A] {N : ℕ}
    (f : ι → A) (a : Block ι N) : A :=
  (N:ℝ)⁻¹ • ∑ i, f (a i)

private theorem sum_swap {ι A : Type*} [AddCommGroup A] {N : ℕ}
    (f : ι → A) (a b : Block ι N) (i j : Fin N) :
    (∑ k, f (Function.update a i (b j) k)) =
      (∑ k, f (a k)) - f (a i) + f (b j) := by
  have h : (fun k => f (Function.update a i (b j) k)) =
      Function.update (fun k => f (a k)) i (f (b j)) := by
    funext k
    by_cases hk : k = i
    · subst k
      simp
    · simp [Function.update_of_ne hk]
  rw [h,Finset.sum_update_of_mem (Finset.mem_univ i),← Finset.erase_eq,
    ← Finset.sum_erase_add Finset.univ (fun k => f (a k)) (Finset.mem_univ i)]
  abel

variable {ι : Type*} [Fintype ι] {N : ℕ}

private theorem continuous_expect (f : Block ι N → ℝ) :
    Continuous (fun w : Block ι N → ℝ => expect w f) :=
  continuous_finset_sum _ fun a _ => (continuous_apply a).mul continuous_const

private def PreservesLaw (p : ι → ℝ) (w : Block ι N → ℝ) : Prop :=
  ∀ f : ι → ℝ, expect w (blockMean f) = expect p f

private theorem isClosed_preservesLaw (p : ι → ℝ) :
    IsClosed {w : Block ι N → ℝ | PreservesLaw p w} := by
  change IsClosed {w : Block ι N → ℝ | ∀ f : ι → ℝ, expect w (blockMean f) = expect p f}
  rw [setOf_forall]
  exact isClosed_iInter (fun f => isClosed_eq (continuous_expect _) continuous_const)

private theorem const_blocks_feasible (hN : 0 < N) {p : ι → ℝ}
    (hp : p ∈ stdSimplex ℝ ι) :
    (stdSimplex ℝ (Block ι N) ∩ {w | PreservesLaw p w}).Nonempty := by
  classical
  let c : ι → Block ι N := fun x _ => x
  let w : Block ι N → ℝ := fun a => ∑ x, if a = c x then p x else 0
  have hs (F : Block ι N → ℝ) : expect w F = ∑ x, p x*F (c x) := by
    simp only [expect,smul_eq_mul,w,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have htotal : ∑ a, w a = 1 := by
    have h := hs (fun _ => 1)
    simpa only [expect,smul_eq_mul,mul_one,hp.2] using h
  refine ⟨w,⟨(fun a => Finset.sum_nonneg (fun x _ => by split; exact hp.1 x; positivity)),htotal⟩,?_⟩
  intro f
  rw [hs]
  apply Finset.sum_congr rfl
  intro i _
  rw [blockMean]
  simp only [c,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,smul_eq_mul]
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

private def exchangeWeights (w : Block ι N → ℝ) (e : ℝ)
    (a b a' b' : Block ι N) (c : Block ι N) : ℝ := by
  classical
  exact w c - ((if c = a then e else 0)+(if c = b then e else 0)) +
    ((if c = a' then e else 0)+(if c = b' then e else 0))

private theorem exchange_expect (w : Block ι N → ℝ) (e : ℝ) (a b a' b' : Block ι N)
    (F : Block ι N → ℝ) :
    expect (exchangeWeights w e a b a' b') F =
      expect w F - e*(F a+F b) + e*(F a'+F b') := by
  classical
  simp only [expect,smul_eq_mul,exchangeWeights,add_mul,sub_mul,ite_mul,zero_mul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

private theorem exchange_feasible {p : ι → ℝ} {w : Block ι N → ℝ}
    (hw : w ∈ stdSimplex ℝ (Block ι N)) (hlaw : PreservesLaw p w)
    {e : ℝ} (he : 0 ≤ e) {a b : Block ι N} (hab : a ≠ b)
    (ha : e ≤ w a) (hb : e ≤ w b) (i j : Fin N) :
    let a' := Function.update a i (b j)
    let b' := Function.update b j (a i)
    exchangeWeights w e a b a' b' ∈ stdSimplex ℝ (Block ι N) ∧
      PreservesLaw p (exchangeWeights w e a b a' b') := by
  classical
  dsimp only
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro c
    have hrem : 0 ≤ w c-((if c = a then e else 0)+(if c = b then e else 0)) := by
      by_cases hca : c = a
      · subst c
        simpa [hab] using sub_nonneg.mpr ha
      · by_cases hcb : c = b
        · subst c
          simpa [hca] using sub_nonneg.mpr hb
        · simpa [hca,hcb] using hw.1 c
    have hadd (d : Block ι N) : 0 ≤ (if c = d then e else 0) := by split <;> positivity
    exact add_nonneg hrem (add_nonneg (hadd _) (hadd _))
  · have h := exchange_expect w e a b (Function.update a i (b j))
      (Function.update b j (a i)) (fun _ => 1)
    simp only [expect,smul_eq_mul,mul_one,hw.2] at h
    linarith only [h]
  · intro f
    rw [exchange_expect,hlaw f]
    have hf : blockMean f (Function.update a i (b j)) +
        blockMean f (Function.update b j (a i)) = blockMean f a + blockMean f b := by
      simp only [blockMean,sum_swap,smul_eq_mul]
      ring
    rw [hf]
    ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem swap_inner_le {p : ι → ℝ} (v : ι → E)
    {w : Block ι N → ℝ} (hw : w ∈ stdSimplex ℝ (Block ι N)) (hlaw : PreservesLaw p w)
    (hmin : ∀ u ∈ stdSimplex ℝ (Block ι N) ∩ {u | PreservesLaw p u},
      expect w (fun a => ‖∑ i, v (a i)‖^2) ≤ expect u (fun a => ‖∑ i, v (a i)‖^2))
    {a b : Block ι N} (hab : a ≠ b) (ha : 0 < w a) (hb : 0 < w b) (i j : Fin N) :
    ⟪(∑ k, v (a k))-(∑ k, v (b k)),v (a i)-v (b j)⟫_ℝ ≤ ‖v (a i)-v (b j)‖^2 := by
  classical
  let e := min (w a) (w b)
  let a' := Function.update a i (b j)
  let b' := Function.update b j (a i)
  have he : 0 < e := lt_min ha hb
  have hgood := exchange_feasible hw hlaw he.le hab (min_le_left _ _) (min_le_right _ _) i j
  have h := hmin (exchangeWeights w e a b a' b') hgood
  rw [exchange_expect] at h
  have hcost : ‖∑ k, v (a k)‖^2+‖∑ k, v (b k)‖^2 ≤
      ‖∑ k, v (a' k)‖^2+‖∑ k, v (b' k)‖^2 := by
    apply le_of_mul_le_mul_left _ he
    linarith only [h]
  let A := ∑ k, v (a k)
  let B := ∑ k, v (b k)
  let d := v (a i)-v (b j)
  have hA : (∑ k, v (a' k)) = A-d := by rw [sum_swap]; dsimp [A,d]; abel
  have hB : (∑ k, v (b' k)) = B+d := by rw [sum_swap]; dsimp [B,d]; abel
  rw [hA,hB,norm_sub_sq_real,norm_add_sq_real] at hcost
  change ⟪A-B,d⟫_ℝ ≤ ‖d‖^2
  rw [inner_sub_left]
  linarith only [hcost]

omit [Fintype ι] in
private theorem blockMean_pair_le {R : ℝ} (hR : 0 ≤ R) (hN : 0 < N)
    (v : ι → E) (hv : ∀ x, ‖v x‖ ≤ R) (a b : Block ι N)
    (hs : ∀ i j, ⟪(∑ k, v (a k))-(∑ k, v (b k)),v (a i)-v (b j)⟫_ℝ
      ≤ ‖v (a i)-v (b j)‖^2) :
    ‖blockMean v a-blockMean v b‖ ≤ 2*R/Real.sqrt (N:ℝ) := by
  let A := ∑ k, v (a k)
  let B := ∑ k, v (b k)
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hbound (i j : Fin N) : ‖v (a i)-v (b j)‖^2 ≤ (2*R)^2 := by
    have h := (norm_sub_le _ _).trans (add_le_add (hv (a i)) (hv (b j)))
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
  have hsum : (∑ i : Fin N, ∑ j : Fin N, ⟪A-B,v (a i)-v (b j)⟫_ℝ) ≤
      (N:ℝ)^2*(2*R)^2 := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) (fun i _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) (fun j _ =>
        (hs i j).trans (hbound i j)))
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,pow_two,mul_assoc] using h
  have hsum_eq : (∑ i : Fin N, ∑ j : Fin N, ⟪A-B,v (a i)-v (b j)⟫_ℝ) =
      (N:ℝ)*‖A-B‖^2 := by
    simp only [inner_sub_right,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,← inner_sum]
    rw [← mul_sub,← inner_sub_right,real_inner_self_eq_norm_sq]
  rw [hsum_eq] at hsum
  have hsq : ‖A-B‖^2 ≤ (N:ℝ)*(2*R)^2 := by
    apply le_of_mul_le_mul_left _ hn
    simpa only [pow_two,mul_assoc] using hsum
  apply le_of_sq_le_sq _ (by positivity)
  simp only [blockMean,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
    mul_pow,inv_pow,div_pow,Real.sq_sqrt hn.le]
  rw [← div_eq_inv_mul]
  apply (div_le_div_iff₀ (by positivity) hn).2
  have h := mul_le_mul_of_nonneg_right hsq hn.le
  simpa only [pow_two,mul_assoc,mul_left_comm,mul_comm] using h

private theorem vector_mean_preserved {p : ι → ℝ} {w : Block ι N → ℝ}
    (h : PreservesLaw p w) (v : ι → E) :
    expect w (blockMean v) = expect p v := by
  apply ext_inner_left ℝ
  intro z
  simpa only [expect,blockMean,inner_sum,real_inner_smul_right,smul_eq_mul] using
    h (fun i => ⟪z,v i⟫_ℝ)

/-- A finite real probability law is an exact mixture of equal-weight
N-position blocks, each used block having mean within 2R/√N of the law's mean.
Minimize squared block sums over the compact set of feasible real weights.
Exchanging equal mass between two used blocks certifies their mean distance. -/
theorem exact_grouping {p : ι → ℝ} (hp : p ∈ stdSimplex ℝ ι) (hN : 0 < N)
    (v : ι → E) {R : ℝ} (hR : 0 ≤ R) (hv : ∀ i, ‖v i‖ ≤ R) :
    ∃ w : Block ι N → ℝ, w ∈ stdSimplex ℝ (Block ι N) ∧
      (∀ f : ι → ℝ, expect w (blockMean f) = expect p f) ∧
      (∀ a, 0 < w a → ‖blockMean v a-expect p v‖ ≤ 2*R/Real.sqrt (N:ℝ)) := by
  classical
  let F : Block ι N → ℝ := fun a => ‖∑ i, v (a i)‖^2
  have hcompact := (isCompact_stdSimplex (Block ι N)).inter_right (isClosed_preservesLaw (N := N) p)
  obtain ⟨w,hw,hmin⟩ := hcompact.exists_isMinOn (const_blocks_feasible hN hp)
    (continuous_expect F).continuousOn
  have hw₀ : w ∈ stdSimplex ℝ (Block ι N) := hw.1
  have hlaw : PreservesLaw p w := hw.2
  refine ⟨w,hw₀,hlaw,?_⟩
  intro a ha
  let L := 2*R/Real.sqrt (N:ℝ)
  have hpair (b) (hb : 0 < w b) : ‖blockMean v a-blockMean v b‖ ≤ L := by
    by_cases hab : a = b
    · subst b
      simp [L]
      positivity
    · exact blockMean_pair_le hR hN v hv a b (swap_inner_le v hw₀ hlaw hmin hab ha hb)
  have he : blockMean v a-expect p v = ∑ b, w b • (blockMean v a-blockMean v b) := by
    rw [← vector_mean_preserved hlaw v]
    simp only [expect,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hw₀.2,one_smul]
  rw [he]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ b, w b*L := by
      apply Finset.sum_le_sum
      intro b _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw₀.1 b)]
      rcases (hw₀.1 b).eq_or_lt with hb | hb
      · simp [← hb]
      · exact mul_le_mul_of_nonneg_left (hpair b hb) (hw₀.1 b)
    _ = L := by rw [← Finset.sum_mul,hw₀.2,one_mul]

end
end FiniteSampling

namespace Tree

open FiniteSampling

/-- Applying exact grouping to leaf occurrences preserves their label law
after summing over repeated labels. -/
theorem exact_grouping_leafLaw {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : Tree X) {N : ℕ} (hN : 0 < N) (v : X → E) {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ i : T.LeafIndex, ‖v (T.leafLabel i)‖ ≤ R) :
    ∃ w : Block T.LeafIndex N → ℝ, w ∈ stdSimplex ℝ (Block T.LeafIndex N) ∧
      (∀ f : X → ℝ, expect w (blockMean (f ∘ T.leafLabel)) = T.average f) ∧
      (∀ a, 0 < w a → ‖blockMean (v ∘ T.leafLabel) a - T.vectorAverage v‖ ≤
        2*R/Real.sqrt (N:ℝ)) := by
  obtain ⟨w,hw,hlaw,hbound⟩ := exact_grouping (N := N)
    ⟨T.leafWeight_nonneg,T.leafWeight_total⟩ hN (v ∘ T.leafLabel) hR hv
  refine ⟨w,hw,fun f => (hlaw (f ∘ T.leafLabel)).trans (leaf_expect_scalar T f),?_⟩
  simpa only [leaf_expect_vector] using hbound

/-- A two-position regression with arbitrary real weights. The label 0
appears twice in the source tree and must retain its combined mass. -/
theorem exact_grouping_repeated_labels (r : I) :
    let T : Tree ℝ := join r (join half (leaf 0) (leaf 0)) (leaf 1)
    ∃ w : Block T.LeafIndex 2 → ℝ, w ∈ stdSimplex ℝ (Block T.LeafIndex 2) ∧
      expect w (blockMean (({0} : Set ℝ).indicator (fun _ => 1) ∘ T.leafLabel)) = 1-(r:ℝ) ∧
      expect w (blockMean (({1} : Set ℝ).indicator (fun _ => 1) ∘ T.leafLabel)) = (r:ℝ) ∧
      ∀ a, 0 < w a → ‖blockMean T.leafLabel a - (r:ℝ)‖ ≤ 2/Real.sqrt 2 := by
  dsimp only
  let T : Tree ℝ := join r (join half (leaf 0) (leaf 0)) (leaf 1)
  have hlabels (i : T.LeafIndex) : T.leafLabel i ∈ ({0,1} : Set ℝ) := by
    apply leafLabel_mem
    simp [T,LeavesIn]
  have hv (i : T.LeafIndex) : ‖T.leafLabel i‖ ≤ 1 := by
    rcases hlabels i with h | h
    · simp [h]
    · have h' : T.leafLabel i = 1 := h
      simp [h']
  obtain ⟨w,hw,hlaw,hbound⟩ := exact_grouping_leafLaw T (N := 2) (by decide)
    id (R := 1) zero_le_one hv
  refine ⟨w,hw,?_,?_,?_⟩
  · rw [hlaw]
    simp [T,average,half]
  · rw [hlaw]
    simp [T,average]
  · have hmean : T.vectorAverage id = (r:ℝ) := by simp [T,vectorAverage]
    rw [hmean] at hbound
    simpa only [mul_one,Nat.cast_ofNat] using hbound

end Tree

end KKM.InterpolationTreeClipping

#print axioms KKM.InterpolationTreeClipping.FiniteSampling.exact_grouping
#print axioms KKM.InterpolationTreeClipping.Tree.exact_grouping_leafLaw
#print axioms KKM.InterpolationTreeClipping.Tree.exact_grouping_repeated_labels
