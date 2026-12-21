import ManifoldLength

open Set Filter Metric
open scoped Topology

namespace KKM.ManifoldLength

open NormalChartLength

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] {A : MetricAtlas ι E M}

def Piece.relabel {a b a' b' : M} (P : Piece A a b)
    (ha : a' = a) (hb : b' = b) : Piece A a' b' := ha ▸ hb ▸ P

@[simp] theorem Piece.relabel_length {a b a' b' : M} (P : Piece A a b)
    (ha : a' = a) (hb : b' = b) : (P.relabel ha hb).length = P.length := by
  subst a'
  subst b'
  rfl

/-- Reverse a path piece, preserving its chart and speed. -/
def Piece.reverse {a b : M} (P : Piece A a b) : Piece A b a := by
  let f (t : ℝ) := 1-t
  have hf : MapsTo f times times := fun _ h => ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  refine ⟨P.index,P.finish_mem,P.start_mem,
    P.curve.pos ∘ f,fun t => -P.curve.vel (f t),?_,?_,P.curve.mem.comp hf,?_,?_⟩
  · simpa [f] using P.curve.finish
  · simpa [f] using P.curve.start
  · intro t ht
    have H : HasDerivWithinAt f (-1) times t := by
      simpa only [f,id_eq] using ((hasDerivAt_id t).const_sub 1).hasDerivWithinAt (s := times)
    simpa only [neg_smul,one_smul] using (P.curve.deriv _ (hf ht)).scomp t H hf
  · exact (P.curve.vel_cont.comp (by unfold f; fun_prop) hf).neg

@[simp] theorem Piece.reverse_length {a b : M} (P : Piece A a b) :
    P.reverse.length = P.length := by
  let g := (A.metric P.index).g
  change (∫ t in (0:ℝ)..1, √(g (P.curve.pos (1-t)) (-P.curve.vel (1-t)) (-P.curve.vel (1-t)))) = _
  simp only [map_neg,ContinuousLinearMap.neg_apply,neg_neg]
  simpa only [sub_self,sub_zero] using
    (intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
      (fun t => √(g (P.curve.pos t) (P.curve.vel t) (P.curve.vel t))) 1)

def PiecewisePath.reverse {a b : M} (P : PiecewisePath A a b) : PiecewisePath A b a := by
  refine ⟨P.n,fun i => P.point (P.n-i),?_,?_,fun i => ?_⟩
  · simpa only [Nat.sub_zero] using P.finish
  · simpa only [Nat.sub_self] using P.start
  · have h₁ : i.rev.val+1 = P.n-i.val := by rw [Fin.val_rev]; omega
    have h₂ : i.rev.val = P.n-(i.val+1) := Fin.val_rev i
    exact (P.piece i.rev).reverse.relabel
      (congrArg P.point h₁.symm) (congrArg P.point h₂.symm)

@[simp] theorem PiecewisePath.reverse_length {a b : M} (P : PiecewisePath A a b) :
    P.reverse.length = P.length := by
  unfold PiecewisePath.length
  calc
    _ = ∑ i : Fin P.n, (P.piece i.rev).length := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [reverse,Piece.relabel_length,Piece.reverse_length]
    _ = _ := Equiv.sum_comp Fin.revPerm (fun i => (P.piece i).length)

def PiecewisePath.append {a b c : M} (P : PiecewisePath A a b) (Q : PiecewisePath A b c) :
    PiecewisePath A a c := by
  let f (i : ℕ) := if i < P.n then P.point i else Q.point (i-P.n)
  have f₁ (i : ℕ) (hi : i ≤ P.n) : f i = P.point i := by
    rcases hi.lt_or_eq with h|rfl
    · simp [f,h]
    · simp [f,P.finish,Q.start]
  have f₂ (i : ℕ) : f (P.n+i) = Q.point i := by simp [f, Nat.not_lt_of_ge]
  refine ⟨P.n+Q.n,f,(f₁ 0 (Nat.zero_le _)).trans P.start,(f₂ Q.n).trans Q.finish,?_⟩
  refine Fin.addCases ?_ ?_
  · intro i
    exact (P.piece i).relabel (f₁ (i:ℕ) i.isLt.le) (f₁ (i.val+1) i.isLt)
  · intro i
    have he : P.n+i.val+1 = P.n+(i.val+1) := by omega
    exact (Q.piece i).relabel (f₂ i) (show f (P.n+i.val+1) = Q.point (i.val+1) by rw [he,f₂])

@[simp] theorem PiecewisePath.append_length {a b c : M} (P : PiecewisePath A a b)
    (Q : PiecewisePath A b c) : (P.append Q).length = P.length+Q.length := by
  unfold PiecewisePath.length
  change (∑ i : Fin (P.n+Q.n), ((P.append Q).piece i).length) = _
  rw [Fin.sum_univ_add]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi
  · simp only [append,Fin.addCases_left,Piece.relabel_length]
  · simp only [append,Fin.addCases_right,Piece.relabel_length]

private theorem lengths_bddBelow (a b : M) :
    BddBelow {l : ℝ | ∃ P : PiecewisePath A a b, P.length = l} := by
  refine ⟨0,?_⟩
  rintro _ ⟨P,rfl⟩
  exact Finset.sum_nonneg fun j _ => (P.piece j).length_nonneg

theorem MetricAtlas.pathLengthDistance_le_path {a b : M} (P : PiecewisePath A a b) :
    A.pathLengthDistance a b ≤ P.length :=
  csInf_le (lengths_bddBelow a b) ⟨P,rfl⟩

theorem MetricAtlas.pathLengthDistance_self (a : M) : A.pathLengthDistance a a = 0 := by
  let P : PiecewisePath A a a := ⟨0,fun _ => a,rfl,rfl,fun i => i.elim0⟩
  have h : P.length = 0 := by simp [P,PiecewisePath.length]
  refine le_antisymm (h ▸ MetricAtlas.pathLengthDistance_le_path P) ?_
  have hN : {l : ℝ | ∃ Q : PiecewisePath A a a, Q.length = l}.Nonempty := ⟨0,P,h⟩
  apply le_csInf hN
  rintro l ⟨Q,rfl⟩
  exact Finset.sum_nonneg fun j _ => (Q.piece j).length_nonneg

theorem MetricAtlas.pathLengthDistance_comm (a b : M) :
    A.pathLengthDistance a b = A.pathLengthDistance b a := by
  unfold MetricAtlas.pathLengthDistance
  congr 1
  ext l
  constructor <;> rintro ⟨P,rfl⟩ <;> exact ⟨P.reverse,P.reverse_length⟩

theorem MetricAtlas.pathLengthDistance_triangle (a b c : M)
    (hab : Nonempty (PiecewisePath A a b)) (hbc : Nonempty (PiecewisePath A b c)) :
    A.pathLengthDistance a c ≤ A.pathLengthDistance a b + A.pathLengthDistance b c := by
  by_contra! h
  let δ := (A.pathLengthDistance a c - (A.pathLengthDistance a b + A.pathLengthDistance b c)) / 2
  have hδ : 0 < δ := div_pos (sub_pos.mpr h) (by norm_num)
  have near (x y : M) (hne : Nonempty (PiecewisePath A x y)) :
      ∃ P : PiecewisePath A x y, P.length < A.pathLengthDistance x y + δ := by
    have hn : {l : ℝ | ∃ P : PiecewisePath A x y, P.length = l}.Nonempty :=
      ⟨hne.some.length,hne.some,rfl⟩
    obtain ⟨l,⟨P,rfl⟩,hl⟩ := exists_lt_of_csInf_lt hn
      (show A.pathLengthDistance x y < A.pathLengthDistance x y + δ by linarith)
    exact ⟨P,hl⟩
  obtain ⟨P,hP⟩ := near a b hab
  obtain ⟨Q,hQ⟩ := near b c hbc
  have hbound := MetricAtlas.pathLengthDistance_le_path (P.append Q)
  rw [P.append_length] at hbound
  dsimp [δ] at hP hQ
  linarith

end KKM.ManifoldLength
