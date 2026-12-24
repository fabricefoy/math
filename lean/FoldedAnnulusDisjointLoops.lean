import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Algebra.Group.Basic

/-! Glue based loops of maps whose deviations from the basepoint have disjoint supports. -/

open Set
open scoped unitInterval Topology Topology.Homotopy BigOperators

namespace KKM.FoldedAnnulus.DisjointLoops

noncomputable section

variable {ι Y E : Type*} [DecidableEq ι] [TopologicalSpace Y] [LocallyCompactSpace Y]
  [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

abbrev Punctured (E : Type*) [Zero E] := {z : E // z ≠ 0}

abbrev MapLoop (ι Y E : Type*) [Zero E] [TopologicalSpace Y] [TopologicalSpace E]
    (p : Punctured E) := Ω^ ι C(Y, Punctured E) (ContinuousMap.const Y p)

variable {p : Punctured E}

def DisjointDeviations (f g : MapLoop ι Y E p) : Prop :=
  ∀ (u v : I^ι) (y : Y), f u y = p ∨ g v y = p

private def atPair (f g : MapLoop ι Y E p) (h : DisjointDeviations f g)
    (u v : I^ι) (y : Y) : Punctured E :=
  ⟨(f u y : E) + (g v y : E) - p, by
    rcases h u v y with he | he
    · simpa [he, add_comm] using (g v y).2
    · simpa [he] using (f u y).2⟩

omit [DecidableEq ι] in
private theorem continuous_atPair {T : Type*} [TopologicalSpace T] {u v : T → I^ι}
    (hu : Continuous u) (hv : Continuous v)
    (f g : MapLoop ι Y E p) (h : DisjointDeviations f g) :
    Continuous (fun q : T × Y => atPair f g h (u q.1) (v q.1) q.2) := by
  have hf : Continuous fun q : T × Y => (f (u q.1) q.2 : E) := by
    apply continuous_subtype_val.comp
    exact continuous_eval.comp ((f.val.continuous.comp (hu.comp continuous_fst)).prodMk continuous_snd)
  have hg : Continuous fun q : T × Y => (g (v q.1) q.2 : E) := by
    apply continuous_subtype_val.comp
    exact continuous_eval.comp ((g.val.continuous.comp (hv.comp continuous_fst)).prodMk continuous_snd)
  exact ((hf.add hg).sub continuous_const).subtype_mk _

omit [DecidableEq ι] [LocallyCompactSpace Y] [IsTopologicalAddGroup E] in
private theorem atPair_eq_left {f g : MapLoop ι Y E p} (h : DisjointDeviations f g)
    {u v : I^ι} {y : Y} (hg : g v y = p) : atPair f g h u v y = f u y := by
  apply Subtype.ext
  simp [atPair, hg]

omit [DecidableEq ι] [LocallyCompactSpace Y] [IsTopologicalAddGroup E] in
private theorem atPair_eq_right {f g : MapLoop ι Y E p} (h : DisjointDeviations f g)
    {u v : I^ι} {y : Y} (hf : f u y = p) : atPair f g h u v y = g v y := by
  apply Subtype.ext
  simp [atPair, hf, add_comm]

def join (f g : MapLoop ι Y E p) (h : DisjointDeviations f g) : MapLoop ι Y E p :=
  ⟨(⟨fun q : (I^ι) × Y => atPair f g h q.1 q.1 q.2,
      continuous_atPair continuous_id continuous_id f g h⟩ : C((I^ι) × Y, Punctured E)).curry,
    by
      intro u hu
      apply ContinuousMap.ext
      intro y
      change atPair f g h u u y = p
      rw [atPair_eq_left h (by rw [GenLoop.boundary (X := C(Y, Punctured E)) g _ hu]; rfl), GenLoop.boundary (X := C(Y, Punctured E)) f _ hu]
      rfl⟩

omit [DecidableEq ι] in
@[simp] theorem join_apply (f g : MapLoop ι Y E p) (h : DisjointDeviations f g)
    (u : I^ι) (y : Y) : ((join f g h u y : Punctured E) : E) =
      (f u y : E) + (g u y : E) - p := rfl

private def blend (t u v : I) : I :=
  ⟨(1-(t:ℝ))*(u:ℝ) + (t:ℝ)*(v:ℝ), by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) u.2.1) (mul_nonneg t.2.1 v.2.1)
    · calc
        _ ≤ (1-(t:ℝ))*1 + (t:ℝ)*1 :=
          add_le_add (mul_le_mul_of_nonneg_left u.2.2 (sub_nonneg.mpr t.2.2))
            (mul_le_mul_of_nonneg_left v.2.2 t.2.1)
        _ = 1 := by ring⟩

@[simp] private theorem blend_zero (u v : I) : blend 0 u v = u := by ext; simp [blend]
@[simp] private theorem blend_one (u v : I) : blend 1 u v = v := by ext; simp [blend]
private theorem blend_self (t u : I) : blend t u u = u := by ext; simp [blend]; ring

private def compressLeft (u : I) : I := projIcc 0 1 zero_le_one (2 * (u : ℝ))
private def compressRight (u : I) : I := projIcc 0 1 zero_le_one (2 * (u : ℝ) - 1)

@[simp] private theorem compressLeft_zero : compressLeft 0 = 0 := by ext; norm_num [compressLeft, coe_projIcc]
@[simp] private theorem compressLeft_one : compressLeft 1 = 1 := by ext; norm_num [compressLeft, coe_projIcc]
@[simp] private theorem compressRight_zero : compressRight 0 = 0 := by ext; norm_num [compressRight, coe_projIcc]
@[simp] private theorem compressRight_one : compressRight 1 = 1 := by ext; norm_num [compressRight, coe_projIcc]

private def reparam (i : ι) (compress : I → I) (q : I × I^ι) : I^ι :=
  Function.update q.2 i (blend q.1 (q.2 i) (compress (q.2 i)))

private theorem continuous_reparam (i : ι) {compress : I → I} (hc : Continuous compress) :
    Continuous (reparam i compress) := by
  apply continuous_pi
  intro j
  by_cases hji : j = i
  · subst j
    simp only [reparam, Function.update_self]
    apply Continuous.subtype_mk
    change Continuous fun q : I × I^ι => (1-(q.1:ℝ))*((q.2 i):ℝ) +
      (q.1:ℝ)*(compress (q.2 i) : ℝ)
    fun_prop
  · simp only [reparam, Function.update_of_ne hji]
    exact (continuous_apply j).comp continuous_snd

private theorem reparam_boundary (i : ι) (compress : I → I) (h0 : compress 0 = 0)
    (h1 : compress 1 = 1) (t : I) {u : I^ι} (hu : u ∈ Cube.boundary ι) :
    reparam i compress (t,u) ∈ Cube.boundary ι := by
  obtain ⟨j, hj⟩ := hu
  refine ⟨j, ?_⟩
  by_cases hji : j = i
  · subst j
    rcases hj with hj | hj
    · left; simp [reparam, hj, h0, blend_self]
    · right; simp [reparam, hj, h1, blend_self]
  · simpa [reparam, Function.update_of_ne hji]

theorem join_homotopic_transAt (f g : MapLoop ι Y E p) (h : DisjointDeviations f g)
    (i : ι) : GenLoop.Homotopic (join f g h) (GenLoop.transAt i f g) := by
  let C (q : I × I^ι) (y : Y) :=
    atPair f g h (reparam i compressLeft q) (reparam i compressRight q) y
  have hl : Continuous compressLeft :=
    (continuous_projIcc (a := (0:ℝ)) (b := 1) (h := zero_le_one)).comp (by fun_prop)
  have hr : Continuous compressRight :=
    (continuous_projIcc (a := (0:ℝ)) (b := 1) (h := zero_le_one)).comp (by fun_prop)
  have hc : Continuous (Function.uncurry C) :=
    continuous_atPair (continuous_reparam i hl) (continuous_reparam i hr) f g h
  refine ⟨⟨(⟨_, hc⟩ : C((I × I^ι) × Y, Punctured E)).curry, ?_, ?_⟩, ?_⟩
  · intro u
    apply ContinuousMap.ext
    intro y
    change atPair f g h (reparam i compressLeft (0,u)) (reparam i compressRight (0,u)) y =
      atPair f g h u u y
    simp [reparam]
  · intro u
    change (⟨_, hc⟩ : C((I × I^ι) × Y, Punctured E)).curry (1,u) =
      (GenLoop.transAt i f g) u
    rw [GenLoop.transAt, GenLoop.coe_copy]
    apply ContinuousMap.ext
    intro y
    change atPair f g h (reparam i compressLeft (1,u)) (reparam i compressRight (1,u)) y = _
    split_ifs with hu
    · have hz : compressRight (u i) = 0 := by
        ext
        change max 0 (min 1 (2*(u i : ℝ)-1)) = 0
        rw [max_eq_left]
        exact (min_le_right _ _).trans (by linarith only [hu])
      have hg : g (reparam i compressRight (1,u)) y = p := by
        rw [GenLoop.boundary (X := C(Y, Punctured E)) g _ ⟨i, Or.inl (by simp [reparam, hz])⟩]
        rfl
      rw [atPair_eq_left h hg]
      simp [reparam, compressLeft]
    · have ho : compressLeft (u i) = 1 := by
        ext
        change max 0 (min 1 (2*(u i : ℝ))) = 1
        rw [min_eq_left (by linarith only [le_of_not_ge hu]), max_eq_right zero_le_one]
      have hf : f (reparam i compressLeft (1,u)) y = p := by
        rw [GenLoop.boundary (X := C(Y, Punctured E)) f _ ⟨i, Or.inr (by simp [reparam, ho])⟩]
        rfl
      rw [atPair_eq_right h hf]
      simp [reparam, compressRight]
  · intro t u hu
    apply ContinuousMap.ext
    intro y
    change atPair f g h (reparam i compressLeft (t,u)) (reparam i compressRight (t,u)) y =
      join f g h u y
    have hl := GenLoop.boundary (X := C(Y, Punctured E)) f _ (reparam_boundary i compressLeft compressLeft_zero compressLeft_one t hu)
    rw [atPair_eq_right h (congrFun (congrArg DFunLike.coe hl) y)]
    rw [GenLoop.boundary (X := C(Y, Punctured E)) g _ (reparam_boundary i compressRight compressRight_zero compressRight_one t hu),
      GenLoop.boundary (X := C(Y, Punctured E)) (join f g h) _ hu]

variable {J : Type*} [DecidableEq J]

omit [DecidableEq ι] [LocallyCompactSpace Y] [IsTopologicalAddGroup E] [DecidableEq J] in
private theorem finiteVector_ne_zero (f : J → MapLoop ι Y E p)
    (h : Pairwise fun i j => DisjointDeviations (f i) (f j))
    (s : Finset J) (u : I^ι) (y : Y) : (p : E) + ∑ j ∈ s, (((f j u y : Punctured E) : E) - p) ≠ 0 := by
  classical
  by_cases hn : ∃ j ∈ s, f j u y ≠ p
  · obtain ⟨j, hj, he⟩ := hn
    have hs : (∑ k ∈ s, (((f k u y : Punctured E) : E) - p)) = (f j u y : E) - p := by
      apply Finset.sum_eq_single_of_mem j hj
      intro k hk hkj
      rw [(h hkj u u y).resolve_right he, sub_self]
    rw [hs, add_sub_cancel]
    exact (f j u y).2
  · push_neg at hn
    rw [Finset.sum_eq_zero (fun j hj => by rw [hn j hj, sub_self]), add_zero]
    exact p.2

/-- Pointwise gluing of all loops in a finite family with disjoint deviations. -/
def finiteJoin (f : J → MapLoop ι Y E p)
    (h : Pairwise fun i j => DisjointDeviations (f i) (f j)) (s : Finset J) :
    MapLoop ι Y E p := by
  let v (q : (I^ι) × Y) : E := (p : E) + ∑ j ∈ s, (((f j q.1 q.2 : Punctured E) : E) - p)
  have hc : Continuous v := by
    unfold v
    apply continuous_const.add
    apply continuous_finset_sum
    intro j _
    have hh : Continuous fun q : (I^ι) × Y => ((f j q.1 q.2 : Punctured E) : E) :=
      continuous_subtype_val.comp (continuous_eval.comp ((f j).val.continuous.prodMap continuous_id))
    exact hh.sub continuous_const
  refine ⟨(⟨fun q => ⟨v q, finiteVector_ne_zero f h s q.1 q.2⟩,
    hc.subtype_mk _⟩ : C((I^ι) × Y, Punctured E)).curry, ?_⟩
  intro u hu
  apply ContinuousMap.ext
  intro y
  apply Subtype.ext
  change v (u,y) = p.1
  have h0 (j : J) : f j u = ContinuousMap.const Y p :=
    GenLoop.boundary (X := C(Y, Punctured E)) (f j) _ hu
  simp [v, h0]

omit [DecidableEq ι] [DecidableEq J] in
@[simp] theorem finiteJoin_apply (f : J → MapLoop ι Y E p)
    (h : Pairwise fun i j => DisjointDeviations (f i) (f j)) (s : Finset J)
    (u : I^ι) (y : Y) : (finiteJoin f h s u y : E) =
      (p : E) + ∑ j ∈ s, (((f j u y : Punctured E) : E) - p) := rfl

private theorem disjoint_finiteJoin (f : J → MapLoop ι Y E p)
    (h : Pairwise fun i j => DisjointDeviations (f i) (f j))
    (s : Finset J) {j : J} (hj : j ∉ s) :
    DisjointDeviations (f j) (finiteJoin f h s) := by
  intro u v y
  by_cases he : f j u y = p
  · exact Or.inl he
  right
  apply Subtype.ext
  rw [finiteJoin_apply, Finset.sum_eq_zero (fun k hk => by
    have hn : j ≠ k := fun h => hj (h.symm ▸ hk)
    rw [(h hn u v y).resolve_left he, sub_self]), add_zero]

variable [Nonempty ι] [Nontrivial ι]

def classOf (L : MapLoop ι Y E p) : HomotopyGroup ι C(Y, Punctured E) (ContinuousMap.const Y p) := ⟦L⟧

theorem finiteJoin_class (f : J → MapLoop ι Y E p)
    (h : Pairwise fun i j => DisjointDeviations (f i) (f j)) (s : Finset J) :
    classOf (finiteJoin f h s) = ∏ j ∈ s, classOf (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, HomotopyGroup.one_def]
    unfold classOf
    congr 1
    apply GenLoop.ext
    intro u
    apply ContinuousMap.ext
    intro y
    apply Subtype.ext
    rw [finiteJoin_apply, Finset.sum_empty, add_zero]
    rfl
  | @insert j s hj ih =>
    let he := disjoint_finiteJoin f h s hj
    have hh : finiteJoin f h (insert j s) = join (f j) (finiteJoin f h s) he := by
      apply GenLoop.ext
      intro u
      apply ContinuousMap.ext
      intro y
      apply Subtype.ext
      rw [finiteJoin_apply, join_apply, finiteJoin_apply, Finset.sum_insert hj]
      abel
    rw [hh, Finset.prod_insert hj, ← ih, mul_comm]
    exact (Quotient.sound (join_homotopic_transAt _ _ he (Classical.arbitrary ι))).trans
      (HomotopyGroup.mul_spec (i := Classical.arbitrary ι) (p := finiteJoin f h s) (q := f j)).symm


end

end KKM.FoldedAnnulus.DisjointLoops
