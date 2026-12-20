import AmbientChartDistance
import GaussLemma
import Mathlib.Topology.PartialHomeomorph

/-! Piecewise differentiable length in a Riemannian coordinate atlas.
A competitor can traverse any finite sequence of charts. -/

open Filter Metric Set
open scoped Topology BigOperators

namespace KKM.ManifoldLength

open GaussLemma NormalChartLength AmbientChartDistance

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M]

/-- The coordinate descriptions of one Riemannian metric. -/
structure MetricAtlas (ι E M : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace M] where
  chart : ι → PartialHomeomorph M E
  covers : ∀ x, ∃ i, x ∈ (chart i).source
  metric : ι → MetricConnection E
  domain : ∀ i, (metric i).domain = (chart i).target
  positive : ∀ i x, x ∈ (chart i).target → ∀ v ≠ 0, 0 < (metric i).g x v v
  smooth : ∀ i j x, x ∈ (chart i).target → (chart i).symm x ∈ (chart j).source →
    ContDiffAt ℝ 2 (chart j ∘ (chart i).symm) x
  overlap : ∀ i j x, x ∈ (chart i).target → (chart i).symm x ∈ (chart j).source →
    ∀ v w, (metric j).g (chart j ((chart i).symm x))
      (fderiv ℝ (chart j ∘ (chart i).symm) x v)
      (fderiv ℝ (chart j ∘ (chart i).symm) x w) = (metric i).g x v w

variable (A : MetricAtlas ι E M)

/-- One piece of an ambient path, given in any chart containing its trace. -/
structure Piece (a b : M) where
  index : ι
  start_mem : a ∈ (A.chart index).source
  finish_mem : b ∈ (A.chart index).source
  curve : ChartCurve (A.chart index).target (A.chart index a) (A.chart index b)

variable {A}

abbrev times : Set ℝ := Icc 0 1

def Piece.pos {a b : M} (P : Piece A a b) (t : ℝ) : M :=
  (A.chart P.index).symm (P.curve.pos t)

noncomputable def Piece.length {a b : M} (P : Piece A a b) : ℝ :=
  P.curve.length (A.metric P.index).g

theorem Piece.start {a b : M} (P : Piece A a b) : P.pos 0 = a := by
  simp only [pos, P.curve.start, (A.chart P.index).left_inv P.start_mem]

theorem Piece.finish {a b : M} (P : Piece A a b) : P.pos 1 = b := by
  simp only [pos, P.curve.finish, (A.chart P.index).left_inv P.finish_mem]

theorem Piece.continuousOn {a b : M} (P : Piece A a b) : ContinuousOn P.pos times :=
  (A.chart P.index).continuousOn_symm.comp
    (fun t ht => (P.curve.deriv t ht).continuousWithinAt) P.curve.mem

theorem Piece.length_nonneg {a b : M} (P : Piece A a b) : 0 ≤ P.length :=
  intervalIntegral.integral_nonneg zero_le_one (fun _ _ => Real.sqrt_nonneg _)

theorem metric_continuousOn (A : MetricAtlas ι E M) (i : ι) :
    ContinuousOn (A.metric i).g (A.chart i).target := fun x hx =>
  (HasFDerivAt.continuousAt (𝕜 := ℝ) (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)
    ((A.metric i).deriv x (A.domain i ▸ hx))).continuousWithinAt

/-- Re-express a piece in a chart containing its trace. The metric overlap
identity gives pointwise equality of integrands. -/
noncomputable def Piece.rechart {a b : M} (P : Piece A a b) (i : ι)
    {U : Set E} (h : MapsTo ((A.chart i) ∘ P.pos) times U)
    (hi : MapsTo P.pos times (A.chart i).source) :
    ChartCurve U (A.chart i a) (A.chart i b) where
  pos := (A.chart i) ∘ P.pos
  vel := fun t => fderiv ℝ (A.chart i ∘ (A.chart P.index).symm) (P.curve.pos t) (P.curve.vel t)
  start := congrArg (A.chart i) P.start
  finish := congrArg (A.chart i) P.finish
  mem := h
  deriv := fun t ht => ((A.smooth P.index i _ (P.curve.mem ht) (hi ht)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivWithinAt t (P.curve.deriv t ht)
  vel_cont := ContinuousOn.clm_apply
    (fun t ht => (((A.smooth P.index i _ (P.curve.mem ht) (hi ht)).fderiv_right
      (m := 0) (by norm_num)).continuousAt.comp_continuousWithinAt
        ((P.curve.deriv t ht).continuousWithinAt))) P.curve.vel_cont

theorem Piece.rechart_length {a b : M} (P : Piece A a b) (i : ι)
    {U : Set E} (h : MapsTo ((A.chart i) ∘ P.pos) times U)
    (hi : MapsTo P.pos times (A.chart i).source) :
    (P.rechart i h hi).length (A.metric i).g = P.length := by
  unfold ChartCurve.length Piece.length
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ times := by simpa only [uIcc_of_le zero_le_one] using ht
  exact congrArg Real.sqrt (A.overlap P.index i _ (P.curve.mem ht') (hi ht') _ _)

def Piece.cut {a b : M} (P : Piece A a b) {s : ℝ} (hs : s ∈ times) :
    Piece A a (P.pos s) where
  index := P.index
  start_mem := P.start_mem
  finish_mem := (A.chart P.index).map_target (P.curve.mem hs)
  curve := {
    cutCurve P.curve hs (P.curve.mem.mono_left (Icc_subset_Icc_right hs.2)) with
    finish := (by change P.curve.pos (1*s) = _
                  rw [one_mul]
                  exact ((A.chart P.index).right_inv (P.curve.mem hs)).symm) }

@[simp] theorem Piece.cut_pos {a b : M} (P : Piece A a b) {s : ℝ} (hs : s ∈ times) (t : ℝ) :
    (P.cut hs).pos t = P.pos (t*s) := rfl

theorem Piece.cut_length_le {a b : M} (P : Piece A a b) {s : ℝ} (hs : s ∈ times) :
    (P.cut hs).length ≤ P.length :=
  prefix_length_le P.curve (metric_continuousOn A P.index) hs
    (P.curve.mem.mono_left (Icc_subset_Icc_right hs.2))

/-- A finite concatenation in the manifold with no restriction on
the charts used for the individual pieces. -/
structure PiecewisePath (A : MetricAtlas ι E M) (a b : M) where
  n : ℕ
  point : ℕ → M
  start : point 0 = a
  finish : point n = b
  piece : ∀ i : Fin n, Piece A (point i) (point (i.val + 1))

noncomputable def PiecewisePath.length {a b : M} (P : PiecewisePath A a b) : ℝ :=
  ∑ i : Fin P.n, (P.piece i).length

theorem Piece.exists_path {a b : M} (P : Piece A a b) :
    ∃ Q : PiecewisePath A a b, Q.length = P.length := by
  let x (i : ℕ) := if i = 0 then a else b
  let piece (i : Fin 1) : Piece A (x i) (x (i.val + 1)) := by
    have hi : i = 0 := Subsingleton.elim i 0
    subst i
    simpa [x] using P
  let Q : PiecewisePath A a b := ⟨1, x, by simp [x], by simp [x], piece⟩
  refine ⟨Q, ?_⟩
  change (∑ i : Fin 1, (piece i).length) = P.length
  rw [Fin.sum_univ_one]
  rfl

/-- The infimum of lengths of finite piecewise differentiable paths in the atlas. -/
noncomputable def MetricAtlas.pathLengthDistance (A : MetricAtlas ι E M) (a b : M) : ℝ :=
  sInf {l : ℝ | ∃ P : PiecewisePath A a b, P.length = l}

theorem MetricAtlas.pathLengthDistance_le_piece (A : MetricAtlas ι E M) {a b : M}
    (P : Piece A a b) : A.pathLengthDistance a b ≤ P.length := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro l ⟨Q, rfl⟩
    exact Finset.sum_nonneg fun i _ => (Q.piece i).length_nonneg
  · exact P.exists_path

/-- Every exit from an open set reaches its closed enclosure first. -/
theorem first_exit {f : ℝ → M} {V K : Set M}
    (hf : ContinuousOn f times) (hV : IsOpen V) (hK : IsClosed K)
    (hVK : V ⊆ K) (hstart : f 0 ∈ V) (hexit : ¬ MapsTo f times V) :
    ∃ s ∈ Ioc (0 : ℝ) 1, f s ∉ V ∧ MapsTo f (Icc 0 s) K := by
  let S := times ∩ f ⁻¹' Vᶜ
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc hV.isClosed_compl) inter_subset_left
  unfold MapsTo at hexit
  push_neg at hexit
  obtain ⟨t,ht,hout⟩ := hexit
  obtain ⟨s,hs,hmin⟩ := hS.exists_isLeast ⟨t,ht,hout⟩
  have hs0 : 0 < s := lt_of_le_of_ne hs.1.1 (fun e => hs.2 (e ▸ hstart))
  have hb : MapsTo f (Ico 0 s) V := fun u hu => by
    by_contra hn
    exact (not_le_of_gt hu.2) (hmin (show u ∈ S from ⟨⟨hu.1,hu.2.le.trans hs.1.2⟩,hn⟩))
  refine ⟨s,⟨hs0,hs.1.2⟩,hs.2,?_⟩
  intro u hu
  rcases lt_or_eq_of_le hu.2 with hlt | he
  · exact hVK (hb ⟨hu.1,hlt⟩)
  · subst u
    have hlim := (hf s hs.1).mono (show Ico 0 s ⊆ times from
      fun w hw => ⟨hw.1,hw.2.le.trans hs.1.2⟩)
    have hmem : s ∈ closure (Ico (0 : ℝ) s) := by
      rw [closure_Ico hs0.ne]
      exact ⟨hs0.le,le_rfl⟩
    simpa only [hK.closure_eq] using hlim.mem_closure hmem (hb.mono_right hVK)

section Trapping

variable [T2Space M] [CompleteSpace E] [FiniteDimensional ℝ E]

structure TrappingBall (A : MetricAtlas ι E M) (i : ι) (p : E) where
  radius : ℝ
  pos : 0 < radius
  contained : closedBall p radius ⊆ (A.chart i).target
  lower : ∀ x ∈ closedBall p radius, ∀ v,
    (1/2 : ℝ) * ‖v‖ ≤ Real.sqrt ((A.metric i).g x v v)

variable {i : ι} {p : E} (B : TrappingBall A i p)

def TrappingBall.inside : Set M := (A.chart i).symm '' ball p B.radius

def TrappingBall.enclosure : Set M := (A.chart i).symm '' closedBall p B.radius

omit [T2Space M] [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem TrappingBall.mem_inside {x : M} :
    x ∈ B.inside ↔ x ∈ (A.chart i).source ∧ A.chart i x ∈ ball p B.radius :=
  by rw [TrappingBall.inside, (A.chart i).symm_image_eq_source_inter_preimage
    (ball_subset_closedBall.trans B.contained)]; rfl

omit [T2Space M] [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem TrappingBall.mem_enclosure {x : M} :
    x ∈ B.enclosure ↔ x ∈ (A.chart i).source ∧ A.chart i x ∈ closedBall p B.radius :=
  by rw [TrappingBall.enclosure, (A.chart i).symm_image_eq_source_inter_preimage B.contained]; rfl

omit [T2Space M] [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem TrappingBall.open_inside : IsOpen B.inside :=
  (A.chart i).symm.isOpen_image_of_subset_source isOpen_ball
    (ball_subset_closedBall.trans B.contained)

omit [CompleteSpace E] in
theorem TrappingBall.closed_enclosure : IsClosed B.enclosure :=
  (isCompact_closedBall p B.radius |>.image_of_continuousOn
    ((A.chart i).continuousOn_symm.mono B.contained)).isClosed

omit [T2Space M] [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem TrappingBall.inside_subset : B.inside ⊆ B.enclosure :=
  image_mono ball_subset_closedBall

omit [T2Space M] [FiniteDimensional ℝ E] in
private theorem Piece.length_ge_displacement {a b : M} (P : Piece A a b)
    (hP : MapsTo P.pos times B.enclosure) :
    (1/2 : ℝ) * dist (A.chart i b) (A.chart i a) ≤ P.length := by
  have hU : MapsTo ((A.chart i) ∘ P.pos) times (closedBall p B.radius) :=
    fun _ ht => (B.mem_enclosure.mp (hP ht)).2
  have hsource : MapsTo P.pos times (A.chart i).source :=
    fun _ ht => (B.mem_enclosure.mp (hP ht)).1
  rw [← P.rechart_length i hU hsource]
  exact coordinate_displacement_le_length (P.rechart i hU hsource)
    ((metric_continuousOn A i).mono B.contained) (by norm_num) B.lower

/-- Leaving the trapping ball costs at least its radial margin. -/
theorem Piece.exit_length {a b : M} (P : Piece A a b)
    (ha : a ∈ B.inside) (hnot : ¬ MapsTo P.pos times B.inside) :
    (1/2 : ℝ) * (B.radius - dist (A.chart i a) p) ≤ P.length := by
  have hstart : P.pos 0 ∈ B.inside := by rw [P.start]; exact ha
  obtain ⟨s,hs,hsout,hstay⟩ := first_exit P.continuousOn B.open_inside
    B.closed_enclosure B.inside_subset hstart hnot
  have htime : s ∈ times := ⟨hs.1.le,hs.2⟩
  have hcut : MapsTo (P.cut htime).pos times B.enclosure := by
    intro t ht
    rw [P.cut_pos]
    exact hstay ⟨mul_nonneg ht.1 hs.1.le,mul_le_of_le_one_left hs.1.le ht.2⟩
  have hsen := B.mem_enclosure.mp (hstay ⟨hs.1.le,le_rfl⟩)
  have hr : dist (A.chart i (P.pos s)) p = B.radius :=
    le_antisymm hsen.2 (le_of_not_gt (fun hl => hsout (B.mem_inside.mpr ⟨hsen.1,hl⟩)))
  have htri := dist_triangle (A.chart i (P.pos s)) (A.chart i a) p
  rw [hr] at htri
  exact (mul_le_mul_of_nonneg_left (by linarith) (by norm_num) |>.trans
    ((P.cut htime).length_ge_displacement B hcut)).trans (P.cut_length_le htime)

private noncomputable def TrappingBall.potential (x : M) : ℝ := by
  classical
  exact if x ∈ B.inside then dist (A.chart i x) p else B.radius

omit [T2Space M] [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem TrappingBall.potential_le (x : M) : B.potential x ≤ B.radius := by
  classical
  by_cases hx : x ∈ B.inside
  · simpa only [TrappingBall.potential,if_pos hx] using (B.mem_inside.mp hx).2.le
  · simp [TrappingBall.potential,hx]

private theorem Piece.potential_change {a b : M} (P : Piece A a b) :
    (1/2 : ℝ) * (B.potential b - B.potential a) ≤ P.length := by
  classical
  by_cases ha : a ∈ B.inside
  · by_cases hP : MapsTo P.pos times B.inside
    · have hb : b ∈ B.inside := by
        rw [← P.finish]; exact hP (show (1 : ℝ) ∈ times from ⟨zero_le_one,le_rfl⟩)
      have htri := dist_triangle (A.chart i b) (A.chart i a) p
      simp only [TrappingBall.potential,if_pos ha,if_pos hb]
      exact (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)).trans
        (P.length_ge_displacement B (hP.mono_right B.inside_subset))
    · have hb := B.potential_le b
      have haeq : B.potential a = dist (A.chart i a) p := by simp [TrappingBall.potential,ha]
      rw [haeq]
      exact (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)).trans
        (P.exit_length B ha hP)
  · have hb := B.potential_le b
    simp only [TrappingBall.potential,if_neg ha]
    exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hb)).trans P.length_nonneg

theorem PiecewisePath.localize {a b : M} (P : PiecewisePath A a b) (ha : a ∈ B.inside)
    (hlen : P.length < (1/2 : ℝ) * (B.radius - dist (A.chart i a) p)) :
    ∀ j, MapsTo (P.piece j).pos times B.inside := by
  classical
  have hp (j : ℕ) (hj : j ≤ P.n) :
      (1/2 : ℝ) * (B.potential (P.point j) - B.potential a) ≤
        ∑ k : Fin j, (P.piece ⟨k,k.isLt.trans_le hj⟩).length := by
    calc
      _ = ∑ k : Fin j, (1/2 : ℝ) *
          (B.potential (P.point (k.val+1)) - B.potential (P.point k)) := by
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range
          (fun k => B.potential (P.point (k+1)) - B.potential (P.point k)),
          Finset.sum_range_sub (fun k => B.potential (P.point k)),P.start]
      _ ≤ _ := Finset.sum_le_sum fun k _ => (P.piece ⟨k,k.isLt.trans_le hj⟩).potential_change B
  have hsum (j : Fin P.n) :
      (∑ k : Fin j.val, (P.piece ⟨k,k.isLt.trans j.isLt⟩).length) +
        (P.piece j).length ≤ P.length := by
    have he := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun k : Fin P.n => k.val ≤ j.val) Finset.univ)
      (f := fun k => (P.piece k).length) (fun k _ _ => (P.piece k).length_nonneg)
    change _ ≤ ∑ k : Fin P.n, (P.piece k).length
    apply le_trans _ he
    apply le_of_eq
    calc
      _ = ∑ k : Fin (j.val+1), (P.piece ⟨k.val,k.isLt.trans_le j.isLt⟩).length := by
        rw [Fin.sum_univ_castSucc]
        rfl
      _ = _ := ?_
    apply Finset.sum_bij (fun k _ => (⟨k.val,k.isLt.trans_le j.isLt⟩ : Fin P.n))
    · intro k _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ k.isLt⟩
    · intro k _ l _ h
      exact Fin.ext (congrArg (fun x : Fin P.n => x.val) h)
    · intro k hk
      exact ⟨⟨k.val,Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2⟩,Finset.mem_univ _,Fin.ext rfl⟩
    · intro k _
      rfl
  intro j
  by_cases hstay : MapsTo (P.piece j).pos times B.inside
  · exact hstay
  exfalso
  have hj := hp j.val j.isLt.le
  have ht := hsum j
  have hnon := (P.piece j).length_nonneg
  have hpa : B.potential a = dist (A.chart i a) p := by simp [TrappingBall.potential,ha]
  by_cases hin : P.point j ∈ B.inside
  · have h := (P.piece j).exit_length B hin hstay
    have hc : B.potential (P.point j) = dist (A.chart i (P.point j)) p := by
      simp [TrappingBall.potential,hin]
    rw [hc,hpa] at hj
    linarith
  · rw [hpa,show B.potential (P.point j) = B.radius by simp [TrappingBall.potential,hin]] at hj
    linarith
end Trapping
end KKM.ManifoldLength

#print axioms KKM.ManifoldLength.PiecewisePath.localize
