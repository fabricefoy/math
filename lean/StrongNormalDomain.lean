import CartanHadamardNormalAtlas
import MovingBallChartField
import NormalDomainData

open Set Filter Metric
open scoped Topology ContDiff InnerProductSpace

noncomputable section

namespace KKM
open GaussLemma ManifoldLength NormalChartLength CartanHadamardNormalAtlas

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MetricSpace M] {A : MetricAtlas ι E M}

/-- A strongly convex normal domain described by its normalized inverse
exponential coordinates. The minimizing requirement concerns their actual
Riemannian lengths and every ambient competitor. The charts are compatible
with the original atlas and need not be among its indices. -/
structure StrongNormalDomain (A : MetricAtlas ι E M) where
  U : Set M
  open_U : IsOpen U
  charts : M → CompatibleChart A
  source : ∀ x ∈ U, (charts x).chart.source = U
  origin : ∀ x ∈ U, (charts x).chart x = 0
  star : ∀ x ∈ U, ∀ v ∈ (charts x).chart.target, ∀ t ∈ times,
    t • v ∈ (charts x).chart.target
  initial : ∀ x ∈ U, ∀ i, x ∈ (A.chart i).source → ∀ u v : E,
    let q := A.chart i ∘ (charts x).chart.symm
    (A.metric i).g (q 0) (fderiv ℝ q 0 u) (fderiv ℝ q 0 v) = ⟪u,v⟫_ℝ
  affineRay : ∀ a ∈ U, ∀ v ∈ (charts a).chart.target, ∀ t ∈ times,
    ∀ i, (charts a).chart.symm (t • v) ∈ (A.chart i).source →
      let q := A.chart i ∘ (charts a).chart.symm
      let x := t • v
      let J := fderiv ℝ q
      fderiv ℝ J x v v + (A.metric i).Γ (q x) (J x v) (J x v) = 0
  radial_min : ∀ a ∈ U, ∀ b ∈ U, ∀ P : PiecewisePath A a b,
    let v := (charts a).chart b
    (∫ t in (0 : ℝ)..1, Real.sqrt ((charts a).metric.g (t • v) v v)) ≤ P.length
  unique_min : ∀ a ∈ U, ∀ b ∈ U, ∀ (C D : AffineChord A a b),
    C.Minimizing → D.Minimizing → EqOn C.pos D.pos times

namespace StrongNormalDomain

variable (N : StrongNormalDomain A) (hs : SmoothTransitions A)

private abbrev B := extend hs N.charts
private abbrev e (a : M) := (N.charts a).chart
private abbrev m (a : M) := (N.charts a).metric

private theorem mem_source {a b : M} (ha : a ∈ N.U) (hb : b ∈ N.U) :
    b ∈ (N.e a).source := (N.source a ha).symm ▸ hb

private theorem center {a : M} (ha : a ∈ N.U) : (N.e a).symm 0 = a := by
  rw [← N.origin a ha]
  exact (N.e a).left_inv (N.mem_source ha ha)

theorem normalized {a : M} (ha : a ∈ N.U) (u v : E) : (N.m a).g 0 u v = ⟪u,v⟫_ℝ := by
  obtain ⟨i,hi⟩ := A.covers a
  have h₀ : (0 : E) ∈ (N.e a).target := N.origin a ha ▸ (N.e a).map_source (N.mem_source ha ha)
  have hi' : (N.e a).symm 0 ∈ (A.chart i).source := by rwa [N.center ha]
  rw [(N.charts a).metric_in_original h₀ hi']
  exact N.initial a ha i hi u v

include hs in
theorem radial {a : M} (ha : a ∈ N.U) {v : E} (hv : v ∈ (N.e a).target)
    {t : ℝ} (ht : t ∈ times) : (N.m a).Γ (t • v) v v = 0 := by
  let x := t • v
  have hx : x ∈ (N.e a).target := N.star a ha v hv t ht
  obtain ⟨i,hi⟩ := A.covers ((N.e a).symm x)
  let q : E → E := A.chart i ∘ (N.e a).symm
  let J := fderiv ℝ q x
  have he := connection_overlap (A := N.B hs) (i := Sum.inr a) (j := Sum.inl i) hx hi v v
  change fderiv ℝ (fderiv ℝ q) x v v + (A.metric i).Γ (q x) (J v) (J v) =
    J ((N.m a).Γ x v v) at he
  rw [N.affineRay a ha v hv t ht i hi, ← map_zero J] at he
  let r : E → E := N.e a ∘ (A.chart i).symm
  have hq := (N.charts a).forward i x hx hi
  have hqt : q x ∈ (A.chart i).target := (A.chart i).map_source hi
  have hrx : (A.chart i).symm (q x) ∈ (N.e a).source := by
    change (A.chart i).symm (A.chart i ((N.e a).symm x)) ∈ (N.e a).source
    rw [(A.chart i).left_inv hi]
    exact (N.e a).map_target hx
  have hr := (N.charts a).backward i (q x) hqt hrx
  have hcomp : r ∘ q =ᶠ[𝓝 x] id := by
    filter_upwards [(N.e a).open_target.mem_nhds hx,
      ((N.e a).continuousAt_symm hx).eventually ((A.chart i).open_source.mem_nhds hi)] with y hy hy'
    change N.e a ((A.chart i).symm (A.chart i ((N.e a).symm y))) = y
    rw [(A.chart i).left_inv hy',(N.e a).right_inv hy]
  have hJ := (((hr.differentiableAt (by simp)).hasFDerivAt.comp x
    (hq.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hcomp.symm).unique
      (hasFDerivAt_id x)
  have hj (w : E) : fderiv ℝ r (q x) (J w) = w :=
    congrArg (fun L : E →L[ℝ] E => L w) hJ
  exact (hj _).symm.trans (by rw [← he,map_zero,map_zero])

private def rayPiece {a b : M} (ha : a ∈ N.U) (hb : b ∈ N.U) :
    Piece (N.B hs) a b := by
  let v := N.e a b
  have hv : v ∈ (N.e a).target := (N.e a).map_source (N.mem_source ha hb)
  refine ⟨Sum.inr a,N.mem_source ha ha,N.mem_source ha hb,
    fun t => t • v, fun _ => v, ?_, ?_, ?_, ?_, continuousOn_const⟩
  · exact (zero_smul ℝ v).trans (N.origin a ha).symm
  · exact one_smul ℝ v
  · exact fun t ht => N.star a ha v hv t ht
  · intro t ht
    simpa using ((hasDerivAt_id t).smul_const v).hasDerivWithinAt (s := times)

private theorem rayAffine {a b : M} (ha : a ∈ N.U) (hb : b ∈ N.U) :
    IsAffine ((N.B hs).metric (N.rayPiece hs ha hb).index) (N.rayPiece hs ha hb).curve := by
  intro t ht
  let v := N.e a b
  have hv : v ∈ (N.e a).target := (N.e a).map_source (N.mem_source ha hb)
  change HasDerivWithinAt (fun _ => v) (-(N.m a).Γ (t • v) v v) times t
  rw [N.radial hs ha hv ht,neg_zero]
  exact hasDerivWithinAt_const _ _ _

private theorem ray_length {a b : M} (ha : a ∈ N.U) (hb : b ∈ N.U) :
    (N.rayPiece hs ha hb).length = ‖N.e a b‖ := by
  let P := N.rayPiece hs ha hb
  let v := N.e a b
  have hsq (t : ℝ) (ht : t ∈ times) : (N.m a).g (t • v) v v = ‖v‖ ^ 2 := by
    have he := ((N.B hs).metric P.index).geodesic_speed_sq
      (fun u hu => ((N.B hs).domain P.index).symm ▸ P.curve.mem hu)
      P.curve.deriv (N.rayAffine hs ha hb) ht
    change (N.m a).g (t • v) v v = (N.m a).g ((0 : ℝ) • v) v v at he
    rw [he,zero_smul,N.normalized ha,real_inner_self_eq_norm_sq]
  change (∫ t in (0 : ℝ)..1, Real.sqrt ((N.m a).g (t • v) v v)) = ‖v‖
  rw [intervalIntegral.integral_congr (fun t ht => by
    rw [hsq t (by rwa [uIcc_of_le zero_le_one] at ht),Real.sqrt_sq (norm_nonneg v)]),
    intervalIntegral.integral_const]
  simp

private theorem dist_eq_atlas (hd : ∀ a b, dist a b = A.pathLengthDistance a b) :
    dist = (N.B hs).pathLengthDistance := by
  funext a b
  exact A.dist_eq_pathLengthDistance_of_chart_extension _ Sum.inl
    (extend_old_chart hs N.charts) (extend_old_metric hs N.charts) hd a b

include hs in
theorem radialDistance (hd : ∀ a b, dist a b = A.pathLengthDistance a b)
    {a b : M} (ha : a ∈ N.U) (hb : b ∈ N.U) : dist a b = ‖N.e a b‖ := by
  have hlo : (N.rayPiece hs ha hb).length ≤ dist a b := by
    rw [hd]
    by_contra! h
    let L : Set ℝ := {l | ∃ P : PiecewisePath A a b, P.length = l}
    have hne : L.Nonempty := by
      by_contra hn
      have hempty : L = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
      have hab : a = b := dist_eq_zero.mp (by
        rw [hd]
        change sInf L = 0
        simp [hempty])
      subst b
      exact hn ⟨0,⟨⟨0,fun _ => a,rfl,rfl,isEmptyElim⟩,by simp [PiecewisePath.length]⟩⟩
    obtain ⟨_,⟨P,rfl⟩,hP⟩ := exists_lt_of_csInf_lt hne (show sInf L < _ from h)
    have hmin := N.radial_min a ha b hb P
    change (N.rayPiece hs ha hb).length ≤ P.length at hmin
    linarith
  have hhi : dist a b ≤ (N.rayPiece hs ha hb).length := by
    rw [N.dist_eq_atlas hs hd]
    exact (N.B hs).pathLengthDistance_le_piece (N.rayPiece hs ha hb)
  exact (le_antisymm hhi hlo).trans (N.ray_length hs ha hb)

private def originalChord {a b : M} (C : AffineChord (N.B hs) a b) : AffineChord A a b :=
  ⟨C.pos,C.start,C.finish,C.continuous,C.length,C.nonnegative,
    fun i s t h₁ h₂ h₃ hm => C.in_chart (Sum.inl i) s t h₁ h₂ h₃ hm⟩

private theorem originalChord_min {a b : M} (C : AffineChord (N.B hs) a b)
    (hC : C.Minimizing) : (N.originalChord hs C).Minimizing := by
  intro P
  let Q : PiecewisePath (N.B hs) a b :=
    ⟨P.n,P.point,P.start,P.finish,fun i =>
      let R := P.piece i
      ⟨Sum.inl R.index,R.start_mem,R.finish_mem,R.curve⟩⟩
  exact hC Q

private theorem reverseAffine {a b : M} (ha : a ∈ N.U) (hb : b ∈ N.U) :
    IsAffine ((N.B hs).metric (N.rayPiece hs ha hb).reverse.index)
      (N.rayPiece hs ha hb).reverse.curve := by
  intro t ht
  let v := N.e a b
  have hv := (N.e a).map_source (N.mem_source ha hb)
  have htime : 1-t ∈ times := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  change HasDerivWithinAt (fun _ => -v) (-(N.m a).Γ ((1-t) • v) (-v) (-v)) times t
  have hz : (N.m a).Γ ((1-t) • v) v v = 0 := N.radial hs ha hv htime
  simp only [map_neg,ContinuousLinearMap.neg_apply,neg_neg,hz,neg_zero]
  exact hasDerivWithinAt_const _ _ _

include hs in
theorem reverse_trace (hd : ∀ a b, dist a b = A.pathLengthDistance a b)
    {a b : M} (ha : a ∈ N.U) (hb : b ∈ N.U) {t : ℝ} (ht : t ∈ times) :
    N.e b ((N.e a).symm (t • N.e a b)) = (1-t) • N.e b a := by
  let P := N.rayPiece hs ha hb
  let Q := N.rayPiece hs hb ha
  let C : AffineChord (N.B hs) b a :=
    AffineChord.ofChart P.reverse.start_mem P.reverse.finish_mem P.reverse.curve
      (N.reverseAffine hs ha hb)
  let D : AffineChord (N.B hs) b a :=
    AffineChord.ofChart Q.start_mem Q.finish_mem Q.curve (N.rayAffine hs hb ha)
  have hC : C.length = dist b a := by
    change P.reverse.length = dist b a
    rw [Piece.reverse_length,N.ray_length hs ha hb, ← N.radialDistance hs hd ha hb,dist_comm]
  have hD : D.length = dist b a := by
    change Q.length = dist b a
    rw [N.ray_length hs hb ha,← N.radialDistance hs hd hb ha]
  have hminC : C.Minimizing := fun R =>
    hC.trans_le ((congrFun (congrFun (N.dist_eq_atlas hs hd) b) a).trans_le
      ((N.B hs).pathLengthDistance_le_path R))
  have hminD : D.Minimizing := fun R =>
    hD.trans_le ((congrFun (congrFun (N.dist_eq_atlas hs hd) b) a).trans_le
      ((N.B hs).pathLengthDistance_le_path R))
  have htime : 1-t ∈ times := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have he := N.unique_min b hb a ha (N.originalChord hs C) (N.originalChord hs D)
    (N.originalChord_min hs C hminC) (N.originalChord_min hs D hminD) htime
  change (N.e a).symm ((1-(1-t)) • N.e a b) = (N.e b).symm ((1-t) • N.e b a) at he
  have hv := N.star b hb _ ((N.e b).map_source (N.mem_source hb ha)) (1-t) htime
  rw [sub_sub_cancel] at he
  rw [he,(N.e b).right_inv hv]

/-- The ambient geometry supplies the normal data on the whole domain. -/
noncomputable def data (hd : ∀ a b, dist a b = A.pathLengthDistance a b) :
    PairwiseNormal.Data E M :=
  (N.B hs).normalDomainData N.open_U Sum.inr N.source N.origin
    (fun _ h => N.normalized h) (fun x hx w hw t ht => ⟨N.star x hx w hw t ht,N.radial hs hx hw ht⟩)
    (fun _ hx _ hy _ ht => N.reverse_trace hs hd hx hy ht)
    (fun _ hx _ hy => N.radialDistance hs hd hx hy)

open RegularHullContact

variable [FiniteDimensional ℝ E] [CompleteSpace E]

/-- The moving-ball theorem for an arbitrary first-hit time on a strongly
convex normal domain. All minimizing competitors belong to the original
ambient metric, and the Killing equation is imposed on one coherent field. -/
theorem first_hit (hd : ∀ a b, dist a b = A.pathLengthDistance a b)
    (o : M) (ho : o ∈ N.U) (X : E → E)
    (hX : ∀ u ∈ (N.m o).domain, DifferentiableAt ℝ X u)
    (hK : ∀ u ∈ (N.m o).domain, IsKillingAt (N.m o) X u)
    {Q : Set M} (hQ : IsCompact Q) (hQU : Q ⊆ N.U) (hconv : MinimizingConvex A Q)
    (y : ℝ → M) {T : ℝ} (hT : 0 < T)
    (hy : ContinuousOn y (Icc 0 T)) (hy₀ : y 0 ∈ interior Q) (hyT : y T ∈ frontier Q)
    (hno : ∀ t ∈ Ico (0 : ℝ) T, y t ∉ frontier Q)
    (hder : ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt (N.e o ∘ y) (X (N.e o (y t))) t) :
    let V := fun z => (N.B hs).fieldIn (Sum.inr o) (Sum.inr z) X 0
    ∃ t ∈ Ioo (0 : ℝ) T, ∃ q ∈ frontier Q, ∃ c : InscribedContact E Q q,
      c.center = y t ∧ c.normal = (dist q (y t))⁻¹ • N.e q (y t) ∧
      dist (y t) q = infDist (y t) (frontier Q) ∧ ⟪c.normal,V q⟫_ℝ < 0 ∧
      KKM.TangentChord.tangentCone (N.e q '' Q) 0 = {v | 0 ≤ ⟪c.normal, v⟫_ℝ} ∧
      dist (y t) q ≤ ∫ s in t..T, ‖V (y s)‖ := by
  let D := N.data hs hd
  have hconv' : MinimizingConvex (N.B hs) Q := by
    intro a ha b hb C hC t ht
    exact hconv a ha b hb (N.originalChord hs C) (N.originalChord_min hs C hC) ht
  exact D.first_hit_of_chart_killing (N.B hs) (N.dist_eq_atlas hs hd) Sum.inr
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun q hq z hz t ht => N.radial hs hq ((N.e q).map_source (N.mem_source hq hz)) ht)
    o ho X hX hK hQ hQU hconv' y hT hy hy₀ hyT hno hder

#print axioms radialDistance
#print axioms reverse_trace
#print axioms first_hit
end StrongNormalDomain
end KKM
