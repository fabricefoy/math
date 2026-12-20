import KerrParallelChord
import JacobiSecondPairing

/-! Metric pairings for the three Jacobi operators of a normalized chart. -/

open Filter Set
open scoped Matrix Topology BigOperators

namespace KKM.EinsteinJacobiMetric

open CoordinateMetricJet CoordinateCurvature ShortGeodesicChart
open GaussLemma ShortChordJacobiJet CovariantJacobi

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "X" => Coords ι
local notation "Phase" => X × (X × X)
local notation "PairPhase" => Phase × X
local notation "Mat" => Matrix ι ι ℝ
local notation "Γ" => metricChristoffel
local notation "C₄" => ι → ι → ι → ι → ℝ

open private KKM.Kerr.axis_sum KKM.Kerr.quad_deriv KKM.Kerr.weighted_deriv
  KKM.Kerr.weighted_quad from KerrParallelChord

theorem metricChristoffel_zero {G : X → Mat} {q : X}
    (hD : ∀ i j k, D i (fun y => G y j k) q = 0) : Γ G q = 0 := by
  ext u w i
  simp [metricChristoffel_apply, christoffel_zero hD]

theorem component_smooth {G : X → Mat} {q : X} {n : WithTop ℕ∞}
    (hg : ∀ i j, ContDiffAt ℝ n (fun x => G x i j) q)
    (hΓ : ContDiffAt ℝ (n + 1) (Γ G) q) (a b c d : ι) :
    ContDiffAt ℝ n (component G a b c d) q := by
  unfold component
  rw [show (fun x => metricPairing G x (axis c)
      (riemann (Γ G) x (axis a) (axis b) (axis d))) = fun x =>
        axis c ⬝ᵥ (G x *ᵥ riemann (Γ G) x (axis a) (axis b) (axis d)) from
    funext fun x => metricPairing_eq_dotProduct _ _ _ _]
  have hR : ContDiffAt ℝ n (fun x => riemann (Γ G) x (axis a) (axis b) (axis d)) q := by
    have hG := hΓ.of_le (show n ≤ n + 1 by exact le_self_add)
    have h := hΓ.fderiv_right (m := n) le_rfl
    exact ((((h.clm_apply contDiffAt_const).clm_apply contDiffAt_const).clm_apply contDiffAt_const).sub
      (((h.clm_apply contDiffAt_const).clm_apply contDiffAt_const).clm_apply contDiffAt_const)).add
        ((hG.clm_apply contDiffAt_const).clm_apply
          ((hG.clm_apply contDiffAt_const).clm_apply contDiffAt_const)) |>.sub
        ((hG.clm_apply contDiffAt_const).clm_apply
          ((hG.clm_apply contDiffAt_const).clm_apply contDiffAt_const))
  unfold dotProduct Matrix.mulVec
  exact ContDiffAt.sum fun i _ => contDiffAt_const.mul
    (ContDiffAt.sum fun j _ => (hg i j).mul (contDiffAt_pi.mp hR j))

private theorem component_derivative_smooth {G : X → Mat} {q : X}
    (hg : ∀ i j, ContDiffAt ℝ 3 (fun x => G x i j) q)
    (hpos : (G q).PosDef) (hΓ : ContDiffAt ℝ 3 (Γ G) q) (m a b c d : ι) :
    ContDiffAt ℝ 1 (derivativeComponent G m a b c d) q := by
  have hg' (i j : ι) : ContDiffAt ℝ 2 (fun x => G x i j) q :=
    (hg i j).of_le (by decide)
  have hr := component_smooth hg' hΓ
  have hc (k i j : ι) : ContDiffAt ℝ 1 (christoffelEntry G k i j) q :=
    christoffelEntry_contDiffAt_succ (n := 1) hpos hg' k i j
  unfold derivativeComponent D
  exact (((hr a b c d).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).sub
    (ContDiffAt.sum fun k _ =>
      (((hc k m a).mul ((hr k b c d).of_le (by decide))).add
        ((hc k m b).mul ((hr a k c d).of_le (by decide)))).add
        ((hc k m c).mul ((hr a b k d).of_le (by decide))) |>.add
        ((hc k m d).mul ((hr a b c k).of_le (by decide))))

private theorem fderiv_axis_sum (f : X → ℝ) (q u : X) :
    fderiv ℝ f q u = Kerr.weighted u (fun i => D i f q) := by
  conv_lhs => rw [← KKM.Kerr.axis_sum u]
  simp only [D, Kerr.weighted, map_sum, map_smul, smul_eq_mul]

set_option maxHeartbeats 1600000 in
theorem metric_jacobiSecond_contraction_at_rest
    (G : X → Mat) {O : Set X} (hO : IsOpen O) (hpos : ∀ q ∈ O, (G q).PosDef)
    (hg : ∀ q ∈ O, ∀ i j, ContDiffAt ℝ 4 (fun x => G x i j) q)
    {q : X} (hq : q ∈ O) (hzero : Γ G q = 0) (w n u : X) :
    metricPairing G q n (jacobiSecond (Γ G) q u w) =
      Kerr.weighted u (fun m => Kerr.weighted u (fun k =>
        Kerr.quad (fun a b c d => secondDerivativeComponent G m k a b c d q) w u n u)) := by
  let hreg (x : X) (hx : x ∈ O) (i j : ι) := (hg x hx i j).differentiableAt (by decide)
  let conn := coordinateMetricConnection G O hO hpos hreg
  have hΓ (x : X) (hx : x ∈ O) : ContDiffAt ℝ 3 (Γ G) x :=
    metricChristoffel_contDiffAt_succ (n := 3) (hpos x hx) (hg x hx)
  let J := parallelDerivative (Γ G) (jacobi (Γ G))
  have hJ : DifferentiableAt ℝ J (q,u,w) := by
    apply ContDiffAt.differentiableAt (n := 1)
    · exact parallelDerivative_contDiffAt ((hΓ q hq).of_le (by decide))
        (jacobi_contDiffAt_two (hΓ q hq))
    · decide
  let line (t : ℝ) := q + t • u
  have hl : HasDerivAt line u 0 := by
    simpa only [line,id_eq,one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add q
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), line t ∈ O :=
    hl.continuousAt.eventually (by simpa [line] using hO.mem_nhds hq)
  let P (t : ℝ) : PairPhase := ((line t,u,w),n)
  have hP : HasDerivAt P ((u,0,0),0) 0 :=
    ((hl.prodMk (hasDerivAt_const (x := 0) (c := (u,w)))).prodMk
      (hasDerivAt_const (x := 0) (c := n)))
  have hP₀ : P 0 = ((q,u,w),n) := by simp [P,line]
  have hx := (pairedField_derivative conn (z := ((q,u,w),n)) hq hJ).symm
  have hDiff : DifferentiableAt ℝ (pairedField conn J) ((q,u,w),n) := by
    have hd : DifferentiableAt ℝ (J ∘ (Prod.fst : PairPhase → Phase)) ((q,u,w),n) :=
      hJ.comp ((q,u,w),n) (differentiableAt_fst (𝕜 := ℝ) (E := Phase) (F := X))
    exact ((((conn.deriv q hq).differentiableAt.comp _
      (differentiableAt_fst.comp _ differentiableAt_fst)).clm_apply
        differentiableAt_snd).clm_apply hd)
  have hLeft := hDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hP hP₀.symm
  have hv : pairedVelocity conn ((q,u,w),n) = ((u,0,0),0) := by
    change ((u, (-(Γ G q u u), -(Γ G q u w))), -(Γ G q u n)) = _
    simp [hzero]
  have hLeft' : HasDerivAt (fun t => pairedField conn J (P t))
      (metricPairing G q n (jacobiSecond (Γ G) q u w)) 0 := by
    rw [show metricPairing G q n (jacobiSecond (Γ G) q u w) =
      pairedDerivative conn (pairedField conn J) ((q,u,w),n) from hx, pairedDerivative, hv]
    exact hLeft
  let f (t : ℝ) := Kerr.weighted u (fun k =>
    Kerr.quad (fun a b c d => derivativeComponent G k a b c d (line t)) w u n u)
  have he : (fun t => pairedField conn J (P t)) =ᶠ[𝓝 (0 : ℝ)] f := hn.mono fun t ht => by
    have hs (a b c d : ι) : DifferentiableAt ℝ (component G a b c d) (line t) :=
      (component_smooth (n := 2) (fun i j => (hg _ ht i j).of_le (by decide))
        (hΓ _ ht) a b c d).differentiableAt (by decide)
    exact Kerr.metric_jacobiDerivative_contraction G hO hpos hreg ht
      ((hΓ _ ht).of_le (by decide)) hs w n u
  have hf : HasDerivAt f
      (Kerr.weighted u (fun k => Kerr.quad
        (fun a b c d => fderiv ℝ (derivativeComponent G k a b c d) q u) w u n u)) 0 := by
    have hT (k a b c d : ι) : HasDerivAt (fun t => derivativeComponent G k a b c d (line t))
        (fderiv ℝ (derivativeComponent G k a b c d) q u) 0 :=
      ((component_derivative_smooth (fun i j => (hg q hq i j).of_le (by decide))
        (hpos q hq) (hΓ q hq) k a b c d).differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt_of_eq
          0 hl (by simp [line])
    have hquad (k : ι) := KKM.Kerr.quad_deriv (hasDerivAt_const (x := 0) (c := w))
      (hasDerivAt_const (x := 0) (c := u)) (hasDerivAt_const (x := 0) (c := n))
      (hasDerivAt_const (x := 0) (c := u)) (hT k)
    have hquad' (k : ι) : HasDerivAt
        (fun t => Kerr.quad (fun a b c d => derivativeComponent G k a b c d (line t)) w u n u)
        (Kerr.quad (fun a b c d => fderiv ℝ (derivativeComponent G k a b c d) q u) w u n u) 0 := by
      simpa only [Kerr.quad, Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
        using hquad k
    have h := KKM.Kerr.weighted_deriv (hasDerivAt_const (x := 0) (c := u)) hquad'
    simpa only [f, Kerr.weighted, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] using h
  have hRes (m k a b c d : ι) :
      secondDerivativeComponent G m k a b c d q = D m (derivativeComponent G k a b c d) q := by
    have hc (i j l : ι) : christoffelEntry G i j l q = 0 := by
      rw [← christoffel_basis, hzero]
      rfl
    simp [secondDerivativeComponent,hc]
  rw [(hLeft'.congr_of_eventuallyEq he.symm).unique hf]
  simp only [fderiv_axis_sum, hRes, ← KKM.Kerr.weighted_quad]
  exact Kerr.weighted_comm u u _

private def swapPhase : PairPhase →L[ℝ] PairPhase :=
  let a := ContinuousLinearMap.fst ℝ Phase X
  let b := ContinuousLinearMap.snd ℝ Phase X
  let x := (ContinuousLinearMap.fst ℝ X (X × X)).comp a
  let uw := (ContinuousLinearMap.snd ℝ X (X × X)).comp a
  let u := (ContinuousLinearMap.fst ℝ X X).comp uw
  let w := (ContinuousLinearMap.snd ℝ X X).comp uw
  (x.prod (u.prod b)).prod w

omit [DecidableEq ι] in
private theorem pairedDerivative_swap (m : MetricConnection X)
    {F : PairPhase → ℝ} {z : PairPhase}
    (hF : DifferentiableAt ℝ F (swapPhase z))
    (h : F ∘ swapPhase =ᶠ[𝓝 z] F) :
    pairedDerivative m F (swapPhase z) = pairedDerivative m F z := by
  have hs : HasFDerivAt (⇑(swapPhase : PairPhase →L[ℝ] PairPhase)) swapPhase z :=
    (swapPhase : PairPhase →L[ℝ] PairPhase).hasFDerivAt
  have hd := hF.hasFDerivAt.comp z hs
  have he := h.fderiv_eq (𝕜 := ℝ)
  rw [hd.fderiv] at he
  have hv := congrArg (fun L : PairPhase →L[ℝ] ℝ => L (pairedVelocity m z)) he
  exact hv

omit [DecidableEq ι] in
private theorem pairedField_differentiable (m : MetricConnection X)
    {A : Phase → X} {z : PairPhase} (hx : z.1.1 ∈ m.domain)
    (hA : DifferentiableAt ℝ A z.1) : DifferentiableAt ℝ (pairedField m A) z :=
  ((((m.deriv _ hx).differentiableAt.comp z
    (differentiableAt_fst.comp z differentiableAt_fst)).clm_apply
      differentiableAt_snd).clm_apply (hA.comp z differentiableAt_fst))

set_option maxHeartbeats 1600000 in
/-- Metric adjointness differentiates twice while the two vector slots are
parallel. The normalized chart converts the resulting pairings to dots. -/
theorem metric_jacobi_three_symmetric
    (G : X → Mat) {O : Set X} (hO : IsOpen O) (hpos : ∀ q ∈ O, (G q).PosDef)
    (hg : ∀ q ∈ O, ∀ i j, ContDiffAt ℝ 4 (fun x => G x i j) q)
    {q : X} (hq : q ∈ O) (hI : G q = 1) (u n w : X) :
    n ⬝ᵥ curvature (Γ G) q u w = w ⬝ᵥ curvature (Γ G) q u n ∧
    n ⬝ᵥ jacobiDerivative (Γ G) q u w = w ⬝ᵥ jacobiDerivative (Γ G) q u n ∧
    n ⬝ᵥ jacobiSecond (Γ G) q u w = w ⬝ᵥ jacobiSecond (Γ G) q u n := by
  let hreg (x : X) (hx : x ∈ O) (i j : ι) := (hg x hx i j).differentiableAt (by decide)
  let m := coordinateMetricConnection G O hO hpos hreg
  let J := jacobi (Γ G)
  let J₁ := parallelDerivative (Γ G) J
  let J₂ := parallelDerivative (Γ G) J₁
  have hΓ (x : X) (hx : x ∈ O) : ContDiffAt ℝ 3 (Γ G) x :=
    metricChristoffel_contDiffAt_succ (n := 3) (hpos x hx) (hg x hx)
  have hJ (z : Phase) (hz : z.1 ∈ O) : ContDiffAt ℝ 2 J z :=
    jacobi_contDiffAt_two (hΓ _ hz)
  have hJ₁ (z : Phase) (hz : z.1 ∈ O) : ContDiffAt ℝ 1 J₁ z :=
    parallelDerivative_contDiffAt ((hΓ _ hz).of_le (by decide)) (hJ z hz)
  have hn (z : PairPhase) (hz : z.1.1 ∈ O) : ∀ᶠ y in 𝓝 z, y.1.1 ∈ O :=
    continuous_fst.fst.continuousAt.eventually (hO.mem_nhds hz)
  have hbase (z : PairPhase) (hz : z.1.1 ∈ O) :
      pairedField m J (swapPhase z) = pairedField m J z := by
    obtain ⟨⟨x,v,a⟩,b⟩ := z
    have hp : ∀ᶠ y in 𝓝 x, (G y).PosDef := (show ∀ᶠ y in 𝓝 x, y ∈ O from hO.mem_nhds hz).mono hpos
    have h := metric_jacobi_self_adjoint hp
      (fun i j => (hg _ hz i j).of_le (by decide)) v a b
    change m.g x (J (x,v,a)) b = m.g x a (J (x,v,b)) at h
    rw [m.symmetric x hz] at h
    exact h.symm
  have hstep (A : Phase → X) (ha : ∀ z : Phase, z.1 ∈ O → DifferentiableAt ℝ A z)
      (hs : ∀ z : PairPhase, z.1.1 ∈ O → pairedField m A (swapPhase z) = pairedField m A z)
      (z : PairPhase) (hz : z.1.1 ∈ O) :
      pairedField m (parallelDerivative (Γ G) A) (swapPhase z) =
        pairedField m (parallelDerivative (Γ G) A) z := by
    have hswap : (swapPhase z).1.1 ∈ m.domain := hz
    change pairedField m (parallelDerivative m.Γ A) (swapPhase z) =
      pairedField m (parallelDerivative m.Γ A) z
    rw [← pairedField_derivative m hswap (ha _ hswap), ← pairedField_derivative m hz (ha _ hz)]
    exact pairedDerivative_swap m (pairedField_differentiable m hswap (ha _ hswap))
      ((hn z hz).mono fun y hy => hs y hy)
  have hfirst := hstep J (fun z hz => (hJ z hz).differentiableAt (by decide)) hbase
  have hsecond := hstep J₁ (fun z hz => (hJ₁ z hz).differentiableAt le_rfl) hfirst
  have hdot (A : Phase → X) (a b : X) :
      pairedField m A ((q,u,a),b) = b ⬝ᵥ A (q,u,a) := by
    change metricPairing G q b _ = _
    rw [metricPairing_eq_dotProduct,hI,Matrix.one_mulVec]
  refine ⟨?_,?_,?_⟩
  · have h := (hbase ((q,u,w),n) hq).symm
    change pairedField m J ((q,u,w),n) = pairedField m J ((q,u,n),w) at h
    simpa only [hdot,J,jacobi] using h
  · have h := (hfirst ((q,u,w),n) hq).symm
    change pairedField m J₁ ((q,u,w),n) = pairedField m J₁ ((q,u,n),w) at h
    simpa only [hdot,J₁,J,parallelDerivative,jacobiDerivative] using h
  · have h := (hsecond ((q,u,w),n) hq).symm
    change pairedField m J₂ ((q,u,w),n) = pairedField m J₂ ((q,u,n),w) at h
    simpa only [hdot,J₂,J₁,J,jacobiSecond] using h

end KKM.EinsteinJacobiMetric

#print axioms KKM.EinsteinJacobiMetric.metric_jacobiSecond_contraction_at_rest
