import ManifoldLength
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import AffineSubchord
import ShortSegmentMinimization

/-! The affine geodesic equation and minimizing chords in a metric atlas. -/

open Filter Metric Set
open scoped Topology

namespace KKM.ManifoldLength

open GaussLemma NormalChartLength AmbientChartDistance ShortGeodesicChart ShortSegmentMinimization HullInterpolation VariationalFlow

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] {A : MetricAtlas ι E M}

private theorem transition_surjective {i j : ι} {x : E} (hx : x ∈ (A.chart i).target)
    (hy : (A.chart i).symm x ∈ (A.chart j).source) :
    Function.Surjective (fderiv ℝ (A.chart j ∘ (A.chart i).symm) x) := by
  let q : E → E := A.chart j ∘ (A.chart i).symm
  let r : E → E := A.chart i ∘ (A.chart j).symm
  have hq : HasFDerivAt q (fderiv ℝ q x) x :=
    ((A.smooth i j x hx hy).differentiableAt (by norm_num)).hasFDerivAt
  have hqr : q x ∈ (A.chart j).target := (A.chart j).map_source hy
  have hre : (A.chart j).symm (q x) = (A.chart i).symm x := (A.chart j).left_inv hy
  have hry : (A.chart j).symm (q x) ∈ (A.chart i).source :=
    hre.symm ▸ (A.chart i).map_target hx
  have hr : HasFDerivAt r (fderiv ℝ r (q x)) (q x) :=
    ((A.smooth j i _ hqr hry).differentiableAt (by norm_num)).hasFDerivAt
  have he : q ∘ r =ᶠ[𝓝 (q x)] id := by
    have hout : ∀ᶠ y in 𝓝 (q x), y ∈ (A.chart j).target :=
      (A.chart j).open_target.mem_nhds hqr
    have hin : ∀ᶠ y in 𝓝 (q x), (A.chart j).symm y ∈ (A.chart i).source :=
      (((A.chart j).continuousOn_symm _ hqr).continuousAt hout).eventually
        ((A.chart i).open_source.mem_nhds hry)
    filter_upwards [hout,hin] with y hj hi
    change A.chart j ((A.chart i).symm (A.chart i ((A.chart j).symm y))) = y
    rw [(A.chart i).left_inv hi,(A.chart j).right_inv hj]
  have hc : r (q x) = x := by
    change A.chart i ((A.chart j).symm (q x)) = x
    rw [hre,(A.chart i).right_inv hx]
  -- Apply the chain rule at the actual inverse image.
  have hq' : HasFDerivAt q (fderiv ℝ q x) (r (q x)) := hc.symm ▸ hq
  have hid := ((hq'.comp (q x) hr).congr_of_eventuallyEq he.symm).fderiv
  intro v
  refine ⟨fderiv ℝ r (q x) v, ?_⟩
  have h := congrArg (fun T : E →L[ℝ] E => T v) hid
  simpa only [fderiv_id,ContinuousLinearMap.id_apply,ContinuousLinearMap.comp_apply] using h.symm

/-- The metric relation on overlaps and the Levi-Civita identities
give the inhomogeneous change-of-coordinates term. -/
theorem connection_overlap {i j : ι} {x : E} (hx : x ∈ (A.chart i).target)
    (hy : (A.chart i).symm x ∈ (A.chart j).source) (a b : E) :
    let q : E → E := A.chart j ∘ (A.chart i).symm
    let J := fderiv ℝ q
    fderiv ℝ J x a b + (A.metric j).Γ (q x) (J x a) (J x b) =
      J x ((A.metric i).Γ x a b) := by
  classical
  dsimp only
  let q : E → E := A.chart j ∘ (A.chart i).symm
  let J := fderiv ℝ q
  let n := A.metric i
  let m := A.metric j
  have hn : x ∈ n.domain := A.domain i ▸ hx
  have hqy : q x ∈ (A.chart j).target := (A.chart j).map_source hy
  have hqm : q x ∈ m.domain := A.domain j ▸ hqy
  have hq : ContDiffAt ℝ 2 q x := A.smooth i j x hx hy
  have hdq := (hq.differentiableAt (by norm_num)).hasFDerivAt
  have hJ := ((hq.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt
  have hsource := (A.chart i).open_target.mem_nhds hx
  have htarg := (((A.chart i).continuousOn_symm _ hx).continuousAt hsource).eventually
    ((A.chart j).open_source.mem_nhds hy)
  have hmetric (b c : E) : (fun y => m.g (q y) (J y b) (J y c)) =ᶠ[𝓝 x]
      (fun y => n.g y b c) := by
    filter_upwards [hsource,htarg] with y hsy hty
    exact A.overlap i j y hsy hty b c
  let U (a b : E) := fderiv ℝ J x a b + m.Γ (q x) (J x a) (J x b)
  let V (a b : E) := J x (n.Γ x a b)
  have hU (a b : E) : U a b = U b a := by
    unfold U
    rw [m.torsion_free _ hqm (J x a) (J x b)]
    exact congrArg (fun z => z + m.Γ (q x) (J x b) (J x a))
      ((hq.isSymmSndFDerivAt (by simp)).eq a b)
  have hV (a b : E) : V a b = V b a := by unfold V; rw [n.torsion_free _ hn]
  have hder (a b c : E) :
      m.g (q x) (U a b) (J x c) + m.g (q x) (J x b) (U a c) =
      m.g (q x) (V a b) (J x c) + m.g (q x) (J x b) (V a c) := by
    have hdv (v : E) := hJ.clm_apply (hasFDerivAt_const (c := v) (x := x))
    have hdg := HasFDerivAt.comp (g := m.g) (f := q) x (m.deriv _ hqm) hdq
    have hm1 := HasFDerivAt.clm_apply (c := fun y => m.g (q y)) hdg (hdv b)
    have h1 := HasFDerivAt.clm_apply (c := fun y => m.g (q y) (J y b)) hm1 (hdv c)
    have hn1 := HasFDerivAt.clm_apply (c := n.g) (n.deriv _ hn)
      (hasFDerivAt_const (c := b) (x := x))
    have h2 := HasFDerivAt.clm_apply (c := fun y => n.g y b) hn1
      (hasFDerivAt_const (c := c) (x := x))
    have h := congrArg (fun T : E →L[ℝ] ℝ => T a)
      ((h1.congr_of_eventuallyEq (hmetric b c).symm).unique h2)
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.zero_apply,map_zero,add_zero,zero_add] at h
    rw [m.compatible _ hqm,n.compatible _ hn,← A.overlap i j x hx hy,
      ← A.overlap i j x hx hy] at h
    change m.g (q x) (J x b) (fderiv ℝ J x a c) +
      (m.g (q x) (fderiv ℝ J x a b) (J x c) +
        (m.g (q x) (m.Γ (q x) (J x a) (J x b)) (J x c) +
          m.g (q x) (J x b) (m.Γ (q x) (J x a) (J x c)))) =
        m.g (q x) (V a b) (J x c) + m.g (q x) (J x b) (V a c) at h
    dsimp only [U]
    simp only [map_add,ContinuousLinearMap.add_apply]
    linarith only [h]
  let P (a b c : E) := m.g (q x) (U a b - V a b) (J x c)
  have hsym (a b c : E) : P a b c = P b a c := by unfold P; rw [hU a b,hV a b]
  have hsk (a b c : E) : P a b c + P a c b = 0 := by
    have he := hder a b c
    rw [m.symmetric _ hqm (J x b) (U a c),m.symmetric _ hqm (J x b) (V a c)] at he
    unfold P
    simp only [map_sub,ContinuousLinearMap.sub_apply]
    linarith only [he]
  have hz (a b c : E) : P a b c = 0 := by
    linarith only [hsk a b c,hsk b a c,hsk c a b,hsym a b c,hsym b c a,hsym c a b]
  change U a b = V a b
  apply sub_eq_zero.mp
  by_cases hne : U a b - V a b = 0
  · exact hne
  exfalso
  obtain ⟨c,hc⟩ := transition_surjective hx hy (U a b - V a b)
  have he := hz a b c
  change m.g (q x) (U a b - V a b) (J x c) = 0 at he
  rw [show J x c = U a b - V a b from hc] at he
  exact (ne_of_gt (A.positive j _ hqy _ hne)) he

def IsAffine (m : MetricConnection E) {U : Set E} {a b : E} (γ : ChartCurve U a b) : Prop :=
  ∀ t ∈ times, HasDerivWithinAt γ.vel (-(m.Γ (γ.pos t) (γ.vel t) (γ.vel t))) times t

theorem Piece.rechart_affine {a b : M} (P : Piece A a b) (i : ι) {U : Set E}
    (h : MapsTo ((A.chart i) ∘ P.pos) times U)
    (hi : MapsTo P.pos times (A.chart i).source) (ha : IsAffine (A.metric P.index) P.curve) :
    IsAffine (A.metric i) (P.rechart i h hi) := by
  intro t ht
  let q : E → E := A.chart i ∘ (A.chart P.index).symm
  let J := fderiv ℝ q
  let x := P.curve.pos t
  let v := P.curve.vel t
  have hd := ((A.smooth P.index i x (P.curve.mem ht) (hi ht)).fderiv_right
    (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hD := (hd.hasFDerivAt.comp_hasDerivWithinAt t (P.curve.deriv t ht)).clm_apply
    (ha t ht)
  have he := connection_overlap (A := A) (P.curve.mem ht) (hi ht) v v
  change fderiv ℝ J x v v + (A.metric i).Γ (q x) (J x v) (J x v) =
    J x ((A.metric P.index).Γ x v v) at he
  change HasDerivWithinAt _ (-((A.metric i).Γ (q x) (J x v) (J x v))) times t
  change HasDerivWithinAt _ (fderiv ℝ J x v v + J x (-((A.metric P.index).Γ x v v))) times t at hD
  convert hD using 1
  rw [map_neg]
  rw [← he]
  abel


/-- A parametrized geodesic on a metric atlas. On every chart-covered
subinterval its lift solves the affine equation and has the stated
constant-speed length. -/
structure AffineChord (A : MetricAtlas ι E M) (a b : M) where
  pos : ℝ → M
  start : pos 0 = a
  finish : pos 1 = b
  continuous : ContinuousOn pos times
  length : ℝ
  nonnegative : 0 ≤ length
  in_chart : ∀ (i : ι) (s t : ℝ), s ∈ times → t ∈ times → s < t →
    MapsTo pos (Icc s t) (A.chart i).source →
    ∃ γ : ChartCurve (A.chart i).target (A.chart i (pos s)) (A.chart i (pos t)),
      IsAffine (A.metric i) γ ∧ γ.length (A.metric i).g = (t-s)*length ∧
      ∀ u ∈ times, γ.pos u = A.chart i (pos (s+(t-s)*u))

def AffineChord.Minimizing {a b : M} (C : AffineChord A a b) : Prop :=
  ∀ P : PiecewisePath A a b, C.length ≤ P.length

private theorem subinterval_maps {s t : ℝ} (hst : s ≤ t) :
    MapsTo (fun u : ℝ => s+(t-s)*u) times (Icc s t) := by
  intro u hu
  have h := sub_nonneg.mpr hst
  change s ≤ s+(t-s)*u ∧ s+(t-s)*u ≤ t
  constructor
  · linarith [mul_nonneg h hu.1]
  · linarith [mul_le_of_le_one_right h hu.2]

/-- A coordinate affine geodesic gives an ambient affine geodesic.
In each other chart this follows from the Levi-Civita overlap identity. -/
noncomputable def AffineChord.ofChart {i : ι} {a b : M}
    (ha : a ∈ (A.chart i).source) (hb : b ∈ (A.chart i).source)
    (γ : ChartCurve (A.chart i).target (A.chart i a) (A.chart i b))
    (hγ : IsAffine (A.metric i) γ) : AffineChord A a b := by
  let P : Piece A a b := ⟨i,ha,hb,γ⟩
  have hsq (u : ℝ) (hu : u ∈ times) :
      (A.metric i).g (γ.pos u) (γ.vel u) (γ.vel u) =
        (A.metric i).g (γ.pos 0) (γ.vel 0) (γ.vel 0) :=
    (A.metric i).geodesic_speed_sq (fun u hu => by rw [A.domain i]; exact γ.mem hu) γ.deriv hγ hu
  let L := Real.sqrt ((A.metric i).g (γ.pos 0) (γ.vel 0) (γ.vel 0))
  have hL : γ.length (A.metric i).g = L := by
    unfold ChartCurve.length
    have he : (∫ u in (0 : ℝ)..1,
        Real.sqrt ((A.metric i).g (γ.pos u) (γ.vel u) (γ.vel u))) =
        ∫ _ in (0 : ℝ)..1, L := by
      apply intervalIntegral.integral_congr
      intro u hu
      exact congrArg Real.sqrt (hsq u (by simpa only [uIcc_of_le zero_le_one] using hu))
    rw [he]
    simp
  refine ⟨P.pos,P.start,P.finish,P.continuousOn,γ.length (A.metric i).g,P.length_nonneg,?_⟩
  intro j s t hs ht hst hsource
  let f (u : ℝ) := s+(t-s)*u
  have hf := subinterval_maps hst.le
  have hf' : MapsTo f times times := hf.mono_right (Icc_subset_Icc hs.1 ht.2)
  have hphase (u : ℝ) (hu : u ∈ times) :
      HasDerivWithinAt (fun u => (γ.pos u,γ.vel u))
        (spray (christoffelAcceleration (A.metric i).Γ) (γ.pos u,γ.vel u)) times u :=
    (γ.deriv u hu).prodMk (hγ u hu)
  have hh := AffineSubchord.affine_path_derivative
    (fun x v k => by simp [christoffelAcceleration,map_smul,smul_smul,← smul_neg,pow_two])
    hphase hs ht
  let J : ChartCurve (A.chart i).target (A.chart i (P.pos s)) (A.chart i (P.pos t)) :=
    { pos := fun u => γ.pos (f u)
      vel := fun u => (t-s) • γ.vel (f u)
      start := by
        change γ.pos (s + (t-s)*0) = _
        rw [mul_zero,add_zero]
        exact ((A.chart i).right_inv (γ.mem hs)).symm
      finish := by
        change γ.pos (s + (t-s)*1) = _
        rw [show s+(t-s)*1 = t by ring]
        exact ((A.chart i).right_inv (γ.mem ht)).symm
      mem := fun _ hu => γ.mem (hf' hu)
      deriv := fun u hu => (hh u hu).fst
      vel_cont := continuous_snd.comp_continuousOn
        (fun u hu => (hh u hu).continuousWithinAt) }
  let Q : Piece A (P.pos s) (P.pos t) :=
    ⟨i,(A.chart i).map_target (γ.mem hs),(A.chart i).map_target (γ.mem ht),J⟩
  have hj : MapsTo Q.pos times (A.chart j).source := fun _ hu => hsource (hf hu)
  have hT : MapsTo ((A.chart j) ∘ Q.pos) times (A.chart j).target :=
    fun _ hu => (A.chart j).map_source (hj hu)
  refine ⟨Q.rechart j hT hj,Q.rechart_affine j hT hj (fun u hu => (hh u hu).snd),?_,?_⟩
  · rw [Q.rechart_length j hT hj]
    change J.length (A.metric i).g = _
    rw [hL]
    unfold ChartCurve.length
    have he : (∫ u in (0 : ℝ)..1, Real.sqrt ((A.metric i).g (γ.pos (f u))
        ((t-s) • γ.vel (f u)) ((t-s) • γ.vel (f u)))) =
        ∫ _ in (0 : ℝ)..1, (t-s)*L := by
      apply intervalIntegral.integral_congr
      intro u hu
      have hu' : u ∈ times := by simpa only [uIcc_of_le zero_le_one] using hu
      simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,← mul_assoc]
      rw [Real.sqrt_mul (mul_nonneg (sub_nonneg.mpr hst.le) (sub_nonneg.mpr hst.le)), ← pow_two,
        Real.sqrt_sq (sub_nonneg.mpr hst.le), hsq _ (hf' hu')]
    change (∫ u in (0 : ℝ)..1, Real.sqrt ((A.metric i).g (γ.pos (f u))
        ((t-s) • γ.vel (f u)) ((t-s) • γ.vel (f u)))) = _
    rw [he]
    simp
  · intro u _
    rfl

section Compare

variable [T2Space M] [CompleteSpace E] [FiniteDimensional ℝ E]

private noncomputable def PiecewisePath.inChart {a b : M} (P : PiecewisePath A a b)
    (i : ι) (h : ∀ j, MapsTo (P.piece j).pos times (A.chart i).source) :
    PiecewiseCurve (A.metric i).domain (A.chart i a) (A.chart i b) :=
  ⟨P.n,A.chart i ∘ P.point,congrArg (A.chart i) P.start,congrArg (A.chart i) P.finish,
    fun j => (P.piece j).rechart i
      (fun _ hu => A.domain i ▸ (A.chart i).map_source (h j hu)) (h j)⟩

omit [T2Space M] [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem PiecewisePath.inChart_length {a b : M} (P : PiecewisePath A a b)
    (i : ι) (h : ∀ j, MapsTo (P.piece j).pos times (A.chart i).source) :
    (P.inChart i h).length (A.metric i).g = P.length := by
  unfold PiecewiseCurve.length PiecewisePath.length
  apply Finset.sum_congr rfl
  intro j _
  exact (P.piece j).rechart_length i
    (fun _ hu => A.domain i ▸ (A.chart i).map_source (h j hu)) (h j)

/-- Any ambient minimizing affine competitor shorter than the exit cost
can be written as one affine geodesic in the distinguished chart. -/
theorem AffineChord.localize {i : ι} {p : E} (B : TrappingBall A i p)
    {a b : M} (C : AffineChord A a b) (ha : a ∈ B.inside)
    (hlen : C.length < (1/2 : ℝ) * (B.radius - dist (A.chart i a) p)) :
    MapsTo C.pos times B.inside := by
  by_cases hstay : MapsTo C.pos times B.inside
  · exact hstay
  exfalso
  obtain ⟨s,hs,hout,hstay'⟩ := first_exit C.continuous B.open_inside
    B.closed_enclosure B.inside_subset (by rw [C.start]; exact ha) hstay
  have htime : s ∈ times := ⟨hs.1.le,hs.2⟩
  obtain ⟨γ,_,hγlen,hpos⟩ := C.in_chart i 0 s ⟨le_rfl,zero_le_one⟩ htime hs.1
    (fun _ hu => (B.mem_enclosure.mp (hstay' hu)).1)
  have h0 : C.pos 0 ∈ (A.chart i).source := by rw [C.start]; exact (B.mem_inside.mp ha).1
  have hsen := B.mem_enclosure.mp (hstay' ⟨hs.1.le,le_rfl⟩)
  let P : Piece A (C.pos 0) (C.pos s) := ⟨i,h0,hsen.1,γ⟩
  have hP (t : ℝ) (ht : t ∈ times) : P.pos t = C.pos (t*s) := by
    have hts : t*s ∈ Icc (0 : ℝ) s :=
      ⟨mul_nonneg ht.1 hs.1.le,mul_le_of_le_one_left hs.1.le ht.2⟩
    change (A.chart i).symm (γ.pos t) = _
    rw [hpos t ht,sub_zero,zero_add,mul_comm s t]
    exact (A.chart i).left_inv (B.mem_enclosure.mp (hstay' hts)).1
  have hnot : ¬ MapsTo P.pos times B.inside := by
    intro h
    apply hout
    simpa only [hP 1 ⟨zero_le_one,le_rfl⟩,one_mul] using
      (h (show (1 : ℝ) ∈ times from ⟨zero_le_one,le_rfl⟩))
  have he := P.exit_length B (by rw [C.start]; exact ha) hnot
  change _ ≤ γ.length (A.metric i).g at he
  rw [hγlen,sub_zero,C.start] at he
  linarith [mul_le_of_le_one_left C.nonnegative hs.2]

/-- If a chart minimizer is shorter than the cost of exiting the
trapping ball, it minimizes against all ambient competitors. -/
theorem minimizes_ambient {i : ι} {p : E} (B : TrappingBall A i p)
    {a b : M} (ha : a ∈ B.inside) (C : AffineChord A a b)
    (hlen : C.length < (1/2 : ℝ) * (B.radius - dist (A.chart i a) p))
    (hlow : ∀ W : PiecewiseCurve (A.metric i).domain (A.chart i a) (A.chart i b),
      C.length ≤ W.length (A.metric i).g) :
    C.Minimizing := by
  intro P
  by_contra! hn
  have h := P.localize B ha (hn.trans hlen)
  have hsource (j : Fin P.n) : MapsTo (P.piece j).pos times (A.chart i).source :=
    fun _ ht => (B.mem_inside.mp (h j ht)).1
  exact (not_le_of_gt hn) ((hlow (P.inChart i hsource)).trans_eq (P.inChart_length i hsource))

/-- An affine coordinate segment realizing the chart length distance. -/
def ChartMinimizing (m : MetricConnection E) {a b : E} (γ : ChartCurve m.domain a b) : Prop :=
  γ.length m.g = piecewiseLengthDistance m.g m.domain a b ∧ IsAffine m γ

set_option maxHeartbeats 1200000 in
/-- On a single endpoint neighborhood the chart chord is the unique
ambient minimizing chord, with the same affine parameter. -/
theorem eventually_ambient_chords {i : ι} {p : E}
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) p)
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ p) (hp : p ∈ (A.chart i).target)
    (hinner : ∀ v, (A.metric i).g p v v = ‖v‖^2) :
    ∀ᶠ ab in 𝓝 (p,p), ab.1 ∈ (A.chart i).target ∧ ab.2 ∈ (A.chart i).target ∧
      ∃ C : AffineChord A ((A.chart i).symm ab.1) ((A.chart i).symm ab.2),
        C.Minimizing ∧ EqOn C.pos ((A.chart i).symm ∘ g.segment ab) times ∧
        (∃ J : ChartCurve (A.metric i).domain ab.1 ab.2,
          ChartMinimizing (A.metric i) J ∧
          EqOn C.pos ((A.chart i).symm ∘ J.pos) times) ∧
        (∀ W : ChartCurve (A.metric i).domain ab.1 ab.2,
          ChartMinimizing (A.metric i) W →
          EqOn C.pos ((A.chart i).symm ∘ W.pos) times) ∧
        ∀ D : AffineChord A ((A.chart i).symm ab.1) ((A.chart i).symm ab.2),
          D.Minimizing → EqOn D.pos C.pos times := by
  let m := A.metric i
  have hdom : IsOpen m.domain := by rw [A.domain i]; exact (A.chart i).open_target
  have hp' : p ∈ m.domain := A.domain i ▸ hp
  have hpsd (x : E) (hx : x ∈ m.domain) (v : E) : 0 ≤ m.g x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (A.positive i x (A.domain i ▸ hx) v hv).le
  have hout : ∀ᶠ x in 𝓝 p, x ∈ (A.chart i).target := (A.chart i).open_target.mem_nhds hp
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp
    (hout.and (eventually_metric_speed_lower hp' hinner))
  let B : TrappingBall A i p :=
    ⟨R/2,half_pos hR,fun _ hx => (hball (closedBall_subset_ball (half_lt_self hR) hx)).1,
      fun _ hx => (hball (closedBall_subset_ball (half_lt_self hR) hx)).2⟩
  have hmin := eventually_segment_minimizes g hΓ hdom hp' hpsd hinner
  have hinv := endpointInverse_contDiffAt g (christoffel_spray_contDiffAt hΓ)
  let len (ab : E × E) := Real.sqrt (m.g ab.1 (pairLog g ab.1 ab.2) (pairLog g ab.1 ab.2))
  have hlc : ContinuousAt len (p,p) := by
    have hlog : ContinuousAt (fun ab : E × E => pairLog g ab.1 ab.2) (p,p) :=
      continuous_snd.continuousAt.comp hinv.continuousAt
    have hm : ContinuousAt (fun ab : E × E => m.g ab.1) (p,p) :=
      (HasFDerivAt.continuousAt (𝕜 := ℝ) (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)
        (m.deriv p hp')).comp continuous_fst.continuousAt
    have h₁ : Continuous (fun z : (E →L[ℝ] E →L[ℝ] ℝ) × E => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    have h₂ : Continuous (fun z : (E →L[ℝ] ℝ) × E => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    exact Real.continuous_sqrt.continuousAt.comp
      (h₂.continuousAt.comp ((h₁.continuousAt.comp (hm.prodMk hlog)).prodMk hlog))
  have hsmall : ∀ᶠ ab in 𝓝 (p,p), len ab < R/8 := by
    have hzero : len (p,p) = 0 := by
      simp only [len,pairLog_self g g.segmentDomain_base,map_zero,
        ContinuousLinearMap.zero_apply,Real.sqrt_zero]
    exact hlc.eventually (Iio_mem_nhds (by rw [hzero]; positivity))
  have hnear : ∀ᶠ x in 𝓝 p, x ∈ ball p (R/4) := ball_mem_nhds p (by positivity)
  filter_upwards [hmin,hsmall,hnear.prod_nhds hnear] with ab hγ hl hab
  obtain ⟨γ,hseg,hpos,hlen,hcomp,huniq⟩ := hγ
  have hhalf : R/4 < B.radius := by change R/4 < R/2; linarith
  have hB₁ : ab.1 ∈ ball p B.radius := lt_trans hab.1 hhalf
  have hB₂ : ab.2 ∈ ball p B.radius := lt_trans hab.2 hhalf
  have ha := B.contained (ball_subset_closedBall hB₁)
  have hb := B.contained (ball_subset_closedBall hB₂)
  refine ⟨ha,hb,?_⟩
  let a := (A.chart i).symm ab.1
  let b := (A.chart i).symm ab.2
  have hae : A.chart i a = ab.1 := (A.chart i).right_inv ha
  have hbe : A.chart i b = ab.2 := (A.chart i).right_inv hb
  have hstay (t : ℝ) (ht : t ∈ times) : g.segment ab t ∈ m.domain := by rw [← hpos]; exact γ.mem ht
  let J := segmentCurve g hseg hstay
  have hJaff : IsAffine m J := fun t ht => (g.follows _ hseg.1.2 t ht).snd
  have he : EqOn J.pos γ.pos times := fun t ht => congrFun hpos.symm t
  have hvel (t : ℝ) (ht : t ∈ times) : J.vel t = γ.vel t :=
    let hdiff := uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num) t ht
    ((J.deriv t ht).derivWithin hdiff).symm.trans
      ((derivWithin_congr he (he ht)).trans ((γ.deriv t ht).derivWithin hdiff))
  have hlenJ : J.length m.g = γ.length m.g := by
    unfold ChartCurve.length
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ times := by simpa only [uIcc_of_le zero_le_one] using ht
    change Real.sqrt (m.g (J.pos t) (J.vel t) (J.vel t)) =
      Real.sqrt (m.g (γ.pos t) (γ.vel t) (γ.vel t))
    rw [he ht',hvel t ht']
  let W : ChartCurve (A.chart i).target (A.chart i a) (A.chart i b) :=
    { J with
      start := J.start.trans hae.symm
      finish := J.finish.trans hbe.symm
      mem := fun _ ht => A.domain i ▸ J.mem ht }
  let C := AffineChord.ofChart ((A.chart i).map_target ha) ((A.chart i).map_target hb)
    W (show IsAffine m W from hJaff)
  have hCL : C.length = J.length m.g := rfl
  have hCpos : EqOn C.pos ((A.chart i).symm ∘ J.pos) times := fun _ _ => rfl
  have hain : a ∈ B.inside := ⟨ab.1,hB₁,rfl⟩
  have hlC : C.length < (1/2 : ℝ) * (B.radius - dist (A.chart i a) p) := by
    rw [hCL,length_segmentCurve g hseg hstay,hae]
    change len ab < _
    have ha4 : dist ab.1 p < R/4 := hab.1
    dsimp only [B]
    linarith [ha4]
  have hcomp' (P : PiecewiseCurve m.domain (A.chart i a) (A.chart i b)) :
      C.length ≤ P.length m.g := by
    rw [hCL,hlenJ]
    let P' : PiecewiseCurve m.domain ab.1 ab.2 :=
      { P with start := P.start.trans hae, finish := P.finish.trans hbe }
    exact hcomp P'
  have hCmin := minimizes_ambient B hain C hlC hcomp'
  refine ⟨C,hCmin,hCpos,⟨J,⟨hlenJ.trans hlen,hJaff⟩,hCpos⟩,?_,?_⟩
  · intro Z hZ t ht
    rw [hCpos ht]
    exact congrArg (A.chart i).symm ((he ht).trans
      (huniq Z hZ.2 (hZ.1.trans hlen.symm) ht).symm)
  · intro D hD
    let P : Piece A a b := ⟨i,(A.chart i).map_target ha,(A.chart i).map_target hb,W⟩
    obtain ⟨S,hS⟩ := P.exists_path
    have hDle := hD S
    rw [hS,show P.length = C.length from rfl] at hDle
    have hDin := D.localize B hain (hDle.trans_lt hlC)
    obtain ⟨V,hV,hVl,hVpos⟩ := D.in_chart i 0 1 ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩
      zero_lt_one (fun _ ht => (B.mem_inside.mp (hDin ht)).1)
    have hVL : V.length m.g = D.length := by simpa only [sub_zero,one_mul] using hVl
    let Z : ChartCurve m.domain ab.1 ab.2 :=
      { V with
        start := V.start.trans ((congrArg (A.chart i) D.start).trans hae)
        finish := V.finish.trans ((congrArg (A.chart i) D.finish).trans hbe)
        mem := fun _ ht => by rw [A.domain i]; exact V.mem ht }
    have hVL' : Z.length m.g = D.length := hVL
    obtain ⟨T,hT⟩ := PiecewiseCurve.exists_one_piece Z m.g
    have hDlen : D.length = γ.length m.g := le_antisymm (hDle.trans_eq (hCL.trans hlenJ))
      ((hcomp T).trans_eq (hT.trans hVL'))
    have h := huniq Z hV (hVL'.trans hDlen)
    intro t ht
    have hZt : Z.pos t = A.chart i (D.pos t) := by
      simpa only [sub_zero,one_mul,zero_add] using hVpos t ht
    rw [hCpos ht]
    change D.pos t = (A.chart i).symm (J.pos t)
    rw [he ht,← h ht,hZt,(A.chart i).left_inv (B.mem_inside.mp (hDin ht)).1]

end Compare
end KKM.ManifoldLength

#print axioms KKM.ManifoldLength.connection_overlap
#print axioms KKM.ManifoldLength.eventually_ambient_chords
