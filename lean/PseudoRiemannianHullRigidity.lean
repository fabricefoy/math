import ProjectiveTractor
import AffineCoordinateChange
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The pseudo-Riemannian Beltrami consequence of compact small affine hulls.
The topology and the short-segment estimates use the auxiliary Euclidean
norm. The actual metric is the symmetric nondegenerate coordinate pairing. -/

open Filter Set
open scoped Topology ContDiff

set_option maxSynthPendingDepth 4

namespace KKM.PseudoRiemannianHullRigidity

open GaussLemma CoordinateCurvature AffineProjectiveRigidity ProjectiveTractor
open ShortGeodesicChart HullInterpolation

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

local notation "Form" => (E →L[ℝ] E →L[ℝ] ℝ)

private def lower (g : Form) : E →ₗ[ℝ] Module.Dual ℝ E :=
  (LinearMap.toContinuousLinearMap.symm : (E →L[ℝ] ℝ) ≃ₗ[ℝ] Module.Dual ℝ E).toLinearMap.comp
    g.toLinearMap

private theorem lower_apply (g : Form) (a b : E) : lower g a b = g a b := rfl

private def raised (g P : Form) (h : Function.Injective g) : E →ₗ[ℝ] E := by
  have hi : Function.Injective (lower g) := fun x y he => h
    (ContinuousLinearMap.ext fun z => LinearMap.congr_fun he z)
  have he := LinearEquiv.ofBijective (lower g) ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm).mp hi⟩
  exact he.symm.toLinearMap.comp (lower P)

private theorem raised_pair (g P : Form) (h : Function.Injective g) (a b : E) :
    g (raised g P h a) b = P a b := by
  unfold raised
  simp [← lower_apply g, lower_apply P]

/-- Pure projective Schouten curvature that is skew for a nondegenerate
symmetric pairing must be of space-form type. The trace argument also
forces the initially nonsymmetric Schouten form to be symmetric. -/
theorem schouten_proportional_of_metric_skew (g P : Form)
    (hd : 2 < Module.finrank ℝ E) (hnd : Function.Injective g)
    (hs : ∀ a b, g a b = g b a)
    (hsk : ∀ a b c d, g (P b c • a - P a c • b - (P a b-P b a) • c) d +
      g c (P b d • a - P a d • b - (P a b-P b a) • d) = 0) :
    ∃ k : ℝ, ∀ b c, P b c = k * g b c := by
  let S := raised g P hnd
  let n : ℝ := Module.finrank ℝ E
  let k := LinearMap.trace ℝ E S
  have hS (a b : E) : g (S a) b = P a b := raised_pair g P hnd a b
  have hv (a b c : E) :
      P b c • a - P a c • b + g a c • S b - g b c • S a -
        (2*(P a b-P b a)) • c = 0 := by
    apply hnd
    apply ContinuousLinearMap.ext
    intro d
    have he := hsk a b c d
    rw [hs c] at he
    simp only [map_add,map_sub,map_smul,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.zero_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
      map_zero,smul_eq_mul,hS] at he ⊢
    rw [hs d c] at he
    linarith only [he]
  have htr (b c : E) : (n+2)*P b c - 2*P c b = k*g b c := by
    let L : E →ₗ[ℝ] E := P b c • LinearMap.id -
      (P.flip c).toLinearMap.smulRight b + (g.flip c).toLinearMap.smulRight (S b) -
      g b c • S - ((2:ℝ) • ((P.flip b).toLinearMap - (P b).toLinearMap)).smulRight c
    have hL : L = 0 := by
      apply LinearMap.ext
      intro a
      simpa [L,sub_smul,smul_sub,smul_smul,mul_sub] using hv a b c
    have he := congrArg (LinearMap.trace ℝ E) hL
    simp only [L,map_sub,map_add,map_smul,map_zero,LinearMap.trace_id,trace_rank_one] at he
    change P b c * n - P b c + g (S b) c - g b c * k - 2 * (P c b - P b c) = 0 at he
    rw [hS] at he
    linear_combination he
  have hn : (2 : ℝ) < n := by dsimp [n]; exact_mod_cast hd
  have hsym (b c : E) : P b c = P c b := by
    have h₁ := htr b c
    have h₂ := htr c b
    rw [hs c b] at h₂
    have he : (n+4)*(P b c-P c b) = 0 := by linear_combination h₁-h₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by linarith))
  refine ⟨k/n,?_⟩
  intro b c
  have he := htr b c
  rw [hsym c b] at he
  have hn₀ : n ≠ 0 := by linarith
  field_simp [hn₀]
  linear_combination he

/-- Weyl vanishing for a Levi-Civita connection in any signature gives the
pointwise space-form tensor and its normalized Schouten form. -/
theorem pointwise_space_form_of_weyl_zero (m : MetricConnection E) {x : E}
    (hd : 2 < Module.finrank ℝ E) (hx : m.domain ∈ 𝓝 x)
    (hnd : Function.Injective (m.g x)) (hg : ContDiffAt ℝ 2 m.g x)
    (hΓ : DifferentiableAt ℝ m.Γ x) (hW : weyl (curvature m.Γ x) = 0) :
    ∃ k : ℝ, schoutenForm m.Γ x = k • m.g x ∧
      ∀ a b c, riemann m.Γ x a b c = k • (m.g x b c • a - m.g x a c • b) := by
  let P := schoutenForm m.Γ x
  have hR (a b c : E) :
      riemann m.Γ x a b c = P b c • a - P a c • b - (P a b-P b a) • c := by
    have he := weyl_apply (curvature m.Γ x) a b c
    rw [hW] at he
    exact sub_eq_zero.mp (by simpa only [P,schoutenForm_apply,LinearMap.zero_apply] using he.symm)
  have hs := m.symmetric x (mem_of_mem_nhds hx)
  obtain ⟨k,hk⟩ := schouten_proportional_of_metric_skew (m.g x) P hd hnd hs (by
    intro a b c d
    simpa only [hR] using riemann_metric_skew m hx hg hΓ a b c d)
  refine ⟨k,ContinuousLinearMap.ext fun b => ContinuousLinearMap.ext fun c => hk b c,?_⟩
  intro a b c
  rw [hR,hk b c,hk a c,hk a b,hk b a,hs a b]
  module

omit [FiniteDimensional ℝ E] in
/-- The tensor form gives the sectional curvature on every nondegenerate
two-plane, with the sign convention of the coordinate curvature. -/
theorem sectional_curvature_eq_of_space_form {g : Form} {a b r : E} {k : ℝ}
    (h : r = k • (g b b • a - g a b • b)) (hs : g b a = g a b)
    (hn : g a a * g b b - (g a b)^2 ≠ 0) :
    g r a / (g a a * g b b - (g a b)^2) = k := by
  apply (div_eq_iff hn).mpr
  rw [h]
  simp only [map_smul,map_sub,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    smul_eq_mul,hs]
  ring

/-- The Schouten equation of the flat tractor implies Schur's conclusion
without a positive pairing or a choice of spacelike planes. -/
theorem schur_of_flat_tractor (m : MetricConnection E) {x : E}
    (hd : 2 < Module.finrank ℝ E) (hx : m.domain ∈ 𝓝 x)
    (hnd : Function.Injective (m.g x)) (hΓ : ContDiffAt ℝ ∞ m.Γ x)
    (hA : DifferentiableAt ℝ (tractor m.Γ) x)
    (hflat : ∀ a b, FlatBundleConnection.curvature (tractor m.Γ) x a b = 0)
    (κ : E → ℝ) (hP : ∀ᶠ y in 𝓝 x, schoutenForm m.Γ y = κ y • m.g y) :
    HasFDerivAt κ (0 : E →L[ℝ] ℝ) x := by
  let P := schoutenForm m.Γ
  let g := m.g
  have hm := mem_of_mem_nhds hx
  have hg := m.deriv x hm
  have hPs := (schoutenForm_smooth hΓ).differentiableAt (by simp)
  obtain ⟨b,hb,_,_⟩ := CubicHullRigidity.common_perpendicular hd (0 : E) 0
  have he : ∃ c, g x b c ≠ 0 := by
    by_contra hc
    apply hb
    apply hnd
    apply ContinuousLinearMap.ext
    intro c
    simp only [not_exists,not_not] at hc
    simpa using hc c
  obtain ⟨c,hbc⟩ := he
  have hgval (u v : E) : HasFDerivAt (fun y => g y u v)
      (((m.dg x).flip u).flip v) x := by
    have d := (hg.clm_apply (hasFDerivAt_const (c := u) (x := x))).clm_apply
      (hasFDerivAt_const (c := v) (x := x))
    convert d using 1
    ext a
    simp
  have hpval (u v : E) : HasFDerivAt (fun y => P y u v)
      (((fderiv ℝ P x).flip u).flip v) x := by
    have d := (hPs.hasFDerivAt.clm_apply (hasFDerivAt_const (c := u) (x := x))).clm_apply
      (hasFDerivAt_const (c := v) (x := x))
    convert d using 1
    ext a
    simp [P]
  have hk : DifferentiableAt ℝ κ x := by
    have hq : DifferentiableAt ℝ (fun y => P y b c / g y b c) x := by
      simpa only [div_eq_mul_inv] using
        (hpval b c).differentiableAt.mul ((hgval b c).differentiableAt.inv hbc)
    apply hq.congr_of_eventuallyEq
    filter_upwards [hP,(hgval b c).continuousAt.eventually_ne hbc] with y hy hne
    apply (eq_div_iff hne).mpr
    change P y = _ at hy
    simp [hy,smul_eq_mul,g]
  have hD (a u v : E) : fderiv ℝ P x a u v =
      fderiv ℝ κ x a * g x u v + κ x * m.dg x a u v := by
    have heq : (fun y => P y u v) =ᶠ[𝓝 x] fun y => κ y * g y u v :=
      hP.mono fun y hy => by
        change P y = _ at hy
        simp [hy,smul_eq_mul,g]
    have he := (hk.hasFDerivAt.mul (hgval u v)).congr_of_eventuallyEq heq
    have hh := (hpval u v).unique he
    have hd' := congrArg (fun L : E →L[ℝ] ℝ => L a) hh
    simpa only [ContinuousLinearMap.flip_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,smul_eq_mul,add_comm,mul_comm] using hd'
  have hh (a b c : E) : fderiv ℝ κ x a * g x b c - fderiv ℝ κ x b * g x a c = 0 := by
    have he := schouten_derivative_swap_of_flat hΓ hA a b c (hflat a b)
    change fderiv ℝ P x a b c - fderiv ℝ P x b a c =
      P x b (m.Γ x a c) - P x a (m.Γ x b c) at he
    have heq : P x = κ x • g x := hP.self_of_nhds
    simp only [hD,m.compatible x hm,m.torsion_free x hm b a,heq,
      ContinuousLinearMap.smul_apply,smul_eq_mul] at he
    linear_combination he
  have he (a b : E) : fderiv ℝ κ x a • b - fderiv ℝ κ x b • a = 0 := by
    apply hnd
    apply ContinuousLinearMap.ext
    intro c
    simpa only [map_smul,map_sub,map_zero,ContinuousLinearMap.zero_apply,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] using hh a b c
  have hdκ : fderiv ℝ κ x = 0 := by
    apply ContinuousLinearMap.ext
    intro a
    let L := fderiv ℝ κ x a • (LinearMap.id : E →ₗ[ℝ] E) -
      (fderiv ℝ κ x).toLinearMap.smulRight a
    have hL : L = 0 := LinearMap.ext (he a)
    have ht := congrArg (LinearMap.trace ℝ E) hL
    simp only [L,map_sub,map_zero,map_smul,LinearMap.trace_id,trace_rank_one] at ht
    change fderiv ℝ κ x a * (Module.finrank ℝ E : ℝ) - fderiv ℝ κ x a = 0 at ht
    have hn : (2 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hd
    have hz : ((Module.finrank ℝ E : ℝ)-1) * fderiv ℝ κ x a = 0 := by
      linear_combination ht
    exact (mul_eq_zero.mp hz).resolve_left (by linarith)
  exact hdκ ▸ hk.hasFDerivAt

/-- The constant-curvature tensor identity, stated with no signature
restriction on the pairing. -/
def SpaceFormAt (m : MetricConnection E) (x : E) (k : ℝ) : Prop :=
  ∀ a b c, riemann m.Γ x a b c = k • (m.g x b c • a - m.g x a c • b)

private theorem schouten_of_space_form {m : MetricConnection E} {x : E} {k : ℝ}
    (hd : 2 < Module.finrank ℝ E) (hx : x ∈ m.domain) (h : SpaceFormAt m x k) :
    schoutenForm m.Γ x = k • m.g x := by
  let R := curvature m.Γ x
  let n : ℝ := Module.finrank ℝ E
  have htr (b c : E) : ricci R b c = (n-1)*k*m.g x b c := by
    have he : (R.flip b).flip c = (k*m.g x b c) • LinearMap.id -
        k • ((m.g x).flip c).toLinearMap.smulRight b := by
      apply LinearMap.ext
      intro a
      change riemann m.Γ x a b c = _
      rw [h a b c]
      simp [smul_smul,smul_sub]
    unfold ricci
    rw [he,map_sub,map_smul,map_smul,LinearMap.trace_id,trace_rank_one]
    change k*m.g x b c*n - k*m.g x b c = _
    ring
  apply ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_
  rw [schoutenForm_apply,schouten_apply]
  change (n * ricci R a b + ricci R b a) / (n^2-1) = k * m.g x a b
  rw [htr a b,htr b a,m.symmetric x hx b a]
  have hn : (2:ℝ) < n := by dsimp [n]; exact_mod_cast hd
  have hn₂ : n^2-1 ≠ 0 := by nlinarith
  change (n*((n-1)*k*m.g x a b)+(n-1)*k*m.g x a b)/(n^2-1) = _
  field_simp [hn₂]
  ring

/-- A coordinate atlas with smooth nondegenerate metric pairings.
The chart connection is torsion-free and metric-compatible by its type. -/
structure PseudoMetricAtlas (ι E M : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace M] where
  chart : ι → PartialHomeomorph M E
  covers : ∀ x, ∃ i, x ∈ (chart i).source
  metric : ι → MetricConnection E
  domain : ∀ i, (metric i).domain = (chart i).target
  nondegenerate : ∀ i x, x ∈ (chart i).target → Function.Injective ((metric i).g x)
  smooth : ∀ i j x, x ∈ (chart i).target → (chart i).symm x ∈ (chart j).source →
    ContDiffAt ℝ 4 (chart j ∘ (chart i).symm) x
  overlap : ∀ i j x, x ∈ (chart i).target → (chart i).symm x ∈ (chart j).source →
    ∀ v w, (metric j).g (chart j ((chart i).symm x))
      (fderiv ℝ (chart j ∘ (chart i).symm) x v)
      (fderiv ℝ (chart j ∘ (chart i).symm) x w) = (metric i).g x v w

omit [FiniteDimensional ℝ E] in
private theorem eq_connection_of_same_metric (m n : MetricConnection E) {x : E}
    (hm : x ∈ m.domain) (hn : x ∈ n.domain)
    (hg : m.g =ᶠ[𝓝 x] n.g) (hnd : Function.Injective (n.g x)) :
    m.Γ x = n.Γ x := by
  let B (a b c : E) := n.g x (m.Γ x a b - n.Γ x a b) c
  have hg₀ := hg.self_of_nhds
  have hD : HasFDerivAt n.g (m.dg x) x := (m.deriv x hm).congr_of_eventuallyEq hg.symm
  have hd := hD.unique (n.deriv x hn)
  have hb (a b c : E) : B a b c = B b a c := by simp [B,m.torsion_free x hm,n.torsion_free x hn]
  have hc (a b c : E) : B a b c + B a c b = 0 := by
    have he := congrArg (fun L : E →L[ℝ] Form => L a b c) hd
    change m.dg x a b c = n.dg x a b c at he
    rw [m.compatible x hm,n.compatible x hn,hg₀,n.symmetric x hn b (m.Γ x a c),
      n.symmetric x hn b (n.Γ x a c)] at he
    simp only [B,map_sub,ContinuousLinearMap.sub_apply]
    linarith only [he]
  have hz (a b c : E) : B a b c = 0 := by
    linarith only [hc a b c,hc b a c,hc c a b,hb a b c,hb b c a,hb c a b]
  apply ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_
  apply sub_eq_zero.mp
  apply hnd
  apply ContinuousLinearMap.ext
  intro c
  simpa only [B,map_zero,ContinuousLinearMap.zero_apply] using hz a b c

section Atlas

variable {M ι : Type*} [TopologicalSpace M]

omit [FiniteDimensional ℝ E] in
private theorem affine_overlap (A : PseudoMetricAtlas ι E M) {i j : ι} {x : E}
    (hx : x ∈ (A.chart i).target) (hy : (A.chart i).symm x ∈ (A.chart j).source) :
    AffineCoordinateChange.ConnectionLaw (A.metric j).Γ (A.metric i).Γ
      (A.chart j ∘ (A.chart i).symm) x := by
  let q := (A.chart i).symm.trans (A.chart j)
  have hsource : q.source = (A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.chart j).source :=
    PartialHomeomorph.trans_source _ _
  have hxq : x ∈ q.source := hsource.symm ▸ ⟨hx,hy⟩
  have hdom : q.target ⊆ (A.metric j).domain := by
    intro y hy
    rw [A.domain j]
    rw [show q.target = _ from PartialHomeomorph.trans_target _ _] at hy
    exact hy.1
  have hf (y : E) (hy : y ∈ q.source) : ContDiffAt ℝ 4 q y := by
    rw [show q.source = _ from PartialHomeomorph.trans_source _ _] at hy
    exact A.smooth i j y hy.1 hy.2
  have hi (y : E) (hy : y ∈ q.target) : ContDiffAt ℝ 4 q.symm y := by
    rw [show q.target = _ from PartialHomeomorph.trans_target _ _] at hy
    exact A.smooth j i y hy.1 hy.2
  let m := (A.metric j).pullback q hdom hf hi
  have hmg : m.g =ᶠ[𝓝 x] (A.metric i).g := by
    filter_upwards [q.open_source.mem_nhds hxq] with y hz
    rw [hsource] at hz
    obtain ⟨hyi,hyj⟩ := hz
    apply ContinuousLinearMap.ext fun b => ContinuousLinearMap.ext fun c => ?_
    rw [MetricConnection.pullback_metric_apply]
    exact A.overlap i j y hyi hyj b c
  have hnx : x ∈ (A.metric i).domain := by rwa [A.domain i]
  have hme := eq_connection_of_same_metric m (A.metric i) hxq hnx hmg (A.nondegenerate i x hx)
  apply AffineCoordinateChange.connection_law_of_pullback q hxq
    ((hf x hxq).differentiableAt (by decide)) ((hi _ (q.map_source hxq)).differentiableAt (by decide))
  intro u v
  rw [← hme]
  exact MetricConnection.pullback_connection_apply (A.metric j) q hdom hf hi x u v

omit [FiniteDimensional ℝ E] in
private theorem transport_space_form (A : PseudoMetricAtlas ι E M)
    {i j : ι} {x : E} {k : ℝ}
    (hx : x ∈ (A.chart i).target) (hy : (A.chart i).symm x ∈ (A.chart j).source)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → DifferentiableAt ℝ (A.metric i).Γ x)
    (h : SpaceFormAt (A.metric j) (A.chart j ((A.chart i).symm x)) k) :
    SpaceFormAt (A.metric i) x k := by
  let q : E → E := A.chart j ∘ (A.chart i).symm
  let J := fderiv ℝ q x
  have hg (a b : E) :
      (A.metric j).g (q x) (J a) (J b) = (A.metric i).g x a b :=
    A.overlap i j x hx hy a b
  have hJ : Function.Injective J := by
    intro a b he
    apply A.nondegenerate i x hx
    apply ContinuousLinearMap.ext
    intro c
    rw [← hg,← hg,he]
  have hqt : q x ∈ (A.chart j).target := (A.chart j).map_source hy
  have ho : ∀ᶠ y in 𝓝 x, AffineCoordinateChange.ConnectionLaw
      (A.metric j).Γ (A.metric i).Γ q y := by
    have hnear := (A.chart i).open_target.mem_nhds hx
    have hynear := (((A.chart i).continuousOn_symm x hx).continuousAt hnear).eventually
      ((A.chart j).open_source.mem_nhds hy)
    filter_upwards [hnear,hynear] with y hiy hjy
    exact affine_overlap A hiy hjy
  intro a b c
  apply hJ
  have hc := CubicHullCurvatureOverlap.riemann_coordinate_change
    ((A.smooth i j x hx hy).of_le (by decide)) (hΓ i x hx) (hΓ j (q x) hqt) ho a b c
  change riemann (A.metric j).Γ (q x) (J a) (J b) (J c) = _ at hc
  change SpaceFormAt (A.metric j) (q x) k at h
  rw [← hc, h (J a) (J b) (J c), hg, hg,map_smul,map_sub,map_smul,map_smul]

variable [PreconnectedSpace M]

/-- The pseudo-Riemannian Beltrami conclusion for a connected atlas:
vanishing projective Weyl curvature in a chart at each point forces one
space-form constant in every chart. -/
theorem constant_curvature_of_weyl_zero (A : PseudoMetricAtlas ι E M)
    (hd : 2 < Module.finrank ℝ E)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
    (hW : ∀ p : M, ∃ i, p ∈ (A.chart i).source ∧
      weyl (curvature (A.metric i).Γ (A.chart i p)) = 0) :
    ∃ k : ℝ, ∀ i x, x ∈ (A.chart i).target → SpaceFormAt (A.metric i) x k := by
  classical
  have hdom (i : ι) {x : E} (hx : x ∈ (A.chart i).target) : (A.metric i).domain ∈ 𝓝 x := by
    rw [A.domain i]
    exact (A.chart i).open_target.mem_nhds hx
  have hΓd (i : ι) (x : E) (hx : x ∈ (A.chart i).target) :
      DifferentiableAt ℝ (A.metric i).Γ x := (hΓ i x hx).differentiableAt (by simp)
  have hpoint (p : M) :
      ∃ k : ℝ, ∀ i x, x ∈ (A.chart i).target → (A.chart i).symm x = p →
        SpaceFormAt (A.metric i) x k := by
    obtain ⟨j,hj,hWj⟩ := hW p
    have hq := (A.chart j).map_source hj
    obtain ⟨k,_,hk⟩ := pointwise_space_form_of_weyl_zero (A.metric j) hd (hdom j hq)
      (A.nondegenerate j _ hq) (hg j _ hq) (hΓd j _ hq) hWj
    refine ⟨k,fun i x hx he => ?_⟩
    have hy : (A.chart i).symm x ∈ (A.chart j).source := he.symm ▸ hj
    apply transport_space_form A hx hy hΓd
    simpa only [he] using hk
  choose κ hκ using hpoint
  have hmodel (i : ι) (x : E) (hx : x ∈ (A.chart i).target) :
      SpaceFormAt (A.metric i) x (κ ((A.chart i).symm x)) :=
    hκ ((A.chart i).symm x) i x hx rfl
  have hW' (i : ι) (x : E) (hx : x ∈ (A.chart i).target) :
      weyl (curvature (A.metric i).Γ x) = 0 := by
    have hm := hdom i hx
    refine (weyl_zero_iff_preserves_planes hd (hΓd i x hx)
      (eventually_of_mem hm (fun y hy => (A.metric i).torsion_free y hy))).2 ?_
    intro a b
    let k := κ ((A.chart i).symm x)
    let g := (A.metric i).g x
    refine Submodule.mem_span_pair.mpr ⟨k*g b b,-(k*g a b),?_⟩
    rw [hmodel i x hx a b b]
    change _ = k • (g b b • a - g a b • b)
    module
  have hdiff (i : ι) (x : E) (hx : x ∈ (A.chart i).target) :
      HasFDerivAt (κ ∘ (A.chart i).symm) (0 : E →L[ℝ] ℝ) x := by
    let T := (A.chart i).target
    let m := A.metric i
    have hT : IsOpen T := (A.chart i).open_target
    have hA : DifferentiableAt ℝ (tractor m.Γ) x :=
      ((tractor_smoothOn (hΓ i) x hx).contDiffAt (hT.mem_nhds hx)).differentiableAt (by simp)
    have hflat := tractor_flat_of_weyl_zero hT hd (hΓ i)
      (fun y hy => m.torsion_free y (mem_of_mem_nhds (hdom i hy))) (hW' i) x hx
    apply schur_of_flat_tractor m hd (hdom i hx) (A.nondegenerate i x hx) (hΓ i x hx)
      hA hflat (κ ∘ (A.chart i).symm)
    filter_upwards [hT.mem_nhds hx] with y hy
    exact schouten_of_space_form hd (mem_of_mem_nhds (hdom i hy)) (hmodel i y hy)
  have hloc : IsLocallyConstant κ := by
    apply IsLocallyConstant.iff_isOpen_fiber.mpr
    intro k
    rw [isOpen_iff_mem_nhds]
    intro p hp
    obtain ⟨i,hi⟩ := A.covers p
    let T := (A.chart i).target
    have hT : IsOpen T := (A.chart i).open_target
    have hWκ : IsOpen (T ∩ (κ ∘ (A.chart i).symm) ⁻¹' {k}) :=
      hT.isOpen_inter_preimage_of_fderiv_eq_zero
        (fun x hx => (hdiff i x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => (hdiff i x hx).fderiv) _
    have hpW : A.chart i p ∈ T ∩ (κ ∘ (A.chart i).symm) ⁻¹' {k} := by
      refine ⟨(A.chart i).map_source hi,?_⟩
      simpa only [mem_preimage,Function.comp_apply,(A.chart i).left_inv hi] using hp
    have hpre := ((A.chart i).continuousOn p hi).continuousAt
      ((A.chart i).open_source.mem_nhds hi) |>.eventually (hWκ.mem_nhds hpW)
    filter_upwards [hpre,(A.chart i).open_source.mem_nhds hi] with y hy hyi
    simpa only [mem_preimage,Function.comp_apply,(A.chart i).left_inv hyi] using hy.2
  obtain ⟨k,hk⟩ := hloc.exists_eq_const
  exact ⟨k,fun i x hx => by simpa only [hk,Function.const_apply] using hmodel i x hx⟩

variable [CompleteSpace E] [ProperSpace E]

/-- If all sufficiently small anchored triples have compact ordinary
affine hulls in a chart at every point, the pseudo-Riemannian metric has
constant sectional curvature on its connected manifold. -/
theorem constant_curvature_of_compact_affine_hulls (A : PseudoMetricAtlas ι E M)
    (hd : 2 < Module.finrank ℝ E)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
    (hcompact : ∀ p : M, ∃ i, p ∈ (A.chart i).source ∧
      ∃ g : ShortExponential (christoffelAcceleration (A.metric i).Γ) (A.chart i p),
        ∀ᶠ ab : E × E in 𝓝 (A.chart i p,A.chart i p),
          IsCompact (shortHull g ({A.chart i p,ab.1,ab.2} : Set E))) :
    ∃ k : ℝ, ∀ i x, x ∈ (A.chart i).target → SpaceFormAt (A.metric i) x k := by
  apply constant_curvature_of_weyl_zero A hd hΓ hg
  intro p
  obtain ⟨i,hi,g,hc⟩ := hcompact p
  have hu := (A.chart i).open_target.mem_nhds ((A.chart i).map_source hi)
  refine ⟨i,hi,weyl_zero_of_locally_compact_hulls g hd (eventually_of_mem hu (hΓ i)) ?_ hc⟩
  exact eventually_of_mem hu (fun x hx => (A.metric i).torsion_free x (by rwa [A.domain i]))

end Atlas
end
end KKM.PseudoRiemannianHullRigidity

#print axioms KKM.PseudoRiemannianHullRigidity.schur_of_flat_tractor
#print axioms KKM.PseudoRiemannianHullRigidity.sectional_curvature_eq_of_space_form
#print axioms KKM.PseudoRiemannianHullRigidity.constant_curvature_of_weyl_zero
#print axioms KKM.PseudoRiemannianHullRigidity.constant_curvature_of_compact_affine_hulls
