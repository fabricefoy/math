import OriginalImageChart
import AnalyticDirectionalJets

open Set Filter
open scoped Topology BigOperators
namespace KKM.SmoothMetricConvergence

open CoordinateMetricJet GaussianMetricPullback AnalyticDirectionalJets
open ShortGeodesicChart CoordinateRicci EinsteinSmoothAssembly

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "X" => Coords I
local notation "∞" => (↑(⊤ : ℕ∞) : WithTop ℕ∞)

/-- Convergence of all ordered coordinate derivatives, uniformly on compact subsets. -/
def JetConv (U : Set X) (F : ℕ → X → ℝ) (f : X → ℝ) : Prop :=
  ∀ w : List I, ∀ K : Set X, IsCompact K → K ⊆ U →
    TendstoUniformlyOn (fun n => jet axis w (F n)) (jet axis w f) atTop K

omit [DecidableEq I] in
private theorem d_smooth {f : X → ℝ} {x : X} (hf : ContDiffAt ℝ ∞ f x) (v : X) :
    ContDiffAt ℝ ∞ (d v f) x := by
  exact ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp x
    (hf.fderiv_right (by simp)))

private theorem jet_smooth (w : List I) {f : X → ℝ} {x : X}
    (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (jet axis w f) x := by
  induction w generalizing f with
  | nil => exact hf
  | cons i w ih => exact ih (d_smooth hf (axis i))

private theorem jet_add_smooth (w : List I) {f g : X → ℝ} {U : Set X}
    (ho : IsOpen U) (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g x) :
    ∀ x ∈ U, jet axis w (fun y => f y + g y) x = jet axis w f x + jet axis w g x := by
  induction w generalizing f g with
  | nil => exact fun _ _ => rfl
  | cons i w ih =>
    intro x hx
    have he : d (axis i) (fun y => f y + g y) =ᶠ[𝓝 x]
        (fun y => d (axis i) f y + d (axis i) g y) := by
      filter_upwards [ho.mem_nhds hx] with y hy
      simp [d, fderiv_add ((hf y hy).differentiableAt (by simp))
        ((hg y hy).differentiableAt (by simp))]
    change jet axis w _ x = _
    rw [(congr_jet axis w he).self_of_nhds]
    exact ih (fun y hy => d_smooth (hf y hy) _) (fun y hy => d_smooth (hg y hy) _) x hx

private theorem conv_add {U : Set X} (ho : IsOpen U)
    {F G : ℕ → X → ℝ} {f g : X → ℝ}
    (hf : ∀ n x, x ∈ U → ContDiffAt ℝ ∞ (F n) x)
    (hg : ∀ n x, x ∈ U → ContDiffAt ℝ ∞ (G n) x)
    (h : ∀ x ∈ U, ContDiffAt ℝ ∞ f x) (h' : ∀ x ∈ U, ContDiffAt ℝ ∞ g x)
    (hF : JetConv U F f) (hG : JetConv U G g) :
    JetConv U (fun n x => F n x + G n x) (fun x => f x + g x) := by
  intro w K hK hKU
  have hc := (hF w K hK hKU).add (hG w K hK hKU)
  have he : EqOn (jet axis w (fun x => f x + g x))
      (fun x => jet axis w f x + jet axis w g x) K :=
    fun x hx => jet_add_smooth w ho h h' x (hKU hx)
  apply (Metric.tendstoUniformlyOn_iff.mpr ?_)
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hc ε hε] with n hn x hx
  rw [he hx, jet_add_smooth w ho (hf n) (hg n) x (hKU hx)]
  exact hn x hx

private theorem axis_decomp (v : X) : (∑ j, v j • axis j) = v := by
  ext j
  simp [axis, Pi.single_apply, Finset.sum_apply, mul_ite]

private theorem d_comp_axis {f : X → ℝ} {φ : X → X} {x : X}
    (hf : DifferentiableAt ℝ f (φ x)) (hφ : DifferentiableAt ℝ φ x) (i : I) :
    d (axis i) (f ∘ φ) x =
      ∑ j, d (axis i) (fun y => φ y j) x * d (axis j) f (φ x) := by
  have hj (j : I) : d (axis i) (fun y => φ y j) x = fderiv ℝ φ x (axis i) j := by
    exact congrArg (fun L : X →L[ℝ] ℝ => L (axis i))
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) j).hasFDerivAt.comp x
        hφ.hasFDerivAt).fderiv)
  unfold d at *
  rw [(hf.hasFDerivAt.comp x hφ.hasFDerivAt).fderiv]
  change fderiv ℝ f (φ x) (fderiv ℝ φ x (axis i)) = _
  conv_lhs => rw [← axis_decomp (fderiv ℝ φ x (axis i))]
  simp only [map_sum, map_smul, smul_eq_mul, hj]

omit [Fintype I] [DecidableEq I] in
private theorem uniform_weight {K : Set X} (hK : IsCompact K)
    {b : X → ℝ} (hb : ContinuousOn b K) {F : ℕ → X → ℝ} {f : X → ℝ}
    (h : TendstoUniformlyOn F f atTop K) :
    TendstoUniformlyOn (fun n x => b x * F n x) (fun x => b x * f x) atTop K := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hb
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hC' : 0 < |C| + 1 := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (ε / (|C| + 1))
    (div_pos hε hC')] with n hn x hx
  have ht := hn x hx
  rw [Real.dist_eq] at ht ⊢
  rw [← mul_sub, abs_mul]
  have hb' : |b x| ≤ |C| + 1 := by
    have := hC x hx
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self C]
  calc
    |b x| * |f x - F n x| ≤ (|C| + 1) * |f x - F n x| :=
      mul_le_mul_of_nonneg_right hb' (abs_nonneg _)
    _ < ε := by simpa only [mul_comm] using (lt_div_iff₀ hC').mp ht

private theorem weight_value {U V : Set X} {F : ℕ → X → ℝ} {f b : X → ℝ}
    {φ : X → X} (hm : MapsTo φ V U) (hc : ContinuousOn φ V)
    (hb : ContinuousOn b V) (hF : JetConv U F f) {K : Set X} (hK : IsCompact K)
    (hKV : K ⊆ V) :
    TendstoUniformlyOn (fun n x => b x * F n (φ x)) (fun x => b x * f (φ x)) atTop K := by
  have ht := hF [] (φ '' K) (hK.image_of_continuousOn (hc.mono hKV))
    (image_subset_iff.mpr (fun x hx => hm (hKV hx)))
  have ht' : TendstoUniformlyOn (fun n x => F n (φ x)) (fun x => f (φ x)) atTop K :=
    ((ht.comp φ).mono (fun x hx => ⟨x, hx, rfl⟩))
  exact uniform_weight hK (hb.mono hKV) ht'

private theorem weighted_d {b f : X → ℝ} {φ : X → X} {x : X}
    (hb : DifferentiableAt ℝ b x) (hf : DifferentiableAt ℝ f (φ x))
    (hφ : DifferentiableAt ℝ φ x) (i : I) :
    d (axis i) (fun y => b y * f (φ y)) x =
      d (axis i) b x * f (φ x) +
        ∑ j, (b x * d (axis i) (fun y => φ y j) x) * d (axis j) f (φ x) := by
  have hh : d (axis i) (fun y => b y * f (φ y)) x =
      d (axis i) b x * f (φ x) + b x * d (axis i) (f ∘ φ) x := by
    change d (axis i) (fun y => b y * (f ∘ φ) y) x = _
    unfold d
    rw [fderiv_mul hb (hf.comp x hφ)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Function.comp_apply]
    ring
  rw [hh, d_comp_axis hf hφ i, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem word_add {U K : Set X} (ho : IsOpen U) (hKU : K ⊆ U) (w : List I)
    {F G : ℕ → X → ℝ} {f g : X → ℝ}
    (hF : ∀ n x, x ∈ U → ContDiffAt ℝ ∞ (F n) x)
    (hG : ∀ n x, x ∈ U → ContDiffAt ℝ ∞ (G n) x)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g x)
    (hF' : TendstoUniformlyOn (fun n => jet axis w (F n)) (jet axis w f) atTop K)
    (hG' : TendstoUniformlyOn (fun n => jet axis w (G n)) (jet axis w g) atTop K) :
    TendstoUniformlyOn (fun n => jet axis w (fun x => F n x + G n x))
      (jet axis w (fun x => f x + g x)) atTop K := by
  have hc := hF'.add hG'
  have hc' : TendstoUniformlyOn
      (fun n x => jet axis w (F n) x + jet axis w (G n) x)
      (fun x => jet axis w f x + jet axis w g x) atTop K := hc
  exact (hc'.congr (Eventually.of_forall fun n x hx =>
    (jet_add_smooth w ho (hF n) (hG n) x (hKU hx)).symm)).congr_right
      (fun x hx => (jet_add_smooth w ho hf hg x (hKU hx)).symm)

private theorem word_sum {J : Type} [DecidableEq J] {U K : Set X}
    (ho : IsOpen U) (hKU : K ⊆ U) (w : List I) (s : Finset J)
    {F : J → ℕ → X → ℝ} {f : J → X → ℝ}
    (hF : ∀ j ∈ s, ∀ n x, x ∈ U → ContDiffAt ℝ ∞ (F j n) x)
    (hf : ∀ j ∈ s, ∀ x ∈ U, ContDiffAt ℝ ∞ (f j) x)
    (hc : ∀ j ∈ s, TendstoUniformlyOn (fun n => jet axis w (F j n))
      (jet axis w (f j)) atTop K) :
    TendstoUniformlyOn (fun n => jet axis w (fun x => ∑ j ∈ s, F j n x))
      (jet axis w (fun x => ∑ j ∈ s, f j x)) atTop K := by
  induction s using Finset.induction_on with
  | empty =>
    have hz : TendstoUniformlyOn (fun _ : ℕ => jet axis w (fun _ : X => (0 : ℝ)))
        (jet axis w (fun _ : X => (0 : ℝ))) atTop K := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      exact Eventually.of_forall fun _ x _ => by simpa using hε
    simpa using hz
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    apply word_add ho hKU w (hF a (Finset.mem_insert_self ..))
      (fun n x hx => ContDiffAt.sum fun j hj => hF j (Finset.mem_insert_of_mem hj) n x hx)
      (hf a (Finset.mem_insert_self ..))
      (fun x hx => ContDiffAt.sum fun j hj => hf j (Finset.mem_insert_of_mem hj) x hx)
      (hc a (Finset.mem_insert_self ..))
    exact ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))
      (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj => hc j (Finset.mem_insert_of_mem hj))

private theorem word_congr {U K : Set X} (ho : IsOpen U) (hKU : K ⊆ U) (w : List I)
    {F G : ℕ → X → ℝ} {f g : X → ℝ}
    (hFG : ∀ n, EqOn (F n) (G n) U) (hfg : EqOn f g U)
    (hc : TendstoUniformlyOn (fun n => jet axis w (F n)) (jet axis w f) atTop K) :
    TendstoUniformlyOn (fun n => jet axis w (G n)) (jet axis w g) atTop K := by
  have he {a b : X → ℝ} (h : EqOn a b U) : EqOn (jet axis w a) (jet axis w b) K := by
    intro x hx
    have hh : a =ᶠ[𝓝 x] b := (show ∀ᶠ y in 𝓝 x, y ∈ U from ho.mem_nhds (hKU hx)).mono
      fun y hy => h hy
    exact (congr_jet axis w hh).self_of_nhds
  exact (hc.congr (Eventually.of_forall fun n x hx => he (hFG n) hx)).congr_right (he hfg)

private theorem weighted_word (w : List I) {U V K : Set X}
    (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    {φ : X → X} (hm : MapsTo φ V U) (hφ : ∀ x ∈ V, ContDiffAt ℝ ∞ φ x)
    {F : ℕ → X → ℝ} {f b : X → ℝ}
    (hF : ∀ n x, x ∈ U → ContDiffAt ℝ ∞ (F n) x)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    (hb : ∀ x ∈ V, ContDiffAt ℝ ∞ b x) (hc : JetConv U F f) :
    TendstoUniformlyOn
      (fun n => jet axis w (fun x => b x * F n (φ x)))
      (jet axis w (fun x => b x * f (φ x))) atTop K := by
  induction w generalizing F f b with
  | nil =>
    exact weight_value hm (fun x hx => (hφ x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hb x hx).continuousAt.continuousWithinAt) hc hK hKV
  | cons i w ih =>
    change TendstoUniformlyOn
      (fun n => jet axis w (d (axis i) (fun x => b x * F n (φ x))))
      (jet axis w (d (axis i) (fun x => b x * f (φ x)))) atTop K
    have hcoord (j : I) (x : X) (hx : x ∈ V) :
        ContDiffAt ℝ ∞ (fun y => φ y j) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) j).contDiff.contDiffAt.comp x (hφ x hx)
    have hdb : ∀ x ∈ V, ContDiffAt ℝ ∞ (d (axis i) b) x :=
      fun x hx => d_smooth (hb x hx) _
    have hbc (j : I) (x : X) (hx : x ∈ V) :
        ContDiffAt ℝ ∞ (fun y => b y * d (axis i) (fun z => φ z j) y) x :=
      (hb x hx).mul (d_smooth (hcoord j x hx) _)
    have hdf (j : I) (x : X) (hx : x ∈ U) :
        ContDiffAt ℝ ∞ (d (axis j) f) x := d_smooth (hf x hx) _
    have hdF (j : I) (n : ℕ) (x : X) (hx : x ∈ U) :
        ContDiffAt ℝ ∞ (d (axis j) (F n)) x := d_smooth (hF n x hx) _
    have hdc (j : I) : JetConv U (fun n => d (axis j) (F n)) (d (axis j) f) :=
      fun z K hK hKU => hc (j :: z) K hK hKU
    have h1 := ih hF hf hdb hc
    have h2 (j : I) := ih (hdF j) (hdf j) (hbc j) (hdc j)
    have hs := word_sum (U := V) (K := K) hV hKV w (Finset.univ : Finset I)
      (F := fun j n x => (b x * d (axis i) (fun z => φ z j) x) * d (axis j) (F n) (φ x))
      (f := fun j x => (b x * d (axis i) (fun z => φ z j) x) * d (axis j) f (φ x))
      (fun j _ n x hx => (hbc j x hx).mul ((hdF j n (φ x) (hm hx)).comp x (hφ x hx)))
      (fun j _ x hx => (hbc j x hx).mul ((hdf j (φ x) (hm hx)).comp x (hφ x hx)))
      (fun j _ => h2 j)
    have hsumSmooth (x : X) (hx : x ∈ V) :
        ContDiffAt ℝ ∞ (fun y => ∑ j, (b y * d (axis i) (fun z => φ z j) y) *
          d (axis j) f (φ y)) x :=
      ContDiffAt.sum fun j _ => (hbc j x hx).mul ((hdf j (φ x) (hm hx)).comp x (hφ x hx))
    have hsumSmooth' (n : ℕ) (x : X) (hx : x ∈ V) :
        ContDiffAt ℝ ∞ (fun y => ∑ j, (b y * d (axis i) (fun z => φ z j) y) *
          d (axis j) (F n) (φ y)) x :=
      ContDiffAt.sum fun j _ => (hbc j x hx).mul ((hdF j n (φ x) (hm hx)).comp x (hφ x hx))
    simp only [Finset.sum_const_zero] at hs
    have h1' (n : ℕ) (x : X) (hx : x ∈ V) :
        ContDiffAt ℝ ∞ (fun y => d (axis i) b y * F n (φ y)) x :=
      (hdb x hx).mul ((hF n (φ x) (hm hx)).comp x (hφ x hx))
    have h1'' (x : X) (hx : x ∈ V) :
        ContDiffAt ℝ ∞ (fun y => d (axis i) b y * f (φ y)) x :=
      (hdb x hx).mul ((hf (φ x) (hm hx)).comp x (hφ x hx))
    have hadd := word_add hV hKV w h1' hsumSmooth' h1'' hsumSmooth h1 hs
    apply word_congr hV hKV w (F := fun n x => d (axis i) b x * F n (φ x) +
        ∑ j, (b x * d (axis i) (fun z => φ z j) x) * d (axis j) (F n) (φ x))
      (f := fun x => d (axis i) b x * f (φ x) +
        ∑ j, (b x * d (axis i) (fun z => φ z j) x) * d (axis j) f (φ x))
    · exact fun n x hx => (weighted_d ((hb x hx).differentiableAt (by simp))
        ((hF n (φ x) (hm hx)).differentiableAt (by simp))
        ((hφ x hx).differentiableAt (by simp)) i).symm
    · exact fun x hx => (weighted_d ((hb x hx).differentiableAt (by simp))
        ((hf (φ x) (hm hx)).differentiableAt (by simp))
        ((hφ x hx).differentiableAt (by simp)) i).symm
    · exact hadd

/-- Fixed smooth reparametrization with a fixed smooth weight preserves
    convergence of every ordered coordinate derivative on compact sets. -/
theorem weighted_comp {U V : Set X}
    (hV : IsOpen V) {φ : X → X}
    (hm : MapsTo φ V U) (hφ : ∀ x ∈ V, ContDiffAt ℝ ∞ φ x)
    {F : ℕ → X → ℝ} {f b : X → ℝ}
    (hF : ∀ n x, x ∈ U → ContDiffAt ℝ ∞ (F n) x)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    (hb : ∀ x ∈ V, ContDiffAt ℝ ∞ b x) (hc : JetConv U F f) :
    JetConv V (fun n x => b x * F n (φ x)) (fun x => b x * f (φ x)) :=
  fun w _ hK hKV => weighted_word w hV hK hKV hm hφ hF hf hb hc

private theorem pullback_entry_sum (A : X → Mat I) (Ψ : X → X) (y : X) (i j : I) :
    pullback A Ψ y i j = ∑ ab : I × I,
      ((fderiv ℝ Ψ y (axis i)) ab.1 * (fderiv ℝ Ψ y (axis j)) ab.2) * A (Ψ y) ab.1 ab.2 := by
  simp only [pullback, d, metricPairing_eq_dotProduct, dotProduct, Matrix.mulVec,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

set_option maxHeartbeats 800000 in
/-- On the exact image of a fixed smooth inverse chart, entrywise convergence
    of all ordered derivatives on compact subsets transfers to metric pullbacks.
    The limit is the original metric, by the inverse-germ identity. -/
theorem chart_convergence {Q Ψ : X → X} {U W : Set X}
    (ho : IsOpen U) (hU : U ⊆ chartRegion Q Ψ W)
    (g : X → Mat I) (A : ℕ → X → Mat I)
    (hg : ∀ x ∈ U, ∀ i j, ContDiffAt ℝ ∞ (fun y => pullback g Q y i j) x)
    (hA : ∀ n x, x ∈ U → ∀ i j, ContDiffAt ℝ ∞ (fun y => A n y i j) x)
    (hc : ∀ i j, JetConv U (fun n x => A n x i j) (fun x => pullback g Q x i j)) :
    ∀ i j, JetConv (Q '' U) (fun n y => pullback (A n) Ψ y i j) (fun y => g y i j) := by
  obtain ⟨e, _, he, _, _, _, _⟩ := KKM.OriginalImageChart.restricted_chart ho hU
  have hS : IsOpen (Q '' U) := he ▸ e.open_target
  have hm : MapsTo Ψ (Q '' U) U := by
    rintro y ⟨x, hx, rfl⟩
    rw [show Ψ (Q x) = x from (hU hx).2.1.self_of_nhds]
    exact hx
  have hs (y : X) (hy : y ∈ Q '' U) : ContDiffAt ℝ ∞ Ψ y := by
    obtain ⟨x, hx, rfl⟩ := hy
    exact (hU hx).2.2.2.2
  have hr (y : X) (hy : y ∈ Q '' U) : pullback (pullback g Q) Ψ y = g y := by
    obtain ⟨x, hx, rfl⟩ := hy
    have hz := hU hx
    have hq : ContDiffAt ℝ 1 Q (Ψ (Q x)) := by
      rw [show Ψ (Q x) = x from hz.2.1.self_of_nhds]
      exact hz.2.2.2.1.of_le (by simp)
    have hψ : ContDiffAt ℝ 1 Ψ (Q x) := hz.2.2.2.2.of_le (by simp)
    have hh : pullback (pullback g Q) Ψ =ᶠ[𝓝 (Q x)] g :=
      EinsteinSmoothAssembly.pullback_inverse_smooth (g := g) (q := Q) (ψ := Ψ)
        hψ hq hz.2.2.1
    exact hh.self_of_nhds
  intro i j w K hK hKS
  let b (ab : I × I) (y : X) :=
    (fderiv ℝ Ψ y (axis i)) ab.1 * (fderiv ℝ Ψ y (axis j)) ab.2
  have hb (ab : I × I) (y : X) (hy : y ∈ Q '' U) : ContDiffAt ℝ ∞ (b ab) y := by
    have hd : ContDiffAt ℝ ∞ (fderiv ℝ Ψ) y := (hs y hy).fderiv_right (by simp)
    have hcoord (k : I) (l : I) : ContDiffAt ℝ ∞
        (fun z => (fderiv ℝ Ψ z (axis k)) l) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) l).contDiff.contDiffAt.comp y
        ((ContinuousLinearMap.apply ℝ X (axis k)).contDiff.contDiffAt.comp y hd)
    exact (hcoord i ab.1).mul (hcoord j ab.2)
  have hcv (ab : I × I) := weighted_comp hS hm hs
    (fun n x hx => hA n x hx ab.1 ab.2) (fun x hx => hg x hx ab.1 ab.2)
    (hb ab) (hc ab.1 ab.2)
  have hsm (ab : I × I) (n : ℕ) (y : X) (hy : y ∈ Q '' U) :
      ContDiffAt ℝ ∞ (fun z => b ab z * A n (Ψ z) ab.1 ab.2) y :=
    (hb ab y hy).mul ((hA n (Ψ y) (hm hy) ab.1 ab.2).comp y (hs y hy))
  have hsm' (ab : I × I) (y : X) (hy : y ∈ Q '' U) :
      ContDiffAt ℝ ∞ (fun z => b ab z * pullback g Q (Ψ z) ab.1 ab.2) y :=
    (hb ab y hy).mul ((hg (Ψ y) (hm hy) ab.1 ab.2).comp y (hs y hy))
  have ht := word_sum hS hKS w (Finset.univ : Finset (I × I))
    (fun ab _ => hsm ab) (fun ab _ => hsm' ab) (fun ab _ => hcv ab w K hK hKS)
  apply word_congr hS hKS w
    (F := fun n y => ∑ ab : I × I, b ab y * A n (Ψ y) ab.1 ab.2)
    (f := fun y => ∑ ab : I × I, b ab y * pullback g Q (Ψ y) ab.1 ab.2)
  · intro n y _
    exact (pullback_entry_sum (A n) Ψ y i j).symm
  · intro y hy
    exact (pullback_entry_sum (pullback g Q) Ψ y i j).symm.trans
      (congrArg (fun M : Mat I => M i j) (hr y hy))
  · simpa only [Finset.sum_const_zero] using ht

/-- Specialize the image statement to an open ball, using uniform convergence
    on its common closed comparison ball. -/
theorem ball_convergence {Q Ψ : X → X} {W : Set X} (R : ℝ)
    (hU : Metric.closedBall (0 : X) R ⊆ chartRegion Q Ψ W)
    (g : X → Mat I) (A : ℕ → X → Mat I)
    (hg : ∀ x ∈ Metric.ball (0 : X) R, ∀ i j,
      ContDiffAt ℝ ∞ (fun y => pullback g Q y i j) x)
    (hA : ∀ n x, x ∈ Metric.ball (0 : X) R → ∀ i j,
      ContDiffAt ℝ ∞ (fun y => A n y i j) x)
    (hc : ∀ w i j, TendstoUniformlyOn (fun n => jet axis w (fun x => A n x i j))
      (jet axis w (fun x => pullback g Q x i j)) atTop (Metric.closedBall 0 R)) :
    ∀ i j, JetConv (Q '' Metric.ball 0 R)
      (fun n y => pullback (A n) Ψ y i j) (fun y => g y i j) := by
  apply chart_convergence Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hU)
    g A hg hA
  intro i j w K hK hKU
  exact (hc w i j).mono (hKU.trans Metric.ball_subset_closedBall)

end KKM.SmoothMetricConvergence

#print axioms KKM.SmoothMetricConvergence.weighted_comp
#print axioms KKM.SmoothMetricConvergence.chart_convergence
#print axioms KKM.SmoothMetricConvergence.ball_convergence
