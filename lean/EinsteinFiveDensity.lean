import EinsteinPrescribedOneJet
import EinsteinJetDimensionFive
import EinsteinStationaryFrameTransport
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Dimension-five algebraic tests and local approximation of metrics in a
single jointly analytic Einstein family. -/

open Filter Set Metric Module
open scoped Topology Matrix BigOperators InnerProductSpace

namespace KKM.EinsteinFiveDensity

open CoordinateMetricJet (Coords axis D)
open CoordinateRicci (Mat)
open EinsteinJetSurjectivity (CurvatureOn FirstJetOn CurvatureConstraints EinsteinVariation)
open EinsteinJetGeneralDimension (variations)
open EinsteinPrescribedOneJet (FiveSpatial JetOn VariationOn ParametersOn parameterDimensionOn
  variationCoordinatesOn CompatibleJetOn curvatureOneJetOn curvatureOneJetOn_compatible
  realize_compatible_first_jets_five)
open EinsteinGaussianEquations (Space)
open EinsteinGaussianEvolution (atParameter atParameter_analytic atParameter_mem_ball_finite
  spatialInclude)
open AnalyticGaussianChart (MetricFamilyOf)
open AnalyticDirectionalJets
open NonlinearRicciPullback (einsteinDefect)

set_option synthInstance.maxSize 400

abbrev I := Fin 5
abbrev V := Coords I
abbrev J := FirstJetOn I ℝ
abbrev E := variations I
abbrev Physical := Option FiveSpatial

/-- Identify the realization coordinates with the five-frame indices,
without changing the slot order of the curvature tensor. -/
noncomputable def index : Physical ≃ I :=
  (Fintype.equivFin Physical).trans (finCongr (by simp [FiveSpatial,EinsteinHigherConstraintNormal.Spatial]))

def reindex {a b : Type} (e : a → b) (j : FirstJetOn b ℝ) : FirstJetOn a ℝ :=
  (fun i k l m => j.1 (e i) (e k) (e l) (e m),
    fun n i k l m => j.2 (e n) (e i) (e k) (e l) (e m))

private theorem reindex_constraints {a b : Type} [Fintype a] [Fintype b]
    (e : a ≃ b) {R : CurvatureOn b ℝ} (hR : CurvatureConstraints R) :
    CurvatureConstraints (fun i j k l => R (e i) (e j) (e k) (e l)) := by
  refine ⟨fun i j k l => hR.1 _ _ _ _,fun i j k l => hR.2.1 _ _ _ _,
    fun i j k l => hR.2.2.1 _ _ _ _,fun j l => ?_⟩
  exact (Equiv.sum_comp e (fun i => R i (e j) i (e l))).trans (hR.2.2.2 _ _)

theorem reindex_variation {a b : Type} [Fintype a] [Fintype b]
    (e : a ≃ b) {j : FirstJetOn b ℝ} (hj : EinsteinVariation j) :
    EinsteinVariation (reindex e j) :=
  ⟨reindex_constraints e hj.1,fun n => reindex_constraints e (hj.2.1 (e n)),
    fun n i k l m => hj.2.2 (e n) (e i) (e k) (e l) (e m)⟩

/-- The linear identification of the variation spaces used by the
realization and by the six-component calculation. -/
noncomputable def reindexVariation {ι a : Type} [Fintype ι] [Fintype a]
    (e : Option ι ≃ a) : VariationOn ι ≃L[ℝ] variations a :=
  (show VariationOn ι ≃ₗ[ℝ] variations a from {
    toFun := fun j => ⟨reindex e.symm j.val,reindex_variation e.symm j.property⟩
    invFun := fun j => ⟨reindex e j.val,reindex_variation e j.property⟩
    left_inv := fun j => by
      apply Subtype.ext
      apply Prod.ext <;> (funext; simp [reindex])
    right_inv := fun j => by
      apply Subtype.ext
      apply Prod.ext <;> (funext; simp [reindex])
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }).toContinuousLinearEquiv

noncomputable def frameVariation : VariationOn FiveSpatial ≃L[ℝ] E :=
  reindexVariation index

/-- The actual jet expressed on the five-frame used by the tests. -/
noncomputable def frameJet (j : JetOn FiveSpatial) : J := reindex index.symm j

theorem frameJet_add_variation (j : JetOn FiveSpatial) (v : VariationOn FiveSpatial) :
    frameJet (j + v.val) = frameJet j + (frameVariation v).val := rfl

/-- The six checked seed directions remain surjective in the coordinates
used for analytic realization. -/
theorem realized_frame_six_component_surjective :
    Function.Surjective (EinsteinJetDimensionFive.residual ∘ frameVariation) :=
  EinsteinJetDimensionFive.six_component_surjective.comp frameVariation.surjective

/-- Jacobi endomorphism at the fixed generator direction `e₀`, restricted
to its four-dimensional orthogonal complement. -/
def jacobiBlock (j : J) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i k => j.1 k.succ 0 i.succ 0

/-- For a curvature tensor, the matrix in output--input order agrees
with the matrix obtained by exchanging the curvature slot pairs. -/
theorem jacobiBlock_eq_pair_order (j : J)
    (hs : ∀ a b c d, j.1 a b c d = j.1 c d a b) :
    jacobiBlock j = (fun i k => j.1 i.succ 0 k.succ 0 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i k
  exact hs k.succ 0 i.succ 0

noncomputable def cyclicDet (j : J) : ℝ :=
  Matrix.det (fun i k : Fin 4 =>
    ((jacobiBlock j ^ k.val).mulVec EinsteinJetDimensionFive.cyclicVector) i)

private def cyclicVariation : E :=
  ⟨(EinsteinJetDimensionFive.cyclicCurvature,0),
    EinsteinJetDimensionFive.cyclicCurvature_constraints,
    by simp [CurvatureConstraints],by simp⟩

theorem cyclicDet_seed : cyclicDet cyclicVariation.val = 48 := by
  have hblock : jacobiBlock cyclicVariation.val = EinsteinJetDimensionFive.cyclicJacobi := by
    calc
      _ = EinsteinJetDimensionFive.cyclicJacobi.transpose := rfl
      _ = _ := by rw [EinsteinJetDimensionFive.cyclicJacobi_eq_diagonal, Matrix.diagonal_transpose]
  unfold cyclicDet
  rw [hblock]
  exact EinsteinJetDimensionFive.cyclic_det_eq_48

private theorem cyclicDet_continuous : Continuous cyclicDet := by
  unfold cyclicDet
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro k
  simp only [Matrix.mulVec, dotProduct]
  apply continuous_finset_sum
  intro l _
  refine Continuous.mul ?_ continuous_const
  have h : Continuous jacobiBlock := by
    unfold jacobiBlock
    fun_prop
  exact ((continuous_apply l).comp (continuous_apply i)).comp (h.pow _)

private theorem analytic_cyclic_line (j : J) :
    AnalyticOnNhd ℝ (fun t : ℝ => cyclicDet ((1-t) • j + t • cyclicVariation.val)) univ := by
  have hj (i k : Fin 4) (t : ℝ) :
      AnalyticAt ℝ (fun s : ℝ => jacobiBlock ((1-s) • j + s • cyclicVariation.val) i k) t := by
    change AnalyticAt ℝ (fun s : ℝ => (1-s) * j.1 k.succ 0 i.succ 0 +
      s * cyclicVariation.val.1 k.succ 0 i.succ 0) t
    exact ((analyticAt_const.sub analyticAt_id).mul analyticAt_const).add
      (analyticAt_id.mul analyticAt_const)
  have hpow (n : ℕ) (i k : Fin 4) (t : ℝ) :
      AnalyticAt ℝ (fun s : ℝ => (jacobiBlock ((1-s) • j + s • cyclicVariation.val) ^ n) i k) t := by
    induction n generalizing i k with
    | zero => simpa only [pow_zero] using
        (analyticAt_const (v := (1 : Matrix (Fin 4) (Fin 4) ℝ) i k))
    | succ n ih =>
      simp only [pow_succ, Matrix.mul_apply]
      exact Finset.analyticAt_sum _ fun l _ => (ih i l).mul (hj l k t)
  intro t _
  unfold cyclicDet
  simp only [Matrix.det_apply, Matrix.mulVec, dotProduct]
  apply Finset.analyticAt_sum
  intro σ _
  have hp := Finset.analyticAt_prod Finset.univ fun i (_ : i ∈ Finset.univ) =>
    Finset.analyticAt_sum Finset.univ fun l (_ : l ∈ Finset.univ) =>
      (hpow i.val (σ i) l t).mul (analyticAt_const (v := EinsteinJetDimensionFive.cyclicVector l))
  simpa only [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ] using
    hp.fun_const_smul (c := ((Equiv.Perm.sign σ : ℤ) : ℝ))

/-- Cyclicity is open and dense on every translate of the homogeneous
variation space. The line argument uses the actual determinant-48 seed. -/
theorem open_dense_cyclic (base : J) :
    IsOpen {j : E | cyclicDet (base + j.val) ≠ 0} ∧
    Dense {j : E | cyclicDet (base + j.val) ≠ 0} := by
  classical
  have hc : Continuous (fun j : E => cyclicDet (base + j.val)) :=
    cyclicDet_continuous.comp (continuous_const.add continuous_subtype_val)
  refine ⟨isOpen_ne_fun hc continuous_const,?_⟩
  intro j
  by_contra hj
  have h0 : ∀ᶠ x : E in 𝓝 j, ¬ (x ∈ {j : E | cyclicDet (base + j.val) ≠ 0}) :=
    not_frequently.mp (mt mem_closure_iff_frequently.mpr hj)
  have hb : ∀ᶠ t in 𝓝 (0 : ℝ), cyclicDet (base + j.val + t • cyclicVariation.val) = 0 := by
    let L (t : ℝ) : E := j + t • cyclicVariation
    have hcont : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
    have hL : Tendsto L (𝓝 0) (𝓝 j) := by
      simpa only [L,zero_smul,add_zero] using hcont.continuousAt (x := (0 : ℝ)) |>.tendsto
    filter_upwards [hL.eventually h0] with t ht
    have he := not_ne_iff.mp ht
    simpa only [L, Submodule.coe_add, Submodule.coe_smul, ← add_assoc] using he
  -- In each column the power of the scalar is the column number.
  have hs (A : J) (t : ℝ) :
      cyclicDet (t • A) = t ^ 6 * cyclicDet A := by
    unfold cyclicDet
    have he : jacobiBlock (t • A) = t • jacobiBlock A := rfl
    rw [he]
    let M : Matrix (Fin 4) (Fin 4) ℝ :=
      fun i k => ((jacobiBlock A ^ k.val).mulVec EinsteinJetDimensionFive.cyclicVector) i
    have hM : (fun i k : Fin 4 =>
        (((t • jacobiBlock A) ^ k.val).mulVec EinsteinJetDimensionFive.cyclicVector) i :
        Matrix (Fin 4) (Fin 4) ℝ) = M * Matrix.diagonal (fun k : Fin 4 => t ^ k.val) := by
      ext i k
      rw [smul_pow, Matrix.smul_mulVec_assoc, Matrix.mul_diagonal]
      exact mul_comm _ _
    rw [hM,Matrix.det_mul,Matrix.det_diagonal,Fin.prod_univ_four]
    change M.det * (t ^ (0 : ℕ) * t ^ (1 : ℕ) * t ^ (2 : ℕ) * t ^ (3 : ℕ)) =
      t ^ 6 * M.det
    ring
  have hC : ∀ᶠ t in 𝓝 (0 : ℝ),
      cyclicDet ((1-t) • (base+j.val) + t • cyclicVariation.val) = 0 := by
    have hfrac : ContinuousAt (fun t : ℝ => t / (1-t)) 0 :=
      (continuous_id.continuousAt.div (continuous_const.sub continuous_id).continuousAt (by norm_num))
    have htend : Tendsto (fun t : ℝ => t / (1-t)) (𝓝 0) (𝓝 0) := by
      simpa using hfrac.tendsto
    filter_upwards [htend.eventually hb,(continuous_const.sub continuous_id).continuousAt.eventually_ne
      (show (1:ℝ)-0 ≠ 0 by norm_num)] with t ht hn
    have he : (1-t) • (base+j.val) + t • cyclicVariation.val =
        (1-t) • (base+j.val + (t/(1-t)) • cyclicVariation.val) := by
      rw [smul_add (1-t) (base + j.val) _,smul_smul]
      have hscalar : (1-t) * (t / (1-t)) = t := by
        have hden : 1-t ≠ 0 := hn
        field_simp
      rw [hscalar]
    rw [he,hs,ht,mul_zero]
  have hconst := (analytic_cyclic_line (base+j.val)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ (0 : ℝ)) hC (mem_univ (1 : ℝ))
  have hne : cyclicDet cyclicVariation.val ≠ 0 := by rw [cyclicDet_seed]; norm_num
  apply hne
  simpa only [sub_self,zero_smul,one_smul,zero_add] using hconst

private abbrev Θ := ParametersOn FiveSpatial
private abbrev Family := MetricFamilyOf FiveSpatial (parameterDimensionOn FiveSpatial)

private theorem analytic_jet {a X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (v : a → X) (w : List a) {f : X → ℝ} {x : X} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (jet v w f) x := by
  induction w generalizing f with
  | nil => exact hf
  | cons a w ih => exact ih (analytic_d hf (v a))

private theorem continuous_atParameter {ι : Type} [Fintype ι] {p : ℕ} :
    Continuous (fun y : Coords (Fin p) × Space ι => atParameter y.1 y.2) := by
  apply continuous_pi
  intro i
  rcases i with _ | (i | i) <;> simp [atParameter,spatialInclude] <;> fun_prop

private theorem slice_jet {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ}
    {G : MetricFamilyOf ι p} {θ : Coords (Fin p)} {x : Space ι} {a b : Option ι}
    (h : AnalyticAt ℝ (fun y => G y a b) (atParameter θ x)) (w : List (Option ι)) :
    jet axis w (fun y => G (atParameter θ y) a b) x =
      jet (axis ∘ fun i : (Option ι) => i.map Sum.inl) w (fun y => G y a b) (atParameter θ x) :=
  jet_affine axis (axis ∘ fun i : (Option ι) => i.map Sum.inl)
    (spatialInclude p) _
    (fun i => by funext j; cases i <;> rcases j with _ | (k | k) <;>
      simp [spatialInclude, axis, Pi.single_apply]) w h

/-- All mixed coordinate derivatives converge uniformly on each smaller
closed coordinate ball as the passive parameters tend to zero. -/
theorem uniform_spatial_jets {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ}
    {G : MetricFamilyOf ι p} {g : Space ι → Mat (Option ι)}
    {r : ℝ} (hr : 0 < r)
    (hG : ∀ y ∈ Metric.ball 0 r, ∀ i j, AnalyticAt ℝ (fun z => G z i j) y)
    (hc : EqOn (G ∘ atParameter 0) g (Metric.ball 0 r))
    (w : List (Option ι)) (i j : (Option ι)) :
    TendstoUniformlyOn (fun θ y => jet axis w (fun z => G (atParameter θ z) i j) y)
      (jet axis w (fun z => g z i j)) (𝓝 0) (Metric.closedBall 0 (r/2)) := by
  let K : Set (Space ι) := Metric.closedBall 0 (r/2)
  let U : Set (Coords (Fin p)) := Metric.ball 0 (r/2)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Space ι) (r/2))
  let f (θ : (Coords (Fin p))) (x : K) := jet axis w (fun z => G (atParameter θ z) i j) x.val
  have hU : U ∈ 𝓝 (0 : (Coords (Fin p))) := Metric.ball_mem_nhds _ (by positivity)
  have hK : K ⊆ Metric.ball 0 r :=
    Metric.closedBall_subset_ball (by linarith : r / 2 < r)
  have hmem (θ : (Coords (Fin p))) (hθ : θ ∈ U) (x : K) : atParameter θ x.val ∈ Metric.ball 0 r :=
    (atParameter_mem_ball_finite hr).2 ⟨hK x.property,
      Metric.ball_subset_ball (by linarith : r / 2 ≤ r) hθ⟩
  have hcon : ContinuousOn (Function.uncurry f) (U ×ˢ (univ : Set K)) := by
    let A : (Coords (Fin p)) × K → _ := fun y => atParameter y.1 y.2.val
    have hA : Continuous A := continuous_atParameter.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    let F := jet (axis ∘ fun i : (Option ι) => i.map Sum.inl) w (fun y => G y i j)
    have he : EqOn (Function.uncurry f) (F ∘ A) (U ×ˢ (univ : Set K)) :=
      fun y hy => slice_jet (hG _ (hmem y.1 hy.1 y.2) i j) w
    refine ContinuousOn.congr ?_ he
    intro y hy
    have hf : AnalyticAt ℝ F (A y) := analytic_jet _ w (hG _ (hmem y.1 hy.1 y.2) i j)
    exact (hf.continuousAt.comp (f := A) hA.continuousAt).continuousWithinAt
  have hlim := Metric.tendstoUniformly_iff.mp (ContinuousOn.tendstoUniformly (f := f) hU hcon)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hlim ε hε] with θ hθ x hx
  have hf : (fun z => G (atParameter (0 : (Coords (Fin p))) z) i j) =ᶠ[𝓝 x] fun z => g z i j := by
    have hn : ∀ᶠ z in 𝓝 x, z ∈ Metric.ball 0 r := Metric.isOpen_ball.mem_nhds (hK hx)
    exact hn.mono fun _ hy => congrFun (congrFun (hc hy) i) j
  have he := (congr_jet axis w hf).self_of_nhds
  exact (by simpa only [f,he] using hθ ⟨x,hx⟩)

set_option maxHeartbeats 1000000 in
/-- A dense set of affine jet directions gives arbitrarily close actual
Einstein metrics in the same analytic family and on a fixed ball.
Closeness holds uniformly for every finite mixed coordinate derivative
on the smaller closed ball. -/
theorem realize_dense_frame_jets
    (g : Space FiveSpatial → Mat Physical) (lam : ℝ)
    (gI : g 0 = 1) (gp : ∀ᶠ y in 𝓝 (0 : Space FiveSpatial), (g y).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0)
    (gD : ∀ k i j, D k (fun y => g y i j) 0 = 0)
    (ge : ∀ᶠ y in 𝓝 (0 : Space FiveSpatial), einsteinDefect g lam y = 0)
    (P : J → Prop) (hd : Dense {v : E | P (frameJet (curvatureOneJetOn g) + v.val)}) :
    ∃ r > 0, ∃ G : Family,
      (∀ y ∈ Metric.ball 0 r, (G y).PosDef ∧ ∀ i j, AnalyticAt ℝ (fun z => G z i j) y) ∧
      (∀ θ x, atParameter θ x ∈ Metric.ball 0 r → einsteinDefect (G ∘ atParameter θ) lam x = 0) ∧
      EqOn (G ∘ atParameter 0) g (Metric.ball 0 r) ∧
      (∀ (w : List Physical) (i j : Physical),
        TendstoUniformlyOn (fun θ y => jet axis w (fun z => G (atParameter θ z) i j) y)
          (jet axis w (fun z => g z i j)) (𝓝 0) (Metric.closedBall 0 (r/2))) ∧
      ∃ᶠ θ : Θ in 𝓝 0, θ ∈ Metric.ball 0 r ∧ G (atParameter θ 0) = 1 ∧
        P (frameJet (curvatureOneJetOn (G ∘ atParameter θ))) := by
  obtain ⟨ε,hε,r,hr,G,hreg,hEin,hCentral,hJet⟩ :=
    realize_compatible_first_jets_five g lam gI gp ga gD ge
  let A : Θ ≃L[ℝ] VariationOn FiveSpatial := (variationCoordinatesOn (ι := FiveSpatial)).symm
  let B := A.trans frameVariation
  have hD : Dense {θ : Θ | P (frameJet (curvatureOneJetOn g) + (B θ).val)} :=
    hd.preimage B.toHomeomorph.isOpenMap
  have hz : CompatibleJetOn lam (curvatureOneJetOn g) :=
    curvatureOneJetOn_compatible lam gI gp ga gD ge
  have hc (θ : Θ) : CompatibleJetOn lam (curvatureOneJetOn g + (A θ).val) := by
    let v := A θ
    -- Compatibility at fixed constant is affine in all tensor entries.
    refine ⟨⟨?_,?_,?_⟩,?_,fun m => ⟨?_,?_,?_,?_⟩,?_⟩
    · intro a b c d
      simp only [Prod.fst_add, Pi.add_apply]
      linear_combination hz.1.1 a b c d + v.property.1.1 a b c d
    · intro a b c d
      simp only [Prod.fst_add, Pi.add_apply]
      rw [hz.1.2.1 a b c d, v.property.1.2.1 a b c d]
    · intro a b c d
      simp only [Prod.fst_add, Pi.add_apply]
      linear_combination hz.1.2.2 a b c d + v.property.1.2.2.1 a b c d
    · intro b d
      simp only [Prod.fst_add,Pi.add_apply,Finset.sum_add_distrib,hz.2.1,
        (A θ).property.1.2.2.2,add_zero]
    · intro a b c d
      simp only [Prod.snd_add,Pi.add_apply]
      linear_combination (hz.2.2.1 m).1 a b c d + (v.property.2.1 m).1 a b c d
    · intro a b c d
      simp only [Prod.snd_add,Pi.add_apply]
      rw [(hz.2.2.1 m).2.1 a b c d, (v.property.2.1 m).2.1 a b c d]
    · intro a b c d
      simp only [Prod.snd_add,Pi.add_apply]
      linear_combination (hz.2.2.1 m).2.2.1 a b c d + (v.property.2.1 m).2.2.1 a b c d
    · intro b d
      simp only [Prod.snd_add,Pi.add_apply,Finset.sum_add_distrib,(hz.2.2.1 m).2.2.2,
        ((A θ).property.2.1 m).2.2.2,zero_add]
    · intro m a b c d
      simp only [Prod.snd_add,Pi.add_apply]
      linear_combination hz.2.2.2 m a b c d + v.property.2.2 m a b c d
  have hn : ∀ᶠ θ in 𝓝 (0 : Θ), dist (curvatureOneJetOn g + (A θ).val) (curvatureOneJetOn g) < ε := by
    have hf : ContinuousAt (fun θ : Θ => curvatureOneJetOn g + (A θ).val) 0 :=
      (continuous_const.add (continuous_subtype_val.comp A.continuous)).continuousAt
    have ht : Tendsto (fun θ : Θ => curvatureOneJetOn g + (A θ).val) (𝓝 0) (𝓝 (curvatureOneJetOn g)) :=
      by simpa only [map_zero,Submodule.coe_zero,add_zero] using hf.tendsto
    exact ht.eventually (Metric.ball_mem_nhds _ hε)
  refine ⟨r,hr,G,hreg,hEin,hCentral,fun w i j => uniform_spatial_jets hr (fun y hy => (hreg y hy).2)
    hCentral w i j,?_⟩
  have hfreq := mem_closure_iff_frequently.mp (hD (0 : Θ))
  refine (hfreq.and_eventually hn).mono ?_
  rintro θ ⟨hgood,hnear⟩
  have hparam : variationCoordinatesOn (ι := FiveSpatial) ⟨curvatureOneJetOn g + (A θ).val -
      curvatureOneJetOn g, (hc θ).sub hz⟩ = θ := by
    rw [show (⟨curvatureOneJetOn g + (A θ).val - curvatureOneJetOn g,
        (hc θ).sub hz⟩ : VariationOn FiveSpatial) = A θ by
      apply Subtype.ext
      exact add_sub_cancel_left _ _]
    exact (variationCoordinatesOn (ι := FiveSpatial)).apply_symm_apply θ
  have h := hJet (curvatureOneJetOn g + (A θ).val) (hc θ) hnear
  dsimp only at h
  rw [hparam] at h
  refine ⟨h.1,h.2.1,?_⟩
  rw [h.2.2,frameJet_add_variation]
  exact hgood

section LocalIncidence

variable {X T Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [TopologicalSpace Y] [T2Space Y] [Zero Y]

/-- Use an ambient test space instead of charts for the test manifold.
The chosen local equations can depend on the incidence point, provided
they vanish on the incidence and have surjective derivative there. -/
theorem ambient_incidence (S : Set T) (hS : IsCompact S)
    (R : X × T → Y) (hR : Continuous R)
    (hDim : finrank ℝ T + 1 ≤ finrank ℝ Z)
    (hX : 0 < finrank ℝ X)
    (hRank : ∀ p : X × T, p.2 ∈ S → R p = 0 →
      ∃ (F : X × T → Z) (L : (X × T) →L[ℝ] Z),
        (∀ q : X × T, q.2 ∈ S → R q = 0 → F q = 0) ∧
        HasStrictFDerivAt F L p ∧ Function.Surjective L) :
    IsOpen {x : X | ∀ t ∈ S, R (x,t) ≠ 0} ∧
      Dense {x : X | ∀ t ∈ S, R (x,t) ≠ 0} ∧
      dimH {x : X | ∃ t ∈ S, R (x,t) = 0} ≤ (finrank ℝ X - 1 : ℕ) := by
  classical
  let C : Set (X × T) := {p | p.2 ∈ S ∧ R p = 0}
  let B : Set X := Prod.fst '' C
  have hLoc (p : X × T) (hp : p ∈ C) :
      ∃ V ∈ 𝓝 p, dimH (V ∩ C) ≤ (finrank ℝ X - 1 : ℕ) := by
    obtain ⟨F,L,hF,hL,hSurj⟩ := hRank p hp.1 hp.2
    obtain ⟨V,hV,hBound⟩ := EinsteinStationaryIncidence.local_zero_dimH (hF p hp.1 hp.2) hL hSurj
    have hRank := LinearMap.finrank_range_add_finrank_ker (L : (X × T) →ₗ[ℝ] Z)
    have hrange : LinearMap.range (L : (X × T) →ₗ[ℝ] Z) = ⊤ :=
      LinearMap.range_eq_top.mpr hSurj
    rw [hrange,finrank_top,Module.finrank_prod] at hRank
    change finrank ℝ Z + finrank ℝ ↥(LinearMap.ker L) = _ at hRank
    have hk : finrank ℝ ↥(LinearMap.ker L) ≤ finrank ℝ X - 1 := by omega
    refine ⟨V,hV,(dimH_mono ?_).trans (hBound.trans (by exact_mod_cast hk))⟩
    exact inter_subset_inter_right V (fun q hq => hF q hq.1 hq.2)
  choose V hV hBound using hLoc
  let W (p : X × T) := if hp : p ∈ C then V p hp ∩ C else ∅
  have hW (p : X × T) (hp : p ∈ C) : W p ∈ 𝓝[C] p := by
    simpa only [W,dif_pos hp] using inter_mem (nhdsWithin_le_nhds (hV p hp)) self_mem_nhdsWithin
  obtain ⟨T',hTC,hcount,hCover⟩ := TopologicalSpace.countable_cover_nhdsWithin hW
  letI : Countable T' := hcount.to_subtype
  have hCov : C ⊆ ⋃ p : T', W p :=
    by simpa only [iUnion_subtype] using hCover
  have hHaus : dimH B ≤ (finrank ℝ X - 1 : ℕ) := by
    refine (LipschitzWith.prod_fst.dimH_image_le C).trans ((dimH_mono hCov).trans ?_)
    rw [dimH_iUnion]
    exact iSup_le fun p => by simpa only [W,dif_pos (hTC p.2)] using hBound p (hTC p.2)
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hclosed : IsClosed B := by
    have he : B = Prod.fst '' {p : X × S | R (p.1,p.2.val) = 0} := by
      ext x
      constructor
      · rintro ⟨⟨_,t⟩,ht,rfl⟩
        exact ⟨(_,⟨t,ht.1⟩),ht.2,rfl⟩
      · rintro ⟨⟨_,t⟩,ht,rfl⟩
        exact ⟨(_,t.val),⟨t.property,ht⟩,rfl⟩
    rw [he]
    exact isClosedMap_fst_of_compactSpace _ (isClosed_eq
      (hR.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) continuous_const)
  have hgood : {x : X | ∀ t ∈ S, R (x,t) ≠ 0} = Bᶜ := by
    ext x
    constructor
    · rintro hx ⟨⟨_,t⟩,ht,rfl⟩
      exact hx t ht.1 ht.2
    · intro hx t ht hzero
      exact hx ⟨(x,t),⟨ht,hzero⟩,rfl⟩
  have hbad : {x : X | ∃ t ∈ S, R (x,t) = 0} = B := by
    ext x
    constructor
    · rintro ⟨t,ht,hz⟩
      exact ⟨(x,t),⟨ht,hz⟩,rfl⟩
    · rintro ⟨⟨_,t⟩,ht,rfl⟩
      exact ⟨t,ht.1,ht.2⟩
  rw [hgood,hbad]
  exact ⟨hclosed.isOpen_compl, dense_compl_of_dimH_lt_finrank (hHaus.trans_lt
    (by exact_mod_cast Nat.sub_lt hX Nat.one_pos)),hHaus⟩

theorem open_dense_of_ambient_incidence (S : Set T) (hS : IsCompact S)
    (R : X × T → Y) (hR : Continuous R)
    (hDim : finrank ℝ T + 1 ≤ finrank ℝ Z)
    (hX : 0 < finrank ℝ X)
    (hRank : ∀ p : X × T, p.2 ∈ S → R p = 0 →
      ∃ (F : X × T → Z) (L : (X × T) →L[ℝ] Z),
        (∀ q : X × T, q.2 ∈ S → R q = 0 → F q = 0) ∧
        HasStrictFDerivAt F L p ∧ Function.Surjective L) :
    IsOpen {x : X | ∀ t ∈ S, R (x,t) ≠ 0} ∧
      Dense {x : X | ∀ t ∈ S, R (x,t) ≠ 0} := by
  obtain ⟨ho,hd,_⟩ := ambient_incidence S hS R hR hDim hX hRank
  exact ⟨ho,hd⟩

end LocalIncidence

abbrev Pair := V × V
abbrev Constraints := ℝ × ℝ × ℝ × ℝ × ℝ
abbrev Six := Coords (Fin 3) × Coords (Fin 3)

/-- The ordered generator pair used by the determinant certificate. -/
noncomputable def v : V := axis 0

noncomputable def w : V := Fin.cons 0 EinsteinJetDimensionFive.cyclicVector

/-- Five equations in the ten-dimensional space of unrestricted pairs:
the two generator orthogonalities, both unit conditions, and the
normal–velocity orthogonality. -/
noncomputable def pairEquations (p : Pair) : Constraints :=
  (v ⬝ᵥ p.1, w ⬝ᵥ p.1, p.1 ⬝ᵥ p.1 - 1, p.2 ⬝ᵥ p.2 - 1, p.1 ⬝ᵥ p.2)

def testPairs : Set Pair := pairEquations ⁻¹' {0}

private theorem continuous_pairEquations : Continuous pairEquations := by
  unfold pairEquations dotProduct
  fun_prop

theorem isCompact_testPairs : IsCompact testPairs := by
  have hclosed : IsClosed testPairs := isClosed_singleton.preimage continuous_pairEquations
  refine (isCompact_closedBall (0 : Pair) 1).of_isClosed_subset hclosed ?_
  intro p hp
  have h₁ : p.1 ⬝ᵥ p.1 = 1 := by
    have h := congrArg (fun x : Constraints => x.2.2.1) (mem_singleton_iff.mp hp)
    change p.1 ⬝ᵥ p.1 - 1 = 0 at h
    linarith
  have h₂ : p.2 ⬝ᵥ p.2 = 1 := by
    have h := congrArg (fun x : Constraints => x.2.2.2.1) (mem_singleton_iff.mp hp)
    change p.2 ⬝ᵥ p.2 - 1 = 0 at h
    linarith
  have hn (u : V) (h : u ⬝ᵥ u = 1) : ‖u‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    intro a
    rw [Real.norm_eq_abs]
    have hh := Finset.single_le_sum (f := fun i => u i * u i)
      (fun i _ => mul_self_nonneg (u i)) (Finset.mem_univ a)
    have hh' : u a * u a ≤ 1 := hh.trans_eq h
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  simpa only [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
    using And.intro (hn p.1 h₁) (hn p.2 h₂)

section
variable {ι : Type*} [Fintype ι]

noncomputable def dotCLM (u : (Coords ι)) : (Coords ι) →L[ℝ] ℝ :=
  ∑ i, u i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i

theorem dotCLM_apply (u x : (Coords ι)) : dotCLM u x = u ⬝ᵥ x := by
  simp [dotCLM,dotProduct]

theorem derivative_dot {A B : (Coords ι × Coords ι) →L[ℝ] (Coords ι)} (p : (Coords ι × Coords ι)) :
    HasFDerivAt (fun x => A x ⬝ᵥ B x)
      ((dotCLM (B p)).comp A + (dotCLM (A p)).comp B) p := by
  unfold dotProduct
  have h (i : ι) : HasFDerivAt (fun x => A x i * B x i)
      (B p i • ((ContinuousLinearMap.proj i).comp A) +
        A p i • ((ContinuousLinearMap.proj i).comp B)) p := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, add_comm] using
      (((ContinuousLinearMap.proj i).comp A).hasFDerivAt.mul
        ((ContinuousLinearMap.proj i).comp B).hasFDerivAt)
  have hL : (∑ i, (B p i • ((ContinuousLinearMap.proj i).comp A) +
        A p i • ((ContinuousLinearMap.proj i).comp B))) =
        (dotCLM (B p)).comp A + (dotCLM (A p)).comp B := by
    apply ContinuousLinearMap.ext
    intro x
    simp [ContinuousLinearMap.sum_apply, dotCLM_apply, dotProduct, Finset.sum_add_distrib]
  rw [← hL]
  exact HasFDerivAt.sum (fun i (_ : i ∈ Finset.univ) => h i)

end

private noncomputable def pairDerivative (p : Pair) : Pair →L[ℝ] Constraints :=
  let a := ContinuousLinearMap.fst ℝ V V
  let b := ContinuousLinearMap.snd ℝ V V
  ((dotCLM v).comp a).prod (((dotCLM w).comp a).prod
    (((dotCLM p.1).comp a + (dotCLM p.1).comp a).prod
      (((dotCLM p.2).comp b + (dotCLM p.2).comp b).prod
        ((dotCLM p.2).comp a + (dotCLM p.1).comp b))))

private theorem pair_hasFDeriv (p : Pair) : HasFDerivAt pairEquations (pairDerivative p) p := by
  let a := ContinuousLinearMap.fst ℝ V V
  let b := ContinuousLinearMap.snd ℝ V V
  have h := (((dotCLM v).comp a).hasFDerivAt).prodMk
    ((((dotCLM w).comp a).hasFDerivAt).prodMk
      (((derivative_dot (A := a) (B := a) p).sub_const 1).prodMk
        (((derivative_dot (A := b) (B := b) p).sub_const 1).prodMk
          (derivative_dot (A := a) (B := b) p))))
  have he : (fun x : Pair => ((dotCLM v).comp a x, (dotCLM w).comp a x,
      a x ⬝ᵥ a x - 1, b x ⬝ᵥ b x - 1, a x ⬝ᵥ b x)) = pairEquations := by
    funext x
    simp only [ContinuousLinearMap.comp_apply,dotCLM_apply]
    rfl
  change HasFDerivAt _ (pairDerivative p) p at h
  rwa [he] at h

section
variable {ι : Type*} [Fintype ι]

theorem dot_smul_right (c : ℝ) (a b : (Coords ι)) : a ⬝ᵥ (c • b) = c * (a ⬝ᵥ b) := by
  rw [← dotCLM_apply, map_smul, dotCLM_apply,smul_eq_mul]

theorem dot_add_right (a b c : (Coords ι)) : a ⬝ᵥ (b+c) = a ⬝ᵥ b + a ⬝ᵥ c := by
  simp [← dotCLM_apply]

end

theorem generator_inner :
    v ⬝ᵥ v = 1 ∧ w ⬝ᵥ w = 1 ∧ v ⬝ᵥ w = 0 := by
  have h0 : w (0 : I) = 0 := rfl
  have h1 : w (1 : I) = 1/2 := rfl
  have h2 : w (2 : I) = 1/2 := rfl
  have h3 : w (3 : I) = 1/2 := rfl
  have h4 : w (4 : I) = 1/2 := rfl
  norm_num [dotProduct,v,axis,Pi.single_apply,Fin.sum_univ_five,h0,h1,h2,h3,h4]

/-- The ambient test constraints have rank five at every normal–chord
pair, so the test locus has the required five free dimensions. -/
theorem pair_equations_surjective {p : Pair} (hp : p ∈ testPairs) :
    Function.Surjective (fderiv ℝ pairEquations p) := by
  rw [(pair_hasFDeriv p).fderiv]
  have hp' : pairEquations p = 0 := mem_singleton_iff.mp hp
  have hn₁ : v ⬝ᵥ p.1 = 0 := congrArg Prod.fst hp'
  have hn₂ : w ⬝ᵥ p.1 = 0 := congrArg (fun x : Constraints => x.2.1) hp'
  have hn : p.1 ⬝ᵥ p.1 = 1 := sub_eq_zero.mp (congrArg (fun x : Constraints => x.2.2.1) hp')
  have hu : p.2 ⬝ᵥ p.2 = 1 := sub_eq_zero.mp (congrArg (fun x : Constraints => x.2.2.2.1) hp')
  have hnu : p.1 ⬝ᵥ p.2 = 0 := congrArg (fun x : Constraints => x.2.2.2.2) hp'
  obtain ⟨hvv,hww,hvw⟩ := generator_inner
  have hwv : w ⬝ᵥ v = 0 := (dotProduct_comm _ _).trans hvw
  have hnv : p.1 ⬝ᵥ v = 0 := (dotProduct_comm _ _).trans hn₁
  have hnw : p.1 ⬝ᵥ w = 0 := (dotProduct_comm _ _).trans hn₂
  have hun : p.2 ⬝ᵥ p.1 = 0 := (dotProduct_comm _ _).trans hnu
  rintro ⟨s,t,a,b,c⟩
  let n' := s • v + t • w + (a/2) • p.1
  let u' := (b/2) • p.2 + (c - p.2 ⬝ᵥ n') • p.1
  refine ⟨(n',u'),?_⟩
  change (v ⬝ᵥ n', w ⬝ᵥ n', p.1 ⬝ᵥ n' + p.1 ⬝ᵥ n',
    p.2 ⬝ᵥ u' + p.2 ⬝ᵥ u', p.2 ⬝ᵥ n' + p.1 ⬝ᵥ u') = (s,t,a,b,c)
  simp only [u', dot_add_right, dot_smul_right,hu,hun,hn,hnu,mul_zero,mul_one,add_zero,zero_add]
  simp [n',dot_add_right,dot_smul_right,hvv,hww,hvw,hwv,hn₁,hn₂,hnv,hnw,hn]

/-- Each test pair can be completed to an orthonormal five-frame, with
the normal and chord in the first and second rows respectively. -/
theorem exists_test_frame {p : Pair} (hp : p ∈ testPairs) :
    ∃ M : Matrix I I ℝ, M * M.transpose = 1 ∧ M 0 = p.1 ∧ M 1 = p.2 := by
  have hz : pairEquations p = 0 := hp
  have hn : p.1 ⬝ᵥ p.1 = 1 := sub_eq_zero.mp (congrArg (fun x : Constraints => x.2.2.1) hz)
  have hu : p.2 ⬝ᵥ p.2 = 1 := sub_eq_zero.mp (congrArg (fun x : Constraints => x.2.2.2.1) hz)
  have hnu : p.1 ⬝ᵥ p.2 = 0 := congrArg (fun x : Constraints => x.2.2.2.2) hz
  let asEuclidean := (WithLp.equiv 2 (I → ℝ)).symm
  have hdot (a b : V) : ⟪asEuclidean a, asEuclidean b⟫_ℝ = a ⬝ᵥ b := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [asEuclidean,dotProduct_comm]
  let a (i : I) := if i = 0 then asEuclidean p.1 else asEuclidean p.2
  let S : Set I := {0,1}
  have h : Orthonormal ℝ (S.restrict a) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i,hi⟩ ⟨j,hj⟩
    have he₁ : i = 0 ∨ i = 1 := by simpa [S] using hi
    have he₂ : j = 0 ∨ j = 1 := by simpa [S] using hj
    rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;>
      simp [Set.restrict,a,hdot,hn,hu,hnu,dotProduct_comm p.2 p.1,Subtype.ext_iff]
  obtain ⟨B,hB⟩ := h.exists_orthonormalBasis_extension_of_card_eq
    (by simp [EuclideanSpace, WithLp, Module.finrank_pi])
  let M : Matrix I I ℝ := fun i => WithLp.equiv 2 _ (B i)
  refine ⟨M,?_,?_,?_⟩
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hInner := orthonormal_iff_ite.mp B.orthonormal i j
    rw [show B i = asEuclidean (M i) from ((WithLp.equiv 2 _).symm_apply_apply _).symm,
      show B j = asEuclidean (M j) from ((WithLp.equiv 2 _).symm_apply_apply _).symm,
      hdot] at hInner
    exact hInner
  · simp [M,hB 0 (by simp [S]),a,asEuclidean]
  · simp [M,hB 1 (by simp [S]),a,asEuclidean]

section
variable {ι : Type*} [Fintype ι] {τ : Type*}

/-- Orthogonal projection transverse to the two test vectors on the
unit orthogonal locus. The formula extends polynomially off that locus. -/
noncomputable def transverse (p : (Coords ι × Coords ι)) (a : (Coords ι)) : (Coords ι) :=
  a - (p.1 ⬝ᵥ a) • p.1 - (p.2 ⬝ᵥ a) • p.2

private noncomputable def transverseL (p : (Coords ι × Coords ι)) : (Coords ι) →ₗ[ℝ] (Coords ι) :=
  (ContinuousLinearMap.id ℝ (Coords ι) - (dotCLM p.1).smulRight p.1 -
      (dotCLM p.2).smulRight p.2).toLinearMap

private theorem transverseL_apply (p : (Coords ι × Coords ι)) (a : (Coords ι)) : transverseL p a = transverse p a := by
  simp [transverseL,transverse,dotCLM_apply]

/-- Components of the two actual tensor residuals in the coordinate
frame, before projection transverse to the normal and chord. -/
noncomputable def raw (j : (FirstJetOn ι ℝ)) (p : (Coords ι × Coords ι)) : (Coords ι × Coords ι) :=
  (fun i => ∑ a, ∑ b, ∑ c, j.1 i a b c * p.2 a * p.1 b * p.2 c,
    fun i => ∑ m, ∑ a, ∑ b, ∑ c, j.2 m i a b c * p.2 m * p.2 a * p.1 b * p.2 c)

private noncomputable def rawL (p : (Coords ι × Coords ι)) : (FirstJetOn ι ℝ) →ₗ[ℝ] (Coords ι × Coords ι) where
  toFun j := raw j p
  map_add' x y := by
    apply Prod.ext <;> funext i <;>
      simp [raw,add_mul,Finset.sum_add_distrib]
  map_smul' c j := by
    apply Prod.ext <;> funext i <;>
      simp [raw,mul_assoc,Finset.mul_sum,smul_eq_mul]

/-- Continuous, globally defined ambient form of the two projected
Jacobi residuals used in the pointwise hull criterion. -/
noncomputable def residualPair (j : (FirstJetOn ι ℝ)) (p : (Coords ι × Coords ι)) : (Coords ι × Coords ι) :=
  (transverse p (raw j p).1,transverse p (raw j p).2)

noncomputable def residualCoordinates (e : τ → (Coords ι)) (j : (FirstJetOn ι ℝ)) (p : (Coords ι × Coords ι)) : (Coords τ × Coords τ) :=
  (fun a => e a ⬝ᵥ (residualPair j p).1,
    fun a => e a ⬝ᵥ (residualPair j p).2)

private noncomputable def coordinateRows (e : τ → (Coords ι)) : (Coords ι) →ₗ[ℝ] Coords (τ) :=
  LinearMap.pi fun a => (dotCLM (e a)).toLinearMap

noncomputable def residualL (e : τ → (Coords ι)) (p : (Coords ι × Coords ι)) : (FirstJetOn ι ℝ) →ₗ[ℝ] (Coords τ × Coords τ) :=
  (LinearMap.prodMap ((coordinateRows e).comp (transverseL p))
    ((coordinateRows e).comp (transverseL p))).comp (rawL p)

theorem residualL_apply (e : τ → (Coords ι)) (p : (Coords ι × Coords ι)) (a : (FirstJetOn ι ℝ)) :
    residualL e p a = residualCoordinates e a p := by
  apply Prod.ext <;> funext i
  · change dotCLM (e i) (transverseL p (raw a p).1) = _
    rw [transverseL_apply,dotCLM_apply]
    rfl
  · change dotCLM (e i) (transverseL p (raw a p).2) = _
    rw [transverseL_apply,dotCLM_apply]
    rfl

end

private theorem raw_axes (j : J) :
    raw j (axis 0,axis 1) =
      (fun i => j.1 i 1 0 1,fun i => j.2 1 i 1 0 1) := by
  apply Prod.ext <;> funext i <;>
    simp [raw,axis,Pi.single_apply,mul_ite,ite_mul]

private theorem dot_axis_left (i : I) (x : V) : axis i ⬝ᵥ x = x i := by
  simp [dotProduct,axis,Pi.single_apply,ite_mul]

private theorem transverse_axes (i : Fin 3) (x : V) :
    axis i.succ.succ ⬝ᵥ transverse (axis 0,axis 1) x = x i.succ.succ := by
  rw [dot_axis_left]
  have h0 : (axis (0 : I)) i.succ.succ = 0 := by
    simp [axis,Pi.single_apply,Fin.succ_ne_zero]
  have hne : i.succ.succ ≠ (1 : I) := by
    change i.succ.succ ≠ (0 : Fin 4).succ
    exact fun h => Fin.succ_ne_zero i (Fin.succ_inj.mp h)
  have h1 : (axis (1 : I)) i.succ.succ = 0 := by
    simp [axis,Pi.single_apply,hne]
  simp [transverse,h0,h1]

/-- The two projected vector equations specialize to the six signed scalar
tests on the standard normal and chord directions. -/
theorem residual_standard (j : E) :
    residualCoordinates (fun a : Fin 3 => axis a.succ.succ) j.val (axis 0,axis 1) =
      (fun a : Fin 3 => j.val.1 a.succ.succ 1 0 1,
        fun a : Fin 3 => j.val.2 1 a.succ.succ 1 0 1) := by
  unfold residualCoordinates residualPair
  rw [raw_axes j.val]
  simp only [transverse_axes]

theorem residual_standard_surjective : Function.Surjective (fun j : E =>
    residualCoordinates (fun a : Fin 3 => axis a.succ.succ) j.val (axis 0,axis 1)) := by
  rintro ⟨a,b⟩
  let y : Fin 6 → ℝ := ![a 0,a 1,a 2,b 0,b 1,b 2]
  obtain ⟨j,hj⟩ := EinsteinJetDimensionFive.six_component_surjective y
  refine ⟨j,?_⟩
  change residualCoordinates (fun a : Fin 3 => axis a.succ.succ) j.val (axis 0,axis 1) = _
  rw [residual_standard]
  apply Prod.ext <;> funext k <;> fin_cases k
  · exact congrFun hj 0
  · exact congrFun hj 1
  · exact congrFun hj 2
  · exact congrFun hj 3
  · exact congrFun hj 4
  · exact congrFun hj 5

section
variable {ι : Type*} [Fintype ι] {τ : Type*} [Fintype τ]

theorem coordinateSmooth (e : τ → (Coords ι)) :
    ContDiff ℝ ⊤ (fun p : (Coords ι × Coords ι) => (fun a => e a ⬝ᵥ p.1,fun a => e a ⬝ᵥ p.2)) :=
  (contDiff_pi.mpr fun a => by
    simpa only [Function.comp_def,dotCLM_apply] using (dotCLM (e a)).contDiff.comp
      (contDiff_fst : ContDiff ℝ ⊤ (Prod.fst : (Coords ι × Coords ι) → (Coords ι)))).prodMk
    (contDiff_pi.mpr fun a => by
      simpa only [Function.comp_def,dotCLM_apply] using (dotCLM (e a)).contDiff.comp
        (contDiff_snd : ContDiff ℝ ⊤ (Prod.snd : (Coords ι × Coords ι) → (Coords ι))))

theorem smooth_dot {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → (Coords ι)} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) :
    ContDiff ℝ ⊤ (fun x => f x ⬝ᵥ g x) :=
  ContDiff.sum fun i _ => (contDiff_pi.mp hf i).mul (contDiff_pi.mp hg i)

theorem residualPair_smooth :
    ContDiff ℝ ⊤ (fun p : (FirstJetOn ι ℝ) × (Coords ι × Coords ι) => residualPair p.1 p.2) := by
  have hn : ContDiff ℝ ⊤ (fun x : (FirstJetOn ι ℝ) × (Coords ι × Coords ι) => x.2.1) := contDiff_fst.comp contDiff_snd
  have ht : ContDiff ℝ ⊤ (fun x : (FirstJetOn ι ℝ) × (Coords ι × Coords ι) => x.2.2) := contDiff_snd.comp contDiff_snd
  have hproj {f : (FirstJetOn ι ℝ) × (Coords ι × Coords ι) → (Coords ι)} (hf : ContDiff ℝ ⊤ f) :
      ContDiff ℝ ⊤ (fun p => transverse p.2 (f p)) :=
    (hf.sub ((smooth_dot hn hf).smul hn)).sub ((smooth_dot ht hf).smul ht)
  have h₁ : ContDiff ℝ ⊤ (fun p : (FirstJetOn ι ℝ) × (Coords ι × Coords ι) => (raw p.1 p.2).1) := by
    apply contDiff_pi.mpr
    intro i
    unfold raw
    dsimp
    apply ContDiff.sum
    intro a _
    apply ContDiff.sum
    intro b _
    apply ContDiff.sum
    intro c _
    have hJ : ContDiff ℝ ⊤ (fun x : (FirstJetOn ι ℝ) × (Coords ι × Coords ι) => x.1.1) := contDiff_fst.comp contDiff_fst
    have ha := contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hJ i) a) b) c
    exact ((ha.mul (contDiff_pi.mp ht a)).mul (contDiff_pi.mp hn b)).mul (contDiff_pi.mp ht c)
  have h₂ : ContDiff ℝ ⊤ (fun p : (FirstJetOn ι ℝ) × (Coords ι × Coords ι) => (raw p.1 p.2).2) := by
    apply contDiff_pi.mpr
    intro i
    unfold raw
    dsimp
    apply ContDiff.sum
    intro m _
    apply ContDiff.sum
    intro a _
    apply ContDiff.sum
    intro b _
    apply ContDiff.sum
    intro c _
    have hJ : ContDiff ℝ ⊤ (fun x : (FirstJetOn ι ℝ) × (Coords ι × Coords ι) => x.1.2) := contDiff_snd.comp contDiff_fst
    have ha := contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp
      (contDiff_pi.mp hJ m) i) a) b) c
    exact (((ha.mul (contDiff_pi.mp ht m)).mul (contDiff_pi.mp ht a)).mul
      (contDiff_pi.mp hn b)).mul (contDiff_pi.mp ht c)
  exact (hproj h₁).prodMk (hproj h₂)

end

section AdaptedFrame

open EinsteinStationaryFrameTransport
  (CovariantArray transport transport_add transport_zero transport_permute transport_mul
    transport_one traceFront traceFront_transport transport_cons transport_empty)

section JetFrameTransport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def packCurvature (R : CurvatureOn ι ℝ) : CovariantArray ι 4 :=
  fun x => R (x 0) (x 1) (x 2) (x 3)

def packDerivative (D : ι → CurvatureOn ι ℝ) : CovariantArray ι 5 :=
  fun x => D (x 0) (x 1) (x 2) (x 3) (x 4)

/-- Read all slots of the curvature and curvature derivative in the
frame given by the rows of the matrix. -/
noncomputable def transportJet (M : Matrix ι ι ℝ) (j : (FirstJetOn ι ℝ)) : (FirstJetOn ι ℝ) :=
  (fun a b c d => transport M (packCurvature j.1) ![a,b,c,d],
    fun m a b c d => transport M (packDerivative j.2) ![m,a,b,c,d])

private def permuted {q : ℕ} (e : Equiv.Perm (Fin q)) (T : CovariantArray ι q) :
    CovariantArray ι q := fun x => T (x ∘ e)

omit [DecidableEq ι] in
private theorem transport_permuted {q : ℕ} (M : Matrix ι ι ℝ)
    (e : Equiv.Perm (Fin q)) (T : CovariantArray ι q) :
    transport M (permuted e T) = permuted e (transport M T) :=
  funext (transport_permute M T e)

omit [DecidableEq ι] in
private theorem transport_sum₂ {q : ℕ} (M : Matrix ι ι ℝ) (e : Equiv.Perm (Fin q))
    (T : CovariantArray ι q) (h : T + permuted e T = 0) :
    transport M T + permuted e (transport M T) = 0 := by
  rw [← transport_permuted, ← transport_add, h, transport_zero]

omit [DecidableEq ι] in
private theorem transport_sum₃ {q : ℕ} (M : Matrix ι ι ℝ) (e f : Equiv.Perm (Fin q))
    (T : CovariantArray ι q) (h : T + permuted e T + permuted f T = 0) :
    transport M T + permuted e (transport M T) + permuted f (transport M T) = 0 := by
  rw [← transport_permuted, ← transport_permuted, ← transport_add, ← transport_add,
    h, transport_zero]

omit [DecidableEq ι] in
private theorem transport_symmetric {q : ℕ} (M : Matrix ι ι ℝ) (e : Equiv.Perm (Fin q))
    (T : CovariantArray ι q) (h : T = permuted e T) :
    transport M T = permuted e (transport M T) := by
  rw [← transport_permuted, ← h]

private theorem transport_trace_zero {q : ℕ} (M : Matrix ι ι ℝ) (hM : M.transpose * M = 1)
    (e : Equiv.Perm (Fin (q + 2))) (T : CovariantArray ι (q + 2))
    (h : traceFront (permuted e T) = 0) :
    traceFront (permuted e (transport M T)) = 0 := by
  rw [← transport_permuted, traceFront_transport M hM, h, transport_zero]

-- Slot permutations for the pair symmetry, the two Bianchi identities, and Ricci traces.
private noncomputable def pair₄ : Equiv.Perm (Fin 4) := Equiv.ofBijective ![2,3,0,1] (by decide)
private noncomputable def cycle₄ : Equiv.Perm (Fin 4) := Equiv.ofBijective ![1,3,2,0] (by decide)
private noncomputable def cycle₄' : Equiv.Perm (Fin 4) := Equiv.ofBijective ![3,0,2,1] (by decide)
private noncomputable def trace₄ : Equiv.Perm (Fin 4) := Equiv.ofBijective ![0,2,1,3] (by decide)
private noncomputable def pair₅ : Equiv.Perm (Fin 5) := Equiv.ofBijective ![0,3,4,1,2] (by decide)
private noncomputable def cycle₅ : Equiv.Perm (Fin 5) := Equiv.ofBijective ![0,2,4,3,1] (by decide)
private noncomputable def cycle₅' : Equiv.Perm (Fin 5) := Equiv.ofBijective ![0,4,1,3,2] (by decide)
private noncomputable def trace₅ : Equiv.Perm (Fin 5) := Equiv.ofBijective ![2,0,3,1,4] (by decide)
private noncomputable def differential₅ : Equiv.Perm (Fin 5) := Equiv.ofBijective ![1,2,0,3,4] (by decide)
private noncomputable def differential₅' : Equiv.Perm (Fin 5) := Equiv.ofBijective ![2,0,1,3,4] (by decide)

/-- Orthogonal transport preserves the curvature symmetries, the algebraic
and differential Bianchi identities, and both Ricci contractions. -/
theorem transportJet_variation (M : Matrix ι ι ℝ) (hM : M.transpose * M = 1)
    (j : (FirstJetOn ι ℝ)) (h : EinsteinVariation j) :
    EinsteinVariation (transportJet M j) := by
  let R := packCurvature j.1
  let D := packDerivative j.2
  have hA : R + permuted (Equiv.swap 0 1) R = 0 :=
    funext fun x => h.1.1 (x 0) (x 1) (x 2) (x 3)
  have hP : R = permuted pair₄ R :=
    funext fun x => h.1.2.1 (x 0) (x 1) (x 2) (x 3)
  have hB : R + permuted cycle₄ R + permuted cycle₄' R = 0 :=
    funext fun x => h.1.2.2.1 (x 0) (x 1) (x 2) (x 3)
  have hT : traceFront (permuted trace₄ R) = 0 :=
    funext fun x => h.1.2.2.2 (x 0) (x 1)
  have hDA : D + permuted (Equiv.swap 1 2) D = 0 :=
    funext fun x => (h.2.1 (x 0)).1 (x 1) (x 2) (x 3) (x 4)
  have hDP : D = permuted pair₅ D :=
    funext fun x => (h.2.1 (x 0)).2.1 (x 1) (x 2) (x 3) (x 4)
  have hDB : D + permuted cycle₅ D + permuted cycle₅' D = 0 :=
    funext fun x => (h.2.1 (x 0)).2.2.1 (x 1) (x 2) (x 3) (x 4)
  have hDT : traceFront (permuted trace₅ D) = 0 :=
    funext fun x => (h.2.1 (x 0)).2.2.2 (x 1) (x 2)
  have hDI : D + permuted differential₅ D + permuted differential₅' D = 0 :=
    funext fun x => h.2.2 (x 0) (x 1) (x 2) (x 3) (x 4)
  refine ⟨⟨?_,?_,?_,?_⟩,fun m => ⟨?_,?_,?_,?_⟩,?_⟩
  · intro a b c d
    exact congrFun (transport_sum₂ M _ R hA) ![a,b,c,d]
  · intro a b c d
    exact congrFun (transport_symmetric M _ R hP) ![a,b,c,d]
  · intro a b c d
    exact congrFun (transport_sum₃ M _ _ R hB) ![a,b,c,d]
  · intro b d
    exact congrFun (transport_trace_zero M hM _ R hT) ![b,d]
  · intro a b c d
    exact congrFun (transport_sum₂ M _ D hDA) ![m,a,b,c,d]
  · intro a b c d
    exact congrFun (transport_symmetric M _ D hDP) ![m,a,b,c,d]
  · intro a b c d
    exact congrFun (transport_sum₃ M _ _ D hDB) ![m,a,b,c,d]
  · intro b d
    exact congrFun (transport_trace_zero M hM _ D hDT) ![m,b,d]
  · intro m a b c d
    exact congrFun (transport_sum₃ M _ _ D hDI) ![m,a,b,c,d]

omit [DecidableEq ι] in
private theorem packCurvature_transport (M : Matrix ι ι ℝ) (j : (FirstJetOn ι ℝ)) :
    packCurvature (transportJet M j).1 = transport M (packCurvature j.1) := by
  funext x
  unfold packCurvature transportJet
  change transport M (packCurvature j.1) ![x 0,x 1,x 2,x 3] = _
  congr 1
  funext k
  fin_cases k <;> rfl

omit [DecidableEq ι] in
private theorem packDerivative_transport (M : Matrix ι ι ℝ) (j : (FirstJetOn ι ℝ)) :
    packDerivative (transportJet M j).2 = transport M (packDerivative j.2) := by
  funext x
  change transport M (packDerivative j.2) ![x 0,x 1,x 2,x 3,x 4] = _
  congr 1
  funext k
  fin_cases k <;> rfl

/-- Reading the transported variation back in the adapted frame recovers
all components, including the covariant derivative slot. -/
theorem transportJet_back (M : Matrix ι ι ℝ) (hM : M * M.transpose = 1) (j : (FirstJetOn ι ℝ)) :
    transportJet M (transportJet M.transpose j) = j := by
  apply Prod.ext
  · funext a b c d
    change transport M (packCurvature (transportJet M.transpose j).1) ![a,b,c,d] = _
    rw [packCurvature_transport,transport_mul,hM,transport_one]
    rfl
  · funext m a b c d
    change transport M (packDerivative (transportJet M.transpose j).2) ![m,a,b,c,d] = _
    rw [packDerivative_transport,transport_mul,hM,transport_one]
    rfl

end JetFrameTransport

section
variable {ι : Type*} [Fintype ι]

theorem dot_transverse (p : (Coords ι × Coords ι)) (row x : (Coords ι))
    (h₀ : row ⬝ᵥ p.1 = 0) (h₁ : row ⬝ᵥ p.2 = 0) :
    row ⬝ᵥ transverse p x = row ⬝ᵥ x := by
  simp [transverse, dotProduct_sub, dot_smul_right, h₀, h₁]

end

section
variable {ι : Type*} [Fintype ι]

theorem read_curvature (M : Matrix ι ι ℝ) (j : (FirstJetOn ι ℝ)) (ν U i : ι) :
    (transportJet M j).1 i U ν U = M i ⬝ᵥ (raw j (M ν,M U)).1 := by
  change transport M (packCurvature j.1)
    (Fin.cons i (Fin.cons U (Fin.cons ν (Fin.cons U Fin.elim0)))) = _
  simp only [transport_cons,transport_empty,packCurvature,Fin.cons_zero,Fin.cons_succ,
    raw,dotProduct,Finset.mul_sum]
  congr 1
  funext a
  congr 1
  funext b
  congr 1
  funext c
  congr 1
  funext d
  change _ * (_ * (_ * (_ * j.1 a b c d))) = _
  ring

theorem read_derivative (M : Matrix ι ι ℝ) (j : (FirstJetOn ι ℝ)) (ν U i : ι) :
    (transportJet M j).2 U i U ν U = M i ⬝ᵥ (raw j (M ν,M U)).2 := by
  change transport M (packDerivative j.2)
    (Fin.cons U (Fin.cons i (Fin.cons U (Fin.cons ν (Fin.cons U Fin.elim0))))) = _
  simp only [transport_cons,transport_empty,packDerivative,Fin.cons_zero,Fin.cons_succ,
    raw,dotProduct,Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  funext m
  congr 1
  funext a
  congr 1
  funext b
  congr 1
  funext c
  congr 1
  funext d
  change _ * (_ * (_ * (_ * (_ * j.2 a m b c d)))) = _
  ring

end

/-- The remaining rows of an adapted frame read the actual projected
Jacobi residuals by the six standard-frame coordinate evaluations. -/
theorem residual_in_frame (M : Matrix I I ℝ) (hM : M * M.transpose = 1) (j : J) :
    residualCoordinates (fun a => M a.succ.succ) j (M 0,M 1) =
      (fun a : Fin 3 => (transportJet M j).1 a.succ.succ 1 0 1,
        fun a : Fin 3 => (transportJet M j).2 1 a.succ.succ 1 0 1) := by
  have horth (a b : I) (hne : a ≠ b) : M a ⬝ᵥ M b = 0 := by
    have h := congrFun (congrFun hM a) b
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct, hne] using h
  have h0 (a : Fin 3) : M a.succ.succ ⬝ᵥ M 0 = 0 :=
    horth _ _ (Fin.succ_ne_zero _)
  have h1 (a : Fin 3) : M a.succ.succ ⬝ᵥ M 1 = 0 :=
    horth _ _ (fun h => Fin.succ_ne_zero a
      (Fin.succ_inj.mp (show a.succ.succ = (0 : Fin 4).succ from h)))
  apply Prod.ext <;> funext a
  · change M a.succ.succ ⬝ᵥ transverse (M 0,M 1) (raw j (M 0,M 1)).1 = _
    rw [dot_transverse _ _ _ (h0 a) (h1 a), ← read_curvature M j 0 1]
  · change M a.succ.succ ⬝ᵥ transverse (M 0,M 1) (raw j (M 0,M 1)).2 = _
    rw [dot_transverse _ _ _ (h0 a) (h1 a), ← read_derivative M j 0 1]

end AdaptedFrame

/-- Move a homogeneous curvature one-jet from an adapted frame to
the fixed coordinate frame. -/
noncomputable def transportVariation (M : Matrix I I ℝ) (hM : M * M.transpose = 1)
    (j : E) : E :=
  ⟨transportJet M.transpose j.val, transportJet_variation M.transpose
    (by simpa only [Matrix.transpose_transpose] using hM) j.val j.property⟩

/-- Both Ricci contractions of every transported seed are zero. -/
theorem adapted_seed_ricci_zero (M : Matrix I I ℝ) (hM : M * M.transpose = 1)
    (col : Fin 6) :
    let j := (transportVariation M hM (EinsteinJetDimensionFive.seed col)).val
    (∀ b d, ∑ a, j.1 a b a d = 0) ∧ (∀ m b d, ∑ a, j.2 m a b a d = 0) := by
  let j := transportVariation M hM (EinsteinJetDimensionFive.seed col)
  exact ⟨j.property.1.2.2.2, fun m => (j.property.2.1 m).2.2.2⟩

private theorem residual_transported (M : Matrix I I ℝ) (hM : M * M.transpose = 1)
    (j : E) :
    residualCoordinates (fun a => M a.succ.succ) (transportVariation M hM j).val (M 0,M 1) =
      residualCoordinates (fun a : Fin 3 => axis a.succ.succ) j.val (axis 0,axis 1) := by
  rw [residual_in_frame M hM,residual_standard]
  change (fun a : Fin 3 => (transportJet M (transportJet M.transpose j.val)).1 a.succ.succ 1 0 1,
    fun a : Fin 3 => (transportJet M (transportJet M.transpose j.val)).2 1 a.succ.succ 1 0 1) = _
  rw [transportJet_back M hM]

/-- In the six signed coordinates, the transported seed matrix is the identity. -/
theorem adapted_seed_residual_eq_one (M : Matrix I I ℝ) (hM : M * M.transpose = 1) :
    (fun row col : Fin 6 =>
      let r := residualCoordinates (fun a : Fin 3 => M a.succ.succ)
        (transportVariation M hM (EinsteinJetDimensionFive.seed col)).val (M 0,M 1)
      (![r.1 0,r.1 1,r.1 2,r.2 0,r.2 1,r.2 2] : Fin 6 → ℝ) row :
      Matrix (Fin 6) (Fin 6) ℝ) = (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
  calc
    _ = EinsteinJetDimensionFive.residualMatrix := by
      ext row col
      change _ = EinsteinJetDimensionFive.residual (EinsteinJetDimensionFive.seed col) row
      rw [residual_transported M hM,residual_standard]
      fin_cases row <;> rfl
    _ = _ := EinsteinJetDimensionFive.residualMatrix_eq_one

/-- Surjectivity of the six transverse components in coordinates
adapted to each test pair. -/
def AdaptedRank : Prop :=
  ∀ p ∈ testPairs, ∃ e : Fin 3 → V, Function.Surjective
    (fun j : E => residualCoordinates e j.val p)

/-- The standard six seed directions give surjectivity in every test frame. -/
theorem adaptedRank : AdaptedRank := by
  intro p hp
  obtain ⟨M,hM,h₀,h₁⟩ := exists_test_frame hp
  refine ⟨fun a => M a.succ.succ,?_⟩
  intro y
  obtain ⟨j,hj⟩ := residual_standard_surjective y
  refine ⟨transportVariation M hM j,?_⟩
  have hp' : (M 0,M 1) = p := Prod.ext h₀ h₁
  simpa only [hp'] using (residual_transported M hM j).trans hj

/-- The geometric first-jet test expressed on the fixed algebraic
five-frame. Compactness and the five ambient test equations give
the 10-versus-11 dimension count with adapted rank. -/
def Good (j : J) : Prop :=
  cyclicDet j ≠ 0 ∧ ∀ p ∈ testPairs, residualPair j p ≠ 0

set_option maxHeartbeats 1200000 in
theorem open_dense_good (base : J) :
    IsOpen {j : E | Good (base + j.val)} ∧ Dense {j : E | Good (base + j.val)} := by
  let s : E →L[ℝ] J := (variations I).subtypeL
  let A (p : E × Pair) : J × Pair := (base + s p.1,p.2)
  let R : E × Pair → Pair := (fun p : J × Pair => residualPair p.1 p.2) ∘ A
  have hA : ContDiff ℝ ⊤ A :=
    (contDiff_const.add (s.contDiff.comp contDiff_fst)).prodMk contDiff_snd
  have hR : ContDiff ℝ ⊤ R := by
    unfold R
    exact ContDiff.comp residualPair_smooth hA
  have hdim : finrank ℝ Pair + 1 ≤ finrank ℝ (Constraints × Six) := by
    simp [Pair,V,Coords,I,Constraints,Six,finrank_prod]
  have hpos : 0 < finrank ℝ E := by
    obtain ⟨x,hx⟩ := EinsteinJetDimensionFive.six_component_surjective (fun _ => 1)
    have hne : x ≠ 0 := by
      intro h
      rw [h,map_zero] at hx
      exact zero_ne_one (congrFun hx 0)
    letI : Nontrivial E := ⟨⟨x,0,hne⟩⟩
    exact Module.finrank_pos
  have hTest : ∀ p : E × Pair, p.2 ∈ testPairs → R p = 0 →
      ∃ (F : E × Pair → Constraints × Six) (L : (E × Pair) →L[ℝ] Constraints × Six),
        (∀ q : E × Pair, q.2 ∈ testPairs → R q = 0 → F q = 0) ∧
        HasStrictFDerivAt F L p ∧ Function.Surjective L := by
    intro p hp _
    obtain ⟨e,he⟩ := adaptedRank p.2 hp
    let L₆ : E →L[ℝ] Six := ((residualL e p.2).comp (variations I).subtype).toContinuousLinearMap
    have hL₆ (x : E) : L₆ x = residualCoordinates e x.val p.2 := residualL_apply _ _ _
    have hS₆ : Function.Surjective L₆ := fun y => by
      obtain ⟨x,hx⟩ := he y
      exact ⟨x,(hL₆ x).trans hx⟩
    let F (x : E × Pair) : Constraints × Six :=
      (pairEquations x.2, residualCoordinates e (base + x.1.val) x.2)
    have hF : ContDiff ℝ ⊤ F := by
      have hc : ContDiff ℝ ⊤ pairEquations :=
        (smooth_dot contDiff_const contDiff_fst).prodMk
          ((smooth_dot contDiff_const contDiff_fst).prodMk
            (((smooth_dot contDiff_fst contDiff_fst).sub contDiff_const).prodMk
              (((smooth_dot contDiff_snd contDiff_snd).sub contDiff_const).prodMk
                (smooth_dot contDiff_fst contDiff_snd))))
      exact (hc.comp contDiff_snd).prodMk ((coordinateSmooth e).comp hR)
    let L := fderiv ℝ F p
    have hder : HasStrictFDerivAt F L p :=
      hF.contDiffAt.hasStrictFDerivAt (by simp)
    refine ⟨F,L,?_,hder,?_⟩
    · intro y hy hzero
      change (pairEquations y.2, residualCoordinates e (base + y.1.val) y.2) = 0
      change residualPair (base + y.1.val) y.2 = 0 at hzero
      have hh : pairEquations y.2 = 0 := hy
      simp [hh,residualCoordinates,hzero,dotProduct]
      rfl
    have hfirst (x : E × Pair) : (L x).1 = fderiv ℝ pairEquations p.2 x.2 := by
      let proj := ContinuousLinearMap.fst ℝ Constraints Six
      let snd := ContinuousLinearMap.snd ℝ E Pair
      have hd := ((pair_hasFDeriv p.2).comp p snd.hasFDerivAt).fderiv
      have hD := (proj.hasFDerivAt.comp p hder.hasFDerivAt).fderiv
      change fderiv ℝ (pairEquations ∘ snd) p = proj.comp L at hD
      change fderiv ℝ (pairEquations ∘ snd) p = _ at hd
      rw [hd] at hD
      rw [(pair_hasFDeriv p.2).fderiv]
      exact (congrFun (congrArg DFunLike.coe hD) x).symm
    have hsecond (x : E) : (L (x,0)).2 = L₆ x := by
      let s₂ := ContinuousLinearMap.snd ℝ Constraints Six
      let inc : E →L[ℝ] E × Pair := ContinuousLinearMap.inl ℝ E Pair
      let f : E → E × Pair := fun z => inc z + (0,p.2)
      have hf : HasFDerivAt f inc p.1 := inc.hasFDerivAt.add_const _
      have hval (z : E) : f z = (z,p.2) := by simp [f,inc]
      have hp' : f p.1 = p := (hval _).trans (Prod.eta p)
      have hbase : HasFDerivAt (s₂ ∘ F) (s₂.comp L) (f p.1) := by
        rw [hp']
        exact s₂.hasFDerivAt.comp p hder.hasFDerivAt
      have hd := hbase.comp p.1 hf
      have heq : s₂ ∘ F ∘ f = fun z : E => residualL e p.2 base + L₆ z := by
        funext z
        rw [Function.comp_apply,Function.comp_apply,hval]
        change residualCoordinates e (base + z.val) p.2 = _
        rw [← residualL_apply,map_add]
        rfl
      have hD : HasFDerivAt (s₂ ∘ F ∘ f) (s₂.comp (L.comp inc)) p.1 := by
        rwa [show (s₂ ∘ F) ∘ f = s₂ ∘ F ∘ f from rfl] at hd
      rw [heq] at hD
      have hlin := (L₆.hasFDerivAt (x := p.1)).const_add (residualL e p.2 base)
      exact congrFun (congrArg DFunLike.coe (hD.fderiv.symm.trans hlin.fderiv)) x
    rintro ⟨a,b⟩
    obtain ⟨t,ht⟩ := pair_equations_surjective hp a
    obtain ⟨x,hx⟩ := hS₆ (b - (L (0,t)).2)
    refine ⟨(x,t),Prod.ext ((hfirst _).trans ht) ?_⟩
    rw [show (x,t) = (x,0) + (0,t) by simp,map_add,Prod.snd_add,hsecond,hx,sub_add_cancel]
  obtain ⟨ho,hd⟩ :=
    open_dense_of_ambient_incidence testPairs isCompact_testPairs R hR.continuous hdim hpos hTest
  have hcy := open_dense_cyclic base
  exact ⟨hcy.1.inter ho,hcy.2.inter_of_isOpen_left hd hcy.1⟩

/-- An open dense algebraic test is attained by arbitrarily small parameters
in a common Einstein family. Every finite coordinate derivative converges
uniformly on its smaller closed spatial ball. -/
theorem realize_good_five
    (g : Space FiveSpatial → Mat Physical) (lam : ℝ)
    (gI : g 0 = 1) (gp : ∀ᶠ y in 𝓝 (0 : Space FiveSpatial), (g y).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0)
    (gD : ∀ k i j, D k (fun y => g y i j) 0 = 0)
    (ge : ∀ᶠ y in 𝓝 (0 : Space FiveSpatial), einsteinDefect g lam y = 0) :
    ∃ r > 0, ∃ G : Family,
      (∀ y ∈ Metric.ball 0 r, (G y).PosDef ∧ ∀ i j, AnalyticAt ℝ (fun z => G z i j) y) ∧
      (∀ θ x, atParameter θ x ∈ Metric.ball 0 r → einsteinDefect (G ∘ atParameter θ) lam x = 0) ∧
      EqOn (G ∘ atParameter 0) g (Metric.ball 0 r) ∧
      (∀ (w : List Physical) (i j : Physical),
        TendstoUniformlyOn (fun θ y => jet axis w (fun z => G (atParameter θ z) i j) y)
          (jet axis w (fun z => g z i j)) (𝓝 0) (Metric.closedBall 0 (r/2))) ∧
      ∃ᶠ θ : Θ in 𝓝 0, θ ∈ Metric.ball 0 r ∧ G (atParameter θ 0) = 1 ∧
        Good (frameJet (curvatureOneJetOn (G ∘ atParameter θ))) :=
  realize_dense_frame_jets g lam gI gp ga gD ge Good
    (open_dense_good (frameJet (curvatureOneJetOn g))).2

end KKM.EinsteinFiveDensity
