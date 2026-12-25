import AnalyticDirectionalJets
import EinsteinConstraintNormalForm
import CoordinateBianchi
import GaussianMetricPullback
import Mathlib.LinearAlgebra.Multilinear.Basis

/-! The metric jet determines the actual covariant curvature jet in any
analytic coordinates, without a normal-coordinate assumption. -/

open Filter
open scoped Topology BigOperators Matrix

namespace KKM.AnalyticCurvatureJets

open CoordinateMetricJet CoordinateRicci CoordinateBianchi ShortGeodesicChart
open AnalyticDirectionalJets

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Equality of coordinate mixed partials up to a prescribed total order. -/
def EqJet (n : ℕ) (x : Coords I) (f g : Coords I → ℝ) : Prop :=
  ∀ w : List I, w.length ≤ n → jet axis w f x = jet axis w g x

private structure Match (n : ℕ) (x : Coords I) (f g : Coords I → ℝ) : Prop where
  left : AnalyticAt ℝ f x
  right : AnalyticAt ℝ g x
  jets : EqJet n x f g

private theorem Match.agree {n : ℕ} {x : Coords I} {f g : Coords I → ℝ}
    (h : Match n x f g) (w : List I) (hw : w.length ≤ n) : Agree axis w x f g :=
  fun z hz => h.jets z (hz.length_le.trans hw)

private theorem Match.mono {n m : ℕ} {x : Coords I} {f g : Coords I → ℝ}
    (h : Match n x f g) (hm : m ≤ n) : Match m x f g :=
  ⟨h.left, h.right, fun w hw => h.jets w (hw.trans hm)⟩

private theorem Match.partial {n : ℕ} {x : Coords I} {f g : Coords I → ℝ}
    (h : Match (n+1) x f g) (a : I) : Match n x (D a f) (D a g) :=
  ⟨analytic_d h.left _, analytic_d h.right _,
    fun w hw => h.jets (a :: w) (Nat.succ_le_succ hw)⟩

private theorem Match.const {n : ℕ} {x : Coords I} (c : ℝ) :
    Match n x (fun _ => c) (fun _ => c) :=
  ⟨analyticAt_const, analyticAt_const, fun _ _ => rfl⟩

private theorem Match.add {n : ℕ} {x : Coords I} {f f' g g' : Coords I → ℝ}
    (hf : Match n x f f') (hg : Match n x g g') :
    Match n x (fun y => f y + g y) (fun y => f' y + g' y) :=
  ⟨hf.left.add hg.left, hf.right.add hg.right, fun w hw =>
    ((hf.agree w hw).add (hg.agree w hw) hf.left hg.left hf.right hg.right) w (List.Sublist.refl _)⟩

private theorem Match.bin {n : ℕ} {x : Coords I} {f f' g g' : Coords I → ℝ}
    (hf : Match n x f f') (hg : Match n x g g') {B : ℝ × ℝ → ℝ}
    (hB : AnalyticAt ℝ B (f x, g x)) :
    Match n x (fun y => B (f y, g y)) (fun y => B (f' y, g' y)) := by
  have hval : (f x, g x) = (f' x, g' x) :=
    Prod.ext (hf.jets [] (Nat.zero_le _)) (hg.jets [] (Nat.zero_le _))
  have hB' : AnalyticAt ℝ B (f' x, g' x) := hval ▸ hB
  exact ⟨AnalyticAt.comp (f := fun y => (f y,g y)) (g := B) hB (hf.left.prod hg.left),
    AnalyticAt.comp (f := fun y => (f' y,g' y)) (g := B) hB' (hf.right.prod hg.right),
    fun w hw => (((hf.agree w hw).prod (hg.agree w hw) hf.left hf.right hg.left hg.right).comp w
      (hf.left.prod hg.left) (hf.right.prod hg.right) hB) w (List.Sublist.refl _)⟩

private theorem Match.sub {n : ℕ} {x : Coords I} {f f' g g' : Coords I → ℝ}
    (hf : Match n x f f') (hg : Match n x g g') :
    Match n x (fun y => f y - g y) (fun y => f' y - g' y) :=
  hf.bin hg (B := fun a => a.1-a.2) (analyticAt_fst.sub analyticAt_snd)

private theorem Match.mul {n : ℕ} {x : Coords I} {f f' g g' : Coords I → ℝ}
    (hf : Match n x f f') (hg : Match n x g g') :
    Match n x (fun y => f y * g y) (fun y => f' y * g' y) :=
  hf.bin hg (B := fun a => a.1*a.2) (analyticAt_fst.mul analyticAt_snd)

private theorem Match.sum {n : ℕ} {x : Coords I} {ι : Type*}
    (s : Finset ι) {f g : ι → Coords I → ℝ} (h : ∀ i, Match n x (f i) (g i)) :
    Match n x (fun y => ∑ i ∈ s, f i y) (fun y => ∑ i ∈ s, g i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Match.const (n := n) (x := x) 0)
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

private theorem inverse_match {n : ℕ} {x : Coords I} {g h : Coords I → Mat I}
    (hp : (g x).PosDef) (hq : (h x).PosDef)
    (hm : ∀ i j, Match n x (fun y => g y i j) (fun y => h y i j)) (i j : I) :
    Match n x (fun y => (g y)⁻¹ i j) (fun y => (h y)⁻¹ i j) := by
  have ha : AnalyticAt ℝ (fun y a b => g y a b) x := AnalyticAt.pi fun a => AnalyticAt.pi fun b => (hm a b).left
  have hb : AnalyticAt ℝ (fun y a b => h y a b) x := AnalyticAt.pi fun a => AnalyticAt.pi fun b => (hm a b).right
  let F (A : I → I → ℝ) : ℝ := (@Inv.inv (Mat I) Matrix.inv A) i j
  have hf : AnalyticAt ℝ F (g x) := EinsteinConstraintNormalForm.analytic_inverse_entry
    (E := I → I → ℝ) (A := fun y => y) (fun a b =>
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) b).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => I → ℝ) a)).analyticAt _))
    (ne_of_gt hp.det_pos) i j
  refine ⟨EinsteinConstraintNormalForm.analytic_inverse_entry (fun a b => (hm a b).left) (ne_of_gt hp.det_pos) i j,
    EinsteinConstraintNormalForm.analytic_inverse_entry (fun a b => (hm a b).right) (ne_of_gt hq.det_pos) i j,
    fun w hw => ?_⟩
  have hs : Agree axis w x (fun y a b => g y a b) (fun y a b => h y a b) :=
    Agree.pi ha hb fun a =>
      Agree.pi (AnalyticAt.pi fun b => (hm a b).left) (AnalyticAt.pi fun b => (hm a b).right)
        (fun b => (hm a b).agree w hw)
  change jet axis w (F ∘ fun y a b => g y a b) x = jet axis w (F ∘ fun y a b => h y a b) x
  exact (hs.comp w ha hb hf) w (List.Sublist.refl _)

private theorem connection_match {n : ℕ} {x : Coords I} {g h : Coords I → Mat I}
    (hp : (g x).PosDef) (hq : (h x).PosDef)
    (hm : ∀ i j, Match (n+1) x (fun y => g y i j) (fun y => h y i j)) (i a b : I) :
    Match n x (fun y => connection g i y a b) (fun y => connection h i y a b) := by
  have hv := inverse_match hp hq (fun i j => (hm i j).mono (Nat.le_succ n))
  have hs := Match.sum Finset.univ fun k => (hv a k).mul
    ((((hm b k).partial i).add ((hm i k).partial b)).sub ((hm i b).partial k))
  simpa [connection, christoffelEntry, div_eq_mul_inv] using hs.mul (Match.const (2:ℝ)⁻¹)

private theorem curvature_match {n : ℕ} {x : Coords I} {A B : I → Coords I → Mat I}
    (hm : ∀ i a b, Match (n+1) x (fun y => A i y a b) (fun y => B i y a b)) (i j a b : I) :
    Match n x (fun y => curvature A i j y a b) (fun y => curvature B i j y a b) := by
  have h (i a b : I) := (hm i a b).mono (Nat.le_succ n)
  have hs (i j : I) := Match.sum Finset.univ fun k => (h i a k).mul (h j k b)
  simpa only [curvature, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, matrixD] using
    ((((hm j a b).partial i).sub ((hm i a b).partial j)).add (hs i j)).sub (hs j i)

/-- The second covariant derivative of the mixed coordinate curvature.
Both derivative slots are retained, in their stated order. -/
noncomputable def covSecond (A : I → Coords I → Mat I)
    (l m i j : I) (x : Coords I) : Mat I :=
  endomorphismDerivative A l (covCurvature A m i j) x -
    ∑ k, (A l x k m • covCurvature A k i j x + A l x k i • covCurvature A m k j x +
      A l x k j • covCurvature A m i k x)

private theorem endomorphism_match {n : ℕ} {x : Coords I} {A B : I → Coords I → Mat I}
    {F G : Coords I → Mat I}
    (hm : ∀ i a b, Match n x (fun y => A i y a b) (fun y => B i y a b))
    (hf : ∀ a b, Match (n+1) x (fun y => F y a b) (fun y => G y a b))
    (l a b : I) :
    Match n x (fun y => endomorphismDerivative A l F y a b)
      (fun y => endomorphismDerivative B l G y a b) := by
  have he (i j : I) := (hf i j).mono (Nat.le_succ n)
  simpa only [endomorphismDerivative, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, matrixD] using
    (((hf a b).partial l).add (Match.sum Finset.univ fun k => (hm l a k).mul (he k b))).sub
      (Match.sum Finset.univ fun k => (he a k).mul (hm l k b))

private theorem covCurvature_match {n : ℕ} {x : Coords I} {A B : I → Coords I → Mat I}
    (hm : ∀ i a b, Match (n+2) x (fun y => A i y a b) (fun y => B i y a b)) (l i j a b : I) :
    Match n x (fun y => covCurvature A l i j y a b) (fun y => covCurvature B l i j y a b) := by
  have hc := curvature_match (fun i a b => (hm i a b).mono (Nat.le_succ (n+1)))
  have h (i a b : I) := (hm i a b).mono (show n ≤ n+2 by omega)
  simpa only [covCurvature, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
    (endomorphism_match h (curvature_match hm i j) l a b).sub
      (Match.sum Finset.univ fun k => ((h l k i).mul (hc k j a b)).add ((h l k j).mul (hc i k a b)))

private theorem covSecond_match {n : ℕ} {x : Coords I} {A B : I → Coords I → Mat I}
    (hm : ∀ i a b, Match (n+3) x (fun y => A i y a b) (fun y => B i y a b)) (l m i j a b : I) :
    Match n x (fun y => covSecond A l m i j y a b) (fun y => covSecond B l m i j y a b) := by
  have hc := covCurvature_match (fun i a b => (hm i a b).mono (Nat.le_succ (n+2)))
  have h (i a b : I) := (hm i a b).mono (show n ≤ n+3 by omega)
  simpa only [covSecond, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
    (endomorphism_match h (covCurvature_match hm m i j) l a b).sub
      (Match.sum Finset.univ fun k =>
        (((h l k m).mul (hc k i j a b)).add ((h l k i).mul (hc m k j a b))).add
          ((h l k j).mul (hc m i k a b)))

/-- Matched metric three-jets give equal curvature and first covariant
derivative at the marked point in the same chart. -/
theorem curvature_one_jet {g h : Coords I → Mat I} {x : Coords I}
    (hp : (g x).PosDef) (hq : (h x).PosDef)
    (ha : ∀ i j, AnalyticAt ℝ (fun y => g y i j) x)
    (hb : ∀ i j, AnalyticAt ℝ (fun y => h y i j) x)
    (he : ∀ i j, EqJet 3 x (fun y => g y i j) (fun y => h y i j)) :
    (∀ i j, curvature (connection g) i j x = curvature (connection h) i j x) ∧
    (∀ m i j, covCurvature (connection g) m i j x = covCurvature (connection h) m i j x) := by
  have hm (i j : I) : Match 3 x (fun y => g y i j) (fun y => h y i j) :=
    ⟨ha i j, hb i j, he i j⟩
  have hc := connection_match hp hq hm
  constructor
  · intro i j
    ext a b
    exact (curvature_match (fun i a b => (hc i a b).mono (by decide : 1 ≤ 2)) i j a b).jets [] le_rfl
  · intro m i j
    ext a b
    exact (covCurvature_match hc m i j a b).jets [] le_rfl

/-- The full mixed metric four-jet also determines the second covariant
curvature derivative, without assuming vanishing connection coefficients. -/
theorem curvature_two_jet {g h : Coords I → Mat I} {x : Coords I}
    (hp : (g x).PosDef) (hq : (h x).PosDef)
    (ha : ∀ i j, AnalyticAt ℝ (fun y => g y i j) x)
    (hb : ∀ i j, AnalyticAt ℝ (fun y => h y i j) x)
    (he : ∀ i j, EqJet 4 x (fun y => g y i j) (fun y => h y i j)) :
    ∀ l m i j, covSecond (connection g) l m i j x = covSecond (connection h) l m i j x := by
  have hm (i j : I) : Match 4 x (fun y => g y i j) (fun y => h y i j) :=
    ⟨ha i j, hb i j, he i j⟩
  intro l m i j
  ext a b
  exact (covSecond_match (connection_match hp hq hm) l m i j a b).jets [] le_rfl

/-- Equal mixed jets stay equal after the same analytic substitution.
The chain rule is expanded in the coordinate basis at each induction step. -/
private theorem Match.precomp {n : ℕ} {x : Coords I} {q : Coords I → Coords I}
    {f g : Coords I → ℝ} (h : Match n (q x) f g) (hq : AnalyticAt ℝ q x) :
    Match n x (f ∘ q) (g ∘ q) := by
  have hex (F : Coords I → ℝ) (a : I) (hF : AnalyticAt ℝ F (q x)) :
      D a (F ∘ q) =ᶠ[𝓝 x] fun y => ∑ i, (d (axis a) q y i) * D i F (q y) := by
    filter_upwards [hq.eventually_analyticAt, hq.continuousAt.tendsto.eventually hF.eventually_analyticAt]
      with y hy hyF
    have hd := (hyF.differentiableAt.hasFDerivAt.comp y hy.differentiableAt.hasFDerivAt).fderiv
    let v := d (axis a) q y
    have hv : (∑ i, v i • axis i) = v := by
      ext i
      simp [axis, Pi.single_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
    unfold D
    rw [hd, ContinuousLinearMap.comp_apply]
    change fderiv ℝ F (q y) v = ∑ i, v i * fderiv ℝ F (q y) (axis i)
    conv_lhs => rw [← hv, map_sum]
    simp only [map_smul, smul_eq_mul]
  induction n generalizing f g with
  | zero =>
    refine ⟨h.left.comp hq, h.right.comp hq, ?_⟩
    intro w hw
    have hh : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    subst w
    exact h.jets [] le_rfl
  | succ n ih =>
    refine ⟨h.left.comp hq, h.right.comp hq, ?_⟩
    intro w hw
    cases w with
    | nil => exact h.jets [] (Nat.zero_le _)
    | cons a w =>
      have hc (i : I) : AnalyticAt ℝ (fun y => d (axis a) q y i) x :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).analyticAt _).comp
          (analytic_d hq _)
      have hs := Match.sum Finset.univ fun i =>
        (show Match n x (fun y => d (axis a) q y i) (fun y => d (axis a) q y i) from
          ⟨hc i, hc i, fun _ _ => rfl⟩).mul (ih (h.partial i))
      change jet axis w (D a (f ∘ q)) x = jet axis w (D a (g ∘ q)) x
      rw [(congr_jet axis w (hex f a h.left)).self_of_nhds,
        (congr_jet axis w (hex g a h.right)).self_of_nhds]
      exact hs.jets w (Nat.le_of_succ_le_succ hw)

/-- Pulling both metrics back by the same analytic mapping preserves the
equality of their metric jets. -/
theorem pullback_match {n : ℕ} {x : (Coords I)}
    {q : (Coords I) → (Coords I)}
    {g h : (Coords I) → Mat I}
    (hq : AnalyticAt ℝ q x)
    (ha : ∀ i j, AnalyticAt ℝ (fun y => g y i j) (q x))
    (hb : ∀ i j, AnalyticAt ℝ (fun y => h y i j) (q x))
    (he : ∀ i j, EqJet n (q x) (fun y => g y i j) (fun y => h y i j)) :
    ∀ i j, EqJet n x (fun y => GaussianMetricPullback.pullback g q y i j)
      (fun y => GaussianMetricPullback.pullback h q y i j) := by
  intro i j
  have hc (a b : I) :
      Match n x (fun y => d (axis a) q y b) (fun y => d (axis a) q y b) := by
    have h := ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : I => ℝ) b).analyticAt _).comp (analytic_d hq (axis a))
    exact ⟨h,h,fun _ _ => rfl⟩
  have hf (a b : I) :
      Match n x (fun y => g (q y) a b) (fun y => h (q y) a b) :=
    (show Match n (q x) (fun y => g y a b) (fun y => h y a b) from
      ⟨ha a b, hb a b, he a b⟩).precomp hq
  have hsum := Match.sum Finset.univ fun a => (hc i a).mul
    (Match.sum Finset.univ fun b => (hf a b).mul (hc j b))
  simpa only [GaussianMetricPullback.pullback, metricPairing_eq_dotProduct, dotProduct, Matrix.mulVec] using hsum.jets

section Transfer

open GaussianMetricPullback

/-- The entrywise pullback is the pullback of the whole bilinear pairing. -/
theorem pairing_pullback (g : (Coords I) → Mat I) (q : (Coords I) → (Coords I))
    (x : (Coords I)) (u v : (Coords I)) :
    metricPairing (pullback g q) x u v =
      metricPairing g (q x) (fderiv ℝ q x u) (fderiv ℝ q x v) := by
  have hs (z : (Coords I)) : ∑ i, z i • axis i = z := by
    ext i
    simp [axis, Pi.single_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
  have hentry (i j : I) :
      metricPairing (pullback g q) x (axis i) (axis j) = pullback g q x i j := by
    simp [metricPairing_eq_dotProduct, dotProduct, Matrix.mulVec, axis, Pi.single_apply, mul_ite]
  conv_lhs => rw [← hs u, ← hs v]
  conv_rhs => rw [← hs u, ← hs v]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    hentry, pullback, d]

/-- Locally pulling back by the chart and then its inverse restores the
original metric. -/
theorem pullback_inverse {g : (Coords I) → Mat I} {q ψ : (Coords I) → (Coords I)} {x : (Coords I)}
    (hψ : AnalyticAt ℝ ψ x) (hq : AnalyticAt ℝ q (ψ x)) (hi : q ∘ ψ =ᶠ[𝓝 x] id) :
    pullback (pullback g q) ψ =ᶠ[𝓝 x] g := by
  filter_upwards [hψ.eventually_analyticAt, hψ.continuousAt.tendsto.eventually hq.eventually_analyticAt,
    hi.fderiv (𝕜 := ℝ), hi] with y hy hqy hd he
  have heq : fderiv ℝ (q ∘ ψ) y = ContinuousLinearMap.id ℝ (Coords I) := by simpa using hd
  have hD : (fderiv ℝ q (ψ y)).comp (fderiv ℝ ψ y) = ContinuousLinearMap.id ℝ (Coords I) :=
    ((hqy.differentiableAt.hasFDerivAt.comp y hy.differentiableAt.hasFDerivAt).fderiv).symm.trans heq
  ext i j
  change metricPairing (pullback g q) (ψ y) (d (axis i) ψ y) (d (axis j) ψ y) = g y i j
  rw [pairing_pullback]
  change metricPairing g ((q ∘ ψ) y) (((fderiv ℝ q (ψ y)).comp (fderiv ℝ ψ y)) (axis i))
    (((fderiv ℝ q (ψ y)).comp (fderiv ℝ ψ y)) (axis j)) = _
  rw [hD, he]
  simp [metricPairing_eq_dotProduct, dotProduct, Matrix.mulVec, axis, Pi.single_apply, mul_ite]

/-- Match the evolved metric to the trial pullback, then use the same
analytic inverse for both. This gives equality of their metric jets
directly in the original coordinates. -/
theorem transfer_metric_jets {n : ℕ} {x : (Coords I)} {q ψ : (Coords I) → (Coords I)}
    {g H : (Coords I) → Mat I} (hψ : AnalyticAt ℝ ψ x)
    (hq : AnalyticAt ℝ q (ψ x)) (hi : q ∘ ψ =ᶠ[𝓝 x] id)
    (ha : ∀ i j, AnalyticAt ℝ (fun y => g y i j) x)
    (hb : ∀ i j, AnalyticAt ℝ (fun y => H y i j) (ψ x))
    (hm : ∀ i j, EqJet n (ψ x) (fun y => H y i j) (fun y => pullback g q y i j)) :
    ∀ i j, EqJet n x (fun y => pullback H ψ y i j) (fun y => g y i j) := by
  have hg : ∀ i j, AnalyticAt ℝ (fun y => g y i j) (q (ψ x)) := by
    have he := hi.self_of_nhds
    change q (ψ x) = x at he
    rw [he]
    exact ha
  have hh := pullback_match hψ hb (pullback_analytic hq hg) hm
  have he := pullback_inverse hψ hq (g := g) hi
  exact fun i j w hw => (hh i j w hw).trans
    (congr_jet axis w (he.mono fun y hy => congrFun (congrFun hy i) j)).self_of_nhds

/-- The pushed-forward metric agrees with the trial curvature and its
first covariant derivative at the point in the original coordinates. -/
theorem transfer_curvature_one_jet {x : (Coords I)} {q ψ : (Coords I) → (Coords I)}
    {g H : (Coords I) → Mat I} (hψ : AnalyticAt ℝ ψ x)
    (hq : AnalyticAt ℝ q (ψ x)) (hi : q ∘ ψ =ᶠ[𝓝 x] id)
    (hp : (g x).PosDef) (ha : ∀ i j, AnalyticAt ℝ (fun y => g y i j) x)
    (hb : ∀ i j, AnalyticAt ℝ (fun y => H y i j) (ψ x))
    (hm : ∀ i j, EqJet 3 (ψ x) (fun y => H y i j) (fun y => pullback g q y i j)) :
    (∀ i j, curvature (connection (pullback H ψ)) i j x = curvature (connection g) i j x) ∧
    (∀ m i j, covCurvature (connection (pullback H ψ)) m i j x = covCurvature (connection g) m i j x) := by
  have he := transfer_metric_jets hψ hq hi ha hb hm
  have hc : pullback H ψ x = g x := by ext i j; exact he i j [] (by simp)
  exact curvature_one_jet (hc.symm ▸ hp) hp (pullback_analytic hψ hb) ha he

/-- A matched four-jet transfers the second covariant derivative in the
same original chart. -/
theorem transfer_curvature_two_jet {x : (Coords I)} {q ψ : (Coords I) → (Coords I)}
    {g H : (Coords I) → Mat I} (hψ : AnalyticAt ℝ ψ x)
    (hq : AnalyticAt ℝ q (ψ x)) (hi : q ∘ ψ =ᶠ[𝓝 x] id)
    (hp : (g x).PosDef) (ha : ∀ i j, AnalyticAt ℝ (fun y => g y i j) x)
    (hb : ∀ i j, AnalyticAt ℝ (fun y => H y i j) (ψ x))
    (hm : ∀ i j, EqJet 4 (ψ x) (fun y => H y i j) (fun y => pullback g q y i j)) :
    ∀ l m i j, covSecond (connection (pullback H ψ)) l m i j x =
      covSecond (connection g) l m i j x := by
  have he := transfer_metric_jets hψ hq hi ha hb hm
  have hc : pullback H ψ x = g x := by ext i j; exact he i j [] (by simp)
  exact curvature_two_jet (hc.symm ▸ hp) hp (pullback_analytic hψ hb) ha he

/-- Once a covariant two-tensor is identified with its pullback in the
new chart, vanishing of its mixed jets transfers through the analytic
coordinate map. For the Einstein defect, the identification itself is
the Ricci pullback identity. -/
theorem pullback_tensor_vanishing {n : ℕ} {x : (Coords I)} {q : (Coords I) → (Coords I)}
    {E F : (Coords I) → Mat I} (hq : AnalyticAt ℝ q x)
    (ha : ∀ i j, AnalyticAt ℝ (fun y => E y i j) (q x))
    (he : ∀ i j, EqJet n (q x) (fun y => E y i j) (fun _ => 0))
    (hF : F =ᶠ[𝓝 x] pullback E q) :
    ∀ i j, EqJet n x (fun y => F y i j) (fun _ => 0) := by
  have hh := pullback_match (h := fun _ => 0) hq ha (fun _ _ => analyticAt_const) he
  have hz : pullback (fun _ => 0) q = 0 := by
    funext y
    ext i j
    simp [pullback, metricPairing_eq_dotProduct, Matrix.zero_mulVec, dotProduct]
  rw [hz] at hh
  exact fun i j w hw => (congr_jet axis w (hF.mono fun y hy => congrFun (congrFun hy i) j)).self_of_nhds.trans
    (hh i j w hw)

end Transfer
private theorem iterated_eq_of_jets {f g : Coords I → ℝ} {x : Coords I}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x)
    (hj : ∀ w : List I, jet axis w f x = jet axis w g x) (n : ℕ) :
    iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x := by
  induction n generalizing f g with
  | zero =>
    ext w
    simp only [iteratedFDeriv_zero_apply]
    exact hj []
  | succ n ih =>
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    apply (Pi.basisFun ℝ I).ext_multilinear
    intro v
    simp only [Pi.basisFun_apply]
    change (iteratedFDeriv ℝ (n+1) f x) (axis ∘ v) =
      (iteratedFDeriv ℝ (n+1) g x) (axis ∘ v)
    let L : (Coords I →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (axis (v (Fin.last n)))
    have h (F : Coords I → ℝ) (hF : AnalyticAt ℝ F x) :
        iteratedFDeriv ℝ n (d (axis (v (Fin.last n))) F) x =
        L.compContinuousMultilinearMap (iteratedFDeriv ℝ n (fderiv ℝ F) x) :=
      L.iteratedFDeriv_comp_left (hF.fderiv.contDiffAt (n := (n : WithTop ℕ∞))) le_rfl
    have he := ih (analytic_d hf (axis (v (Fin.last n)))) (analytic_d hg (axis (v (Fin.last n))))
      (fun w => hj (v (Fin.last n) :: w))
    rw [h f hf,h g hg] at he
    rw [iteratedFDeriv_succ_apply_right,iteratedFDeriv_succ_apply_right]
    exact congrFun (congrArg DFunLike.coe he) (Fin.init (axis ∘ v))

/-- Analytic functions with the same mixed coordinate jets at every
order agree as germs. -/
theorem germ_eq_of_all_jets {f g : Coords I → ℝ} {x : Coords I}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x)
    (hj : ∀ w : List I, jet axis w f x = jet axis w g x) : f =ᶠ[𝓝 x] g := by
  have hFull n := iterated_eq_of_jets hf hg hj n
  obtain ⟨a, ⟨r, ha⟩⟩ := hf
  obtain ⟨b, ⟨s, hb⟩⟩ := hg
  have he (n : ℕ) (z : Coords I) : a n (fun _ => z) = b n (fun _ => z) := by
    have hh := (ha.factorial_smul (y := z) n).trans
      ((congrFun (congrArg DFunLike.coe (hFull n)) (fun _ => z)).trans
        (hb.factorial_smul (y := z) n).symm)
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at hh
    have hz : (n.factorial : ℝ) • (a n (fun _ => z) - b n (fun _ => z)) = 0 := by
      rw [smul_sub,hh,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left
      (by exact_mod_cast Nat.factorial_ne_zero n))
  have hr : ∀ᶠ z in 𝓝 (0 : Coords I), f (x + z) = g (x + z) := by
    filter_upwards [ha.eventually_hasSum,hb.eventually_hasSum] with z hp hq
    simp_rw [he _ z] at hp
    exact hp.unique hq
  have ht : Tendsto (fun y : Coords I => y - x) (𝓝 x) (𝓝 0) := by
    have hc : ContinuousAt (fun y : Coords I => y - x) x := continuous_id.continuousAt.sub continuousAt_const
    simpa only [sub_self] using hc.tendsto
  exact (ht.eventually hr).mono fun y hy => by
    rwa [show x + (y - x) = y from by abel] at hy

end KKM.AnalyticCurvatureJets

#print axioms KKM.AnalyticCurvatureJets.curvature_one_jet
#print axioms KKM.AnalyticCurvatureJets.curvature_two_jet

#print axioms KKM.AnalyticCurvatureJets.pullback_match

#print axioms KKM.AnalyticCurvatureJets.transfer_curvature_one_jet
#print axioms KKM.AnalyticCurvatureJets.transfer_curvature_two_jet

#print axioms KKM.AnalyticCurvatureJets.pullback_tensor_vanishing
