import EinsteinKahlerAxis

/-! Construct the metric connection used in the conformal Kähler chart. -/

open Filter ContinuousLinearMap
open scoped Topology Matrix BigOperators

namespace KKM.EinsteinConformalMetric

open GaussLemma WeylJacobiCompression EinsteinKahlerAxis EinsteinRepeatedJacobi GibbonsHawkingFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def correctionMap (B : Pairing E) (df : E →L[ℝ] ℝ) (G : E) :
    E →L[ℝ] E →L[ℝ] E :=
  (df.smulRight (ContinuousLinearMap.id ℝ E)) +
    smulRightL ℝ E E df - ((smulRightL ℝ E E).flip G).comp B

private theorem correctionMap_apply (B : Pairing E) (df : E →L[ℝ] ℝ) (G X Y : E) :
    correctionMap B df G X Y = conformalCorrection B df G X Y := rfl

/-- The actual torsion-free metric connection for the conformally
rescaled pairing on the open subset where the derivative data hold. -/
noncomputable def rescale (m : MetricConnection E) (S : Set E) (hS : S ⊆ m.domain)
    (f : E → ℝ) (G : E → E) (hf : ∀ x ∈ S, DifferentiableAt ℝ f x)
    (hG : ∀ x ∈ S, ∀ Y, m.g x (G x) Y = fderiv ℝ f x Y) : MetricConnection E where
  domain := S
  g x := Real.exp (2 * f x) • m.g x
  Γ x := m.Γ x + correctionMap (m.g x) (fderiv ℝ f x) (G x)
  dg x := Real.exp (2 * f x) • m.dg x +
    ((Real.exp (2 * f x)) • ((2 : ℝ) • fderiv ℝ f x)).smulRight (m.g x)
  deriv := by
    intro x hx
    have he : HasFDerivAt (fun y => Real.exp (2 * f y))
        (Real.exp (2 * f x) • ((2 : ℝ) • fderiv ℝ f x)) x :=
      ((hf x hx).hasFDerivAt.const_mul (2 : ℝ)).exp
    exact HasFDerivAt.smul (F := Pairing E) he (m.deriv x (hS hx))
  symmetric := by
    intro x hx u v
    simpa only [smul_apply,smul_eq_mul] using congrArg
      (fun a : ℝ => Real.exp (2 * f x) * a) (m.symmetric x (hS hx) u v)
  torsion_free := by
    intro x hx u v
    simp only [add_apply,correctionMap_apply,conformalCorrection]
    rw [m.torsion_free x (hS hx),m.symmetric x (hS hx) u v,add_comm (fderiv ℝ f x u • v)]
  compatible := by
    intro x hx u v w
    simp only [add_apply,smulRight_apply,smul_apply,correctionMap_apply,map_add,smul_eq_mul,
      m.compatible x (hS hx)]
    have h :
        m.g x (conformalCorrection (m.g x) (fderiv ℝ f x) (G x) u v) w +
          m.g x v (conformalCorrection (m.g x) (fderiv ℝ f x) (G x) u w) =
          (2 * fderiv ℝ f x u) * m.g x v w := by
      simp only [conformalCorrection,map_add,map_sub,map_smul,add_apply,sub_apply,
        smul_apply,smul_eq_mul]
      rw [hG x hx w, m.symmetric x (hS hx) v (G x), hG x hx v,
        m.symmetric x (hS hx) v u]
      ring
    linear_combination -Real.exp (2 * f x) * h

theorem rescale_connection (m : MetricConnection E) (S : Set E) (hS : S ⊆ m.domain)
    (f : E → ℝ) (G : E → E) (hf : ∀ x ∈ S, DifferentiableAt ℝ f x)
    (hG : ∀ x ∈ S, ∀ Y, m.g x (G x) Y = fderiv ℝ f x Y) (x X Y : E) :
    (rescale m S hS f G hf hG).Γ x X Y =
      m.Γ x X Y + conformalCorrection (m.g x) (fderiv ℝ f x) (G x) X Y := rfl

/-- Raise the simple normalized Weyl eigenform as a chart endomorphism. -/
noncomputable def metricAxisMap (B : Pairing E) (e : I4 → E) (n : I3 → ℝ) :
    E →L[ℝ] E :=
  ∑ b, ∑ a, ∑ k, (n k * selfDualCoeff k a b) • (B (e a)).smulRight (e b)

theorem metricAxisMap_form (B : Pairing E) (e : I4 → E) (n : I3 → ℝ)
    (ho : ∀ i j, B (e i) (e j) = if i = j then 1 else 0) (i j : I4) :
    B (metricAxisMap B e n (e i)) (e j) = ∑ k, n k * selfDualCoeff k i j := by
  simp only [metricAxisMap,sum_apply,smul_apply,smulRight_apply,map_sum,map_smul,smul_eq_mul]
  simp_rw [ho]
  simp [mul_ite,ite_mul]

theorem metricAxisMap_differentiable {B : E → Pairing E} {e : E → I4 → E} {n : E → I3 → ℝ}
    {x : E} (hB : DifferentiableAt ℝ B x)
    (he : ∀ i, DifferentiableAt ℝ (fun y => e y i) x)
    (hn : ∀ i, DifferentiableAt ℝ (fun y => n y i) x) :
    DifferentiableAt ℝ (fun y => metricAxisMap (B y) (e y) (n y)) x := by
  unfold metricAxisMap
  apply DifferentiableAt.sum
  intro b _
  apply DifferentiableAt.sum
  intro a _
  have hs : DifferentiableAt ℝ
      (fun p : (E →L[ℝ] ℝ) × E => p.1.smulRight p.2) (B x (e x a), e x b) :=
    isBoundedBilinearMap_smulRight.differentiableAt _
  have hsmul : DifferentiableAt ℝ (fun y => (B y (e y a)).smulRight (e y b)) x := by
    exact hs.comp x ((hB.clm_apply (he a)).prodMk (he b))
  exact DifferentiableAt.sum fun k _ => ((hn k).mul_const _).smul hsmul

theorem metricAxisMap_geometry (B : Pairing E) (e : I4 → E) (n : I3 → ℝ)
    (he : MetricFrame B e) (hs : ∀ v w, B v w = B w v)
    (ho : ∀ i j, B (e i) (e j) = if i = j then 1 else 0) (hn : n ⬝ᵥ n = 1) :
    (∀ v, metricAxisMap B e n (metricAxisMap B e n v) = -v) ∧
    ∀ v w, B (metricAxisMap B e n v) (metricAxisMap B e n w) = B v w := by
  let I := metricAxisMap B e n
  have hI (v : E) : I v = metricAxis B e n v :=
    axis_of_normalized_weyl_form B e he hs I n (metricAxisMap_form B e n ho) v
  refine ⟨fun v => by rw [hI,hI,metricAxis_square B e he ho n hn],?_⟩
  have hQ (v : E) : B (I v) (I v) = B v v := by
    have hpair (u w : E) : coordinates B e u ⬝ᵥ coordinates B e w = B u w := by
      have h := congrArg (fun z => B z w) (he.expand u)
      simpa only [coordinates,dotProduct,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul] using h
    have hcoord : coordinates B e (I v) = axis n (coordinates B e v) := by
      rw [hI,metricAxis]
      funext j
      simp only [coordinates,map_sum,map_smul,smul_eq_mul,ho,mul_ite,mul_one,mul_zero,
        Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [← hpair (I v),hcoord,axis_norm,hn,one_mul,hpair]
  intro v w
  have h := hQ (v + w)
  simp only [map_add,add_apply,hs w v,hs (I w) (I v)] at h
  linarith only [h,hQ v,hQ w]

/-- The metric gradient represented in the orthonormal frame. -/
noncomputable def frameGradient (e : I4 → E) (df : E →L[ℝ] ℝ) : E :=
  ∑ i, df (e i) • e i

theorem pairing_frameGradient (e : I4 → E) (he : MetricFrame B e)
    (df : E →L[ℝ] ℝ) (v : E) : B (frameGradient e df) v = df v := by
  have h := congrArg df (he.expand v)
  simp only [frameGradient,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul] at h ⊢
  rw [← h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Differentiating a raised form against a frame parallel to first order
gives the genuine covariant endomorphism derivative in that frame. -/
theorem hasDerivAt_end_pair_parallel (m : MetricConnection E)
    {q u v : ℝ → E} {x X : E} {I : E → E →L[ℝ] E}
    (hq : HasDerivAt q X 0) (hq₀ : q 0 = x) (hx : x ∈ m.domain)
    (hI : DifferentiableAt ℝ I x)
    (hu : HasDerivAt u (-m.Γ x X (u 0)) 0)
    (hv : HasDerivAt v (-m.Γ x X (v 0)) 0) :
    HasDerivAt (fun t => m.g (q t) (I (q t) (u t)) (v t))
      (m.g x (covariantEnd m.Γ I x X (u 0)) (v 0)) 0 := by
  subst x
  have hm : HasDerivAt (fun s => m.g (q s)) (m.dg (q 0) X) 0 :=
    HasFDerivAt.comp_hasDerivAt (E := Pairing E) (F := E) 0 (m.deriv (q 0) hx) hq
  have hii : HasDerivAt (fun s => I (q s)) (fderiv ℝ I (q 0) X) 0 :=
    hI.hasFDerivAt.comp_hasDerivAt 0 hq
  have hc := (hm.clm_apply (hii.clm_apply hu)).clm_apply hv
  refine hc.congr_deriv ?_
  simp only [add_apply,map_add,map_sub,map_neg,m.compatible _ hx,covariantEnd,neg_apply,sub_apply]
  ring

end KKM.EinsteinConformalMetric

#print axioms KKM.EinsteinConformalMetric.rescale
