import ShortChordJacobiSecond

/-! Scalar realization of the second covariant Jacobi contraction. -/

open Filter Set
open scoped Topology

namespace KKM.ShortChordJacobiJet

open GaussLemma
open CovariantJacobi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Phase" => E × (E × E)
local notation "PairPhase" => Phase × E

/-- Pair a vector-valued phase field with a moving normal. -/
def pairedField (m : MetricConnection E) (A : Phase → E) (z : PairPhase) : ℝ :=
  m.g z.1.1 z.2 (A z.1)

def pairedVelocity (m : MetricConnection E) (z : PairPhase) : PairPhase :=
  (parallelJet m.Γ z.1, -(m.Γ z.1.1 z.1.2.1 z.2))

noncomputable def pairedDerivative (m : MetricConnection E) (A : PairPhase → ℝ) (z : PairPhase) : ℝ :=
  fderiv ℝ A z (pairedVelocity m z)

private theorem hasDerivAt_affine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x v : F) : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x

theorem pairedField_derivative (m : MetricConnection E) {A : Phase → E} {z : PairPhase}
    (hx : z.1.1 ∈ m.domain) (hA : DifferentiableAt ℝ A z.1) :
    pairedDerivative m (pairedField m A) z = pairedField m (parallelDerivative m.Γ A) z := by
  let F := pairedField m A
  let V := pairedVelocity m z
  have hdG := m.deriv z.1.1 hx
  have hF : DifferentiableAt ℝ F z :=
    (((hdG.differentiableAt.comp z
      (differentiableAt_fst.comp z differentiableAt_fst)).clm_apply differentiableAt_snd).clm_apply
        (hA.comp z differentiableAt_fst))
  have ha := hasDerivAt_affine z V
  have hf := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 ha (by simp)
  let W (s : ℝ) := z + s • V
  have hx' : HasDerivAt (fun s => (W s).1.1) z.1.2.1 0 := ha.fst.fst
  have hn : HasDerivAt (fun s => (W s).2) (-(m.Γ z.1.1 z.1.2.1 z.2)) 0 := ha.snd
  have hp := hA.hasFDerivAt.comp_hasDerivAt_of_eq 0 ha.fst (by simp)
  have h := m.pairing_deriv (S := univ) hx'.hasDerivWithinAt
    (show (W 0).1.1 ∈ m.domain by simpa [W] using hx) hn.hasDerivWithinAt hp.hasDerivWithinAt
  have h := hf.unique (h.hasDerivAt univ_mem)
  simpa only [pairedDerivative, pairedField, parallelDerivative, Function.comp_apply, W, V,
    zero_smul, add_zero, pairedVelocity, parallelJet, neg_add_cancel, ContinuousLinearMap.zero_apply,
    map_zero, ContinuousLinearMap.add_apply, add_comm, add_neg_cancel, zero_add] using h

theorem pairedField_second (m : MetricConnection E) {x u w n : E}
    (hx : m.domain ∈ 𝓝 x) (hΓ : ContDiffAt ℝ 3 m.Γ x) :
    pairedDerivative m (pairedDerivative m (pairedField m (jacobi m.Γ))) ((x,u,w),n) =
      m.g x n (jacobiSecond m.Γ x u w) := by
  let z : PairPhase := ((x,u,w),n)
  let J := jacobi m.Γ
  have hJ : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ J y.1 :=
    (continuous_fst.fst.continuousAt (x := z)).eventually (hΓ.eventually (by norm_num)) |>.mono
      (fun y hy => (jacobi_contDiffAt_two hy).differentiableAt (by norm_num))
  have hi : ∀ᶠ y in 𝓝 z, y.1.1 ∈ m.domain :=
    (continuous_fst.fst.continuousAt (x := z)).eventually hx
  have he : pairedDerivative m (pairedField m J) =ᶠ[𝓝 z] pairedField m (parallelDerivative m.Γ J) :=
    (hi.and hJ).mono fun _ h => pairedField_derivative m h.1 h.2
  have hh : ContDiffAt ℝ 1 (parallelDerivative m.Γ J) z.1 := by
    apply parallelDerivative_contDiffAt (hΓ.of_le (by decide))
    rw [show (1 + 1 : WithTop ℕ∞) = 2 by decide]
    exact jacobi_contDiffAt_two hΓ
  change pairedDerivative m (pairedDerivative m (pairedField m J)) z = _
  rw [pairedDerivative, he.fderiv_eq, ← pairedDerivative,
    pairedField_derivative m (mem_of_mem_nhds hx) (hh.differentiableAt le_rfl)]
  rfl

/-- In a frame with vanishing symbols, a second covariant scalar derivative
is a raw derivative along the position line minus the first connection
derivatives applied to the three vector slots. -/
theorem pairedSecond_at_rest (m : MetricConnection E) {u w n : E}
    (hz : m.Γ 0 = 0) (hΓ₁ : ContDiffAt ℝ 1 m.Γ (0 : E)) {A : PairPhase → ℝ} (hA : ContDiffAt ℝ 2 A ((0,u,w),n)) :
    pairedDerivative m (pairedDerivative m A) ((0,u,w),n) =
      deriv (deriv fun t : ℝ => A ((t • u,u,w),n)) 0 -
        fderiv ℝ A ((0,u,w),n)
          ((0, (fderiv ℝ m.Γ 0 u u u), (fderiv ℝ m.Γ 0 u u w)), fderiv ℝ m.Γ 0 u u n) := by
  let z : PairPhase := ((0,u,w),n)
  let v : PairPhase := ((u,0,0),0)
  let γ (t : ℝ) : PairPhase := ((t • u,u,w),n)
  let B (t : ℝ) : PairPhase :=
    ((0, m.Γ (t • u) u u, m.Γ (t • u) u w), m.Γ (t • u) u n)
  have hγ (t : ℝ) : HasDerivAt γ v t := by
    have hEq : γ = fun s => z + s • v := by
      funext s
      simp [γ,z,v]
    rw [hEq]
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add z
  have hγ0 : γ 0 = z := by simp [γ,z]
  have hvel : pairedVelocity m z = v := by
    simp [pairedVelocity, parallelJet, z, v, hz]
  have hB0 : B 0 = 0 := by simp [B,hz]
  have hB : HasDerivAt B ((0, fderiv ℝ m.Γ 0 u u u, fderiv ℝ m.Γ 0 u u w),
      fderiv ℝ m.Γ 0 u u n) 0 := by
    have hd : HasDerivAt (fun t : ℝ => t • u) u 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const u)
    have hΓ' := DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (E := E) (F := E →L[ℝ] E →L[ℝ] E)
      (hΓ₁.differentiableAt le_rfl)
    have hF := hΓ'.comp_hasDerivAt_of_eq 0 hd (by simp)
    have hC := hF.clm_apply (hasDerivAt_const (0 : ℝ) u)
    have hC' (q : E) : HasDerivAt (fun t : ℝ => m.Γ (t • u) u q) (fderiv ℝ m.Γ 0 u u q) 0 := by
      simpa only [Function.comp_apply, map_zero, add_zero, ContinuousLinearMap.zero_apply]
        using hC.clm_apply (hasDerivAt_const (0 : ℝ) q)
    exact ((hasDerivAt_const (0 : ℝ) (0 : E)).prodMk ((hC' u).prodMk (hC' w))).prodMk (hC' n)
  have hOp : pairedDerivative m A ∘ γ =
      fun t => fderiv ℝ A (γ t) v - fderiv ℝ A (γ t) (B t) := by
    funext t
    simp only [Function.comp_apply, pairedDerivative, pairedVelocity, parallelJet, γ, B, v]
    rw [← map_sub]
    congr 1
    simp
  have hp : HasDerivAt (fun t => fderiv ℝ A (γ t) (B t))
      (fderiv ℝ A z ((0, fderiv ℝ m.Γ 0 u u u, fderiv ℝ m.Γ 0 u u w),
        fderiv ℝ m.Γ 0 u u n)) 0 := by
    have hD : DifferentiableAt ℝ (fderiv ℝ A) z :=
      (hA.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
    have hF := hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hγ 0) hγ0.symm
    simpa only [Function.comp_apply, hγ0, hB0, map_zero, zero_add] using hF.clm_apply hB
  have hraw : (deriv (A ∘ γ)) =ᶠ[𝓝 (0 : ℝ)] fun t => fderiv ℝ A (γ t) v := by
    have hAn := hA.eventually (by norm_num)
    filter_upwards [(hγ 0).continuousAt.tendsto.eventually (by simpa only [hγ0] using hAn)] with t ht
    exact (ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hγ t) |>.deriv
  have hDiff : DifferentiableAt ℝ (fun t => fderiv ℝ A (γ t) v) 0 := by
    have hD : DifferentiableAt ℝ (fderiv ℝ A) z :=
      (hA.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
    have hF := hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hγ 0) hγ0.symm
    exact (hF.clm_apply (hasDerivAt_const 0 v)).differentiableAt
  have hO : DifferentiableAt ℝ (pairedDerivative m A) z := by
    have hF : ContDiffAt ℝ 1 (fderiv ℝ A) z := hA.fderiv_right (m := 1) (by norm_num)
    have hx : ContDiffAt ℝ 1 (fun q : PairPhase => q.1.1) z :=
      contDiffAt_fst.comp z contDiffAt_fst
    have hu : ContDiffAt ℝ 1 (fun q : PairPhase => q.1.2.1) z :=
      contDiffAt_fst.comp z (contDiffAt_snd.comp z contDiffAt_fst)
    have hw : ContDiffAt ℝ 1 (fun q : PairPhase => q.1.2.2) z :=
      contDiffAt_snd.comp z (contDiffAt_snd.comp z contDiffAt_fst)
    have hn : ContDiffAt ℝ 1 (fun q : PairPhase => q.2) z := contDiffAt_snd
    have hGu := (hΓ₁.comp z hx).clm_apply hu
    have hQ : ContDiffAt ℝ 1 (pairedVelocity m) z :=
      (hu.prodMk ((hGu.clm_apply hu).neg.prodMk (hGu.clm_apply hw).neg)).prodMk
        (hGu.clm_apply hn).neg
    exact (hF.clm_apply hQ).differentiableAt le_rfl
  have hChain := hO.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hγ 0) hγ0.symm
  change fderiv ℝ (pairedDerivative m A) z (pairedVelocity m z) = _
  rw [hvel, ← hChain.deriv, hOp, deriv_sub hDiff hp.differentiableAt, ← hraw.deriv_eq, hp.deriv]
  rfl

end KKM.ShortChordJacobiJet
