import CubicHullCurvatureOverlap
import SmoothVariationalFlow

/-! Curvature and the exterior second Bianchi identity for a connection
on a trivial vector bundle. The fiber may have a different dimension. -/

open Filter Set Metric
open scoped Topology ContDiff NNReal

set_option maxSynthPendingDepth 4

namespace KKM.FlatBundleConnection

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Connection (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  E → E →L[ℝ] F →L[ℝ] F

private abbrev d {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (a : E) (f : E → G) (x : E) : G := fderiv ℝ f x a

/-- Exterior derivative of the connection one-form plus its commutator. -/
def curvature (A : Connection E F) (x a b : E) : F →L[ℝ] F :=
  d a (fun y => A y b) x - d b (fun y => A y a) x +
    (A x a).comp (A x b) - (A x b).comp (A x a)

theorem curvature_swap (A : Connection E F) (x a b : E) :
    curvature A x a b = -curvature A x b a := by
  unfold curvature
  abel

theorem curvature_eq {A : Connection E F} {x : E}
    (h : DifferentiableAt ℝ A x) (a b : E) :
    curvature A x a b = fderiv ℝ A x a b - fderiv ℝ A x b a +
      (A x a).comp (A x b) - (A x b).comp (A x a) := by
  have he (u v : E) : d u (fun y => A y v) x = fderiv ℝ A x u v := by
    unfold d
    rw [fderiv_clm_apply h (differentiableAt_const v)]
    simp
  simp only [curvature,he]

theorem curvature_smul {A : Connection E F} {x : E}
    (h : DifferentiableAt ℝ A x) (a b : E) (k : ℝ) :
    curvature A x a (k • b) = k • curvature A x a b := by
  rw [curvature_eq h,curvature_eq h]
  simp only [map_smul, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_smulₛₗ, ContinuousLinearMap.smul_comp, RingHom.id_apply,
    smul_add, smul_sub]

theorem curvature_differentiable {A : Connection E F} {x : E}
    (hA : ContDiffAt ℝ 2 A x) (a b : E) :
    DifferentiableAt ℝ (fun y => curvature A y a b) x := by
  have h₁ := hA.differentiableAt (by norm_num)
  have h₂ := ((hA.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  have hd (u v : E) : DifferentiableAt ℝ (fun y => fderiv ℝ A y u v) x :=
    (h₂.clm_apply (differentiableAt_const u)).clm_apply (differentiableAt_const v)
  have hc (u v : E) : DifferentiableAt ℝ (fun y => (A y u).comp (A y v)) x :=
    (h₁.clm_apply (differentiableAt_const u)).clm_comp (h₁.clm_apply (differentiableAt_const v))
  apply (((hd a b).sub (hd b a)).add (hc a b) |>.sub (hc b a)).congr_of_eventuallyEq
  filter_upwards [hA.eventually (by norm_num)] with y hy
  exact curvature_eq (hy.differentiableAt (by norm_num)) a b


/-- The covariant derivative in the endomorphism bundle. The cyclic
identity uses constant base directions and needs no torsion hypothesis. -/
def curvatureDerivative (A : Connection E F) (x a b c : E) : F →L[ℝ] F :=
  d a (fun y => curvature A y b c) x +
    (A x a).comp (curvature A x b c) - (curvature A x b c).comp (A x a)

private theorem d_swap {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} {x : E} (hf : ContDiffAt ℝ 2 f x) (a b : E) :
    d a (d b f) x = d b (d a f) x := by
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h (u v : E) : d u (d v f) x = fderiv ℝ (fderiv ℝ f) x u v := by
    unfold d
    rw [fderiv_clm_apply hD (differentiableAt_const v)]
    simp
  rw [h,h]
  exact (hf.isSymmSndFDerivAt (by simp)).eq a b

theorem exterior_bianchi {A : Connection E F} {x : E}
    (hA : ContDiffAt ℝ 2 A x) (a b c : E) :
    curvatureDerivative A x a b c + curvatureDerivative A x b c a +
      curvatureDerivative A x c a b = 0 := by
  have h₂ (u : E) : ContDiffAt ℝ 2 (fun y => A y u) x :=
    hA.clm_apply contDiffAt_const
  have h₁ (u : E) : DifferentiableAt ℝ (fun y => A y u) x :=
    (h₂ u).differentiableAt (by norm_num)
  have hd (u v : E) : DifferentiableAt ℝ (d u (fun y => A y v)) x := by
    unfold d
    exact (((h₂ v).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).clm_apply (differentiableAt_const u)
  have hc (u v : E) : DifferentiableAt ℝ (fun y => (A y u).comp (A y v)) x :=
    (h₁ u).clm_comp (h₁ v)
  have h (u v w : E) : d u (fun y => curvature A y v w) x =
      d u (d v (fun y => A y w)) x - d u (d w (fun y => A y v)) x +
      ((A x v).comp (d u (fun y => A y w) x) +
        (d u (fun y => A y v) x).comp (A x w)) -
      ((A x w).comp (d u (fun y => A y v) x) +
        (d u (fun y => A y w) x).comp (A x v)) := by
    unfold curvature d
    rw [fderiv_sub (((hd v w).sub (hd w v)).add (hc v w)) (hc w v),
      fderiv_add ((hd v w).sub (hd w v)) (hc v w), fderiv_sub (hd v w) (hd w v),
      fderiv_clm_comp (h₁ v) (h₁ w), fderiv_clm_comp (h₁ w) (h₁ v)]
    rfl
  unfold curvatureDerivative
  rw [h a b c,h b c a,h c a b,d_swap (h₂ c) a b,d_swap (h₂ b) a c,d_swap (h₂ a) b c]
  unfold curvature
  simp only [← ContinuousLinearMap.mul_def]
  noncomm_ring

set_option maxHeartbeats 1200000 in
/-- For flat coefficients, differentiation of radial transport in its
endpoint parameter gives exactly the connection equation. K is the
variation of the transport under the base variation t • w. -/
theorem radial_variation_eq {A : Connection E F} {x : ℝ → E} {v w : E}
    {H K : ℝ → F →L[ℝ] F} {T : ℝ}
    (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x v (Icc 0 T) t)
    (hA : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ A (x t))
    (hflat : ∀ t ∈ Icc 0 T, curvature A (x t) (t • w) v = 0)
    (hH : ∀ t ∈ Icc 0 T, HasDerivWithinAt H ((H t).comp (A (x t) v)) (Icc 0 T) t)
    (hK₀ : K 0 = 0)
    (hK : ∀ t ∈ Icc 0 T, HasDerivWithinAt K
      ((K t).comp (A (x t) v) +
        (H t).comp (fderiv ℝ A (x t) (t • w) v + A (x t) w)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, K t = (H t).comp (A (x t) (t • w)) := by
  let B (t : ℝ) := K t - (H t).comp (A (x t) (t • w))
  have hB₀ : B 0 = 0 := by simp [B,hK₀]
  have hB (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt B ((B t).comp (A (x t) v)) (Icc 0 T) t := by
    have hC : HasDerivWithinAt (fun s => A (x s) (s • w))
        (fderiv ℝ A (x t) v (t • w) + A (x t) w) (Icc 0 T) t := by
      have hh := ((hA t ht).hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)).clm_apply
        (((hasDerivAt_id t).smul_const w).hasDerivWithinAt (s := Icc 0 T))
      simpa only [id_eq,one_smul,Function.comp_apply] using hh
    have hh' := (hH t ht).clm_comp hC
    have hf := hflat t ht
    rw [curvature_eq (hA t ht)] at hf
    have he : (K t).comp (A (x t) v) +
        (H t).comp (fderiv ℝ A (x t) (t • w) v + A (x t) w) -
        (((H t).comp (A (x t) v)).comp (A (x t) (t • w)) +
          (H t).comp (fderiv ℝ A (x t) v (t • w) + A (x t) w)) =
        (B t).comp (A (x t) v) := by
      have hz : (H t).comp
          (fderiv ℝ A (x t) (t • w) v - fderiv ℝ A (x t) v (t • w) +
            (A (x t) (t • w)).comp (A (x t) v) - (A (x t) v).comp (A (x t) (t • w))) = 0 := by
        rw [hf, ContinuousLinearMap.comp_zero]
      rw [← sub_eq_zero]
      convert hz using 1
      simp only [B,ContinuousLinearMap.comp_sub,ContinuousLinearMap.sub_comp,
        ContinuousLinearMap.comp_add,ContinuousLinearMap.comp_assoc]
      abel
    exact he ▸ (hK t ht).sub hh'
  have hcont : ContinuousOn (fun t => A (x t) v) (Icc 0 T) := by
    intro t ht
    exact (ContinuousLinearMap.apply ℝ (F →L[ℝ] F) v).continuous.continuousAt.comp_continuousWithinAt
      ((hA t ht).continuousAt.comp_continuousWithinAt (hx t ht).continuousWithinAt)
  obtain ⟨L,hL⟩ := ((isCompact_Icc.image_of_continuousOn hcont).isBounded).exists_norm_le
  let M : ℝ≥0 := ⟨max L 0, le_max_right _ _⟩
  have hLip (t : ℝ) (ht : t ∈ Ico 0 T) :
      LipschitzOnWith M (fun S : F →L[ℝ] F => S.comp (A (x t) v)) univ := by
    apply LipschitzOnWith.of_dist_le_mul
    intro P _ Q _
    rw [dist_eq_norm, ← ContinuousLinearMap.sub_comp, dist_eq_norm]
    exact ((P-Q).opNorm_comp_le (A (x t) v)).trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((hL _ ⟨t,Ico_subset_Icc_self ht,rfl⟩).trans
        (le_max_left _ _)) (norm_nonneg _))
  have he := ODE_solution_unique_of_mem_Icc_right
    (v := fun t (S : F →L[ℝ] F) => S.comp (A (x t) v)) (s := fun _ => univ) hLip
    (fun t ht => (hB t ht).continuousWithinAt)
    (fun t ht => (hB t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun _ _ => mem_univ _)
    (continuousOn_const (c := (0 : F →L[ℝ] F)))
    (fun _ _ => by simpa using hasDerivWithinAt_const _ _ (0 : F →L[ℝ] F))
    (fun _ _ => mem_univ _)
    hB₀
  intro t ht
  exact sub_eq_zero.mp (he ht)

end
end KKM.FlatBundleConnection

#print axioms KKM.FlatBundleConnection.radial_variation_eq
