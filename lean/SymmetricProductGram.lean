import SymmetricProductEndpoint
import SymmetricProductFlowDerivative
import Mathlib.Tactic.Module

open Set
open scoped Topology InnerProductSpace
noncomputable section
namespace KKM.SymmetricProductGram

open KKM.SymmetricProductFlow
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The endpoint pairing of two Jacobi fields. -/
def gram (w z : E) (B : E →L[ℝ] E) : ℝ :=
  ⟪endpoint B w, endpoint B z⟫_ℝ

theorem gram_differentiable (w z : E) : Differentiable ℝ (gram w z) := by
  have h (x : E) : Differentiable ℝ (fun B : E →L[ℝ] E => endpoint B x) :=
    (endpoint_differentiable.clm_apply (differentiable_const x))
  exact (h w).inner ℝ (h z)

/-- The endpoint depends only on the restriction of the operator to a
common invariant image. -/
theorem endpoint_eq_on_projection (B C P : E →L[ℝ] E)
    (hC : ∀ x, P (C x) = C (P x))
    (hBC : ∀ x, C (P x) = B (P x))
    (w : E) (hw : P w = w) :
    endpoint C w = endpoint B w := by
  have h : ∀ x, P (C x) = B (P x) := fun x => (hC x).trans (hBC x)
  have h₁ := endpoint_intertwine C C P hC w
  have h₂ := endpoint_intertwine C B P h w
  rw [hw] at h₁ h₂
  exact h₁.symm.trans h₂

set_option maxHeartbeats 2400000 in
/-- The Gram pairing has zero first variation in a direction whose
compressed tangent block vanishes. The reflection is supplied by the
orthogonal projection; no preservation of the normal block of the
variation is required. -/
theorem gram_derivative_zero
    (P S B D : E →L[ℝ] E)
    (hpp : ∀ x, P (P x) = P x)
    (hs : ∀ x, S x = P x + P x - x)
    (hiso : ∀ x y, ⟪S x,S y⟫_ℝ = ⟪x,y⟫_ℝ)
    (hb : ∀ x, P (B x) = B (P x))
    (hd : ∀ x, P (D (P x)) = 0)
    (w z : E) (hw : P w = w) (hz : P z = z) :
    HasDerivAt (fun t : ℝ => gram w z (B + t • D)) 0 0 := by
  let N := (ContinuousLinearMap.id ℝ E) - P
  let Dn := N.comp (D.comp N)
  let Do := D - Dn
  have hpn (x : E) : P (N x) = 0 := by simp [N,map_sub,hpp]
  have hnp (x : E) : N (P x) = 0 := by simp [N,hpp]
  have hpdn (x : E) : P (Dn x) = 0 := hpn _
  have hdnp (x : E) : Dn (P x) = 0 := by simp [Dn,hnp]
  have hsp (x : E) : S (P x) = P x := by rw [hs,hpp]; abel
  have hps (x : E) : P (S x) = P x := by rw [hs,map_sub,map_add,hpp]; abel
  have hsb (x : E) : S (B x) = B (S x) := by rw [hs,hs,map_sub,map_add,hb]
  have hdo (x : E) : S (Do x) = -(Do (S x)) := by
    simp only [Do,Dn,N,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply,map_sub,map_add,map_zero,smul_zero,neg_zero,zero_add,hs,hpp,hd]
    abel
  have hwn : S w = w := by rw [← hw, hsp]
  have hzn : S z = z := by rw [← hz, hsp]
  have hnconst (t : ℝ) : gram w z (B + t • Dn) = gram w z B := by
    have hc (x : E) : P ((B + t • Dn) x) = (B + t • Dn) (P x) := by
      simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
        map_add,map_smul,hpdn,hdnp,smul_zero,add_zero,hb]
    have he (x : E) : (B + t • Dn) (P x) = B (P x) := by
      simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,hdnp,
        smul_zero,add_zero]
    unfold gram
    rw [endpoint_eq_on_projection B _ P hc he w hw,
      endpoint_eq_on_projection B _ P hc he z hz]
  have heven (t : ℝ) : gram w z (B + t • Do) = gram w z (B + (-t) • Do) := by
    have hc (x : E) : S ((B + t • Do) x) = (B + (-t) • Do) (S x) := by
      simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
        map_add,map_smul,hsb,hdo,neg_smul,smul_neg,ContinuousLinearMap.neg_apply,ContinuousLinearMap.smul_apply]
    have he (x : E) (hx : S x = x) :
        S (endpoint (B + t • Do) x) = endpoint (B + (-t) • Do) x := by
      simpa only [hx] using endpoint_intertwine _ _ S hc x
    unfold gram
    rw [← he w hwn, ← he z hzn, hiso]
  have hdiff (X : E →L[ℝ] E) :
      HasDerivAt (fun t : ℝ => gram w z (B + t • X))
        ((fderiv ℝ (gram w z) B) X) 0 := by
    have hx : HasDerivAt (fun t : ℝ => B + t • X) X 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const X).const_add B
    have hf : HasFDerivAt (gram w z) (fderiv ℝ (gram w z) B) (B + (0:ℝ) • X) := by
      simpa using (gram_differentiable w z B).hasFDerivAt
    exact hf.comp_hasDerivAt 0 hx
  have hn : (fderiv ℝ (gram w z) B) Dn = 0 := by
    have h := hdiff Dn
    have he : (fun t : ℝ => gram w z (B + t • Dn)) = fun _ => gram w z B := funext hnconst
    rw [he] at h
    exact h.unique (hasDerivAt_const (0:ℝ) (gram w z B))
  have ho : (fderiv ℝ (gram w z) B) Do = 0 := by
    have h := (hdiff Do).comp_of_eq 0 (hasDerivAt_neg (0:ℝ)) (by simp)
    have he : (fun t : ℝ => gram w z (B + (-t) • Do)) =
        fun t => gram w z (B + t • Do) := funext fun t => (heven t).symm
    have h' : HasDerivAt (fun t : ℝ => gram w z (B + t • Do))
        (- ((fderiv ℝ (gram w z) B) Do)) 0 := by
      simpa only [Function.comp_def,he,smul_eq_mul,mul_neg,mul_one] using h
    have hh := (hdiff Do).unique h'
    linarith
  have he : D = Do + Dn := by dsimp [Do]; abel
  have hh : (fderiv ℝ (gram w z) B) D = 0 := by rw [he,map_add,ho,hn,add_zero]
  simpa only [hh] using hdiff D

#print axioms gram_differentiable
#print axioms endpoint_eq_on_projection
#print axioms gram_derivative_zero
end KKM.SymmetricProductGram
