import KerrRationalCertificate

/-! The chiral identities throughout the local Kerr exterior. -/

open Filter
open scoped BigOperators Matrix Topology

namespace KKM.Kerr

open Certificate CoordinateMetricJet CoordinateRicci Expr

set_option maxRecDepth 8192 in
private theorem curvatureCertificate :
    ∀ a b c d, same (curvatureExpr a b c d) (chiralExpr a b c d) = true := by
  native_decide

private theorem conformalCertificate :
    ∀ s m k l, same (covJExpr s m k l) (conformalJExpr s m k l) = true := by
  native_decide

/-- Chiral curvature of the actual Kerr metric on the whole chart domain. -/
theorem local_curvature {q : X} (hq : Domain q) (a b c d : I) :
    component metric a b c d q = eval q (chiralExpr a b c d) :=
  (curvature_eq hq.1 a b c d).trans (same_sound hq (curvatureCertificate a b c d))

theorem good_z (q : X) (s : Bool) : definedAt q (zExpr s) := by
  have hr : definedAt q radius := trivial
  have ha : definedAt q spin := trivial
  have hx : definedAt q latitude := trivial
  cases s
  · exact definedAt_add hr (definedAt_mul ha hx)
  · exact definedAt_sub hr (definedAt_mul ha hx)

theorem domain_near {q : X} (hq : Domain q) : ∀ᶠ y in 𝓝 q, Domain y := by
  have hp := (smooth (n := 0) (good_z q true)).continuousAt.eventually_ne hq.2.1
  have hm := (smooth (n := 0) (good_z q false)).continuousAt.eventually_ne hq.2.2
  exact (exterior_near hq.1).and (hp.and hm)

/-- The fixed test point has a neighborhood on which the chiral identities apply. -/
theorem test_domain : Domain testPoint := by
  refine ⟨test_exterior, ?_, ?_⟩ <;>
    norm_num [testPoint, testQ, zExpr, radius, spin, latitude, Expr.eval,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ]

/-- The derivative comparison extends to the same neighborhood by differentiating
the certified identity and then applying all four actual connection terms. -/
theorem local_covariantDerivative {q : X} (hq : Domain q) (m a b c d : I) :
    derivativeComponent metric m a b c d q = eval q (chiralCovDerivativeExpr m a b c d) := by
  have hc (i j k l : I) := (domain_near hq).mono fun _ hy => local_curvature hy i j k l
  have hD := (D_congr m (hc a b c d)).self_of_nhds
  have hz (s : Bool) : eval q (zExpr s) ≠ 0 := by
    cases s
    · exact hq.2.2
    · exact hq.2.1
  have hg (s : Bool) : definedAt q (alphaExpr s) :=
    definedAt_inv (definedAt_mul (definedAt_mul (good_z q s) (good_z q s)) (good_z q s))
      (by simp only [eval_mul]; exact mul_ne_zero (mul_ne_zero (hz s) (hz s)) (hz s))
  have hch : definedAt q (chiralExpr a b c d) := by
    unfold chiralExpr
    dsimp only
    exact definedAt_div (definedAt_add
      (definedAt_sub
        (definedAt_mul (definedAt_neg (definedAt_add (hg true) (hg false)))
          (definedAt_sub (definedAt_mul (good_metric hq.1 a c) (good_metric hq.1 b d))
            (definedAt_mul (good_metric hq.1 a d) (good_metric hq.1 b c))))
        (definedAt_mul (definedAt_sub (hg true) (hg false)) (good_volume q a b c d)))
      (definedAt_mul (definedAt_nat q 3) (definedAt_add
        (definedAt_mul (definedAt_mul (hg true) (good_omega q true a b)) (good_omega q true c d))
        (definedAt_mul (definedAt_mul (hg false) (good_omega q false a b)) (good_omega q false c d)))))
      (definedAt_nat q 2) (by rw [eval_nat]; norm_num)
  rw [derivativeComponent, hD, D_eval hch]
  simp only [chiralCovDerivativeExpr, eval_sub, eval_sum, eval_add, eval_mul,
    local_curvature hq, symbol_eq hq.1]

theorem local_nablaJ {q : X} (hq : Domain q) (s : Bool) (m k l : I) :
    (matrixD m (complexStructure s) q + connection metric m q * complexStructure s q -
      complexStructure s q * connection metric m q) k l =
        eval q (conformalJExpr s m k l) := by
  rw [nablaJ_eq hq.1]
  exact same_sound hq (conformalCertificate s m k l)

end KKM.Kerr

#print axioms KKM.Kerr.local_curvature
#print axioms KKM.Kerr.local_covariantDerivative
#print axioms KKM.Kerr.local_nablaJ
