import SprayNearBase
import SprayEdgePair

/-! Scalar cost of resection through finite interior donors. -/

namespace KKM.SpraySmallSeparation

open SprayNearBase (defect)
open SprayAuxiliaryOverlap (auxProfile speedSq)

noncomputable section

theorem defect_homogeneous (t a b : ℝ) :
    defect (t*a) (t*b) = t^2*defect a b := by
  by_cases ht : t=0
  · simp [ht,defect,auxProfile]
  by_cases h : a^2+b^2=0
  · have ha : a=0 := by nlinarith only [h,sq_nonneg b]
    have hb : b=0 := by nlinarith only [h,sq_nonneg a]
    simp [ha,hb,defect,auxProfile]
  have he : (t*a)^2+(t*b)^2=t^2*(a^2+b^2) := by ring
  unfold defect auxProfile speedSq
  rw [he]
  field_simp [ht,h]
  ring

/-- Symmetric resection preserves the mean of the affine terms. -/
theorem resection_defect {d ε : ℝ} (hd : 0 < d) (hε : 0 ≤ ε)
    (Dm Dp P : ℝ) :
    let t := ε/(2*(d+ε))
    ((1-t)*Dm+t*Dp+t*(1-t)*(2*(d+ε))^2*P +
      ((1-t)*Dp+t*Dm+t*(1-t)*(2*(d+ε))^2*P))/2 =
        (Dm+Dp)/2+ε*(2*d+ε)*P := by
  dsimp only
  have h : 2*(d+ε) ≠ 0 := by linarith only [hd,hε]
  field_simp [h]
  ring

/-- The last term combines the extension and resection bends. -/
theorem donor_resection_cost {r d ε Dm Dp Am Ap P : ℝ} (hr : d < r) :
    let t := ε/(r-d)
    let m := (1-t)*Dm+t*Am+t*(1-t)*(r-d)^2*P
    let p := (1-t)*Dp+t*Ap+t*(1-t)*(r-d)^2*P
    (m+p)/2+ε*(2*d+ε)*P-(Dm+Dp)/2 =
      (ε/(r-d))*((Am+Ap)/2-(Dm+Dp)/2)+ε*(r+d)*P := by
  dsimp only
  have hR : r-d ≠ 0 := (sub_pos.mpr hr).ne'
  rw [show r+d=(r-d)+2*d by ring]
  generalize r-d=R at hR ⊢
  field_simp [hR]
  ring

theorem interior_loss_bound {y d ε old donors P : ℝ} (hy : 0 < y)
    (hd : 0 < d) (hr : d < y/4) (hε : 0 ≤ ε)
    (hOld : 0 ≤ old) (hDon : donors ≤ (3*y/2)^2) (hP : P ≤ 1) :
    (ε/(y/2-d))*(donors-old)+ε*(y/2+d)*P ≤ 12*y*ε := by
  have hden : 0 < y/2-d := by linarith only [hy,hr]
  have hfrac := div_nonneg hε hden.le
  have hA : donors-old ≤ 9*y*(y/2-d) := by
    nlinarith only [hOld,hDon,mul_nonneg hy.le (show 0 ≤ y/4-d by linarith only [hr])]
  have h1 := mul_le_mul_of_nonneg_left hA hfrac
  have he : ε/(y/2-d)*(9*y*(y/2-d)) = 9*y*ε := by
    rw [show ε/(y/2-d)*(9*y*(y/2-d)) = 9*y*(ε/(y/2-d)*(y/2-d)) by ring,
      div_mul_cancel₀ _ hden.ne']
  rw [he] at h1
  have h2 := mul_le_mul_of_nonneg_left hP
    (mul_nonneg hε (show 0 ≤ y/2+d by linarith only [hy,hd]))
  have h3 := mul_le_mul_of_nonneg_left (show y/2+d ≤ 3*y by linarith only [hr,hy]) hε
  linarith only [h1,h2,h3]

theorem horizontal_loss_bound {y d ε old donors : ℝ}
    (hd : d < 1/32) (hε : 0 ≤ ε) (hOld : 0 ≤ old) (hDon : donors ≤ y^2) :
    (ε/(1/16-d))*(donors-old) + ε*(1/16+d)*defect 1 0 ≤ 32*y^2*ε := by
  have hden : 0 < (1:ℝ)/16-d := by linarith only [hd]
  have hA : donors-old ≤ 32*y^2*(1/16-d) := by
    nlinarith only [hOld,hDon,mul_nonneg (sq_nonneg y)
      (show 0 ≤ 1/32-d by linarith only [hd])]
  have h := mul_le_mul_of_nonneg_left hA (div_nonneg hε hden.le)
  have he : ε/(1/16-d)*(32*y^2*(1/16-d)) = 32*y^2*ε := by
    rw [show ε/(1/16-d)*(32*y^2*(1/16-d)) = 32*y^2*(ε/(1/16-d)*(1/16-d)) by ring,
      div_mul_cancel₀ _ hden.ne']
  rw [he] at h
  simpa [defect,auxProfile] using h

/-- A strict bound on the initial excess leaves enough room to extend,
restore the ratio, and fit the prescribed scalar budget. -/
theorem choose_extension {E L K r d loss budget C : ℝ}
    (hL : K < L) (hC : 0 < C) (hE : 0 ≤ E)
    (hroom : E < 2*(L-K)*(r-d))
    (hcost : C*E < 2*(L-K)*(budget-loss)) :
    ∃ ε : ℝ, 0 < ε ∧ ε < r-d ∧ E < 2*(L-K)*ε ∧ loss+C*ε < budget := by
  have hD : 0 < 2*(L-K) := by linarith only [hL]
  have hR : E/(2*(L-K)) < r-d :=
    (div_lt_iff₀ hD).2 (by linarith only [hroom])
  have hf : E/(2*(L-K)) < (budget-loss)/C := by
    apply (lt_div_iff₀ hC).2
    rw [mul_comm, ← mul_div_assoc]
    exact (div_lt_iff₀ hD).2 (by linarith only [hcost])
  obtain ⟨ε, he, hm⟩ := exists_between (lt_min hR hf)
  refine ⟨ε, (div_nonneg hE hD.le).trans_lt he, hm.trans_le (min_le_left _ _),
    by linarith only [(div_lt_iff₀ hD).1 he], ?_⟩
  have hh := (lt_div_iff₀ hC).1 (hm.trans_le (min_le_right _ _))
  linarith only [hh]

end
end KKM.SpraySmallSeparation

#print axioms KKM.SpraySmallSeparation.defect_homogeneous
#print axioms KKM.SpraySmallSeparation.resection_defect
#print axioms KKM.SpraySmallSeparation.donor_resection_cost
#print axioms KKM.SpraySmallSeparation.interior_loss_bound
#print axioms KKM.SpraySmallSeparation.horizontal_loss_bound
#print axioms KKM.SpraySmallSeparation.choose_extension
