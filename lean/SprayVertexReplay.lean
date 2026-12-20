import SprayAuxiliaryIntervals
import SprayTreeCutoffError

/-! Replaying a recipe on the three spokes from a common lifted seed. -/

open scoped unitInterval

namespace KKM.SprayVertexReplay

noncomputable section

open KKM.SprayAuxiliaryIntervals (chord Permits)
local notation "Recipe" => KKM.InterpolationTreeClipping.Tree

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def contractLift (A : E →ₗ[ℝ] F) (b : F) (seed : E × F) (t : ℝ) (x : E × F) : E × F :=
  ((1-t) • seed.1+t • x.1, (1-t) • seed.2+(t*(1-t)) • (A x.1+b)+t^2 • x.2)

/-- At a generator, the affine data agree with the spoke profile. -/
theorem contract_leaf (P : E → F) (A : E →ₗ[ℝ] F) (b : F)
    (seed : E × F) (t : ℝ) (v : E) (hA : A v+b=P (v-seed.1)) :
    contractLift A b seed t (v,0) = chord P seed (v,0) t := by
  simp [contractLift,chord,hA]

/-- Exact conjugacy of the uncut join by the horizontal contraction
and the affine correction of its normal coordinates. -/
theorem contract_join (P : E → F) (hP : ∀ r : ℝ, ∀ x, P (r • x) = r^2 • P x)
    (A : E →ₗ[ℝ] F) (b : F) (seed x y : E × F) (t s : ℝ) :
    chord P (contractLift A b seed t x) (contractLift A b seed t y) s =
      contractLift A b seed t (chord P x y s) := by
  apply Prod.ext
  · simp only [chord,contractLift]
    module
  · simp only [chord,contractLift]
    rw [show ((1-t) • seed.1+t • y.1)-((1-t) • seed.1+t • x.1)=t • (y.1-x.1)
      by module, hP]
    simp only [map_add,map_smul]
    module

/-- Every contracted split obeys the same ratio restriction provided
the affine interpolation and the donor fit the displayed budget. -/
theorem contract_permits (A : E →ₗ[ℝ] F) (b : F) (seed x y : E × F)
    {t G L L' : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (hA : ∀ v, ‖A v‖ ≤ G*‖v‖)
    (hbudget : (1-t)*G+t*L' ≤ L) (hxy : Permits L' x y) :
    Permits L (contractLift A b seed t x) (contractLift A b seed t y) := by
  rcases hxy with he | he
  · exact Or.inl (by simp [contractLift,he])
  · right
    simp only [contractLift]
    rw [show ((1-t) • seed.2+(t*(1-t)) • (A y.1+b)+t^2 • y.2)-
      ((1-t) • seed.2+(t*(1-t)) • (A x.1+b)+t^2 • x.2) =
      (t*(1-t)) • A (y.1-x.1)+t^2 • (y.2-x.2) by rw [map_sub]; module]
    rw [show ((1-t) • seed.1+t • y.1)-((1-t) • seed.1+t • x.1)=t • (y.1-x.1)
      by module]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
    calc
      _ ≤ ‖(t*(1-t)) • A (y.1-x.1)‖+‖t^2 • (y.2-x.2)‖ := norm_add_le _ _
      _ ≤ (t*(1-t))*(G*‖y.1-x.1‖)+t^2*(L'*‖y.1-x.1‖) := by
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg ht (sub_nonneg.mpr ht₁)),abs_of_nonneg (sq_nonneg t)]
        exact add_le_add (mul_le_mul_of_nonneg_left (hA _) (mul_nonneg ht (sub_nonneg.mpr ht₁)))
          (mul_le_mul_of_nonneg_left he (sq_nonneg t))
      _ = (t*‖y.1-x.1‖)*((1-t)*G+t*L') := by ring
      _ ≤ (t*‖y.1-x.1‖)*L := mul_le_mul_of_nonneg_left hbudget (by positivity)
      _ = _ := by ring

def Admissible (P : E → F) (L : ℝ) : Recipe (E × F) → Prop
  | .leaf _ => True
  | .join _ l r => Permits L (l.evalJoin (fun a b t => chord P a b t))
        (r.evalJoin (fun a b t => chord P a b t)) ∧ Admissible P L l ∧ Admissible P L r

def graft (leaf : E × F → Recipe (E × F)) : Recipe (E × F) → Recipe (E × F)
  | .leaf x => leaf x
  | .join s l r => .join s (graft leaf l) (graft leaf r)

/-- The exact value and ratio bound hold through every node of the
replayed tree, including if each spoke uses a prior seed recipe. -/
theorem graft_eval_permits (P : E → F) (hP : ∀ r : ℝ, ∀ x, P (r • x) = r^2 • P x)
    (A : E →ₗ[ℝ] F) (b : F) (seed : E × F) {t G L L' : ℝ}
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hA : ∀ v, ‖A v‖ ≤ G*‖v‖)
    (hbudget : (1-t)*G+t*L' ≤ L) (T : Recipe (E × F)) (hT : Admissible P L' T)
    (leaf : E × F → Recipe (E × F)) {S : Set (E × F)} (hLeaves : T.LeavesIn S)
    (hLeaf : ∀ x ∈ S, (leaf x).evalJoin (fun a b s => chord P a b s) =
      contractLift A b seed t x ∧ Admissible P L (leaf x)) :
    (graft leaf T).evalJoin (fun a b s => chord P a b s) =
      contractLift A b seed t (T.evalJoin (fun a b s => chord P a b s)) ∧
      Admissible P L (graft leaf T) := by
  induction T with
  | leaf x => exact hLeaf x hLeaves
  | join s l r il ir =>
    obtain ⟨el, hl⟩ := il hT.2.1 hLeaves.1
    obtain ⟨er, hr⟩ := ir hT.2.2 hLeaves.2
    refine ⟨?_, ?_⟩
    · simp only [graft,KKM.InterpolationTreeClipping.Tree.evalJoin,el,er]
      exact contract_join P hP A b seed _ _ _ _
    · refine ⟨?_,hl,hr⟩
      simp only [graft,el,er]
      exact contract_permits A b seed _ _ ht ht₁ hA hbudget hT.1

/-- At symmetric projected outputs the linear part of the interpolant
cancels. Only the donor scalar average and the spoke values contribute. -/
theorem paired_graft_loss {t h star z₀ hPlus hMinus donorPlus donorMinus ℓ bend d K : ℝ}
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hseed : z₀ ≤ h)
    (hdonor : t*((donorPlus+donorMinus)/2-h) ≤ K*d)
    (hgain : h-bend ≤ (hPlus+hMinus)/2) :
    let outPlus := (1-t)*z₀+t*(1-t)*(star+ℓ)+t^2*donorPlus
    let outMinus := (1-t)*z₀+t*(1-t)*(star-ℓ)+t^2*donorMinus
    t*((1-t)*(h-star)-K*d)-bend ≤ ((hPlus-outPlus)+(hMinus-outMinus))/2 := by
  dsimp only
  nlinarith only [hgain, mul_le_mul_of_nonneg_left hseed (sub_nonneg.mpr ht₁),
    mul_le_mul_of_nonneg_left hdonor ht]

/-- Comparing the donor roof at the displaced projections to the
target roof retains the donor loss and charges the common contraction. -/
theorem retained_donor_loss {t h star z₀ roof donorRoof donor bend d K : ℝ}
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hseed : z₀ ≤ h)
    (hspatial : t*(donorRoof-roof) ≤ K*d*(1-t))
    (hgain : h-bend ≤ roof) :
    t^2*(donorRoof-donor)+(1-t)*(t*(h-star)-t*K*d-(1+t)*bend) ≤
      roof-((1-t)*z₀+t*(1-t)*star+t^2*donor) := by
  have h₁ := mul_le_mul_of_nonneg_left hspatial ht
  have h₂ := mul_le_mul_of_nonneg_left hseed (sub_nonneg.mpr ht₁)
  have h₃ := mul_le_mul_of_nonneg_left hgain
    (mul_nonneg (sub_nonneg.mpr ht₁) (by linarith : 0 ≤ 1+t))
  nlinarith only [h₁,h₂,h₃]

/-- Returning to the target projections can absorb only the displayed
fraction of the donor pair's ratio excess. -/
theorem necessary_donor_excess {t d L G excess : ℝ} {jump corr : F}
    (ht : 0 < t) (ht₁ : t ≤ 1)
    (hcorr : ‖corr‖ ≤ G*(2*d/t))
    (hjump : ‖jump‖ = L*(2*d/t)+excess)
    (hout : ‖t^2 • jump+(t*(1-t)) • corr‖ ≤ 2*L*d) :
    t^2*excess ≤ 2*d*(1-t)*(L+G) := by
  have hh : ‖t^2 • jump‖ ≤ ‖t^2 • jump+(t*(1-t)) • corr‖+‖(t*(1-t)) • corr‖ := by
    have heq : (t^2 • jump+(t*(1-t)) • corr)-(t*(1-t)) • corr=t^2 • jump :=
      add_sub_cancel_right _ _
    calc
      _ = ‖(t^2 • jump+(t*(1-t)) • corr)-(t*(1-t)) • corr‖ := congrArg norm heq.symm
      _ ≤ _ := norm_sub_le _ _
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg t),abs_of_nonneg (mul_nonneg ht.le (sub_nonneg.mpr ht₁)),
    hjump] at hh
  have hc := mul_le_mul_of_nonneg_left hcorr (mul_nonneg ht.le (sub_nonneg.mpr ht₁))
  have hp : t^2*(L*(2*d/t))=2*L*d*t := by field_simp; ring
  have hq : (t*(1-t))*(G*(2*d/t))=2*d*(1-t)*G := by field_simp; ring
  rw [mul_add,hp] at hh
  rw [hq] at hc
  nlinarith only [hh,hc,hout]

/-- The short-fraction range cannot fit the quadratic loss budget. -/
theorem small_fraction_over_budget {t c K d D B κ loss : ℝ}
    (ht : 0 ≤ t) (ht₁ : t ≤ 1/2) (hd : 0 < d) (hB : 0 ≤ B+κ/2) (hc : 0 < c)
    (hsize : d ≤ D*t) (hsmall : K*d ≤ c/4)
    (hmargin : (B+κ/2)*D*d < c/4)
    (hloss : t*((1-t)*c-K*d)-B*d^2 ≤ loss) :
    κ*d^2/2 < loss := by
  have hpart : c/4 ≤ (1-t)*c-K*d := by
    nlinarith only [hsmall,mul_nonneg hc.le (show 0 ≤ 1/2-t by linarith)]
  have htpos : 0 < t := by
    by_contra! hh
    have heq := le_antisymm hh ht
    simp [heq] at hsize
    exact not_le_of_gt hd hsize
  have hprod := mul_le_mul_of_nonneg_left hsize (mul_nonneg hB hd.le)
  have hh : (B+κ/2)*d^2 < t*(c/4) := by
    nlinarith only [hprod,mul_lt_mul_of_pos_right hmargin htpos]
  nlinarith only [hh,mul_le_mul_of_nonneg_left hpart ht,hloss]

/-- The near-identity replay cannot shrink enough of the quadratic excess. -/
theorem quadratic_excess_not_removed {t d c κ m R excess : ℝ}
    (hd : 0 < d) (hc : 0 < c) (hR : 0 ≤ R)
    (hsize : c*(1-t)/4 ≤ κ*d^2/2)
    (hlower : m*d^2 ≤ t^2*excess)
    (hupper : t^2*excess ≤ 2*d*(1-t)*R)
    (hsmall : 4*κ*R*d < c*m) : False := by
  have h₁ := mul_le_mul_of_nonneg_right hsize (show 0 ≤ 8*d*R by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (hlower.trans hupper) hc.le
  have h₃ := mul_lt_mul_of_pos_right hsmall (sq_pos_of_pos hd)
  nlinarith only [h₁,h₂,h₃]

/-- At the barycenter the central spoke average is the trace term.
The better of the two side fans has the displayed positive surplus. -/
theorem barycenter_spoke_gap :
    let S := fun x y : ℝ => x^2+y^2
    let T := fun x y : ℝ => 4*x*y*(x^2-y^2)/(x^2+y^2)
    let f := fun x y : ℝ => (S x y-T x y)/8
    ((1/6)*f 1 (1/4)+(2/9)*f (-3/2) (1/8)) -
      (f (-1) (-1/12)+f 1 (-1/12)+f 0 (1/6))/3 = 16/7395 := by
  norm_num

end

end KKM.SprayVertexReplay

#print axioms KKM.SprayVertexReplay.contract_leaf
#print axioms KKM.SprayVertexReplay.contract_join
#print axioms KKM.SprayVertexReplay.contract_permits
#print axioms KKM.SprayVertexReplay.graft_eval_permits
#print axioms KKM.SprayVertexReplay.paired_graft_loss
#print axioms KKM.SprayVertexReplay.barycenter_spoke_gap
#print axioms KKM.SprayVertexReplay.retained_donor_loss
#print axioms KKM.SprayVertexReplay.necessary_donor_excess
#print axioms KKM.SprayVertexReplay.small_fraction_over_budget
#print axioms KKM.SprayVertexReplay.quadratic_excess_not_removed
