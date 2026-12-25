import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A constant-fraction construction using two separated anchor joins. -/

namespace KKM.SprayAuxiliaryIntervals

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The uncut join with a horizontal profile. -/
def chord (P : E → F) (p q : E × F) (t : ℝ) : E × F :=
  ((1-t) • p.1+t • q.1, (1-t) • p.2+t • q.2+(t*(1-t)) • P (q.1-p.1))

def Permits (L : ℝ) (p q : E × F) : Prop :=
  p.1 = q.1 ∨ ‖q.2-p.2‖ ≤ L*‖q.1-p.1‖

/-- Compensation applied equally to the two anchor heights. -/
def anchorNormal (P : E → F) (k v : E) (c w : F) (t : ℝ) : F :=
  c+w-P v-(1-t) • ((1/2:ℝ) • (P (k-v)+P (k+v))-P v)

private theorem first_displacement (u d : E) (z a : F) (P : E → F) (t : ℝ) :
    (chord P (u,z) (u+d,a) t).1 = u+t • d := by
  dsimp [chord]; module

private theorem first_normal (u d : E) (z a : F) (P : E → F) (t : ℝ) :
    (chord P (u,z) (u+d,a) t).2 = (1-t) • z+t • a+(t*(1-t)) • P d := by
  simp [chord]

theorem two_anchor_output (P : E → F) (hP : ∀ s : ℝ, ∀ d, P (s • d) = s^2 • P d)
    (u k v : E) (z c w : F) (t : ℝ) :
    let a := anchorNormal P k v c w t
    let l := chord P (u,z) (u+(k-v),a) t
    let r := chord P (u,z) (u+(k+v),a) t
    chord P l r (1/2) = (u+t • k,(1-t) • z+t • (c+w)) := by
  dsimp only
  apply Prod.ext
  · simp only [chord,first_displacement]
    module
  · change (1-(1/2:ℝ)) • (chord P (u,z) (u+(k-v),anchorNormal P k v c w t) t).2+
      (1/2:ℝ) • (chord P (u,z) (u+(k+v),anchorNormal P k v c w t) t).2+
      ((1/2:ℝ)*(1-1/2)) • P
        ((chord P (u,z) (u+(k+v),anchorNormal P k v c w t) t).1-
          (chord P (u,z) (u+(k-v),anchorNormal P k v c w t) t).1) = _
    rw [first_normal,first_normal,first_displacement,first_displacement]
    rw [show (u+t • (k+v))-(u+t • (k-v)) = (2*t) • v by module,hP]
    unfold anchorNormal
    module

/-- The short final join inherits the directional bound from the two profile
values. Both its displacements contain the same factor t. -/
theorem final_join_permits (P : E → F) (u k v : E) (z a : F) {L t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (h : ‖P (k+v)-P (k-v)‖ ≤ L*‖v+v‖) :
    Permits L (chord P (u,z) (u+(k-v),a) t) (chord P (u,z) (u+(k+v),a) t) := by
  right
  rw [first_normal,first_normal,first_displacement,first_displacement]
  rw [show (u+t • (k+v))-(u+t • (k-v)) = t • (v+v) by module]
  rw [show ((1-t) • z+t • a+(t*(1-t)) • P (k+v))-
    ((1-t) • z+t • a+(t*(1-t)) • P (k-v)) =
    (t*(1-t)) • (P (k+v)-P (k-v)) by module]
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ht₀,abs_of_nonneg (mul_nonneg ht₀ (sub_nonneg.mpr ht₁))]
  have hβ : t*(1-t) ≤ t := by nlinarith only [sq_nonneg t]
  calc
    _ ≤ t*‖P (k+v)-P (k-v)‖ := mul_le_mul_of_nonneg_right hβ (norm_nonneg _)
    _ ≤ t*(L*‖v+v‖) := mul_le_mul_of_nonneg_left h ht₀
    _ = _ := by ring

omit [NormedSpace ℝ E] in
private theorem anchor_distance (P : E → F) (k v : E) (c w : F) {R t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (h : ‖w‖+‖P v‖+‖(1/2:ℝ) • (P (k-v)+P (k+v))-P v‖ ≤ R) :
    ‖anchorNormal P k v c w t-c‖ ≤ R := by
  let A := (1/2:ℝ) • (P (k-v)+P (k+v))-P v
  rw [show anchorNormal P k v c w t-c = w-P v-(1-t) • A by
    dsimp [anchorNormal,A]; abel]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add_right (norm_sub_le _ _) _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht₁)]
  have hA := mul_le_mul_of_nonneg_right (show 1-t ≤ 1 by linarith) (norm_nonneg A)
  exact (add_le_add_left (by simpa only [one_mul] using hA) _).trans h

/-- A seed and two points from a common anchor ball produce the requested
output with three joins at the original ratio bound. -/
theorem transport_from_anchors (S : Set (E × F)) (P : E → F)
    (hP : ∀ s : ℝ, ∀ d, P (s • d) = s^2 • P d)
    {L R t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hJoin : ∀ p ∈ S, ∀ q ∈ S, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      Permits L p q → chord P p q s ∈ S)
    (u k v : E) (z c w : F) (hSeed : (u,z) ∈ S)
    (hLeft : ∀ a, ‖a-c‖ ≤ R → (u+(k-v),a) ∈ S)
    (hRight : ∀ a, ‖a-c‖ ≤ R → (u+(k+v),a) ∈ S)
    (hComp : ‖w‖+‖P v‖+‖(1/2:ℝ) • (P (k-v)+P (k+v))-P v‖ ≤ R)
    (hLongLeft : ‖z-c‖+R ≤ L*‖k-v‖)
    (hLongRight : ‖z-c‖+R ≤ L*‖k+v‖)
    (hShort : ‖P (k+v)-P (k-v)‖ ≤ L*‖v+v‖) :
    (u+t • k,(1-t) • z+t • (c+w)) ∈ S := by
  let a := anchorNormal P k v c w t
  have ha : ‖a-c‖ ≤ R := anchor_distance P k v c w ht₀ ht₁ hComp
  have hdist : ‖a-z‖ ≤ ‖z-c‖+R := by
    calc
      _ = ‖(a-c)-(z-c)‖ := by rw [show a-z=(a-c)-(z-c) by abel]
      _ ≤ ‖a-c‖+‖z-c‖ := norm_sub_le _ _
      _ ≤ _ := by linarith only [ha]
  have hpm (d : E) (hd : ‖z-c‖+R ≤ L*‖d‖) : Permits L (u,z) (u+d,a) :=
    Or.inr (by simpa only [Prod.fst,Prod.snd,add_sub_cancel_left] using hdist.trans hd)
  have hl := hJoin (u,z) hSeed _ (hLeft a ha) t ht₀ ht₁ (hpm _ hLongLeft)
  have hr := hJoin (u,z) hSeed _ (hRight a ha) t ht₀ ht₁ (hpm _ hLongRight)
  have hh := hJoin _ hl _ hr (1/2) (by norm_num) (by norm_num)
    (final_join_permits P u k v z a ht₀ ht₁ hShort)
  rw [show chord P (chord P (u,z) (u+(k-v),a) t)
    (chord P (u,z) (u+(k+v),a) t) (1/2) =
    (u+t • k,(1-t) • z+t • (c+w)) from two_anchor_output P hP u k v z c w t] at hh
  exact hh

/-- The two-anchor construction provides a common normal ball over a
horizontal ball. Both radii are multiplied by the same fraction. -/
theorem common_normal_ball (S : Set (E × F)) (P : E → F)
    (hP : ∀ s : ℝ, ∀ d, P (s • d) = s^2 • P d)
    {L R ρ b t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (hJoin : ∀ p ∈ S, ∀ q ∈ S, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      Permits L p q → chord P p q s ∈ S)
    (u v : E) (z c : F) (hSeed : (u,z) ∈ S)
    (hAnchor : ∀ k, ‖k‖ ≤ ρ → ∀ a, ‖a-c‖ ≤ R →
      (u+(k-v),a) ∈ S ∧ (u+(k+v),a) ∈ S)
    (hComp : ∀ k, ‖k‖ ≤ ρ →
      b+‖P v‖+‖(1/2:ℝ) • (P (k-v)+P (k+v))-P v‖ ≤ R)
    (hLongLeft : ∀ k, ‖k‖ ≤ ρ → ‖z-c‖+R ≤ L*‖k-v‖)
    (hLongRight : ∀ k, ‖k‖ ≤ ρ → ‖z-c‖+R ≤ L*‖k+v‖)
    (hShort : ∀ k, ‖k‖ ≤ ρ → ‖P (k+v)-P (k-v)‖ ≤ L*‖v+v‖)
    (x : E) (y : F) (hx : ‖x-u‖ ≤ t*ρ) (hy : ‖y-((1-t) • z+t • c)‖ ≤ t*b) :
    (x,y) ∈ S := by
  let k := t⁻¹ • (x-u)
  let w := t⁻¹ • (y-((1-t) • z+t • c))
  have hk : ‖k‖ ≤ ρ := by
    dsimp [k]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
    exact (mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr ht.le)).trans_eq
      (by rw [← mul_assoc,inv_mul_cancel₀ ht.ne',one_mul])
  have hw : ‖w‖ ≤ b := by
    dsimp [w]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
    exact (mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr ht.le)).trans_eq
      (by rw [← mul_assoc,inv_mul_cancel₀ ht.ne',one_mul])
  have h := transport_from_anchors S P hP ht.le ht₁ hJoin u k v z c w hSeed
    (fun a ha => (hAnchor k hk a ha).1) (fun a ha => (hAnchor k hk a ha).2)
    (by linarith only [hw,hComp k hk]) (hLongLeft k hk) (hLongRight k hk) (hShort k hk)
  have hx' : u+t • k = x := by
    dsimp [k]; rw [smul_smul,mul_inv_cancel₀ ht.ne',one_smul]; abel
  have hy' : (1-t) • z+t • (c+w) = y := by
    dsimp [w]; rw [smul_add,smul_smul,mul_inv_cancel₀ ht.ne',one_smul]; abel
  simpa only [hx',hy'] using h

/-- Close anchors from a fixed stage with a strict objective gap have a
first-order cost, even after adding the join's quadratic bend. -/
theorem fixed_stage_anchor_loss {M Jx Jy Jout gap t bend : ℝ}
    (hgap : 0 ≤ gap) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hx : M-gap/4 ≤ Jx) (hy : Jy ≤ M-gap) (hb : bend ≤ gap/4)
    (h : Jout = (1-t)*Jx+t*Jy+t*(1-t)*bend) :
    Jout ≤ Jx-t*gap/2 := by
  have hdiff : Jy-Jx ≤ -(3*gap)/4 := by linarith only [hx,hy]
  have h₁ := mul_le_mul_of_nonneg_left hdiff ht₀
  have hb' : (1-t)*bend ≤ gap/4 := by
    calc
      _ ≤ (1-t)*(gap/4) := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht₁)
      _ ≤ 1*(gap/4) := mul_le_mul_of_nonneg_right (sub_le_self _ ht₀) (by positivity)
      _ = _ := one_mul _
  have h₂ := mul_le_mul_of_nonneg_left hb' ht₀
  linarith only [h,h₁,h₂]

end
end KKM.SprayAuxiliaryIntervals

#print axioms KKM.SprayAuxiliaryIntervals.two_anchor_output
#print axioms KKM.SprayAuxiliaryIntervals.final_join_permits
#print axioms KKM.SprayAuxiliaryIntervals.transport_from_anchors
#print axioms KKM.SprayAuxiliaryIntervals.common_normal_ball
#print axioms KKM.SprayAuxiliaryIntervals.fixed_stage_anchor_loss
