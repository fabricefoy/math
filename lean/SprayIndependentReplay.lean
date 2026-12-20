import SprayVertexReplay

/-! Independent vertex replays with nearby seed and donor projections. -/

open scoped unitInterval

namespace KKM.SprayIndependentReplay

noncomputable section

open KKM.SprayAuxiliaryIntervals (chord)
local notation "Recipe" => KKM.InterpolationTreeClipping.Tree

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The seed at each vertex may have a different normal value. Their
affine interpolant is evaluated at the original root. -/
theorem independent_leaf_join (P : E → F) (hP : ∀ r : ℝ, ∀ x, P (r • x) = r^2 • P x)
    (A S : E →ₗ[ℝ] F) (b a : F) (c : E) (x y : E × F) (t s : ℝ) :
    let lift := fun p : E × F => ((1-t) • c+t • p.1,
      (1-t) • (S p.1+a)+(t*(1-t)) • (A p.1+b)+t^2 • p.2)
    chord P (lift x) (lift y) s = lift (chord P x y s) := by
  apply Prod.ext
  · simp only [chord]
    module
  · simp only [chord]
    rw [show ((1-t) • c+t • y.1)-((1-t) • c+t • x.1)=t • (y.1-x.1)
      by module, hP]
    simp only [map_add,map_smul]
    module

/-- Exact root evaluation for any tree with prescribed vertex replacements.
Admissibility of each replacement and split is a separate geometric test. -/
theorem independent_root (P : E → F) (hP : ∀ r : ℝ, ∀ x, P (r • x) = r^2 • P x)
    (A S : E →ₗ[ℝ] F) (b a : F) (c : E) (t : ℝ) (T : Recipe (E × F))
    (leaf : E × F → Recipe (E × F)) {U : Set (E × F)} (hT : T.LeavesIn U)
    (hLeaf : ∀ p ∈ U, (leaf p).evalJoin (fun x y s => chord P x y s) =
      ((1-t) • c+t • p.1,
        (1-t) • (S p.1+a)+(t*(1-t)) • (A p.1+b)+t^2 • p.2)) :
    let p := T.evalJoin (fun x y s => chord P x y s)
    (KKM.SprayVertexReplay.graft leaf T).evalJoin (fun x y s => chord P x y s) =
      ((1-t) • c+t • p.1,
        (1-t) • (S p.1+a)+(t*(1-t)) • (A p.1+b)+t^2 • p.2) := by
  induction T with
  | leaf p => exact hLeaf p hT
  | join s l r il ir =>
    dsimp only [KKM.SprayVertexReplay.graft,KKM.InterpolationTreeClipping.Tree.evalJoin]
    rw [il hT.1, ir hT.2]
    exact independent_leaf_join P hP A S b a c _ _ _ _

/-- For a general affine change of the three vertex projections the
entire change in the bend is the replacement of P by P composed with A. -/
theorem retarget_join (P : E → F) (A : E →ₗ[ℝ] E) (b : E) (x y : E × F) (t : ℝ) :
    let move := fun p : E × F => (A p.1+b,p.2)
    chord P (move x) (move y) t =
      move (chord (fun d => P (A d)) x y t) := by
  apply Prod.ext
  · simp only [chord,map_add,map_smul]
    module
  · simp only [chord]
    rw [show A y.1+b-(A x.1+b)=A (y.1-x.1) by
      rw [map_sub]
      abel]

/-- When the seed and donor projections are close, both input deficits
and a fixed fraction of the spoke gap are charged to the output. -/
theorem local_scalar_cost {t r hC hV hX z w star ell K G δ : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hr : 0 ≤ r) (hK : 0 ≤ K)
    (hc : hC-K*t*r ≤ hX) (hv : hV-K*(1-t)*r ≤ hX)
    (ha : ell ≤ star+G*r) (hgap : δ ≤ hC-star)
    (hsmall : (3*K+G)*r ≤ δ/2) :
    (1-t)*(hC-z)+t^2*(hV-w)+(δ/2)*t*(1-t) ≤
      hX-((1-t)*z+t*(1-t)*ell+t^2*w) := by
  have hu : 0 ≤ t*(1-t) := mul_nonneg ht (sub_nonneg.mpr ht')
  have h₁ := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ht')
  have h₂ := mul_le_mul_of_nonneg_left hv (sq_nonneg t)
  have h₃ : δ-(K*t+G)*r ≤ hX-ell := by linarith only [hc,ha,hgap]
  have h₄ := mul_le_mul_of_nonneg_left h₃ hu
  have h₅ : (1+2*t)*K*r+G*r ≤ δ/2 := by
    nlinarith only [hsmall,mul_nonneg (mul_nonneg (sub_nonneg.mpr ht') hK) hr]
  have h₆ := mul_le_mul_of_nonneg_left h₅ hu
  nlinarith only [h₁,h₂,h₄,h₆]

/-- The retained input carries at least (1-2s) of its original
deficit, with (s) the smaller interpolation fraction. -/
theorem retained_scalar_cost {t c η gapSeed gapDonor : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hc : 0 ≤ c)
    (hs : 0 ≤ gapSeed) (hd : 0 ≤ gapDonor)
    (hη : (1-t)*gapSeed+t^2*gapDonor+2*c*t*(1-t) ≤ η) :
    let s := min t (1-t)
    let gap := if t ≤ 1/2 then gapSeed else gapDonor
    gap/4 ≤ η ∧ (1-2*s)*gap+c*s ≤ η ∧ c*s ≤ η := by
  by_cases h : t ≤ 1/2
  · have hmin : t ≤ 1-t := by linarith only [h]
    simp only [min_eq_left hmin,if_pos h]
    have h₀ := mul_nonneg (sq_nonneg t) hd
    have h₁ := mul_nonneg (mul_nonneg (by linarith only [h] : 0 ≤ 1-2*t) hc) ht
    have h₂ := mul_nonneg ht hs
    have h₃ := mul_nonneg (by linarith only [h] : 0 ≤ 3/4-t) hs
    have h₄ := mul_nonneg (mul_nonneg hc ht) (sub_nonneg.mpr ht')
    have h₅ := mul_nonneg (sub_nonneg.mpr ht') hs
    exact ⟨by nlinarith only [hη,h₀,h₃,h₄], by nlinarith only [hη,h₀,h₁,h₂],
      by nlinarith only [hη,h₀,h₁,h₅]⟩
  · have h' : 1/2 < t := lt_of_not_ge h
    have hmin : 1-t ≤ t := by linarith only [h']
    simp only [min_eq_right hmin,if_neg h]
    have h₀ := mul_nonneg (sub_nonneg.mpr ht') hs
    have h₁ := mul_nonneg (mul_nonneg (by linarith only [h'] : 0 ≤ 2*t-1) hc)
      (sub_nonneg.mpr ht')
    have h₂ := mul_nonneg (sq_nonneg (1-t)) hd
    have h₃ := mul_nonneg (mul_nonneg (by linarith only [h'] : 0 ≤ t-1/2)
      (by linarith only [ht] : 0 ≤ t+1/2)) hd
    have h₄ := mul_nonneg (mul_nonneg hc ht) (sub_nonneg.mpr ht')
    have h₅ := mul_nonneg (sq_nonneg t) hd
    exact ⟨by nlinarith only [hη,h₀,h₃,h₄], by nlinarith only [hη,h₀,h₁,h₂],
      by nlinarith only [hη,h₀,h₁,h₅]⟩

/-- With a small output deficit, transporting the retained point costs
at most the portion already charged to replacing the leaves. -/
theorem transport_retained_loss {s c η gap moved : ℝ}
    (hs : 0 ≤ s) (hsmall : η ≤ c/16)
    (hsize : gap/4 ≤ η) (hgap : (1-2*s)*gap+c*s ≤ η)
    (hmoved : moved ≤ gap+(c/2)*s) :
    moved ≤ η := by
  have hsmallGap : gap ≤ c/4 := by linarith only [hsmall,hsize]
  have hprod := mul_le_mul_of_nonneg_right hsmallGap hs
  nlinarith only [hmoved,hgap,hprod]

/-- Estimate the normal change from a replay to either of its inputs.
If the input with the larger weight is retained, this is linear in the
smaller fraction. -/
theorem replay_normal_bounds {t M : ℝ} {z w ell : F}
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hz : ‖z‖ ≤ M) (hw : ‖w‖ ≤ M) (ha : ‖ell‖ ≤ M) :
    let out := (1-t) • z+(t*(1-t)) • ell+t^2 • w
    ‖out-z‖ ≤ 2*M*t ∧ ‖out-w‖ ≤ 4*M*(1-t) := by
  dsimp only
  have ht0 := sub_nonneg.mpr ht'
  have ht1 := mul_nonneg ht ht0
  have ht2 : 0 ≤ 1-t^2 := by nlinarith only [mul_nonneg ht ht0,ht0]
  have bound (x y q : F) {r s u : ℝ}
      (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u)
      (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (hq : ‖q‖ ≤ M) :
      ‖r • x+s • y-u • q‖ ≤ (r+s+u)*M := by
    calc
      _ ≤ ‖r • x+s • y‖+‖u • q‖ := norm_sub_le _ _
      _ ≤ (‖r • x‖+‖s • y‖)+‖u • q‖ := add_le_add_right (norm_add_le _ _) _
      _ ≤ (r+s+u)*M := by
        simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,abs_of_nonneg hs,
          abs_of_nonneg hu]
        nlinarith only [mul_le_mul_of_nonneg_left hx hr, mul_le_mul_of_nonneg_left hy hs,
          mul_le_mul_of_nonneg_left hq hu]
  constructor
  · rw [show (1-t) • z+(t*(1-t)) • ell+t^2 • w-z =
      (t*(1-t)) • ell+t^2 • w-t • z by module]
    calc
      _ ≤ (t*(1-t)+t^2+t)*M := bound ell w z ht1 (sq_nonneg t) ht ha hw hz
      _ = _ := by ring
  · rw [show (1-t) • z+(t*(1-t)) • ell+t^2 • w-w =
      (1-t) • z+(t*(1-t)) • ell-(1-t^2) • w by module]
    calc
      _ ≤ ((1-t)+t*(1-t)+(1-t^2))*M := bound z ell w ht0 ht1 ht2 hz ha hw
      _ ≤ _ := by
        have hm : 0 ≤ M := (norm_nonneg z).trans hz
        nlinarith only [mul_nonneg (sq_nonneg (1-t)) hm]

omit [NormedSpace ℝ F] in
/-- A compatible replay and two transports would put the retained pair
below its necessary edge margin when the ratio bound is large enough. -/
theorem retained_pair_contradiction
    {plus minus plusRet minusRet : F} {L K J C c κ d sp sm : ℝ}
    (hJ : 0 < J) (hc : 0 < c) (hC : 0 ≤ C) (hd : 0 < d) (hκ : 0 < κ)
    (hchosen : C*J < (L-K)*c)
    (hout : ‖plus-minus‖ ≤ 2*L*d)
    (hp : ‖plusRet-plus‖ ≤ C*sp) (hm : ‖minusRet-minus‖ ≤ C*sm)
    (hs : c*(sp+sm) ≤ κ*d^2)
    (hmargin : 2*L*d+(L-K)*κ*d^2/J ≤ ‖plusRet-minusRet‖) :
    False := by
  have ht₁ := norm_sub_le_norm_sub_add_norm_sub plusRet plus minusRet
  have ht₂ := norm_sub_le_norm_sub_add_norm_sub plus minus minusRet
  rw [norm_sub_rev minus minusRet] at ht₂
  have he : (L-K)*κ*d^2/J ≤ C*(sp+sm) := by
    nlinarith only [hout,hp,hm,hmargin,ht₁,ht₂]
  have hp' := mul_le_mul_of_nonneg_left ((div_le_iff₀ hJ).1 he) hc.le
  have hm' := mul_le_mul_of_nonneg_left hs (mul_nonneg hC hJ.le)
  have hstrict := mul_lt_mul_of_pos_right hchosen (mul_pos hκ (sq_pos_of_pos hd))
  nlinarith only [hp',hm',hstrict]

end

end KKM.SprayIndependentReplay

#print axioms KKM.SprayIndependentReplay.independent_leaf_join
#print axioms KKM.SprayIndependentReplay.independent_root
#print axioms KKM.SprayIndependentReplay.local_scalar_cost
#print axioms KKM.SprayIndependentReplay.retained_scalar_cost
#print axioms KKM.SprayIndependentReplay.transport_retained_loss
#print axioms KKM.SprayIndependentReplay.replay_normal_bounds
#print axioms KKM.SprayIndependentReplay.retained_pair_contradiction
#print axioms KKM.SprayIndependentReplay.retarget_join
