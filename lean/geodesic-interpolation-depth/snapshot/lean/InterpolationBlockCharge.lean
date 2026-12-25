import InterpolationBlockPrefix
import InterpolationBlockConditional

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

namespace Block
open Finset
set_option linter.unusedSectionVars false

open Graph
variable {ι : Type} (P : Avg ι) (B : ι → Tensor)
def Z (a : Tensor) := (2:ℝ)⁻¹ • (a+P.mat B)
def energy (a : Tensor) : ℝ :=
  gap a (Z P B a) + P.E (fun i => gap (B i) (Z P B a))
def drift (M : ℝ) (_a : Tensor) (S : Tensor) : ℝ :=
  P.E fun i => fnorm (S-clip M (B i))
def loss (M : ℝ) (a : Tensor) (S : Tensor) :=
  30 * L M^3 * (√(energy P B a)+energy P B a) + 6 * drift P B M a S

lemma epos (a : Tensor) : 0 ≤ energy P B a :=
  add_nonneg (gap_pos _ _) (P.nnE fun _ => gap_pos _ _)

lemma grad_clip (x y : Tensor) {M : ℝ} (hm : 0 < M) :
    fnorm (clip M x-clip M y) ≤ 2*L M^3 * √(gap x y) := by
  have hh := gap_pos x y
  have := Lpos M
  apply (clipped hm x y).trans
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have hs : √2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  rw [mul_comm 2 (L M^3), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul_of_nonneg_right hs (sqrt_nonneg _)

lemma between (a : Tensor) {M : ℝ} (hm : 0 < M) :
    P.E (fun i => fnorm (clip M a - clip M (B i))) ≤
      4*L M^3*√(energy P B a) := by
  let z := Z P B a
  let f := fun i => gap (B i) z
  have hf : ∀ i, 0 ≤ f i := fun _ => gap_pos _ _
  have hu : √(gap a z) ≤ √(energy P B a) :=
    sqrt_le_sqrt (le_add_of_nonneg_right (P.nnE hf))
  have hv := (P.sqrt_avg f hf).trans (sqrt_le_sqrt
    (show P.E f ≤ energy P B a from le_add_of_nonneg_left (gap_pos _ _)))
  have ha := P.mono (fun i => (dist (clip M a) (clip M z) (clip M (B i))).trans
    (add_le_add (grad_clip a z hm) ((flip _ _).le.trans (grad_clip (B i) z hm))))
  rw [P.add,P.scalar,P.mul] at ha
  have := Lpos M
  exact ha.trans (by linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*L M^3 by positivity),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ 2*L M^3 by positivity)])

lemma gap_control (a : Tensor) :
    energy P B a ≤ psi a + P.E (fun i => psi (B i)) - 2*psi (Z P B a) := by
  rw [energy,P.divergence,gap]
  have hd (x y z : Tensor) : dot (x+y) z = dot x z + dot y z := by
    simp [dot,add_mul,sum_add_distrib]
  have hz : dot (Z P B a) (grad (Z P B a)) =
      (2:ℝ)⁻¹ * (dot a (grad (Z P B a))+dot (P.mat B) (grad (Z P B a))) := by
    rw [dot_swap, Z,dot_scale,dot_swap (grad _),hd]
  rw [dot_diff,dot_diff _ _ (grad _),hz]
  exact le_of_eq (by ring)

lemma certificate {J : ℕ} (a S : Tensor) {M e : ℝ} (hm : 4 ≤ M) (he : e ≤ 1)
    (hg : fnorm S ≤ M/2)
    (bad : e ≤ √2 * P.E (fun i => fnorm (B i-S)) + (1+√2)*fnorm S/(J:ℝ))
    (floor : 16*(M+1) ≤ (J:ℝ)*e) (hj : 0 < J) :
    e ≤ loss P B M a S := by
  let z := Z P B a
  let T := energy P B a
  let b := drift P B M a S
  have ht : 0 ≤ T := epos _ _ _
  have hv : 0 ≤ b := P.nnE fun _ => nn _
  have hl := Lpos M
  have hh : 0 < M := by linarith
  have hz : fnorm (clip M z - S) ≤ b + 2*L M^3 * √T := by
    have h := P.mono (fun i => (dist (clip M z) (clip M (B i)) S).trans
      (add_le_add (show fnorm (clip M z-clip M (B i)) ≤ 2*L M^3 * √(gap (B i) z) by
        rw [flip];exact grad_clip (B i) z hh) (flip _ _).le))
    rw [P.scalar,P.add,P.mul] at h
    have h1 := (P.sqrt_avg (fun i => gap (B i) z) (fun _ => gap_pos _ _)).trans
      (sqrt_le_sqrt (show P.E (fun i => gap (B i) z) ≤ T from le_add_of_nonneg_left (gap_pos _ _)))
    refine h.trans ?_
    rw [add_comm]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (by positivity))
  change e ≤ 30 * L M^3 * (√T+T) + 6*b
  have h0 := mul_nonneg (show 0 ≤ L M^3 by positivity) ht
  have h1 := mul_nonneg (show 0 ≤ L M^3 by positivity) (Real.sqrt_nonneg T)
  by_cases hy : fnorm z ≤ M
  · rw [clip, if_pos hy] at hz
    have hq := P.mono (fun i => (dist (B i) z S).trans (add_le_add (recover (x := B i) hy) hz))
    simp only [P.add,P.mul,P.scalar] at hq
    have hd := P.sqrt_avg (fun i => gap (B i) z) (fun _ => gap_pos _ _)
    have hv' : P.E (fun i => gap (B i) z) ≤ T := le_add_of_nonneg_left (gap_pos _ _)
    have hh' := mul_le_mul_of_nonneg_left (add_le_add (hd.trans (sqrt_le_sqrt hv')) hv')
      (show 0 ≤ 2*L M^3 by positivity)
    have hj' : (1+√2)*fnorm S/(J:ℝ) ≤ e/4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hg,floor,hm,mul_le_mul_of_nonneg_right
        (show √2 ≤ 2 by exact Real.sqrt_le_iff.mpr (by norm_num)) (nn S)]
    linarith only [hq,hh',h0,h1,hv,hj',bad,mul_le_mul_of_nonneg_right
      (show √2 ≤ 2 by exact Real.sqrt_le_iff.mpr (by norm_num)) (P.nnE (fun i => nn (B i-S)))]
  · have eq : fnorm (clip M z) = M := by
      rw [clip,if_neg hy,scale_norm,abs_of_pos (div_pos hh (hh.trans (lt_of_not_ge hy))),
        div_mul_cancel₀ _ (hh.trans (lt_of_not_ge hy)).ne']
    have mx := tri (clip M z - S) S
    rw [sub_add_cancel,eq] at mx
    linarith only [mx,hg,hz,hm,he,h0,h1,hv]
