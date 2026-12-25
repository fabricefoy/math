import InterpolationGeometricStencils
import InterpolationSlotPhase
import OscillatoryCollarSplit

open Set
open scoped BigOperators

namespace InterpolationGeometricHeight

/-- A curve whose horizontal speed is close to one reaches both mesh
endpoints within four mesh steps of the source time. -/
theorem mesh_times (x : ℝ → ℝ) {T l r : ℝ} (hT : 0 < T)
    (hl : T ≤ l) (hl' : l ≤ 2*T) (hr : T ≤ r) (hr' : r ≤ 2*T)
    (hc : ContinuousOn x (Icc (-(4*T)) (4*T)))
    (h : ∀ t ∈ Icc (-(4*T)) (4*T), |x t-x 0-t| ≤ |t|/2) :
    ∃ u ∈ Icc (-(4*T)) 0, ∃ v ∈ Icc 0 (4*T),
      x u = x 0-l ∧ x v = x 0+r ∧ u ≤ -(T/2) ∧ T/2 ≤ v := by
  have hneg : -(4*T) ≤ (0 : ℝ) := by linarith
  have hpos : (0 : ℝ) ≤ 4*T := by linarith
  have hL := (abs_le.mp (h (-(4*T)) ⟨le_rfl, by linarith⟩)).2
  have hR := (abs_le.mp (h (4*T) ⟨by linarith, le_rfl⟩)).1
  rw [abs_of_nonpos hneg] at hL
  rw [abs_of_nonneg hpos] at hR
  obtain ⟨u, hu, hxu⟩ := intermediate_value_Icc hneg
    (hc.mono (Icc_subset_Icc le_rfl hpos))
    (show x 0-l ∈ Icc (x (-(4*T))) (x 0) from ⟨by linarith, by linarith⟩)
  obtain ⟨v, hv, hxv⟩ := intermediate_value_Icc hpos
    (hc.mono (Icc_subset_Icc hneg le_rfl))
    (show x 0+r ∈ Icc (x 0) (x (4*T)) from ⟨by linarith, by linarith⟩)
  have hu' := (abs_le.mp (h u ⟨hu.1, hu.2.trans hpos⟩)).1
  have hv' := (abs_le.mp (h v ⟨hneg.trans hv.1, hv.2⟩)).2
  rw [abs_of_nonpos hu.2, hxu] at hu'
  rw [abs_of_nonneg hv.1, hxv] at hv'
  exact ⟨u,hu,v,hv,hxu,hxv,by linarith,by linarith⟩

theorem mesh_barrier_drop {H H₀ a δ T t : ℝ} (ha : 0 ≤ a*δ) (hT : 0 ≤ T)
    (ht : T/2 ≤ |t|) (hdrop : H ≤ H₀-a*δ*t^2/4) :
    H ≤ H₀-a*δ*T^2/16 := by
  have hsq := pow_le_pow_left₀ (show 0 ≤ T/2 by positivity) ht 2
  rw [sq_abs] at hsq
  nlinarith only [hdrop, mul_le_mul_of_nonneg_left hsq ha]

theorem mesh_split_drop (x H : ℝ → ℝ) {T l r a δ : ℝ} (hT : 0 < T)
    (hl : T ≤ l) (hl' : l ≤ 2*T) (hr : T ≤ r) (hr' : r ≤ 2*T)
    (hc : ContinuousOn x (Icc (-(4*T)) (4*T)))
    (hx : ∀ t ∈ Icc (-(4*T)) (4*T), |x t-x 0-t| ≤ |t|/2)
    (ha : 0 ≤ a*δ) (hH : ∀ t ∈ Icc (-(4*T)) (4*T), H t ≤ H 0-a*δ*t^2/4) :
    ∃ u v : ℝ, x u = x 0-l ∧ x v = x 0+r ∧ u < 0 ∧ 0 < v ∧
      H u ≤ H 0-a*δ*T^2/16 ∧ H v ≤ H 0-a*δ*T^2/16 := by
  obtain ⟨u,hu,v,hv,hxu,hxv,hu',hv'⟩ := mesh_times x hT hl hl' hr hr' hc hx
  have hneg : u < 0 := by linarith
  have hpos : 0 < v := by linarith
  refine ⟨u,v,hxu,hxv,hneg,hpos,?_,?_⟩
  · apply mesh_barrier_drop ha hT.le _ (hH u ⟨hu.1, by linarith⟩)
    rw [abs_of_neg hneg]
    linarith
  · apply mesh_barrier_drop ha hT.le _ (hH v ⟨by linarith, hv.2⟩)
    rwa [abs_of_pos hpos]

def transversePath (c : ℤ → ℝ) : List Bool → ℤ → ℝ
  | [], _ => 0
  | b :: rest, k =>
      let q := InterpolationGeometricStencils.destination k b
      ((q-k : ℤ) : ℝ)*c k + transversePath c rest q

/-- Three equal-depth cosine responses for the actual parity stencil. -/
theorem three_return_responses (c : ℤ → ℝ) (h₀ : c 0 = 1)
    (h₁ : c (-1) = c 1) (h₂ : c (-2) = c 2) :
    transversePath c [false,false,true,true,false] 0 = c 2-1 ∧
    transversePath c [true,false,false,true,false] 0 = 0 ∧
    transversePath c [true,true,false,false,false] 0 = 1+c 1-c 2-c 3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [transversePath, InterpolationGeometricStencils.destination,
      InterpolationGeometricStencils.rightJump, h₀, h₁, h₂] <;> ring

theorem three_returns_same_column :
    [false,false,true,true,false].foldl InterpolationGeometricStencils.destination 0 = 0 ∧
    [true,false,false,true,false].foldl InterpolationGeometricStencils.destination 0 = 0 ∧
    [true,true,false,false,false].foldl InterpolationGeometricStencils.destination 0 = 0 := by
  decide

theorem cosine_return_signs {η : ℝ} (hη : 0 < η) (hπ : 3*η ≤ Real.pi) :
    Real.cos (2*η)-1 < 0 ∧ 0 < 1+Real.cos η-Real.cos (2*η)-Real.cos (3*η) := by
  have h₂ : Real.cos (2*η) < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ))
      (show 2*η ≤ Real.pi by linarith) (show 0 < 2*η by linarith)
  have h₃ := Real.cos_lt_cos_of_nonneg_of_le_pi hη.le hπ (show η < 3*η by linarith)
  constructor <;> linarith

theorem three_separated_responses {C a b e x y z : ℝ} (ha : 2*e < a)
    (hb : 2*e < b) (hx : |x-(C-a)| ≤ e) (hy : |y-C| ≤ e) (hz : |z-(C+b)| ≤ e) :
    x < y ∧ y < z := by
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  have hz' := abs_le.mp hz
  constructor <;> linarith only [hx'.2,hy'.1,hy'.2,hz'.1,ha,hb]

/-- Subtract drift and remainders from the transported root-to-terminal height. -/
theorem terminal_signed_lower (n : ℕ) (average : ℕ → ℝ)
    (signed drift residual root B D J : ℝ)
    (hr : root ≤ average 0) (hb : average n ≤ B)
    (hd : drift ≤ D) (hj : residual ≤ J)
    (hs : (∑ j ∈ Finset.range n, (average j-average (j+1))) =
      signed+drift+residual) :
    root-B-D-J ≤ signed := by
  have h := Finset.sum_range_sub average n
  rw [Finset.sum_sub_distrib] at h hs
  linarith only [h,hs,hr,hb,hd,hj]

/-- The difference between accumulated split variance and the endpoint
second moment comes from the scalar affine defects. -/
theorem square_balance_error {m z M : ℝ} (hm : |m| ≤ M) (hz : |z| ≤ M) :
    |m^2-z^2| ≤ 2*M*|m-z| := by
  rw [show m^2-z^2 = (m+z)*(m-z) by ring, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact (abs_add_le m z).trans (by linarith)

theorem weighted_transverse_cauchy {I : Type*} (s : Finset I)
    (w v : I → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i*|v i|) ≤
      √(∑ i ∈ s, w i) * √(∑ i ∈ s, w i*(v i)^2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => √(w i))
    (fun i => √(w i)*|v i|)
  have hroot : ∀ i ∈ s, (√(w i))^2 = w i := fun i hi => Real.sq_sqrt (hw i hi)
  have hL : (∑ i ∈ s, √(w i)*(√(w i)*|v i|)) = ∑ i ∈ s, w i*|v i| := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_assoc, ← sq, hroot i hi]
  have hR : (∑ i ∈ s, (√(w i)*|v i|)^2) = ∑ i ∈ s, w i*(v i)^2 := by
    exact Finset.sum_congr rfl (fun i hi => by rw [mul_pow, hroot i hi, sq_abs])
  rw [hL, hR, Finset.sum_congr rfl hroot] at h
  exact h

theorem weighted_phase_budget {I : Type*} (s : Finset I)
    (w τ charge potential defect transverse : I → ℝ) {B K : ℝ}
    (hK : 0 ≤ K) (hw : ∀ i ∈ s, 0 ≤ w i) (hτ : ∀ i ∈ s, 0 ≤ τ i)
    (hp : |∑ i ∈ s, w i * potential i| ≤ B)
    (hfit : ∀ i ∈ s, |charge i-potential i| ≤ defect i+K*(τ i*|transverse i|)) :
    |∑ i ∈ s, w i*charge i| ≤ B+(∑ i ∈ s, w i*defect i) +
      K*(√(∑ i ∈ s, w i*τ i)*√(∑ i ∈ s, w i*τ i*(transverse i)^2)) := by
  have hpart : |∑ i ∈ s, w i*(charge i-potential i)| ≤
      (∑ i ∈ s, w i*defect i)+K*(∑ i ∈ s, w i*τ i*|transverse i|) := calc
    _ ≤ ∑ i ∈ s, |w i*(charge i-potential i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, (w i*defect i+K*(w i*τ i*|transverse i|)) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (hw i hi)]
      convert mul_le_mul_of_nonneg_left (hfit i hi) (hw i hi) using 1
      ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hc := weighted_transverse_cauchy s (fun i => w i*τ i) transverse
    (fun i hi => mul_nonneg (hw i hi) (hτ i hi))
  have hs : (∑ i ∈ s, w i*charge i) =
      (∑ i ∈ s, w i*potential i)+(∑ i ∈ s, w i*(charge i-potential i)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hs, add_assoc]
  exact (abs_add_le _ _).trans (add_le_add hp
    (hpart.trans (add_le_add_left (mul_le_mul_of_nonneg_left hc hK) _)))

/-- Once the height budget has been charged, the target forces variance
in the transverse differences remaining after subtracting block slopes. -/
theorem necessary_transverse_variance {H B K V : ℝ}
    (hg : 0 ≤ H-B) (hK : 0 < K) (hV : 0 ≤ V)
    (hbudget : H ≤ B+K*√V) :
    ((H-B)/K)^2 ≤ V := by
  have h : (H-B)/K ≤ √V := (div_le_iff₀ hK).2 (by linarith)
  have hs := pow_le_pow_left₀ (div_nonneg hg hK.le) h 2
  rwa [Real.sq_sqrt hV] at hs

end InterpolationGeometricHeight
