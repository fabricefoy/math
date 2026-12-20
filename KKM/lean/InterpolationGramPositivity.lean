import InterpolationDepthInduction
import InterpolationRadialLimit
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Finite squared-distance kernels near the base point. -/

open Set Filter Metric
open scoped BigOperators unitInterval Topology InnerProductSpace ENNReal

namespace KKM.InterpolationTreeClipping

noncomputable section

open Tree

variable {X ι : Type*} [MetricSpace X]

omit [MetricSpace X] in
/-- Realize a finitely supported probability by binary splits. -/
theorem tree_of_weights (z : ι → X) (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (h₁ : ∑ i ∈ s, w i = 1) :
    ∃ T : Tree X, T.LeavesIn (z '' (s : Set ι)) ∧
      ∀ f : X → ℝ, T.average f = ∑ i ∈ s, w i * f (z i) := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp at h₁
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at h₁
    have htail : 0 ≤ ∑ j ∈ s, w j :=
      Finset.sum_nonneg fun j hj => hw j (Finset.mem_insert_of_mem hj)
    have hwi := hw i (Finset.mem_insert_self i s)
    let q := ∑ j ∈ s, w j
    have hq : w i + q = 1 := h₁
    have hq₁ : q ≤ 1 := by linarith
    by_cases hq₀ : q = 0
    · refine ⟨.leaf (z i),⟨i,Finset.mem_insert_self i s,rfl⟩,?_⟩
      intro f
      have hz : ∀ j ∈ s, w j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => hw j (Finset.mem_insert_of_mem hj))).1 hq₀
      have hf : ∑ j ∈ s, w j * f (z j) = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hz j hj,zero_mul]
      rw [Finset.sum_insert hi,hf,add_zero,show w i = 1 by linarith,one_mul]
      rfl
    have hpos := lt_of_le_of_ne htail (Ne.symm hq₀)
    obtain ⟨T,hT,he⟩ := ih (fun j => w j/q)
      (fun j hj => div_nonneg (hw j (Finset.mem_insert_of_mem hj)) htail)
      (by simp only [← Finset.sum_div]; exact div_self hq₀)
    let t : I := ⟨q,htail,hq₁⟩
    have hmono : ∀ {U : Tree X}, U.LeavesIn (z '' (s : Set ι)) →
        U.LeavesIn (z '' (↑(insert i s) : Set ι)) := by
      intro U hU
      induction U with
      | leaf x =>
        obtain ⟨j,hj,rfl⟩ := hU
        exact ⟨j,Finset.mem_insert_of_mem hj,rfl⟩
      | join _ _ _ il ir => exact ⟨il hU.1,ir hU.2⟩
    refine ⟨.join t (.leaf (z i)) T,⟨⟨i,Finset.mem_insert_self i s,rfl⟩,hmono hT⟩,?_⟩
    intro f
    change (1-q)*f (z i)+q*T.average f = _
    rw [Finset.sum_insert hi,he,Finset.mul_sum,show 1-q = w i by linarith]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc,mul_comm q,div_mul_cancel₀ _ hpos.ne']

theorem nodes_of_leaves_ball (g : Interpolation X) {T : Tree X} {p : X} {r : ℝ}
    (h : T.LeavesIn (closedBall p r)) : T.NodesIn g (closedBall p r) := by
  induction T with
  | leaf _ => exact h
  | join t l r il ir =>
    exact ⟨g.mem_closedBall (value_mem_of_nodesIn (il h.1)) (value_mem_of_nodesIn (ir h.2)) t,
      il h.1,ir h.2⟩

omit [MetricSpace X] in
theorem leaves_mono {T : Tree X} {A B : Set X} (hT : T.LeavesIn A) (h : A ⊆ B) :
    T.LeavesIn B := by
  induction T with
  | leaf x => exact h hT
  | join t l r il ir => exact ⟨il hT.1,ir hT.2⟩

variable [Fintype ι]

private def energy (z : ι → X) (w v : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, w i*v j*dist (z i) (z j)^2

private theorem energy_lower {g : Interpolation X} {K : ℝ} (hc : SquareComparison g K)
    (z : ι → X) (w v : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (T U : Tree X)
    (hT : ∀ f, T.average f = ∑ i, w i*f (z i))
    (hU : ∀ f, U.average f = ∑ i, v i*f (z i)) :
    T.cost g+U.cost g ≤ energy z w v := by
  have hV (i) : U.cost g+dist (z i) (U.value g)^2 ≤ ∑ j, v j*dist (z i) (z j)^2 := by
    have h := average_dist_sq_lower hc U (z i)
    rw [hU] at h
    have hEq : (∑ j, v j*dist (z i) (z j)^2) =
        ∑ j, v j*dist (z j) (z i)^2 := Finset.sum_congr rfl fun j _ => by rw [dist_comm]
    rw [hEq,dist_comm (z i) (U.value g)]
    linarith only [h]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hV i) (hw i)
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc,← Finset.sum_mul,hw₁,one_mul] at h
  have h' := average_dist_sq_lower hc T (U.value g)
  rw [hT] at h'
  unfold energy
  simp_rw [mul_assoc]
  linarith only [h,h',sq_nonneg (dist (T.value g) (U.value g))]

private theorem energy_upper {g : Interpolation X} {K r : ℝ} (hc : SquareComparison g K)
    (z : ι → X) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (T : Tree X) (hT : ∀ f, T.average f = ∑ i, w i*f (z i))
    {p : X} (hz : ∀ i, z i ∈ closedBall p r)
    (hn : T.LeavesIn (closedBall p r)) :
    energy z w w ≤ 2*(1+K*(2*r)^2/3)*T.cost g := by
  let c := 1+K*(2*r)^2/3
  have hb (b : X) (hb : b ∈ closedBall p r) :
      T.average (fun x => dist x b^2)-dist (T.value g) b^2 ≤ c*T.cost g := by
    apply average_dist_sq_upper hc
    apply nodes_of_leaves_ball g
    apply leaves_mono hn
    intro x hx
    change dist x b ≤ 2*r
    have h := dist_triangle x p b
    rw [dist_comm p b] at h
    linarith only [h,show dist x p ≤ r from hx,show dist b p ≤ r from hb]
  have h₀ := hb (T.value g) (value_mem_of_nodesIn (nodes_of_leaves_ball g hn))
  rw [dist_self,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,hT] at h₀
  have h₁ (i) :
      (∑ j, w j*dist (z i) (z j)^2) ≤ c*T.cost g+dist (z i) (T.value g)^2 := by
    have h := hb (z i) (hz i)
    rw [hT] at h
    simp_rw [dist_comm (z i)]
    linarith only [h]
  have h₂ := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h₁ i) (hw i)
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc,← Finset.sum_mul,hw₁,one_mul] at h₂
  unfold energy
  simp_rw [mul_assoc]
  change _ ≤ 2*(c*T.cost g)
  linarith only [h₀,h₂]

/-- Two probability measures on points in the ball give an approximate
negative-type inequality, with a quartic radius error. -/
private theorem probability_distance_defect {g : Interpolation X} {K r : ℝ}
    (hc : SquareComparison g K) (hK : 0 ≤ K) {p : X} (z : ι → X)
    (hz : ∀ i, z i ∈ closedBall p r)
    (w v : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (hw₁ : ∑ i, w i = 1) (hv₁ : ∑ i, v i = 1) :
    energy z w w+energy z v v-2*energy z w v ≤ (16/3)*K*r^4 := by
  obtain ⟨T,hTl,hT⟩ := tree_of_weights z Finset.univ w (fun i _ => hw i) hw₁
  obtain ⟨U,hUl,hU⟩ := tree_of_weights z Finset.univ v (fun i _ => hv i) hv₁
  have hTb := leaves_mono hTl (show z '' (↑(Finset.univ : Finset ι) : Set ι) ⊆ _ from
    fun _ ⟨i,_,hi⟩ => hi ▸ hz i)
  have hUb := leaves_mono hUl (show z '' (↑(Finset.univ : Finset ι) : Set ι) ⊆ _ from
    fun _ ⟨i,_,hi⟩ => hi ▸ hz i)
  have hcost (L : Tree X) (hL : L.LeavesIn (closedBall p r)) : L.cost g ≤ r^2 := by
    have h := average_dist_sq_lower hc L p
    have h' := average_mono_on_leaves hL (f := fun x => dist x p^2)
      (g := fun _ => r^2) (fun _ hx => pow_le_pow_left₀ dist_nonneg hx 2)
    rw [average_const] at h'
    linarith only [h,h',sq_nonneg (dist (L.value g) p)]
  have h₁ := energy_upper hc z w hw hw₁ T hT hz hTb
  have h₂ := energy_upper hc z v hv hv₁ U hU hz hUb
  have h₃ := energy_lower hc z w v hw hw₁ T U hT hU
  have h₄ := mul_le_mul_of_nonneg_left (add_le_add (hcost T hTb) (hcost U hUb))
    (show 0 ≤ 2*K*(2*r)^2/3 by positivity)
  linarith only [h₁,h₂,h₃,h₄]

private def kernelSum (L : ι → ι → ℝ) (w v : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, w i*v j*L i j

private theorem kernel_swap {L : ι → ι → ℝ} (hL : ∀ i j, L i j = L j i) (w v : ι → ℝ) :
    kernelSum L w v = kernelSum L v w := by
  unfold kernelSum
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
    rw [hL i j,mul_comm (w i)]

private theorem kernel_sub (L : ι → ι → ℝ) (w v : ι → ℝ) :
    kernelSum L (w-v) (w-v) =
      kernelSum L w w+kernelSum L v v-kernelSum L w v-kernelSum L v w := by
  simp only [kernelSum,Pi.sub_apply,sub_mul,mul_sub,Finset.sum_sub_distrib]
  ring

private theorem kernel_scale (L : ι → ι → ℝ) (w v : ι → ℝ) (a : ℝ) :
    kernelSum L (fun i => a*w i) (fun i => a*v i) = a^2*kernelSum L w v := by
  simp only [kernelSum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem kernel_zero_sum {L : ι → ι → ℝ} (hL : ∀ i j, L i j = L j i)
    (hprob : ∀ w v : ι → ℝ, (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ v i) →
      (∑ i, w i = 1) → (∑ i, v i = 1) →
      kernelSum L w w+kernelSum L v v-2*kernelSum L w v ≤ 0)
    (a : ι → ℝ) (ha : ∑ i, a i = 0) :
    kernelSum L a a ≤ 0 := by
  let u := fun i => max (a i) 0
  let v := fun i => max (-a i) 0
  have hu (i) : 0 ≤ u i := le_max_right _ _
  have hv (i) : 0 ≤ v i := le_max_right _ _
  have he (i) : u i-v i = a i := by
    dsimp [u,v]
    by_cases h : 0 ≤ a i
    · rw [max_eq_left h,max_eq_right (by linarith : -a i ≤ 0),sub_zero]
    · rw [max_eq_right (le_of_not_ge h),max_eq_left (by linarith : 0 ≤ -a i)]
      ring
  have hsum : ∑ i, u i = ∑ i, v i := by
    have h : (∑ i, (u i-v i)) = ∑ i, a i :=
      Finset.sum_congr rfl (fun i _ => he i)
    rw [Finset.sum_sub_distrib,ha,sub_eq_zero] at h
    exact h
  let m := ∑ i, u i
  by_cases hm : m = 0
  · have hu₀ := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hu i)).1 hm
    have hv₀ := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hv i)).1 (hsum.symm.trans hm)
    have ha₀ (i) : a i = 0 := by rw [← he,hu₀ i (Finset.mem_univ _),hv₀ i (Finset.mem_univ _),sub_zero]
    simp [kernelSum,ha₀]
  have hm' : 0 < m := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hu i) (Ne.symm hm)
  let w := fun i => u i/m
  let v' := fun i => v i/m
  have h := hprob w v' (fun i => div_nonneg (hu i) hm'.le)
    (fun i => div_nonneg (hv i) hm'.le)
    (by simp only [w,← Finset.sum_div]; exact div_self hm)
    (by simp only [v',← Finset.sum_div,← hsum]; exact div_self hm)
  have hu' : u = fun i => m*w i := by funext i; dsimp only [w]; field_simp
  have hv' : v = fun i => m*v' i := by funext i; dsimp only [v']; field_simp
  have ha' : a = u-v := funext fun i => (he i).symm
  rw [ha',kernel_sub,kernel_swap hL v u,hu',hv',kernel_scale,kernel_scale,kernel_scale]
  have h' := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg m) h
  linarith only [h']

private def tangentSq (g : Interpolation X) (p x y : X) : ℝ :=
  dist x p^2+dist y p^2-2*tangentGram g p x y

private theorem tangentSq_lim {g : Interpolation X} {K : ℝ}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) (p x y : X) :
    Tendsto (fun t => dist (g.point p x t) (g.point p y t)^2/t^2) (𝓝[>] (0:ℝ))
      (𝓝 (tangentSq g p x y)) := by
  refine (tendsto_const_nhds.sub ((diagonal_radial_limit hc hs p x y).const_mul 2)).congr' ?_
  have h : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [h] with t ht
  unfold radialPair
  field_simp [ht.ne']; ring

private theorem tangentGram_symm {g : Interpolation X} {K : ℝ}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) (p x y : X) :
    tangentGram g p x y = tangentGram g p y x :=
  tendsto_nhds_unique (diagonal_radial_limit hc hs p x y)
    ((diagonal_radial_limit hc hs p y x).congr fun t => (radialPair_swap g p x y t t).symm)

private theorem tangentGram_base {g : Interpolation X} {K : ℝ}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) (p x : X) :
    tangentGram g p p x = 0 := by
  apply tendsto_nhds_unique (diagonal_radial_limit hc hs p p x)
  have ht : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t ∈ Ioo (0:ℝ) 1 := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
    exact self_mem_nhdsWithin
  apply tendsto_const_nhds.congr'
  filter_upwards [ht] with t ht
  have h := (hs p x ⟨t,ht.1.le,ht.2.le⟩).1
  change dist (g.point p x t) p = t*dist p x at h
  unfold radialPair
  rw [g.same p ⟨ht.1.le,ht.2.le⟩,dist_comm p (g.point p x t),h,dist_comm p x]
  simp

private theorem tangentGram_diag {g : Interpolation X} {K : ℝ}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) (p x : X) :
    tangentGram g p x x = dist x p^2 := by
  apply tendsto_nhds_unique (diagonal_radial_limit hc hs p x x)
  apply tendsto_const_nhds.congr'
  filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin] with t ht
  unfold radialPair
  rw [dist_self]
  field_simp [ht.ne']; ring

private theorem tangentSq_nonexpanding {g : Interpolation X} {K : ℝ}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) (p x y : X) :
    tangentSq g p x y ≤ dist x y^2 := by
  apply le_of_tendsto (tangentSq_lim hc hs p x y)
  have ht : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t ∈ Ioo (0:ℝ) 1 := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
    exact self_mem_nhdsWithin
  filter_upwards [ht] with t ht
  have h := paired_dist_le hc hs p x p y ⟨t,ht.1.le,ht.2.le⟩
  change dist (g.point p x t) (g.point p y t) ≤
    (1-t)*dist p p+t*dist x y at h
  simp only [dist_self,mul_zero,zero_add] at h
  apply (div_le_iff₀ (sq_pos_of_pos ht.1)).2
  simpa only [mul_pow,mul_comm (dist x y^2)] using pow_le_pow_left₀ dist_nonneg h 2

private theorem tangentSq_negativeType {g : Interpolation X} {K : ℝ}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) (hK : 0 ≤ K) (p : X) (x : ι → X)
    (a : ι → ℝ) (ha : ∑ i, a i = 0) :
    kernelSum (fun i j => tangentSq g p (x i) (x j)) a a ≤ 0 := by
  apply kernel_zero_sum (fun i j => by
    simp only [tangentSq,tangentGram_symm hc hs p (x i) (x j),add_comm (dist (x i) p^2)]) _ a ha
  intro w v hw hv hw₁ hv₁
  let R := ∑ i, dist (x i) p
  have hR (i) : dist (x i) p ≤ R :=
    Finset.single_le_sum (fun j _ => dist_nonneg (x := x j) (y := p)) (Finset.mem_univ i)
  let Z := fun (t : ℝ) i => g.point p (x i) t
  let L := fun i j => tangentSq g p (x i) (x j)
  have hlim (a b : ι → ℝ) :
      Tendsto (fun t => energy (Z t) a b/t^2) (𝓝[>] (0:ℝ))
        (𝓝 (kernelSum L a b)) := by
    have h := tendsto_finset_sum Finset.univ fun i _ => tendsto_finset_sum Finset.univ fun j _ =>
      (tangentSq_lim hc hs p (x i) (x j)).const_mul (a i*b j)
    simpa only [energy,kernelSum,L,Z,Finset.sum_div,mul_div_assoc] using h
  have h := ((hlim w w).add (hlim v v)).sub ((hlim w v).const_mul 2)
  have hzero : Tendsto (fun t : ℝ => (16/3)*K*R^4*t^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := nhdsWithin_le_nhds
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using
      (ht.pow 2).const_mul ((16/3)*K*R^4)
  apply le_of_tendsto_of_tendsto h hzero
  have ht : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t ∈ Ioo (0:ℝ) 1 := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
    exact self_mem_nhdsWithin
  filter_upwards [ht] with t ht
  have hz (i) : Z t i ∈ closedBall p (t*R) := by
    have h := (hs p (x i) ⟨t,ht.1.le,ht.2.le⟩).1
    change dist (Z t i) p = t*dist p (x i) at h
    change dist (Z t i) p ≤ t*R
    rw [h,dist_comm p (x i)]
    exact mul_le_mul_of_nonneg_left (hR i) ht.1.le
  have h := probability_distance_defect hc hK (Z t) hz w v hw hv hw₁ hv₁
  have h' := div_le_div_of_nonneg_right h (sq_nonneg t)
  rw [sub_div,add_div, mul_div_assoc] at h'
  refine h'.trans_eq ?_
  field_simp [ht.1.ne']; ring

private theorem tangentGram_zeroSum {g : Interpolation X} {K : ℝ}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) (hK : 0 ≤ K) (p : X)
    (x : ι → X) (a : ι → ℝ) (ha : ∑ i, a i = 0) :
    0 ≤ kernelSum (fun i j => tangentGram g p (x i) (x j)) a a := by
  have h := tangentSq_negativeType hc hs hK p x a ha
  have hL (i j) : a i*a j*tangentSq g p (x i) (x j) =
      (a i*dist (x i) p^2)*a j+a i*(a j*dist (x j) p^2)-
        2*(a i*a j*tangentGram g p (x i) (x j)) := by
    unfold tangentSq
    ring
  unfold kernelSum at h ⊢
  simp_rw [hL,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul] at h
  rw [ha] at h
  simp only [mul_zero,zero_mul,Finset.sum_const_zero,add_zero,zero_sub] at h
  have h' : ∑ i, a i*(∑ x_1, a x_1*dist (x x_1) p^2) = 0 := by
    rw [← Finset.sum_mul,ha,zero_mul]
  have he : (∑ i, ∑ j, 2*(a i*a j*tangentGram g p (x i) (x j))) =
      2*(∑ i, ∑ j, a i*a j*tangentGram g p (x i) (x j)) := by
    simp only [Finset.mul_sum]
  linarith only [h,h',he]

/-- The finite radial Gram matrix is positive semidefinite. Appending the base
point lets the negative-type estimate test arbitrary coefficients. -/
theorem tangentGram_posSemidef {g : Interpolation X} {K : ℝ}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) (hK : 0 ≤ K)
    (p : X) (x : ι → X) :
    (Matrix.of (fun i j => tangentGram g p (x i) (x j))).PosSemidef := by
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply,Matrix.of_apply,star_trivial]
    exact tangentGram_symm hc hs p (x j) (x i)
  · intro a
    let x' : Option ι → X := fun i => i.elim p x
    let a' : Option ι → ℝ := fun i => i.elim (-(∑ j, a j)) a
    have htotal : ∑ i, a' i = 0 := by simp [Fintype.sum_option,a']
    have h := tangentGram_zeroSum hc hs hK p x' a' htotal
    have h₀ (y) : tangentGram g p p y = 0 := tangentGram_base hc hs p y
    have h₁ (y) : tangentGram g p y p = 0 :=
      (tangentGram_symm hc hs p y p).trans (h₀ y)
    simp only [kernelSum,Fintype.sum_option,x',a',Option.elim,h₀,h₁,
      mul_zero,Finset.sum_const_zero,zero_add] at h
    simpa only [Matrix.mulVec,Matrix.of_apply,dotProduct,Pi.star_apply,star_trivial,Finset.mul_sum,mul_assoc,
      mul_comm (a _) (tangentGram g _ _ _)] using h

/-- A fixed real Hilbert space accommodates every finite Gram representation. -/
abbrev LogHilbert := lp (fun _ : ℕ => ℝ) 2

private theorem gram_vectors {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    ∃ v : ι → LogHilbert, ∀ i j, ⟪v i,v j⟫_ℝ = M i j := by
  classical
  let e : ι ↪ ℕ := (Fintype.equivFin ι).toEmbedding.trans Fin.valEmbedding
  let v (i : ι) : LogHilbert := ∑ k, lp.single 2 (e k) (hM.sqrt i k)
  have hsym (j k) : hM.sqrt j k = hM.sqrt k j := by
    have h := congrFun (congrFun hM.posSemidef_sqrt.isHermitian.eq k) j
    simpa only [Matrix.conjTranspose_apply,star_trivial] using h
  refine ⟨v,fun i j => ?_⟩
  calc
    ⟪v i,v j⟫_ℝ = ∑ k, hM.sqrt i k*hM.sqrt j k := by
      simp only [v,sum_inner,inner_sum,lp.inner_single_left,lp.single_apply]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_eq_single k]
      · simp [RCLike.inner_apply,mul_comm]
      · intro l _ hl
        rw [Pi.single_eq_of_ne (fun h : e l = e k => hl (e.injective h))]
        simp
      · simp
    _ = M i j := by
      simp_rw [hsym j]
      simpa only [Matrix.mul_apply] using congrFun (congrFun hM.sqrt_mul_self i) j

/-- The comparison and geodesic laws supply a common finite logarithm
representation, with its one-sided first variation on every test ray. -/
theorem finiteLogComparison_of_squareComparison {g : Interpolation X} {K : ℝ}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) (hK : 0 ≤ K) :
    Depth.FiniteLogComparison g LogHilbert := by
  classical
  intro p A hA
  letI := hA.fintype
  obtain ⟨v,hv⟩ := gram_vectors (tangentGram_posSemidef hc hs hK p (fun i : A => (i:X)))
  let log (x : X) := if hx : x ∈ A then v ⟨x,hx⟩ else 0
  have hi (x) (hx : x ∈ A) (y) (hy : y ∈ A) :
      ⟪log x,log y⟫_ℝ = tangentGram g p x y := by simpa [log,hx,hy] using hv ⟨x,hx⟩ ⟨y,hy⟩
  have hn (x) (hx : x ∈ A) : ‖log x‖ = dist x p := by
    apply le_antisymm
    · apply le_of_sq_le_sq _ dist_nonneg
      rw [← real_inner_self_eq_norm_sq,hi _ hx _ hx,tangentGram_diag hc hs]
    · apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [← real_inner_self_eq_norm_sq,hi _ hx _ hx,tangentGram_diag hc hs]
  refine ⟨log,hn,?_,?_⟩
  · intro x hx y hy
    apply le_of_sq_le_sq _ dist_nonneg
    rw [norm_sub_sq_real,hn _ hx,hn _ hy,hi _ hx _ hy]
    have h := tangentSq_nonexpanding hc hs p x y
    unfold tangentSq at h
    linarith only [h]
  · intro b hb x hx
    unfold FirstVariation
    rw [hi _ hb _ hx]
    exact tangentGram_firstVariation hc hs p b x

/-- The depth bound now uses the metric comparisons alone. -/
theorem hausdorff_depth_bound_of_squareComparison {g : Interpolation X} {K D : ℝ}
    {S : Set X} {o : X}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) (hK : 0 ≤ K)
    (hD : 0 < D) (hS : S.Nonempty) (ho : o ∈ HullStageDescent.hull g.interp S)
    (hdiam : ∀ x ∈ HullStageDescent.hull g.interp S, ∀ y ∈ HullStageDescent.hull g.interp S,
      dist x y ≤ D) {k : ℕ} (hk : 1 ≤ k) :
    hausdorffDist (HullStageDescent.stage g.interp S (Depth.schedule k))
      (closure (HullStageDescent.hull g.interp S)) ≤
      min D (2*Depth.constant K D*D/Real.sqrt k) :=
  Depth.hausdorff_depth_bound hc hs (finiteLogComparison_of_squareComparison hc hs hK)
    hK hD hS ho hdiam hk

end

end KKM.InterpolationTreeClipping

#print axioms KKM.InterpolationTreeClipping.tangentGram_posSemidef
#print axioms KKM.InterpolationTreeClipping.finiteLogComparison_of_squareComparison
#print axioms KKM.InterpolationTreeClipping.hausdorff_depth_bound_of_squareComparison
