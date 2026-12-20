import SprayShrinkingAnchors

/-! Finite maximization of the three vertex responses. -/

namespace KKM.SprayVertexOptimization

open Set
open scoped BigOperators

/-- The entire coefficient box has the absolute sum as its exact maximum. -/
theorem box_maximum {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    (∀ j : ι → ℝ, (∀ i, |j i| ≤ 1) →
      |∑ i, c i*j i| ≤ ∑ i, |c i|) ∧
    ∃ j : ι → ℝ, (∀ i, |j i| ≤ 1) ∧ (∑ i, c i*j i) = ∑ i, |c i| := by
  classical
  constructor
  · intro j hj
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left (hj i) (abs_nonneg (c i))
  · let j (i : ι) : ℝ := if 0 ≤ c i then 1 else -1
    refine ⟨j, ?_, Finset.sum_congr rfl ?_⟩
    · intro i
      simp only [j]
      split <;> norm_num
    · intro i _
      by_cases h : 0 ≤ c i
      · simp [j, h, abs_of_nonneg h]
      · simp [j, h, abs_of_neg (lt_of_not_ge h)]

/-- Signed masses on the unrotated triangle are the sum of a centered
mass and the derivative of the three barycentric coordinates. -/
theorem signed_triangle_masses (u v x y m a b c : ℝ)
    (hm : a+b+c=m) (hx : b-a=m*u+x) (hy : c/4=m*v+y) :
    a=m*((1-4*v-u)/2)+(-4*y-x)/2 ∧
    b=m*((1-4*v+u)/2)+(-4*y+x)/2 ∧ c=m*(4*v)+4*y := by
  constructor
  · nlinarith only [hm,hx,hy]
  constructor
  · nlinarith only [hm,hx,hy]
  · nlinarith only [hm,hx,hy]

/-- The unrestricted score is the sum of the individual signed responses. -/
theorem vertex_score_sum {ι : Type*} [Fintype ι] (w j p a b : ι → ℝ) (L n₁ n₂ : ℝ) :
    L*(∑ i, w i*j i*p i) -
      (n₁*(∑ i, w i*j i*a i)+n₂*(∑ i, w i*j i*b i)) =
      ∑ i, (w i*(L*p i-n₁*a i-n₂*b i))*j i := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A signed bound valid for every direct pair bounds every constrained
angular score as soon as that score agrees with the signed response. -/
theorem matched_price_bound {ι : Type*} [Fintype ι] (c : ι → ℝ) {k C Δ : ℝ}
    (hk : 0 ≤ k)
    (hpair : ∀ j : ι → ℝ, (∀ i, |j i| ≤ 1) →
      2*k*|∑ i, c i*j i| ≤ C*Δ)
    {j : ι → ℝ} (hj : ∀ i, |j i| ≤ 1) {g : ℝ}
    (hg : g = |∑ i, c i*j i|) :
    2*k*g ≤ 2*k*(∑ i, |c i|) ∧ 2*k*(∑ i, |c i|) ≤ C*Δ := by
  obtain ⟨upper, j₀, hj₀, he⟩ := box_maximum c
  refine ⟨?_, ?_⟩
  · rw [hg]
    exact mul_le_mul_of_nonneg_left (upper j hj) (by positivity)
  · have h := hpair j₀ hj₀
    rwa [he, abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (c i))] at h

/-- An absolute affine numerator divided by a positive affine denominator
attains its interval maximum at an endpoint. -/
theorem affine_ratio_endpoints {p q r s l u x : ℝ} (hx : x ∈ Icc l u)
    (hl : 0 < r+s*l) (hu : 0 < r+s*u) (hp : 0 < r+s*x) :
    |p+q*x|/(r+s*x) ≤ max (|p+q*l|/(r+s*l)) (|p+q*u|/(r+s*u)) := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with h | h
  · have he : x=l := le_antisymm (h ▸ hx.2) hx.1
    subst x
    exact le_max_left _ _
  let t := (x-l)/(u-l)
  have hd : 0 < u-l := sub_pos.2 h
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.2 hx.1) hd.le
  have ht' : t ≤ 1 := (div_le_iff₀ hd).2 (by linarith only [hx.2])
  have he : t*(u-l)=x-l := div_mul_cancel₀ _ hd.ne'
  have hn : p+q*x=(1-t)*(p+q*l)+t*(p+q*u) := by
    linear_combination -q*he
  have hd' : r+s*x=(1-t)*(r+s*l)+t*(r+s*u) := by
    linear_combination -s*he
  let m := max (|p+q*l|/(r+s*l)) (|p+q*u|/(r+s*u))
  have ha : |p+q*l| ≤ m*(r+s*l) := (div_le_iff₀ hl).1 (le_max_left _ _)
  have hb : |p+q*u| ≤ m*(r+s*u) := (div_le_iff₀ hu).1 (le_max_right _ _)
  have hc := mul_le_mul_of_nonneg_left ha (sub_nonneg.2 ht')
  have hh := mul_le_mul_of_nonneg_left hb ht
  apply (div_le_iff₀ hp).2
  calc
    |p+q*x| ≤ (1-t)*|p+q*l|+t*|p+q*u| := by
      rw [hn]
      calc
        |(1-t)*(p+q*l)+t*(p+q*u)| ≤ |(1-t)*(p+q*l)|+|t*(p+q*u)| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 ht'), abs_of_nonneg ht]
    _ ≤ m*(r+s*x) := by
      rw [hd']
      nlinarith only [hc,hh]

/-- Between consecutive crossings the active denominator stays fixed.
Only the finitely many endpoints and crossings need to be tested. -/
theorem envelope_ratio_candidates {ι : Type*} (a b : ι → ℝ)
    (den : ℝ → ℝ) (p q : ℝ) {l u x : ℝ} (hx : x ∈ Icc l u)
    (grid : Finset ℝ) (hgrid : ∀ y ∈ grid, y ∈ Icc l u)
    (hl : l ∈ grid) (hu : u ∈ grid)
    (hroot : ∀ (i j : ι) (y : ℝ), y ∈ Icc l u → b i ≠ b j →
      a i+b i*y=a j+b j*y → y ∈ grid)
    (hden : ∀ y ∈ Icc l u,
      0 < den y ∧ (∀ i, a i+b i*y ≤ den y) ∧ ∃ i, den y=a i+b i*y) :
    ∃ y ∈ grid, |p+q*x|/den x ≤ |p+q*y|/den y := by
  classical
  let left := grid.filter (· ≤ x)
  let right := grid.filter (x ≤ ·)
  have hl' : left.Nonempty := ⟨l, Finset.mem_filter.2 ⟨hl,hx.1⟩⟩
  have hu' : right.Nonempty := ⟨u, Finset.mem_filter.2 ⟨hu,hx.2⟩⟩
  let lo := left.max' hl'
  let hi := right.min' hu'
  have hlo := Finset.mem_filter.1 (Finset.max'_mem left hl')
  have hhi := Finset.mem_filter.1 (Finset.min'_mem right hu')
  by_cases hxg : x ∈ grid
  · exact ⟨x,hxg,le_rfl⟩
  have hlox : lo < x := lt_of_le_of_ne hlo.2 fun e => hxg (e ▸ hlo.1)
  have hxhi : x < hi := lt_of_le_of_ne hhi.2 fun e => hxg (e.symm ▸ hhi.1)
  have hempty : ∀ y ∈ grid, lo < y → y < hi → False := by
    intro y hy hly hyh
    rcases le_total y x with h | h
    · exact (not_lt_of_ge (Finset.le_max' left y (Finset.mem_filter.2 ⟨hy,h⟩))) hly
    · exact (not_lt_of_ge (Finset.min'_le right y (Finset.mem_filter.2 ⟨hy,h⟩))) hyh
  obtain ⟨_, hactive, i, hiEq⟩ := hden x hx
  rw [hiEq] at hactive
  have sameLeft (j : ι) : a j+b j*lo ≤ a i+b i*lo := by
    by_contra! h
    have hs : b i ≠ b j := by
      intro e
      rw [e] at h
      have hh := hactive j
      rw [e] at hh
      linarith only [h,hh]
    let f (y : ℝ) := a i+b i*y-(a j+b j*y)
    have hf : Continuous f := by fun_prop
    have hz : 0 ∈ Icc (f lo) (f x) :=
      ⟨by dsimp [f]; linarith only [h], by dsimp [f]; linarith only [hactive j]⟩
    obtain ⟨y, hy, he⟩ := intermediate_value_Icc hlox.le hf.continuousOn hz
    change f y=0 at he
    have hyl : lo < y := by
      apply lt_of_le_of_ne hy.1
      intro e
      subst y
      dsimp [f] at he
      linarith only [h,he]
    have hy' : y ∈ Icc l u :=
      ⟨(hgrid lo hlo.1).1.trans hy.1,hy.2.trans hx.2⟩
    have hh : a i+b i*y=a j+b j*y := by dsimp [f] at he; linarith only [he]
    exact hempty y (hroot i j y hy' hs hh) hyl (hy.2.trans_lt hxhi)
  have sameRight (j : ι) : a j+b j*hi ≤ a i+b i*hi := by
    by_contra! h
    have hs : b i ≠ b j := by
      intro e
      rw [e] at h
      have hh := hactive j
      rw [e] at hh
      linarith only [h,hh]
    let f (y : ℝ) := a j+b j*y-(a i+b i*y)
    have hf : Continuous f := by fun_prop
    have hz : 0 ∈ Icc (f x) (f hi) :=
      ⟨by dsimp [f]; linarith only [hactive j], by dsimp [f]; linarith only [h]⟩
    obtain ⟨y, hy, he⟩ := intermediate_value_Icc hxhi.le hf.continuousOn hz
    change f y=0 at he
    have hyh : y < hi := by
      apply lt_of_le_of_ne hy.2
      intro e
      subst y
      dsimp [f] at he
      linarith only [h,he]
    have hy' : y ∈ Icc l u :=
      ⟨hx.1.trans hy.1,hy.2.trans (hgrid hi hhi.1).2⟩
    have hh : a i+b i*y=a j+b j*y := by dsimp [f] at he; linarith only [he]
    exact hempty y (hroot i j y hy' hs hh) (hlox.trans_le hy.1) hyh
  have hEq {y : ℝ} (hy : y ∈ Icc l u) (hm : ∀ j, a j+b j*y ≤ a i+b i*y) :
      den y=a i+b i*y := by
    obtain ⟨_, hdom, j, he⟩ := hden y hy
    exact le_antisymm (he ▸ hm j) (hdom i)
  have helo := hEq (hgrid lo hlo.1) sameLeft
  have hehi := hEq (hgrid hi hhi.1) sameRight
  have hfinal := affine_ratio_endpoints (p := p) (q := q) (r := a i) (s := b i)
    (show x ∈ Icc lo hi from ⟨hlox.le,hxhi.le⟩)
    (helo ▸ (hden lo (hgrid lo hlo.1)).1) (hehi ▸ (hden hi (hgrid hi hhi.1)).1)
    (hiEq ▸ (hden x hx).1)
  rw [← helo, ← hehi, ← hiEq] at hfinal
  by_cases hcomp : |p+q*lo|/den lo ≤ |p+q*hi|/den hi
  · exact ⟨hi,hhi.1,by simpa only [max_eq_right hcomp] using hfinal⟩
  · exact ⟨lo,hlo.1,by simpa only [max_eq_left (le_of_not_ge hcomp)] using hfinal⟩

/-- The crossing of distinct affine slopes is a single explicit point. -/
theorem affine_crossing {a b c d x : ℝ} (hne : b ≠ d)
    (h : a+b*x=c+d*x) : x=(c-a)/(b-d) := by
  apply (eq_div_iff (sub_ne_zero.mpr hne)).2
  linarith only [h, show x*(b-d)=b*x-d*x by ring]

/-- The largest affine coefficient determines the end of a feasible ray. -/
theorem ray_box_scale {ι : Type*} (a : ι → ℝ) {m t : ℝ}
    (hm : 0 < m) (ht : 0 ≤ t) (hmax : ∀ i, |a i| ≤ m)
    (he : ∃ i, |a i| = m) :
    (∀ i, |t*a i| ≤ 1) ↔ t ≤ 1/m := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := he
    apply (le_div_iff₀ hm).2
    simpa only [abs_mul, abs_of_nonneg ht, hi] using h i
  · intro h i
    rw [abs_mul, abs_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_left (hmax i) ht).trans ((le_div_iff₀ hm).1 h)

/-- When the common shift is free, two extreme slopes give the entire
interval of feasible shifts. -/
theorem free_shift_interval {ι : Type*} (a : ι → ℝ) {lo hi t z : ℝ}
    (ht : 0 ≤ t) (bounds : ∀ i, lo ≤ a i ∧ a i ≤ hi)
    (hl : ∃ i, a i=lo) (hh : ∃ i, a i=hi) :
    (∀ i, |t*a i+z| ≤ 1) ↔ -1-t*lo ≤ z ∧ z ≤ 1-t*hi := by
  constructor
  · intro h
    obtain ⟨il, el⟩ := hl
    obtain ⟨ih, eh⟩ := hh
    have h1 := (abs_le.mp (h il)).1
    have h2 := (abs_le.mp (h ih)).2
    rw [el] at h1
    rw [eh] at h2
    exact ⟨by linarith only [h1],by linarith only [h2]⟩
  · intro h i
    have h1 := mul_le_mul_of_nonneg_left (bounds i).1 ht
    have h2 := mul_le_mul_of_nonneg_left (bounds i).2 ht
    exact abs_le.mpr ⟨by linarith only [h.1,h1], by linarith only [h.2,h2]⟩

/-- In the free-shift case the endpoint on the ray and the two zero-ray
corners bound the value of the whole feasible triangle. -/
theorem free_shift_triangle_max {lo hi t z G H : ℝ}
    (hgap : lo < hi) (ht : 0 ≤ t) (hl : -1-t*lo ≤ z) (hh : z ≤ 1-t*hi) :
    |G*t+H*z| ≤ max |H| |(2*G-H*(hi+lo))/(hi-lo)| := by
  let T := 2/(hi-lo)
  have hd : 0 < hi-lo := sub_pos.2 hgap
  have htT : t ≤ T := (le_div_iff₀ hd).2 (by linarith only [hl,hh])
  have ht0 : t ∈ Icc 0 T := ⟨ht,htT⟩
  have hsum : T*(hi-lo)=2 := div_mul_cancel₀ _ hd.ne'
  have htip : G*T+H*(-1-T*lo)=(2*G-H*(hi+lo))/(hi-lo) := by
    apply (eq_div_iff hd.ne').2
    linear_combination (G-H*lo)*hsum
  have htip' : G*T+H*(1-T*hi)=G*T+H*(-1-T*lo) := by
    linear_combination -H*hsum
  have hbase (p q : ℝ) {l u x : ℝ} (hx : x ∈ Icc l u) :
      |p+q*x| ≤ max |p+q*l| |p+q*u| := by
    simpa using affine_ratio_endpoints (p := p) (q := q) (r := 1) (s := 0) hx
      (by norm_num) (by norm_num) (by norm_num)
  have hb := hbase (G*t) H (show z ∈ Icc (-1-t*lo) (1-t*hi) from ⟨hl,hh⟩)
  apply hb.trans
  apply max_le
  · have h := hbase (-H) (G-H*lo) ht0
    convert h using 1
    · congr 1
      ring
    · simp only [mul_zero, add_zero, abs_neg]
      rw [← htip]
      congr 2
      ring
  · have h := hbase H (G-H*hi) ht0
    convert h using 1
    · congr 1
      ring
    · simp only [mul_zero, add_zero]
      rw [← htip, ← htip']
      congr 2
      ring

#print axioms KKM.SprayVertexOptimization.box_maximum
#print axioms KKM.SprayVertexOptimization.signed_triangle_masses
#print axioms KKM.SprayVertexOptimization.vertex_score_sum
#print axioms KKM.SprayVertexOptimization.matched_price_bound
#print axioms KKM.SprayVertexOptimization.affine_ratio_endpoints
#print axioms KKM.SprayVertexOptimization.envelope_ratio_candidates

#print axioms KKM.SprayVertexOptimization.affine_crossing
#print axioms KKM.SprayVertexOptimization.ray_box_scale
#print axioms KKM.SprayVertexOptimization.free_shift_interval
#print axioms KKM.SprayVertexOptimization.free_shift_triangle_max

end KKM.SprayVertexOptimization
