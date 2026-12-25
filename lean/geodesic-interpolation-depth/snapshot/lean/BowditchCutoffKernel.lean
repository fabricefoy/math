import BowditchAnderson

/-! Compactly supported smoothing kernels built from squared distance. -/

open Filter Metric Real Set
open scoped Topology unitInterval

namespace KKM.BowditchAnderson

open BowditchVisual BowditchDistanceJets InterpolationTreeClipping

noncomputable section

private def positivePower (n : ℕ) (r : ℝ) : ℝ := (max r 0)^n

private theorem hasDerivAt_positivePower (n : ℕ) (hn : 1 ≤ n) (r : ℝ) :
    HasDerivAt (positivePower (n+1)) ((n+1)*positivePower n r) r := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · have heq : positivePower (n+1) =ᶠ[𝓝 r] fun _ => (0:ℝ) := by
      filter_upwards [gt_mem_nhds h] with s hs
      simp [positivePower,max_eq_right hs.le]
    simpa [positivePower,max_eq_right h.le,zero_pow (by omega : n ≠ 0)]
      using (hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq heq
  · have ht : Tendsto (fun s : ℝ => positivePower n s) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (positivePower n) :=
        (continuous_id.max continuous_const).pow n
      have h := hc.continuousAt (x := (0:ℝ))
      have h₀ : positivePower n 0 = 0 := by simp [positivePower,zero_pow (by omega : n ≠ 0)]
      rw [ContinuousAt,h₀] at h
      exact h.mono_left nhdsWithin_le_nhds
    have he : slope (positivePower (n+1)) (0:ℝ) =ᶠ[𝓝[≠] 0] positivePower n := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs₀ : s ≠ 0 := hs
      rw [slope_def_field]
      simp only [positivePower,max_self,zero_pow (by omega : n+1 ≠ 0),sub_zero]
      by_cases h : 0 ≤ s
      · rw [max_eq_left h,pow_succ,mul_div_cancel_right₀ _ hs₀]
      · rw [max_eq_right (le_of_not_ge h),zero_pow (by omega : n+1 ≠ 0),
          zero_pow (by omega : n ≠ 0),zero_div]
    simpa [positivePower,zero_pow (by omega : n ≠ 0)] using
      (hasDerivAt_iff_tendsto_slope.mpr (ht.congr' he.symm))
  · have heq : positivePower (n+1) =ᶠ[𝓝 r] fun s : ℝ => s^(n+1) := by
      filter_upwards [lt_mem_nhds h] with s hs
      simp [positivePower,max_eq_left hs.le]
    simpa [positivePower,max_eq_left h.le] using
      ((hasDerivAt_id r).pow (n+1)).congr_of_eventuallyEq heq

variable {X : Type*} [MetricSpace X] {g : Interpolation X}

/-- A nonnegative unit-supported C² kernel. -/
def distanceKernel (p z : X) : ℝ := positivePower 3 (1-dist p z ^ 2)

@[continuity, fun_prop]
theorem continuous_distanceKernel : Continuous (fun p : X × X => distanceKernel p.1 p.2) := by
  unfold distanceKernel positivePower
  fun_prop

theorem distanceKernel_nonneg (p z : X) : 0 ≤ distanceKernel p z :=
  pow_nonneg (le_max_right _ _) _

theorem distanceKernel_le_one (p z : X) : distanceKernel p z ≤ 1 := by
  unfold distanceKernel positivePower
  exact pow_le_one₀ (le_max_right _ _) (max_le (by nlinarith [sq_nonneg (dist p z)]) zero_le_one)

theorem distanceKernel_zero {p z : X} (hz : 1 ≤ dist p z) : distanceKernel p z = 0 := by
  unfold distanceKernel positivePower
  rw [max_eq_right (by nlinarith only [hz, sq_nonneg (dist p z-1)]),zero_pow (by decide)]

theorem distanceKernel_ge {p z : X} (hz : dist p z ≤ 1/2) :
    (3/4:ℝ)^3 ≤ distanceKernel p z := by
  unfold distanceKernel positivePower
  have hh := (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mpr hz
  exact pow_le_pow_left₀ (by norm_num) ((by linarith only [hh] : (3/4:ℝ) ≤ 1-dist p z^2).trans
    (le_max_left _ _)) _

private theorem chord_squared_first (hs : ConstantSpeed g) {a b z : X} {t v : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (hv : HasDerivAt (fun s => dist (g.point a b s) z^2) v t) :
    |v| ≤ 2*dist (g.point a b t) z*dist a b := by
  let r := dist (g.point a b t) z
  let L := dist a b
  have hR : 0 ≤ r := dist_nonneg
  have hL : 0 ≤ L := dist_nonneg
  apply le_of_forall_pos_le_add
  intro ε hε
  let e := ε/(L+1)
  have he : 0 < e := div_pos hε (by linarith only [hL])
  have hR' : ContinuousAt (fun s => dist (g.point a b s) z) t :=
    ((g.continuousOn a b t ⟨ht.1.le,ht.2.le⟩).continuousAt
      (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)).dist continuousAt_const
  have hnear : ∀ᶠ s in 𝓝 t, dist (g.point a b s) z < r+e :=
    hR' (gt_mem_nhds (show r < r+e by linarith only [he]))
  have hC : 0 ≤ (2*r+e)*L := mul_nonneg (by linarith only [hR,he]) hL
  have H := hv.le_of_lip' hC (by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2,hnear] with s hs' hnear'
    have hds := hs a b ⟨s,hs'.1.le,hs'.2.le⟩ ⟨t,ht.1.le,ht.2.le⟩
    change dist (g.point a b s) (g.point a b t) = |s-t| * L at hds
    let q := dist (g.point a b s) z
    have hh := abs_dist_sub_le (g.point a b s) (g.point a b t) z
    change |q-r| ≤ _ at hh
    rw [hds] at hh
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    change |q^2-r^2| ≤ _
    rw [show q^2-r^2 = (q+r)*(q-r) by ring,abs_mul,
      abs_of_nonneg (add_nonneg dist_nonneg hR)]
    have h₁ : q+r ≤ 2*r+e := by change q < r+e at hnear'; linarith only [hnear']
    calc
      _ ≤ (2*r+e)*(|s-t| * L) :=
        mul_le_mul h₁ hh (abs_nonneg _) (by linarith only [hR,he])
      _ = _ := by ring)
  rw [Real.norm_eq_abs] at H
  have heL : e*L ≤ ε := by
    have heq : e*(L+1) = ε := div_mul_cancel₀ _ (by linarith only [hL])
    nlinarith only [heq,he]
  linarith only [H,heL,show (2*r+e)*L = 2*r*L+e*L by ring]

/-- Both kernel derivatives are uniformly bounded on a chord and supported
on the same closed unit ball as the kernel. -/
theorem distanceKernel_chord_jets (hs : ConstantSpeed g) {K : ℝ} (hK : 0 ≤ K)
    (hjets : SquaredChordComparison g K) (a b z : X) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    let f (s : ℝ) := distanceKernel (g.point a b s) z
    HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (deriv (deriv f) t) t ∧
      |deriv f t| ≤ 6*dist a b ∧
      |deriv (deriv f) t| ≤ (30+2*K)*dist a b^2 ∧
      (1 ≤ dist (g.point a b t) z → deriv f t = 0 ∧ deriv (deriv f) t = 0) := by
  let f (s : ℝ) := distanceKernel (g.point a b s) z
  let r := dist (g.point a b t) z
  let L := dist a b
  obtain ⟨dq,ddq,hq,hqq,hlo,hhi⟩ := hjets a b z t ht
  have h₁ : ∀ᶠ s in 𝓝 t, HasDerivAt (fun u => 1-dist (g.point a b u) z^2) (-dq s) s := by
    filter_upwards [hq] with s hs'
    simpa using (hasDerivAt_const s (1:ℝ)).sub hs'
  let P (n : ℕ) (s : ℝ) := positivePower n (1-dist (g.point a b s) z^2)
  have hd₃ : ∀ᶠ s in 𝓝 t, HasDerivAt f (3*P 2 s*(-dq s)) s := by
    filter_upwards [h₁] with s hs'
    convert (hasDerivAt_positivePower 2 (by norm_num) _).comp s hs' using 1 ; norm_num [f,P,distanceKernel]
  have hd₂ : HasDerivAt (P 2) (2*P 1 t*(-dq t)) t := by
    convert (hasDerivAt_positivePower 1 (by norm_num) _).comp t h₁.self_of_nhds using 1 ; norm_num [P]
  have H₁ := hd₃.self_of_nhds
  have H₂ : HasDerivAt (deriv f) (6*P 1 t*(dq t)^2-3*P 2 t*ddq) t := by
    have h := (hd₂.const_mul 3).mul hqq.neg
    convert h.congr_of_eventuallyEq (hd₃.mono fun _ hs' => hs'.deriv) using 1
    ring
  have hr : 0 ≤ r := dist_nonneg
  have hL : 0 ≤ L := dist_nonneg
  have hp₁ : 0 ≤ P 1 t := pow_nonneg (le_max_right _ _) _
  have hp₂ : 0 ≤ P 2 t := pow_nonneg (le_max_right _ _) _
  have hu₁ : P 1 t ≤ 1 := pow_le_one₀ (le_max_right _ _)
    (max_le (by change 1-r^2 ≤ 1; nlinarith only [sq_nonneg r]) zero_le_one)
  have hu₂ : P 2 t ≤ 1 := pow_le_one₀ (le_max_right _ _)
    (max_le (by change 1-r^2 ≤ 1; nlinarith only [sq_nonneg r]) zero_le_one)
  have zeros (hr' : 1 ≤ r) : P 1 t = 0 ∧ P 2 t = 0 := by
    have h : 1-r^2 ≤ 0 := by nlinarith only [hr', sq_nonneg (r-1)]
    have h' : 1-dist (g.point a b t) z^2 ≤ 0 := h
    simp [P,positivePower,max_eq_right h']
  change HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (deriv (deriv f) t) t ∧
    |deriv f t| ≤ 6*L ∧ |deriv (deriv f) t| ≤ (30+2*K)*L^2 ∧
    (1 ≤ r → deriv f t = 0 ∧ deriv (deriv f) t = 0)
  refine ⟨H₁.deriv ▸ H₁,H₂.deriv ▸ H₂,?_⟩
  rw [H₁.deriv,H₂.deriv]
  by_cases hr' : 1 ≤ r
  · have ⟨h₁,h₂⟩ := zeros hr'
    refine ⟨?_,?_,?_⟩ <;> simp [h₁,h₂] <;> positivity
  · have h' := chord_squared_first hs ht hq.self_of_nhds
    change |dq t| ≤ 2*r*L at h'
    have hq₂ : |dq t| ≤ 2*L :=
      h'.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hr')) hL])
    refine ⟨?_,?_,fun h => (hr' h).elim⟩
    · rw [abs_mul,abs_neg,abs_mul,abs_of_nonneg hp₂,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
      have h := mul_le_mul hu₂ hq₂ (abs_nonneg _) (by linarith only [hL])
      linarith only [h,show 3 * P 2 t * |dq t| = 3*(P 2 t * |dq t|) by ring]
    · have hr₂ := (sq_le_sq₀ hr zero_le_one).mpr (le_of_not_ge hr')
      change 2*L^2 ≤ ddq at hlo
      change ddq ≤ 2*(1+K*r^2/3)*L^2 at hhi
      have hsquare := (sq_le_sq₀ (abs_nonneg (dq t)) (by positivity : 0 ≤ 2*L)).mpr hq₂
      rw [sq_abs] at hsquare
      have hddq : 0 ≤ ddq := (by positivity : 0 ≤ 2*L^2).trans hlo
      have hA : 0 ≤ 6*P 1 t*(dq t)^2 := by positivity
      have hB : 0 ≤ 3*P 2 t*ddq := by positivity
      have hA' := mul_le_mul_of_nonneg_right hu₁ (sq_nonneg (dq t))
      have hB' := mul_le_mul_of_nonneg_right hu₂ hddq
      have hK' := mul_le_mul_of_nonneg_left hr₂ hK
      have hh := mul_le_mul_of_nonneg_right
        (show 2*(1+K*r^2/3) ≤ 2*(1+K/3) by nlinarith only [hK']) (sq_nonneg L)
      apply abs_le.mpr
      constructor <;> nlinarith only [hA,hB,hA',hB',hhi,hh,hsquare]

end
end KKM.BowditchAnderson
