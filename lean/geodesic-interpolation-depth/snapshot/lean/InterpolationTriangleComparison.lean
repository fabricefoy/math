import InterpolationGramPositivity
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.Deriv

/-! The model estimate for the vertex-to-side triangle comparison. -/

open Set Filter Real
open scoped Topology unitInterval

namespace KKM.InterpolationTreeClipping

noncomputable section

private theorem cosh_sinh_bounds {s : ℝ} (hs : 0 ≤ s) :
    sinh s ≤ s * cosh s ∧ s * cosh s ≤ (1 + s^2/3) * sinh s := by
  have hF (x : ℝ) : HasDerivAt (fun y => y*cosh y-sinh y) (x*sinh x) x := by
    convert ((hasDerivAt_id x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x) using 1; simp only [id_eq]; ring
  have hF₀ (x : ℝ) (hx : 0 ≤ x) : 0 ≤ x*cosh x-sinh x := by
    have hm : MonotoneOn (fun y : ℝ => y*cosh y-sinh y) (Ici 0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun x _ => (hF x).continuousAt.continuousWithinAt)
        (fun x _ => (hF x).hasDerivWithinAt)
      intro y hy
      exact mul_nonneg (interior_subset hy) (sinh_nonneg_iff.2 (interior_subset hy))
    simpa using hm (show (0:ℝ) ∈ Ici 0 by exact (le_rfl : (0:ℝ) ≤ 0)) hx hx
  have hG (x : ℝ) : HasDerivAt (fun y => (1+y^2/3)*sinh y-y*cosh y)
      ((x/3)*(x*cosh x-sinh x)) x := by
    convert ((((hasDerivAt_id x).pow 2).div_const 3).const_add 1).mul (hasDerivAt_sinh x)
      |>.sub ((hasDerivAt_id x).mul (hasDerivAt_cosh x)) using 1; simp only [id_eq]; ring
  have hm : MonotoneOn (fun y : ℝ => (1+y^2/3)*sinh y-y*cosh y) (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (hG x).continuousAt.continuousWithinAt)
      (fun x _ => (hG x).hasDerivWithinAt)
    intro y hy
    have hy' : 0 ≤ y := interior_subset hy
    exact mul_nonneg (by positivity) (hF₀ y hy')
  have hh := hm (show (0:ℝ) ∈ Ici 0 by exact (le_rfl : (0:ℝ) ≤ 0)) hs hs
  simp only [sinh_zero,zero_mul,mul_zero,sub_zero] at hh
  exact ⟨sub_nonneg.mp (hF₀ s hs),sub_nonneg.mp hh⟩

/-- Inverse to cosh on the nonnegative ray, extended continuously to ℝ. -/
def modelAcosh (z : ℝ) : ℝ := arsinh (√(z^2-1))

private theorem continuous_modelAcosh : Continuous modelAcosh :=
  ((continuous_id.pow 2).sub continuous_const).sqrt.arsinh

private theorem modelAcosh_nonneg (z : ℝ) : 0 ≤ modelAcosh z :=
  arsinh_nonneg_iff.mpr (sqrt_nonneg _)

private theorem cosh_modelAcosh {z : ℝ} (hz : 1 ≤ z) : cosh (modelAcosh z) = z := by
  have hz' : 0 ≤ z := by linarith
  have hsq : 0 ≤ z^2-1 := by nlinarith [sq_nonneg (z-1)]
  unfold modelAcosh
  rw [cosh_arsinh,sq_sqrt hsq,show 1 + (z^2-1) = z^2 by ring,sqrt_sq hz']

private theorem modelAcosh_cosh {z : ℝ} (hz : 0 ≤ z) : modelAcosh (cosh z) = z := by
  have h := cosh_modelAcosh (one_le_cosh z)
  have h₁ := cosh_le_cosh.1 h.le
  have h₂ := cosh_le_cosh.1 h.ge
  rw [abs_of_nonneg (modelAcosh_nonneg _),abs_of_nonneg hz] at h₁ h₂
  exact le_antisymm h₁ h₂

private theorem modelAcosh_mono {x y : ℝ} (hx : 1 ≤ x) (h : x ≤ y) :
    modelAcosh x ≤ modelAcosh y := by
  have h' : cosh (modelAcosh x) ≤ cosh (modelAcosh y) := by
    rwa [cosh_modelAcosh hx,cosh_modelAcosh (hx.trans h)]
  have h'' := cosh_le_cosh.1 h'
  simpa only [abs_of_nonneg (modelAcosh_nonneg _)] using h''

private theorem hasDerivAt_modelAcosh {z : ℝ} (hz : 1 < z) :
    HasDerivAt modelAcosh (1/sinh (modelAcosh z)) z := by
  have hsq : 0 < z^2-1 := by nlinarith [sq_nonneg (z-1)]
  have hc : √(1 + (√(z^2-1))^2) = z := by
    rw [sq_sqrt hsq.le,show 1 + (z^2-1) = z^2 by ring,sqrt_sq (by linarith : 0 ≤ z)]
  have h := (((hasDerivAt_id z).pow 2).sub_const 1).sqrt hsq.ne'
  have h' := h.arsinh
  simp only [id_eq,smul_eq_mul,Nat.cast_ofNat,show (2:ℕ)-1 = 1 by decide,pow_one,mul_one,hc] at h'
  convert h' using 1
  unfold modelAcosh
  rw [sinh_arsinh]
  field_simp [(sqrt_pos.2 hsq).ne',show z ≠ 0 by linarith]

private theorem hasDerivAt_radius {C : ℝ → ℝ} {C' t : ℝ} (h : HasDerivAt C C' t)
    (ht : 1 < C t) :
    HasDerivAt (fun u => modelAcosh (C u)) (C'/sinh (modelAcosh (C t))) t := by
  convert (hasDerivAt_modelAcosh ht).comp t h using 1
  ring

/-- Hyperboloid vertex-to-side comparison profile at curvature -1.
The three arguments are the three side lengths, with l the interpolated side. -/
def hyperbolicProfile (a b l t : ℝ) : ℝ :=
  (sinh ((1-t)*l)*cosh a+sinh (t*l)*cosh b)/sinh l

private def profileDerivative (a b l t : ℝ) : ℝ :=
  ((-l)*cosh ((1-t)*l)*cosh a+l*cosh (t*l)*cosh b)/sinh l

private theorem hasDerivAt_profile (a b l t : ℝ) :
    HasDerivAt (hyperbolicProfile a b l) (profileDerivative a b l t) t := by
  have h₁ := (((hasDerivAt_id t).const_sub 1).mul_const l).sinh.mul_const (cosh a)
  have h₂ := ((hasDerivAt_id t).mul_const l).sinh.mul_const (cosh b)
  convert (h₁.add h₂).div_const (sinh l) using 1;
    simp [hyperbolicProfile,profileDerivative,mul_comm,mul_left_comm]

private theorem hasDerivAt_profileDerivative (a b l t : ℝ) :
    HasDerivAt (profileDerivative a b l) (l^2*hyperbolicProfile a b l t) t := by
  have h₁ := (((((hasDerivAt_id t).const_sub 1).mul_const l).cosh).const_mul (-l)).mul_const (cosh a)
  have h₂ := ((((hasDerivAt_id t).mul_const l).cosh).const_mul l).mul_const (cosh b)
  convert (h₁.add h₂).div_const (sinh l) using 1
  simp only [hyperbolicProfile,id_eq]
  ring

private theorem profile_endpoints {a b l : ℝ} (hl : 0 < l) :
    hyperbolicProfile a b l 0 = cosh a ∧ hyperbolicProfile a b l 1 = cosh b := by
  constructor <;> simp [hyperbolicProfile,(sinh_pos_iff.2 hl).ne']

private theorem profile_bounds {a b l A t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 < l)
    (hab : a ≤ A) (hbb : b ≤ A) (h₁ : a ≤ b+l) (h₂ : l ≤ a+b)
    (ht : t ∈ Icc (0:ℝ) 1) :
    1 ≤ hyperbolicProfile a b l t ∧ hyperbolicProfile a b l t ≤ cosh A := by
  let u := (1-t)*l
  let v := t*l
  have hu : 0 ≤ u := mul_nonneg (sub_nonneg.mpr ht.2) hl.le
  have hv : 0 ≤ v := mul_nonneg ht.1 hl.le
  have huv : u+v = l := by dsimp [u,v]; ring
  have hsl := sinh_pos_iff.2 hl
  have hca : cosh a ≤ cosh A := cosh_le_cosh.2 (by simpa [abs_of_nonneg ha,abs_of_nonneg (ha.trans hab)] using hab)
  have hcb : cosh b ≤ cosh A := cosh_le_cosh.2 (by simpa [abs_of_nonneg hb,abs_of_nonneg (hb.trans hbb)] using hbb)
  have hcl : cosh (a-l) ≤ cosh b := cosh_le_cosh.2 (by
    rw [abs_of_nonneg hb,abs_le]
    constructor <;> linarith)
  have he : sinh u*cosh a+sinh v*cosh (a-l) = sinh l*cosh (a-v) := by
    calc
      _ = sinh u*cosh ((a-v)+v)+sinh v*cosh ((a-v)-u) := by
        rw [sub_add_cancel,show a-v-u = a-l by linarith only [huv]]
      _ = sinh (u+v)*cosh (a-v) := by rw [sinh_add,cosh_add (a-v) v,cosh_sub (a-v) u]; ring
      _ = _ := by rw [huv]
  have hsum : sinh u+sinh v ≤ sinh l := by
    rw [← huv,sinh_add]
    have h₁' := mul_le_mul_of_nonneg_left (one_le_cosh v) (sinh_nonneg_iff.2 hu)
    have h₂' := mul_le_mul_of_nonneg_right (one_le_cosh u) (sinh_nonneg_iff.2 hv)
    linarith only [h₁',h₂']
  change 1 ≤ (sinh u*cosh a+sinh v*cosh b)/sinh l ∧
    (sinh u*cosh a+sinh v*cosh b)/sinh l ≤ cosh A
  constructor
  · apply (le_div_iff₀ hsl).2
    calc
      _ ≤ sinh l*cosh (a-v) := by simpa using mul_le_mul_of_nonneg_left (one_le_cosh (a-v)) hsl.le
      _ ≤ _ := by rw [← he]; gcongr
  · apply (div_le_iff₀ hsl).2
    calc
      _ ≤ sinh u*cosh A+sinh v*cosh A :=
        add_le_add (mul_le_mul_of_nonneg_left hca (sinh_nonneg_iff.2 hu))
          (mul_le_mul_of_nonneg_left hcb (sinh_nonneg_iff.2 hv))
      _ ≤ _ := by rw [← add_mul,mul_comm (cosh A)]; exact mul_le_mul_of_nonneg_right hsum (cosh_pos _).le

/-- Bound the squared-distance defect of a positive cosh profile. The
monotonicity of cosh confines the radius throughout the segment. -/
private theorem positive_profile_defect {C C' : ℝ → ℝ} (hC : Continuous C) (l M : ℝ)
    (h₁ : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt C (C' t) t)
    (h₂ : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt C' (l^2*C t) t)
    (hpos : ∀ t ∈ Ioo (0:ℝ) 1, 1 < C t)
    (hM : ∀ t ∈ Ioo (0:ℝ) 1, C t ≤ cosh M) (hM₀ : 0 ≤ M)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (1-t)*modelAcosh (C 0)^2+t*modelAcosh (C 1)^2-modelAcosh (C t)^2 ≤
      (1+M^2/3)*((1-t)*t*l^2) := by
  let r := fun t => modelAcosh (C t)
  let w := fun t => C' t/sinh (r t)
  let q := fun t => r t*cosh (r t)/sinh (r t)
  let H := (1+M^2/3)*l^2
  have hr (t) (ht : t ∈ Ioo (0:ℝ) 1) : 0 < r t := by
    have hc := cosh_modelAcosh (hpos t ht).le
    have h : 0 ≤ r t := modelAcosh_nonneg _
    apply lt_of_le_of_ne h
    intro he
    rw [show modelAcosh (C t) = 0 from he.symm,cosh_zero] at hc
    exact (hpos t ht).ne' hc.symm
  have hr' (t) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt r (w t) t :=
    hasDerivAt_radius (h₁ t ht) (hpos t ht)
  have hw' (t) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt w (cosh (r t)/sinh (r t)*(l^2-(w t)^2)) t := by
    have hn := (sinh_pos_iff.2 (hr t ht)).ne'
    have h := (h₂ t ht).div ((hr' t ht).sinh) hn
    convert h using 1
    rw [← cosh_modelAcosh (hpos t ht).le]
    dsimp only [w,r] at hn ⊢
    field_simp [hn]
    ring
  let f := fun t => r t^2-H*t^2
  let f' := fun t => 2*r t*w t-H*2*t
  let f'' := fun t => 2*(q t*l^2+(1-q t)*(w t)^2-H)
  have hconc : ConcaveOn ℝ (Icc (0:ℝ) 1) f := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (f' := f') (f'' := f'') (convex_Icc 0 1)
    · exact ((continuous_modelAcosh.comp hC).pow 2 |>.sub
        (continuous_const.mul (continuous_id.pow 2))).continuousOn
    · rw [interior_Icc]
      intro s hs
      apply HasDerivAt.hasDerivWithinAt
      convert ((hr' s hs).pow 2).sub (((hasDerivAt_id s).pow 2).const_mul H) using 1
      simp only [f',id_eq]
      ring
    · rw [interior_Icc]
      intro s hs
      apply HasDerivAt.hasDerivWithinAt
      convert (((hr' s hs).mul (hw' s hs)).const_mul 2).sub
        ((hasDerivAt_id s).const_mul (H*2)) using 1
      · funext u; simp only [f',id_eq]; ring
      · dsimp only [f'',q]; ring
    · rw [interior_Icc]
      intro s hs
      have hn := sinh_pos_iff.2 (hr s hs)
      have hQ : 1 ≤ q s := (le_div_iff₀ hn).2 (by
        rw [one_mul]
        exact (cosh_sinh_bounds (hr s hs).le).1)
      have hRM : r s ≤ M := by
        rw [← modelAcosh_cosh hM₀]
        exact modelAcosh_mono (hpos s hs).le (hM s hs)
      have hQ' : q s ≤ 1+M^2/3 := by
        apply (div_le_iff₀ hn).2
        have hsq := pow_le_pow_left₀ (hr s hs).le hRM 2
        exact (cosh_sinh_bounds (hr s hs).le).2.trans
          (mul_le_mul_of_nonneg_right (by linarith only [hsq]) hn.le)
      have hA := mul_le_mul_of_nonneg_right hQ' (sq_nonneg l)
      have hB := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hQ) (sq_nonneg (w s))
      dsimp [f'', H]
      linarith only [hA,hB]
  have h := hconc.2 (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
    (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩) (sub_nonneg.mpr ht.2) ht.1
    (show 1-t+t=1 by ring)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add] at h
  dsimp only [f] at h
  norm_num only [zero_pow,one_pow,mul_zero,mul_one,sub_zero] at h
  change (1-t)*r 0^2+t*r 1^2-r t^2 ≤ _
  dsimp only [H] at h
  linarith only [h]

/-- In curvature -1 the squared-distance interpolation defect is bounded by
(1+A²/3) times the Euclidean split cost, including sides through the vertex. -/
theorem hyperbolic_defect {a b l A t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 < l)
    (hab : a ≤ A) (hbb : b ≤ A) (h₁ : a ≤ b+l) (h₂ : l ≤ a+b)
    (ht : t ∈ Icc (0:ℝ) 1) :
    (1-t)*a^2+t*b^2-modelAcosh (hyperbolicProfile a b l t)^2 ≤
      (1+A^2/3)*((1-t)*t*l^2) := by
  let C := hyperbolicProfile a b l
  let C' := profileDerivative a b l
  have hC : Continuous C := continuous_iff_continuousAt.2
    (fun s => (hasDerivAt_profile a b l s).continuousAt)
  have hbc (s) (hs : s ∈ Icc (0:ℝ) 1) := profile_bounds ha hb hl hab hbb h₁ h₂ hs
  let M := fun e : ℝ => modelAcosh (e*cosh A)
  have h (e : ℝ) (he : 1 < e) :
      (1-t)*modelAcosh (e*C 0)^2+t*modelAcosh (e*C 1)^2-modelAcosh (e*C t)^2 ≤
        (1+(M e)^2/3)*((1-t)*t*l^2) := by
    have he₀ : 0 ≤ e := by linarith
    refine positive_profile_defect (C' := fun s => e*C' s) (continuous_const.mul hC) l (M e)
      (fun s _ => (hasDerivAt_profile a b l s).const_mul e) (fun s _ => ?_)
      (fun s hs => he.trans_le ?_) (fun s hs => ?_) (modelAcosh_nonneg _) ht
    · convert (hasDerivAt_profileDerivative a b l s).const_mul e using 1
      ring
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left (hbc s (Ioo_subset_Icc_self hs)).1 he₀
    · have h₀ : 1 ≤ e*cosh A := by
        simpa only [one_mul] using mul_le_mul he.le (one_le_cosh A) zero_le_one he₀
      rw [show M e = modelAcosh (e*cosh A) from rfl,cosh_modelAcosh h₀]
      exact mul_le_mul_of_nonneg_left (hbc s (Ioo_subset_Icc_self hs)).2 he₀
  have hCont (x : ℝ) : Continuous (fun e : ℝ => modelAcosh (e*x)^2) :=
    (continuous_modelAcosh.comp (continuous_id.mul continuous_const)).pow 2
  have hleft : Continuous (fun e : ℝ => (1-t)*modelAcosh (e*C 0)^2+
      t*modelAcosh (e*C 1)^2-modelAcosh (e*C t)^2) :=
    ((continuous_const.mul (hCont (C 0))).add
      (continuous_const.mul (hCont (C 1)))).sub (hCont (C t))
  have hright : Continuous (fun e : ℝ => (1+(M e)^2/3)*((1-t)*t*l^2)) :=
    (continuous_const.add ((hCont (cosh A)).div_const 3)).mul continuous_const
  have hf := le_of_tendsto_of_tendsto
    ((hleft.tendsto 1).mono_left nhdsWithin_le_nhds :
      Tendsto _ (𝓝[>] (1:ℝ)) _)
    ((hright.tendsto 1).mono_left nhdsWithin_le_nhds) (by
      filter_upwards [show ∀ᶠ e : ℝ in 𝓝[>] (1:ℝ), 1 < e from self_mem_nhdsWithin] with e he
      exact h e he)
  obtain ⟨he₀,he₁⟩ := profile_endpoints (a := a) (b := b) hl
  simpa only [one_mul,M,C,he₀,he₁,modelAcosh_cosh ha,modelAcosh_cosh hb,
    modelAcosh_cosh (ha.trans hab)] using hf

/-- In the unit hyperboloid, normalize the interpolated side to
(cosh(t*l), sinh(t*l), 0). A comparison vertex (cosh a, z, w) exists for
every triangle of side lengths a, b, l, including degenerate triangles.
Its negative Lorentz product with the side point is the cosh profile. -/
theorem hyperbolic_comparison_triangle {a b l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 < l)
    (h₁ : a ≤ b+l) (h₂ : l ≤ a+b) (h₃ : b ≤ a+l) :
    ∃ z w : ℝ, cosh a^2-z^2-w^2 = 1 ∧
      cosh a*cosh l-z*sinh l = cosh b ∧
      ∀ t : ℝ, hyperbolicProfile a b l t = cosh a*cosh (t*l)-z*sinh (t*l) := by
  let z := (cosh a*cosh l-cosh b)/sinh l
  have hn := sinh_pos_iff.2 hl
  have hl₁ : cosh (a-l) ≤ cosh b := cosh_le_cosh.2 (by
    rw [abs_of_nonneg hb,abs_le]
    constructor <;> linarith)
  have hl₂ : cosh b ≤ cosh (a+l) := cosh_le_cosh.2 (by
    rwa [abs_of_nonneg hb,abs_of_nonneg (add_nonneg ha hl.le)])
  have hz : |z| ≤ sinh a := by
    rw [abs_le]
    constructor
    · apply (le_div_iff₀ hn).2
      rw [cosh_add] at hl₂
      linarith only [hl₂]
    · apply (div_le_iff₀ hn).2
      rw [cosh_sub] at hl₁
      linarith only [hl₁]
  have hs : 0 ≤ sinh a^2-z^2 := sub_nonneg.mpr (sq_le_sq.2
    (by simpa only [abs_of_nonneg (sinh_nonneg_iff.2 ha)] using hz))
  refine ⟨z,√(sinh a^2-z^2),?_,?_,?_⟩
  · rw [sq_sqrt hs,cosh_sq']
    ring
  · dsimp only [z]
    rw [div_mul_cancel₀ _ hn.ne']
    ring
  · intro t
    unfold hyperbolicProfile
    rw [show (1-t)*l = l-t*l by ring,sinh_sub]
    dsimp only [z]
    field_simp [hn.ne']
    ring

/-- The normalized unit-hyperboloid side has parameter distance
|u-v|*l in the Lorentz-product distance formula. -/
theorem hyperbolic_side_speed (l u v : ℝ) :
    modelAcosh (cosh (u*l)*cosh (v*l)-sinh (u*l)*sinh (v*l)) = |(u-v)*l| := by
  rw [← cosh_sub,show u*l-v*l = (u-v)*l by ring]
  rw [← cosh_abs ((u-v)*l),modelAcosh_cosh (abs_nonneg _)]

/-- Regression for the degenerate triangle whose midpoint is the vertex. -/
theorem hyperbolic_model_crosses_vertex {a : ℝ} (ha : 0 < a) :
    modelAcosh (hyperbolicProfile a a (2*a) (1/2)) = 0 := by
  have hs := (sinh_pos_iff.2 (by linarith : 0 < 2*a)).ne'
  have he : hyperbolicProfile a a (2*a) (1/2) = 1 := by
    unfold hyperbolicProfile
    rw [show (1-1/2)*(2*a) = a by ring,show (1/2:ℝ)*(2*a) = a by ring]
    apply (div_eq_one_iff_eq hs).2
    rw [show 2*a = a+a by ring,sinh_add]
    ring
  rw [he,← cosh_zero,modelAcosh_cosh le_rfl]

/-- Squared vertex-to-side distance in the Euclidean comparison triangle. -/
def euclideanModelSq (a b l t : ℝ) : ℝ := (1-t)*a^2+t*b^2-(1-t)*t*l^2

/-- Squared vertex-to-side distance in the comparison model of curvature -K,
for positive K and positive length of the interpolated side. -/
def hyperbolicModelSq (K a b l t : ℝ) : ℝ :=
  modelAcosh (hyperbolicProfile (√K*a) (√K*b) (√K*l) t)^2/K

variable {X : Type*} [MetricSpace X]

theorem euclideanModelSq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p x y : E) (t : I) :
    euclideanModelSq (dist x p) (dist y p) (dist x y) t =
      dist ((euclidean E).interp x y t) p^2 :=
  (euclidean_flat E x y p t).symm

/-- The vertex-to-side clause of CAT(0), written in Euclidean side lengths. -/
def CatZeroVertexComparison (g : Interpolation X) : Prop :=
  ∀ p x y (t : I), dist (g.interp x y t) p^2 ≤
    euclideanModelSq (dist x p) (dist y p) (dist x y) t

/-- The vertex-to-side clause of CBB(-K), with the flat and negative models
written in side lengths. The zero side is handled by the segment laws. -/
structure CbbVertexComparison (g : Interpolation X) (K : ℝ) : Prop where
  flat : K = 0 → ∀ p x y (t : I),
    euclideanModelSq (dist x p) (dist y p) (dist x y) t ≤ dist (g.interp x y t) p^2
  negative : 0 < K → ∀ p x y (t : I), x ≠ y →
    hyperbolicModelSq K (dist x p) (dist y p) (dist x y) t ≤ dist (g.interp x y t) p^2

/-- Equation (1), including the flat model, a zero-length side, and endpoint
parameters. The model comparison supplies only the vertex-to-side ordering. -/
theorem squareComparison_of_triangleComparison {g : Interpolation X} {K : ℝ}
    (hK : 0 ≤ K) (hcat : CatZeroVertexComparison g) (hcbb : CbbVertexComparison g K) :
    SquareComparison g K := by
  constructor
  · intro p x y t
    have h := hcat p x y t
    unfold euclideanModelSq at h
    unfold splitCost
    linarith only [h]
  · intro p x y t R hx hy
    rcases hK.eq_or_lt with hk | hk
    · have hz := hk.symm
      have h := hcbb.flat hz p x y t
      unfold euclideanModelSq at h
      simp only [hz,zero_mul,zero_div,add_zero,one_mul,splitCost]
      linarith only [h]
    by_cases hxy : x = y
    · subst y
      change _ - dist (g.point x x t) p^2 ≤ _
      rw [g.same x t.2]
      simp only [splitCost,dist_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
      ring_nf
      exact le_rfl
    let k := √K
    let a := dist x p
    let b := dist y p
    let l := dist x y
    let P := modelAcosh (hyperbolicProfile (k*a) (k*b) (k*l) t)
    let d := dist (g.interp x y t) p
    have hk' : 0 < k := sqrt_pos.2 hk
    have hsq : k^2 = K := sq_sqrt hk.le
    have ha : 0 ≤ a := dist_nonneg
    have hb : 0 ≤ b := dist_nonneg
    have hl : 0 < l := dist_pos.2 hxy
    have h₁ : a ≤ b+l := by
      dsimp [a,b,l]; linarith only [dist_triangle x y p]
    have h₂ : l ≤ a+b := by
      dsimp [a,b,l]; simpa only [dist_comm p y] using dist_triangle x p y
    have hmodel := hyperbolic_defect (mul_nonneg hk'.le ha) (mul_nonneg hk'.le hb)
      (mul_pos hk' hl) (mul_le_mul_of_nonneg_left hx hk'.le)
      (mul_le_mul_of_nonneg_left hy hk'.le) (by rw [← mul_add]; gcongr)
      (by rw [← mul_add]; gcongr) t.2
    change (1-(t:ℝ))*(k*a)^2+(t:ℝ)*(k*b)^2-P^2 ≤
      (1+(k*R)^2/3)*((1-(t:ℝ))*(t:ℝ)*(k*l)^2) at hmodel
    simp only [mul_pow,hsq] at hmodel
    have hCompare := (div_le_iff₀ hk).1 (hcbb.negative hk p x y t hxy)
    change P^2 ≤ d^2*K at hCompare
    apply le_of_mul_le_mul_left _ hk
    change K*((1-(t:ℝ))*a^2+(t:ℝ)*b^2-d^2) ≤
      K*((1+K*R^2/3)*((1-(t:ℝ))*(t:ℝ)*l^2))
    linarith only [hmodel,hCompare]

/-- The finite-depth Hausdorff estimate from the two triangle comparisons. -/
theorem hausdorff_depth_bound_of_triangleComparison {g : Interpolation X} {K D : ℝ}
    {S : Set X} {o : X} (hK : 0 ≤ K) (hcat : CatZeroVertexComparison g)
    (hcbb : CbbVertexComparison g K) (hs : EndpointSpeed g)
    (hD : 0 < D) (hS : S.Nonempty) (ho : o ∈ HullStageDescent.hull g.interp S)
    (hdiam : ∀ x ∈ HullStageDescent.hull g.interp S, ∀ y ∈ HullStageDescent.hull g.interp S,
      dist x y ≤ D) {k : ℕ} (hk : 1 ≤ k) :
    Metric.hausdorffDist (HullStageDescent.stage g.interp S (Depth.schedule k))
      (closure (HullStageDescent.hull g.interp S)) ≤
      min D (2*Depth.constant K D*D/√(k:ℝ)) :=
  hausdorff_depth_bound_of_squareComparison (squareComparison_of_triangleComparison hK hcat hcbb)
    hs hK hD hS ho hdiam hk

end

end KKM.InterpolationTreeClipping

#print axioms KKM.InterpolationTreeClipping.hyperbolic_defect
#print axioms KKM.InterpolationTreeClipping.squareComparison_of_triangleComparison
#print axioms KKM.InterpolationTreeClipping.hausdorff_depth_bound_of_triangleComparison
#print axioms KKM.InterpolationTreeClipping.hyperbolic_comparison_triangle
