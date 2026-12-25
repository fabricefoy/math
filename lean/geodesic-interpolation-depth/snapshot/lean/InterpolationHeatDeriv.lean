import InterpolationHeatSpace
/-! Derivatives on spatial segments and the two open time faces. The correction always uses the next predictable error. -/

open scoped Classical Topology
open Real Set
noncomputable section
namespace InterpolationHeat
variable {r start t s : ℝ}
def shade (r start t : ℝ) (x : Pt) (B : Tensor) :=
  potential t (sqr x) start r - half r start t x ⬝ᵥ B

def first (r start t : ℝ) (x d : Pt) (B : Tensor) :=
  -2*proj x d*U 1 r start t x - third r start t x d ⬝ᵥ B

def second (r start t : ℝ) (x d : Pt) (B : Tensor) :=
  2 * (half r start t x ⬝ᵥ outer d) - fourth r start t x d ⬝ᵥ B

theorem pot_eq (x : Pt) : potential t (sqr x) start r = U 0 r start t x := by
  simp [potential,U,M,lo,hi,K]

lemma ray_dx (x d : Pt) (i : Bool) (a : ℝ) :
    HasDerivAt (fun u => ray x d u i) (d i) a := by
  simpa only [one_mul] using ((hasDerivAt_id' a).mul_const (d i)).const_add (x i)

lemma sq_dx (x d : Pt) (a : ℝ) :
    HasDerivAt (fun u => sqr (ray x d u)) (2*proj (ray x d a) d) a := by
  convert ((ray_dx x d false a).pow 2).add ((ray_dx x d true a).pow 2) using 1
  simp [proj]
  ring

lemma proj_dx (x d : Pt) (a : ℝ) :
    HasDerivAt (fun u => proj (ray x d u) d) (sqr d) a := by
  convert ((ray_dx x d false a).mul_const (d false)).add
    ((ray_dx x d true a).mul_const (d true)) using 1
  unfold sqr
  ring

lemma derivU (v : Cell r start t) (m : ℕ) (x d : Pt) (a : ℝ) :
    HasDerivAt (fun u => U m r start t (ray x d u))
      (-U (m+1) r start t (ray x d a)*(2*proj (ray x d a) d)) a :=
  (dyM m _ v.pl v.pu).comp a (sq_dx x d a)

lemma dcomp (x d : Pt) (i : Bool × Bool) (a : ℝ) :
    HasDerivAt (fun u => comp (ray x d u) i) (crossV (ray x d a) d i) a :=
  (ray_dx x d i.1 a).mul (ray_dx x d i.2 a)

lemma dcross (x d : Pt) (i : Bool × Bool) (a : ℝ) :
    HasDerivAt (fun u => crossV (ray x d u) d i) (2*comp d i) a := by
  convert ((ray_dx x d i.2 a).const_mul (d i.1)).add
    ((ray_dx x d i.1 a).mul_const (d i.2)) using 1
  unfold comp
  ring

lemma half_dx (v : Cell r start t) (x d : Pt) (a : ℝ) (i : Bool × Bool) :
    HasDerivAt (fun u => half r start t (ray x d u) i)
      (third r start t (ray x d a) d i) a := by
  convert (((dcomp x d i a).const_mul 2).mul (derivU v 2 x d a)).sub
    ((derivU v 1 x d a).const_mul (diag i)) using 1
  unfold third
  norm_num
  ring

lemma third_dx (v : Cell r start t) (x d : Pt) (a : ℝ) (i : Bool × Bool) :
    HasDerivAt (fun u => third r start t (ray x d u) d i)
      (fourth r start t (ray x d a) d i) a := by
  convert ((((dcross x d i a).const_mul 2).mul (derivU v 2 x d a)).sub
    ((((dcomp x d i a).const_mul 4).mul (proj_dx x d a)).mul (derivU v 3 x d a))).add
      (((proj_dx x d a).const_mul (2*diag i)).mul (derivU v 2 x d a)) using 1
  unfold fourth
  norm_num
  ring

lemma dcontract {f : ℝ → Tensor} {g : Tensor} (B : Tensor) {a : ℝ}
    (hh : ∀ i, HasDerivAt (fun u => f u i) (g i) a) :
    HasDerivAt (fun u => f u ⬝ᵥ B) (g ⬝ᵥ B) a := by
  simpa only [dotProduct,Fintype.sum_prod_type,Fintype.sum_bool] using
    ((((hh (true,true)).mul_const (B (true,true))).add
      ((hh (true,false)).mul_const (B (true,false)))).add
      (((hh (false,true)).mul_const (B (false,true))).add
        ((hh (false,false)).mul_const (B (false,false)))))

lemma segment_first (v : Cell r start t) (x d : Pt) (B : Tensor) (a : ℝ) :
    HasDerivAt (fun u => shade r start t (ray x d u) B)
      (first r start t (ray x d a) d B) a := by
  simp only [shade,pot_eq]
  have hh := dcontract (f:=fun u => half r start t (ray x d u))
    (g:=third r start t (ray x d a) d) B (half_dx v x d a)
  convert (derivU v 0 x d a).sub hh using 1
  unfold first
  norm_num
  ring

lemma segment_second (v : Cell r start t) (x d : Pt) (B : Tensor) (a : ℝ) :
    HasDerivAt (fun u => first r start t (ray x d u) d B)
      (second r start t (ray x d a) d B) a := by
  have hh := dcontract (f:=fun u => third r start t (ray x d u) d)
    (g:=fourth r start t (ray x d a) d) B (third_dx v x d a)
  convert (((proj_dx x d a).const_mul (-2)).mul (derivU v 1 x d a)).sub hh using 1
  unfold second
  rw [proj_contract]
  norm_num
  ring

lemma half_time (v : Cell r start t) (x : Pt) {s : ℝ} (hs : t ≤ s) (hu : s ≤ 2)
    (hc : s-t ≤ 1) (i : Bool × Bool) :
    |half r start s x i - half r start t x i| ≤ 10/r^4*(s-t) := by
  have a := mdiff (m:=1) v.pos hs hu hc (sqr_nonneg x) start v.start_le
  have b := weighted_change v.pos hs hu hc (sqr_nonneg x) start v.start_le
  change |U 1 r start s x-U 1 r start t x| ≤ 2/r^4*(s-t) at a
  change sqr x * |U 2 r start s x-U 2 r start t x| ≤ 4/r^4*(s-t) at b
  unfold half
  rw [sub_sub_sub_comm,← mul_sub,← mul_sub]
  apply (abs_sub _ _).trans
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h₁ := mul_le_mul_of_nonneg_right (composition x i)
    (abs_nonneg (U 2 r start s x-U 2 r start t x))
  have h₂ := mul_le_mul_of_nonneg_right (diag_le i)
    (abs_nonneg (U 1 r start s x-U 1 r start t x))
  simp only [div_eq_mul_inv] at *
  linarith only [a,b,h₁,h₂]

lemma half_space (v : Cell r start t) (x d : Pt) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (i : Bool × Bool) :
    |half r start t (ray x d u) i - half r start t x i| ≤ 20/r^3*√(sqr d) := by
  let f := fun a => half r start t (ray x d a) i
  have hb (a : ℝ) : ‖deriv f a‖ ≤ 20/r^3*√(sqr d) := by
    rw [show deriv f a = _ from (half_dx v x d a i).deriv,Real.norm_eq_abs]
    exact third_bound v _ _ _
  have h₀ : ray x d 0 = x := by ext j; simp [ray]
  have hf := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (f:=f) (fun a _ => (half_dx v x d a i).differentiableAt) (fun a _ => hb a)
    (left_mem_Icc.mpr zero_le_one) hu
  simp only [f,h₀,Real.norm_eq_abs,sub_zero,abs_of_nonneg hu.1] at hf
  have hp := v.pos
  exact hf.trans (mul_le_of_le_one_right (by positivity) hu.2)

lemma entry_bounded {E : Tensor} {b : ℝ} (he : entry E ≤ b) (i : Bool × Bool) :
    |E i| ≤ b := (each E i).trans he

lemma disk_corr (v : Cell r start t) {B : Tensor} {b : ℝ} (hb : entry B ≤ b) (x : Pt) :
    half r start t x ⬝ᵥ B ≤ 10^5*(b/r^2) := by
  have he := (abs_nonneg _).trans (entry_bounded hb (true,true))
  apply (le_abs_self _).trans
  apply (cauchy_box _ _ (half_bound v x) (entry_bounded hb)).trans
  have hr := v.pos
  rw [div_eq_mul_inv,div_eq_mul_inv]
  linarith [show 0 ≤ b*(r^2)⁻¹ by positivity]

lemma trace_half (x : Pt) :
    half r start t x ⬝ᵥ diag = 2*sqr x*U 2 r start t x-2*U 1 r start t x := by
  simp [half,diag,comp,sqr,dotProduct,Fintype.sum_prod_type,Fintype.sum_bool]
  ring

lemma side_kernel (v : Cell r start t) (x : Pt) (a : ℝ) (ha : r^2 ≤ a)
    (i : Bool × Bool) :
    |2*comp x i*K 2 (sqr x) a - diag i*K 1 (sqr x) a| ≤ 6/r^4 := by
  have h₂ := kernel_weight v.pos (sqr_nonneg x) ha
  have h₁ := Monetime (m:=1) (k:=0) v.pos (sqr_nonneg x) ha (by decide) (by decide)
  rw [pow_zero,mul_one] at h₁
  have hh := (sq_pos_of_pos v.pos).trans_le ha
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (Kpos _ _ hh),abs_of_pos (Kpos _ _ hh),
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hx := mul_le_mul_of_nonneg_right (composition x i) (Kpos 2 (sqr x) hh).le
  have hd := mul_le_mul_of_nonneg_right (diag_le i) (Kpos 1 (sqr x) hh).le
  norm_num at h₁
  simp only [div_eq_mul_inv] at *
  linarith only [h₁,h₂,hx,hd]

def endH (r start t : ℝ) (x : Pt) (w : ℝ) : Tensor :=
  fun i => -(2*comp x i*K 2 (sqr x) (hi r t)-diag i*K 1 (sqr x) (hi r t))+
    w*(2*comp x i*K 2 (sqr x) (lo r start t)-diag i*K 1 (sqr x) (lo r start t))
def endV (r start t : ℝ) (x : Pt) (w : ℝ) :=
  -K 0 (sqr x) (hi r t)+w*K 0 (sqr x) (lo r start t)

lemma endH_bound (v : Cell r start t) (x : Pt) {w : ℝ} (hw : w = 0 ∨ w = 1)
    (i : Bool × Bool) : |endH r start t x w i| ≤ 12/r^4 := by
  have a := side_kernel v x _ (Cell.lower.trans v.across) i
  have b := side_kernel v x _ (Cell.lower (t:=t) (start:=start) (r:=r)) i
  unfold endH
  apply (abs_add_le _ _).trans
  rcases hw with rfl|rfl <;> rw [abs_neg] <;> simp only [zero_mul,one_mul,abs_zero] <;>
    simp only [div_eq_mul_inv] at * <;> linarith only [a,b,abs_nonneg
      (2*comp x i*K 2 (sqr x) (lo r start t)-diag i*K 1 (sqr x) (lo r start t))]

lemma endV_le (v : Cell r start t) (x : Pt) {w : ℝ} (hw : w = 0 ∨ w = 1) :
    endV r start t x w ≤ -(half r start t x ⬝ᵥ diag) := by
  rw [trace_half]
  exact (heat_inequality (y:=sqr x) v.pos (Cell.lower (t:=t) (start:=start)) v.across hw).trans
    (by unfold U; linarith)

lemma cell_deriv (v : Cell r start t) (x : Pt) (B : Tensor)
    {w : ℝ} (hw : w=0 ∨ w=1) (hside : (t < start ∧ w=1) ∨ (start < t ∧ w=0)) :
    HasDerivAt (fun z => shade r start z x B)
      (endV r start t x w - endH r start t x w ⬝ᵥ B) t := by
  have hL : HasDerivAt (lo r start) (-w) t := by
    rcases hside with ⟨ha,rfl⟩|⟨ha,rfl⟩
    · have he : lo r start =ᶠ[𝓝 t] fun z => start-z+r^2 := by
        filter_upwards [gt_mem_nhds ha] with z hz
        simp [lo,max_eq_right (le_of_lt hz)]
      exact (((hasDerivAt_id' t).const_sub start).add_const (r^2)).congr_of_eventuallyEq he
    · have he : lo r start =ᶠ[𝓝 t] fun _ => r^2 := by
        filter_upwards [lt_mem_nhds ha] with z hz
        simp [lo,max_eq_left (le_of_lt hz)]
      simpa using (hasDerivAt_const t (r^2)).congr_of_eventuallyEq he
  have hU : HasDerivAt (hi r) (-1) t :=
    ((hasDerivAt_id' t).const_sub 3).add_const (r^2)
  have d (m : ℕ) := dtime m (sqr x) v.pl v.pu hL hU
  have dH (i : Bool × Bool) : HasDerivAt (fun z => half r start z x i)
      (endH r start t x w i) t := by
    convert ((d 2).const_mul (2*comp x i)).sub ((d 1).const_mul (diag i)) using 1
    unfold endH
    ring
  unfold shade
  simp only [pot_eq]
  convert (d 0).sub (dcontract (f:=fun z => half r start z x) B dH) using 1
  unfold endV
  ring

end InterpolationHeat
