import SprayScalarComparison

/-! Approximation at exact fibers and a smooth restricted-join countermodel. -/

namespace KKM.SprayContactLoss

noncomputable section

/-- Exact-projection density turns strict compatibility of closure lifts
into admissibility of finite lifts, with any prescribed positive loss. -/
theorem finite_lifts_of_closure {F : Type*} [NormedAddCommGroup F]
    (left right : Set F) (height : F → ℝ)
    (hheight : ∀ v w, |height v-height w| ≤ ‖v-w‖)
    {p q : F} (hp : p ∈ closure left) (hq : q ∈ closure right)
    {R η : ℝ} (hR : ‖q-p‖ < R) (hη : 0 < η) :
    ∃ v ∈ left, ∃ w ∈ right, ‖w-v‖ < R ∧
      height p-η < height v ∧ height q-η < height w := by
  let ε := min η ((R-‖q-p‖)/2)
  have hε : 0 < ε := lt_min hη (by linarith)
  obtain ⟨v, hv, hvdist⟩ := Metric.mem_closure_iff.mp hp ε hε
  obtain ⟨w, hw, hwdist⟩ := Metric.mem_closure_iff.mp hq ε hε
  rw [dist_eq_norm] at hvdist hwdist
  refine ⟨v, hv, w, hw, ?_, ?_, ?_⟩
  · have hwp : ‖w-p‖ ≤ ‖w-q‖+‖q-p‖ := norm_sub_le_norm_sub_add_norm_sub w q p
    have hwv : ‖w-v‖ ≤ ‖w-p‖+‖p-v‖ := norm_sub_le_norm_sub_add_norm_sub w p v
    rw [norm_sub_rev w q] at hwp
    have he : ε ≤ (R-‖q-p‖)/2 := min_le_right _ _
    linarith only [hwp, hwv, he, hvdist, hwdist]
  · have he : ε ≤ η := min_le_left _ _
    linarith only [le_abs_self (height p-height v), hheight p v, hvdist, he]
  · have he : ε ≤ η := min_le_left _ _
    linarith only [le_abs_self (height q-height w), hheight q w, hwdist, he]

/-- Moving one projection outward gives strict ratio slack when its normal
movement costs less per unit distance than the allowed ratio. -/
theorem strict_extension {F : Type*} [NormedAddCommGroup F] {p q w : F}
    {L K D ε : ℝ} (hKL : K < L) (hε : 0 < ε)
    (hpair : ‖q-p‖ ≤ L*D) (hmove : ‖w-q‖ ≤ K*ε) :
    ‖w-p‖ < L*(D+ε) := by
  have h := norm_sub_le_norm_sub_add_norm_sub w q p
  linarith only [h, hpair, hmove, mul_lt_mul_of_pos_right hKL hε]

/-- A violation of the full Euclidean ratio test bounds the auxiliary
separation from below once the scalar separation is known. -/
theorem auxiliary_separation {a b z w R S : ℝ}
    (h : R^2 < (b-a)^2+(w-z)^2) (hs : |w-z| ≤ S) :
    R^2-S^2 < (b-a)^2 := by
  have hx := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at hx
  linarith only [h, hx]

def width (x : ℝ) : ℝ := 1-x^2

/-- Scalar heights are in the affine gauge. The parameter k is 1/L. -/
def roof (k x a : ℝ) : ℝ := -2*x^2-k*(width x-x*a)-(k*a)^2/16

def top (k x : ℝ) : ℝ := -k+(2+k)*x^2

def InFiber (k x a z : ℝ) : Prop := |x| ≤ 1 ∧ |a| ≤ width x ∧ -2 ≤ z ∧ z ≤ roof k x a

/-- The roof in the countermodel has one auxiliary maximizer near x = 0. -/
theorem top_attained {k x : ℝ} (hk : 0 < k) (hk₁ : k ≤ 1/2)
    (hx : 16 * |x| ≤ k) :
    let a := 8*x/k
    InFiber k x a (top k x) ∧
      ∀ b z, InFiber k x b z → z ≤ top k x ∧ (z = top k x → b = a) := by
  have he (a : ℝ) : roof k x a = top k x-(k*a-8*x)^2/16 := by
    unfold roof top width
    ring
  dsimp only
  have hx₀ := abs_nonneg x
  have hx₁ : |x| ≤ 1/2 := by linarith only [hx, hk₁]
  have hxsq : x^2 ≤ 1/4 := by
    simpa only [sq_abs, show (1/2:ℝ)^2 = 1/4 by norm_num] using
      (pow_le_pow_left₀ hx₀ hx₁ 2)
  have ha : |8*x/k| ≤ 1/2 := by
    rw [abs_div, abs_of_pos hk, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 8 by norm_num)]
    exact (div_le_iff₀ hk).2 (by linarith only [hx])
  have hka : k*(8*x/k)-8*x = 0 := by field_simp
  refine ⟨⟨by linarith only [hx₁], ha.trans (by unfold width; linarith only [hxsq]),
    ?_, ?_⟩, ?_⟩
  · unfold top
    nlinarith only [hk₁, mul_nonneg (show 0 ≤ 2+k by positivity) (sq_nonneg x)]
  · rw [he, hka]
    ring_nf
    exact le_rfl
  · intro b z hb
    have hroof : z ≤ top k x-(k*b-8*x)^2/16 := by simpa only [he] using hb.2.2.2
    refine ⟨by linarith only [hroof, sq_nonneg (k*b-8*x)], ?_⟩
    intro h
    have hz : (k*b-8*x)^2 = 0 := by
      nlinarith only [h, hroof, sq_nonneg (k*b-8*x)]
    apply (eq_div_iff hk.ne').2
    have h0 : k*b-8*x=0 := pow_eq_zero hz
    linarith only [h0, show b*k=k*b by ring]

/-- Equal horizontal projections permit every vertical join. All other joins
use the auxiliary part of the ratio test, a weaker test than the full one. -/
theorem admissible_join {k x y a b z w t : ℝ}
    (hk : 0 ≤ k) (hk₁ : k ≤ 1) (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (hp : InFiber k x a z) (hq : InFiber k y b w)
    (hjoin : x = y ∨ k * |b-a| ≤ |y-x|) :
    InFiber k ((1-t)*x+t*y) ((1-t)*a+t*b) ((1-t)*z+t*w) := by
  have hs := sub_nonneg.mpr ht₁
  have hβ := mul_nonneg ht hs
  have havg (p q : ℝ) : |(1-t)*p+t*q| ≤ (1-t)*|p|+t*|q| := by
    simpa only [abs_mul, abs_of_nonneg hs, abs_of_nonneg ht] using
      abs_add_le ((1-t)*p) (t*q)
  have habs : |(1-t)*x+t*y| ≤ 1 :=
    (havg x y).trans (by
      linarith only [mul_le_mul_of_nonneg_left hp.1 hs, mul_le_mul_of_nonneg_left hq.1 ht])
  have hwidth : (1-t)*width x+t*width y ≤ width ((1-t)*x+t*y) := by
    have hh := mul_nonneg hβ (sq_nonneg (y-x))
    unfold width
    nlinarith only [hh]
  have ha : |(1-t)*a+t*b| ≤ width ((1-t)*x+t*y) :=
    (havg a b).trans ((add_le_add (mul_le_mul_of_nonneg_left hp.2.1 hs)
      (mul_le_mul_of_nonneg_left hq.2.1 ht)).trans hwidth)
  have hlow : -2 ≤ (1-t)*z+t*w := by
    linarith only [mul_le_mul_of_nonneg_left hp.2.2.1 hs,
      mul_le_mul_of_nonneg_left hq.2.2.1 ht]
  have hcross : k*((y-x)*(b-a)) ≤ (y-x)^2 := by
    rcases hjoin with h | h
    · simp [h]
    · calc
        _ ≤ k*|(y-x)*(b-a)| := mul_le_mul_of_nonneg_left (le_abs_self _) hk
        _ = |y-x| * (k*|b-a|) := by rw [abs_mul]; ring
        _ ≤ |y-x| * |y-x| := mul_le_mul_of_nonneg_left h (abs_nonneg _)
        _ = _ := by rw [← sq, sq_abs]
  have hcurv : 0 ≤ (2-k)*(y-x)^2-k*((y-x)*(b-a))+(k*(b-a))^2/16 := by
    nlinarith only [hcross, mul_nonneg (sub_nonneg.mpr hk₁) (sq_nonneg (y-x)),
      sq_nonneg (k*(b-a))]
  refine ⟨habs, ha, hlow, ?_⟩
  calc
    _ ≤ (1-t)*roof k x a+t*roof k y b :=
      add_le_add (mul_le_mul_of_nonneg_left hp.2.2.2 hs)
        (mul_le_mul_of_nonneg_left hq.2.2.2 ht)
    _ ≤ _ := by
      have hh := mul_nonneg hβ hcurv
      unfold roof width
      nlinarith only [hh]

theorem positive_gain (k d : ℝ) :
    (top k (-d)+top k d)/2 = top k 0+(2+k)*d^2 := by
  unfold top
  ring

/-- Even allowing different auxiliary values that pass the ratio bound
requires a loss larger than the full quadratic gain of the smooth roof. -/
theorem compatible_loss {k d a b zm zp η : ℝ}
    (hk : 0 ≤ k) (hd : 0 ≤ d)
    (hm : zm ≤ roof k (-d) a) (hp : zp ≤ roof k d b)
    (hLm : top k (-d)-η ≤ zm) (hLp : top k d-η ≤ zp) :
    (k * |b-a| ≤ 2*d → (49/16)*d^2 ≤ η) ∧
      (a = b → 4*d^2 ≤ η) := by
  have em : (k*a+8*d)^2 ≤ 16*η := by unfold top roof width at *; nlinarith only [hm,hLm]
  have ep : (k*b-8*d)^2 ≤ 16*η := by unfold top roof width at *; nlinarith only [hp,hLp]
  have hs := sq_nonneg ((k*a+8*d)+(k*b-8*d))
  constructor
  · intro h
    have hdiff : 14*d ≤ (k*a+8*d)-(k*b-8*d) := by
      nlinarith only [h, mul_le_mul_of_nonneg_left (le_abs_self (b-a)) hk]
    have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 14) hd) hdiff 2
    nlinarith only [em, ep, hs, hsq]
  · intro heq
    subst b
    nlinarith only [em, ep, hs]

/-- The model has a fixed lower height and converges to a concave roof.
Its full vertical distance to the singleton endpoint fibers is bounded
by six times the horizontal endpoint distance. -/
theorem roof_and_edge_bounds {k x a z : ℝ} (hk : 0 ≤ k) (hk₁ : k ≤ 1/2)
    (hx : |x| ≤ 1) (ha : |a| ≤ width x) :
    -2 ≤ roof k x a ∧ 0 ≤ -2*x^2-roof k x a ∧
      -2*x^2-roof k x a ≤ 3*k ∧
      (InFiber k x a z → |a|+|z+2| ≤ 6*(1-|x|)) := by
  have hz := sq_nonneg x
  have he : x^2 = |x|^2 := (sq_abs x).symm
  have hw : 0 ≤ width x := (abs_nonneg a).trans ha
  have hw₁ : width x ≤ 1 := by unfold width; linarith only [hz]
  have hxa : |x*a| ≤ width x := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hx (abs_nonneg a)).trans (by simpa using ha)
  have hb : 0 ≤ width x-x*a := by linarith only [le_abs_self (x*a), hxa]
  have hc : width x-x*a ≤ 2*width x := by linarith only [neg_abs_le (x*a), hxa]
  have hd : k*(width x-x*a) ≤ width x := by
    calc
      _ ≤ k*(2*width x) := mul_le_mul_of_nonneg_left hc hk
      _ ≤ (1/2)*(2*width x) := mul_le_mul_of_nonneg_right hk₁ (by positivity)
      _ = _ := by ring
  have hka : |k*a| ≤ width x := by
    rw [abs_mul, abs_of_nonneg hk]
    exact (mul_le_mul_of_nonneg_right (by linarith only [hk₁] : k ≤ 1)
      (abs_nonneg a)).trans (by simpa using ha)
  have hs : (k*a)^2 ≤ width x := by
    rw [← sq_abs]
    calc
      _ ≤ width x ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hka 2
      _ ≤ width x := by nlinarith only [mul_le_mul_of_nonneg_right hw₁ hw]
  have hs' : (k*a)^2 ≤ k := by
    have hkl : |k*a| ≤ k := by
      rw [abs_mul, abs_of_nonneg hk]
      exact (mul_le_mul_of_nonneg_left (ha.trans hw₁) hk).trans_eq (mul_one _)
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hkl 2).trans
      (by nlinarith only [mul_le_mul_of_nonneg_right (by linarith only [hk₁] : k ≤ 1) hk])
  have hb₀ := mul_nonneg hk hb
  have hlower : -2 ≤ roof k x a := by unfold roof width at *; nlinarith only [hd, hs, hw]
  have hroof : roof k x a ≤ -2*x^2 := by unfold roof; linarith only [hb₀, sq_nonneg (k*a)]
  have hb₁ : k*(width x-x*a) ≤ 2*k :=
    calc
      _ ≤ k*2 := mul_le_mul_of_nonneg_left
        (show width x-x*a ≤ 2 by linarith only [hc, hw₁]) hk
      _ = _ := by ring
  refine ⟨hlower, by linarith only [hroof], ?_, ?_⟩
  · unfold roof
    linarith only [hb₁, hs', hk]
  · intro hp
    have hzz : 0 ≤ z+2 := by linarith only [hp.2.2.1]
    rw [abs_of_nonneg hzz]
    have hw' : width x ≤ 2*(1-|x|) := by
      unfold width
      nlinarith only [he, sq_nonneg (1-|x|)]
    unfold width at *
    linarith only [hw', ha, hp.2.2.2, hroof]

theorem no_half_gain_lifts {k d a b zm zp : ℝ}
    (hk : 0 ≤ k) (hk₁ : k ≤ 1/2) (hd : 0 < d)
    (hm : zm ≤ roof k (-d) a) (hp : zp ≤ roof k d b)
    (hLm : top k (-d)-(2+k)*d^2/2 ≤ zm)
    (hLp : top k d-(2+k)*d^2/2 ≤ zp) (h : k * |b-a| ≤ 2*d) : False := by
  have hh := (compatible_loss hk hd.le hm hp hLm hLp).1 h
  nlinarith only [hh, mul_nonneg (sub_nonneg.mpr hk₁) (sq_nonneg d), sq_pos_of_pos hd]

end

end KKM.SprayContactLoss

#print axioms KKM.SprayContactLoss.finite_lifts_of_closure
#print axioms KKM.SprayContactLoss.top_attained
#print axioms KKM.SprayContactLoss.admissible_join
#print axioms KKM.SprayContactLoss.positive_gain
#print axioms KKM.SprayContactLoss.compatible_loss
#print axioms KKM.SprayContactLoss.roof_and_edge_bounds
#print axioms KKM.SprayContactLoss.no_half_gain_lifts
#print axioms KKM.SprayContactLoss.strict_extension
#print axioms KKM.SprayContactLoss.auxiliary_separation
