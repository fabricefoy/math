import InterpolationGainPhase

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false

open Finset
namespace Program
variable {N : ℕ} {live G : Finset (Fin N)} (R : Program N live G)

def X (v : Fin N) := R.coord v false / R.unit
def Y (v : Fin N) := R.coord v true / R.unit
def dx (g : live) := R.X (R.parent g true) - R.X (R.parent g false)
def dy (g : live) := R.Y (R.parent g true) - R.Y (R.parent g false)
def Kgate (g : live) := coeff (R.frac g) (R.X (R.parent g false)) (R.X (R.parent g true))
def Kgood (g : G) := R.Kgate (R.selectedGate g)
def signed (g : live) := R.Kgate g * R.dy g

lemma phase_at (g : G) : (R.witnessSignal R.Kgood).phase g = Real.cos (R.X g.val) := rfl

lemma delta_at (g : G) :
    Graph.diffV (R.witnessSignal R.Kgood) g false = R.dx (R.selectedGate g) ∧
    Graph.diffV (R.witnessSignal R.Kgood) g true = R.dy (R.selectedGate g) := by
  simp [Graph.diffV,witnessSignal,dx,dy,X,Y,div_eq_inv_mul]
  constructor <;> ring

lemma zero_horizontal (g : live) (he : R.dx g = 0) : R.Kgate g = 0 := by
  unfold dx at he
  simp [Kgate,coeff,he]

lemma coeff_identity (g : live) :
    R.Kgate g * R.dx g =
      Real.cos (mix (R.frac g) (R.X (R.parent g false)) (R.X (R.parent g true))) -
      mix (R.frac g) (Real.cos (R.X (R.parent g false))) (Real.cos (R.X (R.parent g true))) := by
  by_cases he : R.dx g = 0
  · rw [he,mul_zero]
    unfold dx at he
    rw [sub_eq_zero.mp he]
    simp only [mix]
    rw [show (1-R.frac g)*R.X (R.parent g false)+R.frac g*R.X (R.parent g false) =
        R.X (R.parent g false) by ring]
    ring
  exact div_mul_cancel₀ _ he

lemma phase_coeff (g : G) : |(R.witnessSignal R.Kgood).K g| ≤
    R.graph.tau g * |Graph.diffV (R.witnessSignal R.Kgood) g false| / 2 := by
  rw [R.parent_factor,(R.delta_at g).1]
  exact coeff_bound (R.lo _) (R.hi _) _ _

/-- Normalized primitive J'=sin(X)Y' on the original chord. Only the
two base velocities and their acceleration bounds enter the local test. -/
structure Chord (a : ℝ) (l : ↥live → ℝ) (g : live) where
  lam : ℝ
  J : ℝ → ℝ
  x : ℝ → ℝ
  v : ℝ → ℝ
  vel : ∀ z ∈ Set.Icc (0:ℝ) 1, |v z| ≤ 2*l g
  speed : ∀ z ∈ Set.Icc (0:ℝ) 1, ∀ w ∈ Set.Icc (0:ℝ) 1, |x z-x w| ≤ 2*l g*|z-w|
  accel : ∀ z ∈ Set.Icc (0:ℝ) 1, ∀ w ∈ Set.Icc (0:ℝ) 1,
    |v z-v w| ≤ 10*l g^2*|z-w|
  posErr : ∀ z ∈ Set.Icc (0:ℝ) 1,
    |x z-mix z (R.X (R.parent g false)) (R.X (R.parent g true))| ≤ 10*R.unit*l g^2
  velErr : ∀ z ∈ Set.Icc (0:ℝ) 1, |v z-R.dy g| ≤ 10*R.unit*l g^2
  deriv : ∀ z ∈ Set.Icc (0:ℝ) 1, HasDerivAt J (Real.sin (x z)*v z) z
  shift : |lam-R.frac g| ≤ 16*R.variance g*(R.unit*l g)
  /-- Integrating F'+J' along the chord gives the same momentum
  coefficient at the gate and the endpoint. -/
  p : ℝ
  whole : R.corrected a (R.parent g true)+J 1 =
    R.corrected a (R.parent g false)+J 0+p
  part : R.corrected a g.val+J (R.frac g) =
    R.corrected a (R.parent g false)+J 0+lam*p

lemma arc_speed {t C : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (J d : ℝ → ℝ)
    (hd : ∀ x ∈ Set.Icc (0:ℝ) 1, HasDerivAt J (d x) x)
    (hl : ∀ x ∈ Set.Icc (0:ℝ) 1, |d x| ≤ C) :
    |arc t J| ≤ 2*(1-t)*t*C := by
  have H (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) (h : a ≤ b) : |J b-J a| ≤ C*(b-a) := by
    have hh := Set.Icc_subset_Icc ha hb
    simpa only [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment'
      (fun x hx => (hd x (hh hx)).hasDerivWithinAt)
      (fun x hx => by simpa using hl x (hh (Set.Ico_subset_Icc_self hx))) b (Set.right_mem_Icc.mpr h)
  rw [show arc t J = (1-t)*(J 0-J t)+t*(J 1-J t) by unfold arc mix; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ht,abs_of_nonneg (sub_nonneg.mpr ht'),abs_sub_comm (J 0)]
  linarith only [mul_le_mul_of_nonneg_left (H 0 t le_rfl ht' ht) (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left (H t 1 ht le_rfl ht') ht]

lemma prod_sin (x y v w : ℝ) :
    |Real.sin x*v-Real.sin y*w| ≤ |x-y| * |v|+|v-w| := by
  rw [show Real.sin x*v-Real.sin y*w =
      (Real.sin x-Real.sin y)*v+Real.sin y*(v-w) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (sin_lip _ _) (abs_nonneg _))
    (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _))

namespace Chord
variable {R} {a : ℝ} {l : ↥live → ℝ} {g : ↥live} (D : R.Chord a l g)
def sine := mix D.lam (D.J 0) (D.J 1)-D.J (R.frac g)

lemma heightEq : R.defect (R.corrected a) g =
    (D.lam-R.frac g)*(R.corrected a (R.parent g true)-R.corrected a (R.parent g false)) +
    (mix D.lam (D.J 0) (D.J 1)-D.J (R.frac g)) := by
  unfold defect mix
  linarith only [D.part,congrArg (fun z => D.lam*z) D.whole]

lemma shift_fee (hl : 0 ≤ l g) :
    |D.sine-arc (R.frac g) D.J| ≤ 32*R.variance g*R.unit*l g^2 := by
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1)
    (fun z hz => (D.deriv z hz).hasDerivWithinAt)
    (C := 2*l g) (fun z hz => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans
        (D.vel z (Set.Ico_subset_Icc_self hz))) 1 (Set.right_mem_Icc.mpr zero_le_one)
  rw [Real.norm_eq_abs,sub_zero,mul_one] at hh
  rw [show D.sine-arc (R.frac g) D.J = (D.lam-R.frac g)*(D.J 1-D.J 0) by
    unfold sine arc mix; ring,abs_mul]
  exact (mul_le_mul D.shift hh (abs_nonneg _) (by have := R.variance_nn g; have := R.hu; positivity)).trans
    (by apply le_of_eq; ring)

lemma rough (hl : 0 ≤ l g) (hu : R.unit ≤ 1) :
    |D.sine| ≤ 64*R.variance g*l g^2 := by
  have hh := arc_bound (R.lo g) (R.hi g) D.J _ D.deriv (C := 14*l g^2) (by
    intro z hz
    have ht := Set.mem_Icc.mpr ⟨R.lo g,R.hi g⟩
    apply (prod_sin _ _ _ _).trans
    have hx := mul_le_mul (D.speed z hz _ ht) (D.vel z hz) (abs_nonneg _) (by positivity)
    linarith only [hx,D.accel z hz _ ht])
  have h := (abs_sub_abs_le_abs_sub D.sine (arc (R.frac g) D.J)).trans (D.shift_fee hl)
  have hn := mul_nonneg (R.variance_nn g) (sq_nonneg (l g))
  have hT := mul_le_mul_of_nonneg_left hu hn
  unfold variance at *
  linarith only [h,hh,hn,hT]

lemma coarse (hl : 0 ≤ l g) (hL : R.unit*l g ≤ 1) :
    |D.sine| ≤ 64*R.variance g*l g := by
  have hh := arc_speed (R.lo g) (R.hi g) D.J _ D.deriv (C := 2*l g) (by
    intro z hz
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans (D.vel z hz))
  have h := (abs_sub_abs_le_abs_sub D.sine (arc (R.frac g) D.J)).trans (D.shift_fee hl)
  have hx := mul_le_mul_of_nonneg_left hL (mul_nonneg (R.variance_nn g) hl)
  have hn := mul_nonneg (R.variance_nn g) hl
  unfold variance at *
  linarith

lemma affine_error {C : ℝ} (hl : 0 ≤ l g) (hc : l g ≤ C) :
    |D.sine-R.signed g| ≤ 100*(1+C)*R.unit*R.variance g*l g^2 := by
  let M := model (R.X (R.parent g false)) (R.X (R.parent g true)) (R.dy g)
  have hm : R.signed g = arc (R.frac g) M := (model_arc _ _ _ _).symm
  let d := fun z => Real.sin (D.x z)*D.v z -
    Real.sin (mix z (R.X (R.parent g false)) (R.X (R.parent g true)))*R.dy g
  have hT := R.hu
  have h := arc_speed (R.lo g) (R.hi g) (D.J-M) d
    (fun z hz => (D.deriv z hz).sub (model_deriv _ _ _ z))
    (C := 10*R.unit*l g^2*(2*C)+10*R.unit*l g^2) (by
      intro z hz
      apply (prod_sin _ _ _ _).trans
      exact add_le_add (mul_le_mul (D.posErr _ hz) ((D.vel _ hz).trans (by linarith))
        (abs_nonneg _) (by positivity)) (D.velErr _ hz))
  rw [show arc (R.frac g) (D.J-M) = arc (R.frac g) D.J - arc (R.frac g) M by
    simp only [arc,mix,Pi.sub_apply]; ring, ← hm] at h
  have h₁ := (abs_sub_le D.sine (arc (R.frac g) D.J) (R.signed g)).trans
    (add_le_add (D.shift_fee hl) h)
  have hn := mul_nonneg (R.variance_nn g) (mul_nonneg hT.le (sq_nonneg (l g)))
  have hc' := mul_nonneg (sub_nonneg.mpr (hl.trans hc)) hn
  unfold variance at *
  linarith only [h₁,hn,hc']

end Chord
end Program
end Excursion
