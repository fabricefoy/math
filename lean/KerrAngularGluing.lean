import KerrBoltCharts

open Set

namespace KKM.KerrBolt

/-- Middle coordinates use x=cos θ and the co-rotating angle ψ.
The polar disk uses (U,V)=sqrt(1−x²)(cos ψ,sin ψ). -/
noncomputable def diskFromMiddle (x ψ : ℝ) : ℝ × ℝ :=
  (Real.sqrt (1-x*x)*Real.cos ψ, Real.sqrt (1-x*x)*Real.sin ψ)

noncomputable def diskDot (ψ : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.cos ψ*z.1 + Real.sin ψ*z.2
noncomputable def diskCross (ψ : ℝ) (z : ℝ × ℝ) : ℝ :=
  -Real.sin ψ*z.1 + Real.cos ψ*z.2

/-- Inverse on a signed hemisphere and the angular interval
(ψ₀−π/2,ψ₀+π/2). -/
noncomputable def middleFromDisk (ε ψ₀ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (ε*Real.sqrt (1-z.1*z.1-z.2*z.2),
    ψ₀ + Real.arctan (diskCross ψ₀ z / diskDot ψ₀ z))

theorem diskFromMiddle_norm (x ψ : ℝ) (hx : x*x ≤ 1) :
    (diskFromMiddle x ψ).1^2 + (diskFromMiddle x ψ).2^2 = 1-x*x := by
  have hs := Real.sq_sqrt (sub_nonneg.mpr hx)
  have ht := Real.sin_sq_add_cos_sq ψ
  unfold diskFromMiddle
  dsimp
  linear_combination (Real.sqrt (1-x*x))^2 * ht + hs

theorem diskDot_cross (ψ : ℝ) (z : ℝ × ℝ) :
    (diskDot ψ z)^2 + (diskCross ψ z)^2 = z.1^2 + z.2^2 := by
  unfold diskDot diskCross
  linear_combination (z.1^2+z.2^2) * Real.sin_sq_add_cos_sq ψ

theorem middleFromDisk_from_middle (ε ψ₀ x ψ : ℝ)
    (hε : ε*ε=1) (hs : 0 < ε*x) (hx : x*x < 1)
    (hψ : ψ-ψ₀ ∈ Ioo (-(Real.pi/2)) (Real.pi/2)) :
    middleFromDisk ε ψ₀ (diskFromMiddle x ψ) = (x,ψ) := by
  let r := Real.sqrt (1-x*x)
  have hr : 0 < r := Real.sqrt_pos.2 (sub_pos.mpr hx)
  have hr2 : r^2 = 1-x*x := Real.sq_sqrt (sub_nonneg.mpr hx.le)
  have hn := diskFromMiddle_norm x ψ hx.le
  have hroot : Real.sqrt (1-(diskFromMiddle x ψ).1*(diskFromMiddle x ψ).1 -
      (diskFromMiddle x ψ).2*(diskFromMiddle x ψ).2) = ε*x := by
    have he : 1-(diskFromMiddle x ψ).1*(diskFromMiddle x ψ).1 -
        (diskFromMiddle x ψ).2*(diskFromMiddle x ψ).2 = (ε*x)^2 := by
      nlinarith only [hn, hε]
    rw [he, Real.sqrt_sq hs.le]
  have hd : diskDot ψ₀ (diskFromMiddle x ψ) = r*Real.cos (ψ-ψ₀) := by
    unfold diskDot diskFromMiddle
    rw [Real.cos_sub]
    dsimp [r]
    ring
  have hw : diskCross ψ₀ (diskFromMiddle x ψ) = r*Real.sin (ψ-ψ₀) := by
    unfold diskCross diskFromMiddle
    rw [Real.sin_sub]
    dsimp [r]
    ring
  unfold middleFromDisk
  rw [hroot, hd, hw, mul_div_mul_left _ _ hr.ne', ← Real.tan_eq_sin_div_cos,
    Real.arctan_tan hψ.1 hψ.2]
  apply Prod.ext
  · dsimp
    calc
      _ = (ε*ε)*x := by ring
      _ = x := by rw [hε, one_mul]
  · dsimp
    ring

theorem diskFromMiddle_from_disk (ε ψ₀ : ℝ) (z : ℝ × ℝ)
    (hε : ε*ε=1) (hz : z.1^2+z.2^2 < 1) (hd : 0 < diskDot ψ₀ z) :
    diskFromMiddle (middleFromDisk ε ψ₀ z).1 (middleFromDisk ε ψ₀ z).2 = z := by
  let d := diskDot ψ₀ z
  let w := diskCross ψ₀ z
  let r := Real.sqrt (z.1^2+z.2^2)
  have hd' : 0 < d := hd
  have hdw : d^2+w^2 = z.1^2+z.2^2 := diskDot_cross ψ₀ z
  have hr : 0 < r := Real.sqrt_pos.2 (by nlinarith [sq_nonneg w])
  have hr2 : r^2 = z.1^2+z.2^2 := Real.sq_sqrt (by positivity)
  have hs : Real.sqrt (1-z.1*z.1-z.2*z.2)^2 = 1-z.1*z.1-z.2*z.2 :=
    Real.sq_sqrt (by nlinarith [hz])
  have he : Real.sqrt (1+(w/d)^2) = r/d := by
    have h1 : 0 ≤ 1+(w/d)^2 := by positivity
    have h2 := Real.sq_sqrt h1
    have h3 : 0 ≤ r/d := (div_pos hr hd').le
    have h4 : (1+(w/d)^2) = (r/d)^2 := by
      field_simp [hd'.ne']
      nlinarith only [hdw,hr2]
    rw [h4, Real.sqrt_sq h3]
  have hrad : Real.sqrt (1-(ε*Real.sqrt (1-z.1*z.1-z.2*z.2))*
      (ε*Real.sqrt (1-z.1*z.1-z.2*z.2))) = r := by
    have hh : (ε*Real.sqrt (1-z.1*z.1-z.2*z.2))*
        (ε*Real.sqrt (1-z.1*z.1-z.2*z.2)) = 1-z.1*z.1-z.2*z.2 := by
      calc
        _ = (ε*ε)*Real.sqrt (1-z.1*z.1-z.2*z.2)^2 := by ring
        _ = _ := by rw [hε,one_mul,hs]
    rw [hh]
    have : 1 - (1-z.1*z.1-z.2*z.2) = z.1^2+z.2^2 := by ring
    rw [this]
  have hcos : Real.cos (Real.arctan (w/d)) = d/r := by
    rw [Real.cos_arctan, he]
    field_simp
  have hsin : Real.sin (Real.arctan (w/d)) = w/r := by
    rw [Real.sin_arctan, he]
    field_simp
  unfold diskFromMiddle middleFromDisk
  dsimp only
  rw [hrad, Real.cos_add, Real.sin_add, hcos, hsin]
  apply Prod.ext
  · dsimp
    field_simp [hr.ne']
    dsimp [d,w,diskDot,diskCross]
    linear_combination z.1 * Real.sin_sq_add_cos_sq ψ₀
  · dsimp
    field_simp [hr.ne']
    dsimp [d,w,diskDot,diskCross]
    linear_combination z.2 * Real.sin_sq_add_cos_sq ψ₀

theorem diskFromMiddle_smooth (x ψ : ℝ) (hx : x*x < 1) :
    ContDiffAt ℝ ⊤ (fun y : ℝ × ℝ => diskFromMiddle y.1 y.2) (x,ψ) := by
  have hn : 1-x*x ≠ 0 := (sub_pos.mpr hx).ne'
  have hb : ContDiffAt ℝ ⊤ (fun y : ℝ × ℝ => 1-y.1*y.1) (x,ψ) :=
    contDiffAt_const.sub (contDiffAt_fst.mul contDiffAt_fst)
  have hsq : ContDiffAt ℝ ⊤ (fun y : ℝ => Real.sqrt y) (1-x*x) :=
    Real.contDiffAt_sqrt hn
  have hs : ContDiffAt ℝ ⊤ (fun y : ℝ × ℝ => Real.sqrt (1-y.1*y.1)) (x,ψ) :=
    ContDiffAt.comp (f := fun y : ℝ × ℝ => 1-y.1*y.1) (g := Real.sqrt)
      (x,ψ) hsq hb
  unfold diskFromMiddle
  exact (hs.mul (Real.contDiff_cos.contDiffAt.comp (x,ψ) contDiffAt_snd)).prodMk
    (hs.mul (Real.contDiff_sin.contDiffAt.comp (x,ψ) contDiffAt_snd))

theorem middleFromDisk_smooth (ε ψ₀ : ℝ) (z : ℝ × ℝ)
    (hz : z.1^2+z.2^2 < 1) (hd : 0 < diskDot ψ₀ z) :
    ContDiffAt ℝ ⊤ (middleFromDisk ε ψ₀) z := by
  have hn : 1-z.1*z.1-z.2*z.2 ≠ 0 := by nlinarith
  have hb : ContDiffAt ℝ ⊤ (fun y : ℝ × ℝ => 1-y.1*y.1-y.2*y.2) z :=
    (contDiffAt_const.sub (contDiffAt_fst.mul contDiffAt_fst)).sub
      (contDiffAt_snd.mul contDiffAt_snd)
  have hsq : ContDiffAt ℝ ⊤ (fun y : ℝ => Real.sqrt y)
      (1-z.1*z.1-z.2*z.2) := Real.contDiffAt_sqrt hn
  have hs : ContDiffAt ℝ ⊤ (fun y : ℝ × ℝ => Real.sqrt (1-y.1*y.1-y.2*y.2)) z :=
    ContDiffAt.comp (f := fun y : ℝ × ℝ => 1-y.1*y.1-y.2*y.2) (g := Real.sqrt)
      z hsq hb
  have hdot : ContDiffAt ℝ ⊤ (diskDot ψ₀) z := by
    exact (contDiffAt_const.mul contDiffAt_fst).add (contDiffAt_const.mul contDiffAt_snd)
  have hw : ContDiffAt ℝ ⊤ (diskCross ψ₀) z := by
    exact (contDiffAt_const.mul contDiffAt_fst).add (contDiffAt_const.mul contDiffAt_snd)
  have ha := Real.contDiff_arctan.contDiffAt.comp z (hw.div hdot hd.ne')
  exact (contDiffAt_const.mul hs).prodMk (contDiffAt_const.add ha)

/-- Transition from a signed middle-coordinate overlap to its Cartesian
pole disk. The sign is +1 at the north pole and −1 at the south pole.
The thermal Cartesian coordinates are spectators. -/
noncomputable def poleTransition (ε ψ₀ : ℝ) (hε : ε*ε=1) :
    PartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) where
  toFun y := diskFromMiddle y.1 y.2
  invFun := middleFromDisk ε ψ₀
  source := {y | 0 < ε*y.1 ∧ y.1*y.1 < 1 ∧
    y.2-ψ₀ ∈ Ioo (-(Real.pi/2)) (Real.pi/2)}
  target := {z | z.1^2+z.2^2 < 1 ∧ 0 < diskDot ψ₀ z}
  map_source' := by
    rintro ⟨x,ψ⟩ ⟨hs,hx,hψ⟩
    change (diskFromMiddle x ψ).1^2 + (diskFromMiddle x ψ).2^2 < 1 ∧
      0 < diskDot ψ₀ (diskFromMiddle x ψ)
    have hx0 : x ≠ 0 := by
      intro h
      rw [h, mul_zero] at hs
      exact (lt_irrefl 0) hs
    constructor
    · rw [diskFromMiddle_norm x ψ hx.le]
      nlinarith [sq_pos_of_ne_zero hx0]
    · have hd : diskDot ψ₀ (diskFromMiddle x ψ) =
          Real.sqrt (1-x*x) * Real.cos (ψ-ψ₀) := by
        unfold diskDot diskFromMiddle
        rw [Real.cos_sub]
        ring
      rw [hd]
      exact mul_pos (Real.sqrt_pos.2 (sub_pos.mpr hx)) (Real.cos_pos_of_mem_Ioo hψ)
  map_target' := by
    intro z hz
    change 0 < ε*(middleFromDisk ε ψ₀ z).1 ∧
      (middleFromDisk ε ψ₀ z).1*(middleFromDisk ε ψ₀ z).1 < 1 ∧
      (middleFromDisk ε ψ₀ z).2-ψ₀ ∈ Ioo (-(Real.pi/2)) (Real.pi/2)
    have hr : 0 < Real.sqrt (1-z.1*z.1-z.2*z.2) :=
      Real.sqrt_pos.2 (by nlinarith [hz.1])
    have hr2 := Real.sq_sqrt (show 0 ≤ 1-z.1*z.1-z.2*z.2 by nlinarith [hz.1])
    have hn : 0 < z.1^2+z.2^2 := by
      have := diskDot_cross ψ₀ z
      nlinarith [sq_nonneg (diskCross ψ₀ z), sq_pos_of_pos hz.2]
    unfold middleFromDisk
    dsimp
    constructor
    · calc
        0 < Real.sqrt (1-z.1*z.1-z.2*z.2) := hr
        _ = ε * (ε * Real.sqrt (1-z.1*z.1-z.2*z.2)) := by
          rw [← mul_assoc, hε, one_mul]
    constructor
    · have hh : (ε * Real.sqrt (1-z.1*z.1-z.2*z.2)) *
          (ε * Real.sqrt (1-z.1*z.1-z.2*z.2)) =
            1-z.1*z.1-z.2*z.2 := by
        calc
          _ = (ε*ε) * (Real.sqrt (1-z.1*z.1-z.2*z.2))^2 := by ring
          _ = _ := by rw [hε, one_mul, hr2]
      rw [hh]
      nlinarith
    · simpa using Real.arctan_mem_Ioo (diskCross ψ₀ z / diskDot ψ₀ z)
  left_inv' := by
    rintro ⟨x,ψ⟩ ⟨hs,hx,hψ⟩
    exact middleFromDisk_from_middle ε ψ₀ x ψ hε hs hx hψ
  right_inv' := by
    intro z hz
    exact diskFromMiddle_from_disk ε ψ₀ z hε hz.1 hz.2
  open_source := by
    exact (isOpen_lt continuous_const (continuous_const.mul continuous_fst)).inter
      ((isOpen_lt (continuous_fst.mul continuous_fst) continuous_const).inter
        (isOpen_Ioo.preimage (continuous_snd.sub continuous_const)))
  open_target := by
    have hd : Continuous (diskDot ψ₀) := by unfold diskDot; fun_prop
    exact (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2))
      continuous_const).inter (isOpen_lt continuous_const hd)
  continuousOn_toFun := by
    intro y hy
    exact (diskFromMiddle_smooth y.1 y.2 hy.2.1).continuousAt.continuousWithinAt
  continuousOn_invFun := by
    intro z hz
    exact (middleFromDisk_smooth ε ψ₀ z hz.1 hz.2).continuousAt.continuousWithinAt

theorem poleTransition_smooth (ε ψ₀ : ℝ) (hε : ε*ε=1) :
    (∀ y ∈ (poleTransition ε ψ₀ hε).source,
      ContDiffAt ℝ ⊤ (poleTransition ε ψ₀ hε) y) ∧
    (∀ z ∈ (poleTransition ε ψ₀ hε).target,
      ContDiffAt ℝ ⊤ (poleTransition ε ψ₀ hε).symm z) := by
  constructor
  · intro y hy
    exact diskFromMiddle_smooth y.1 y.2 hy.2.1
  · intro z hz
    exact middleFromDisk_smooth ε ψ₀ z hz.1 hz.2

#print axioms poleTransition
#print axioms poleTransition_smooth

#print axioms middleFromDisk_from_middle
#print axioms diskFromMiddle_from_disk
#print axioms diskFromMiddle_smooth
#print axioms middleFromDisk_smooth

end KKM.KerrBolt
