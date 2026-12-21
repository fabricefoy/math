import KerrSphereAtlas

open Set Filter
open scoped Topology
namespace KKM.KerrBolt

def sphereXY (p : AngularSphere) : ℝ × ℝ := (p.val.1.re,p.val.1.im)

theorem sphereXY_sq (p : AngularSphere) :
    (sphereXY p).1^2 + (sphereXY p).2^2 + p.val.2^2 = 1 := by
  have hp := p.property
  rw [Complex.sq_norm, Complex.normSq_apply] at hp
  dsimp [sphereXY]
  nlinarith only [hp]

noncomputable def middleRead (ψ₀ : ℝ) (p : AngularSphere) : ℝ × ℝ :=
  (p.val.2, ψ₀ + Real.arctan (diskCross ψ₀ (sphereXY p) / diskDot ψ₀ (sphereXY p)))

noncomputable def middleWrite (y : ℝ × ℝ) : AngularSphere :=
  if h : y.1*y.1 < 1 then
    ⟨(Complex.mk (diskFromMiddle y.1 y.2).1 (diskFromMiddle y.1 y.2).2,y.1), by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp
      nlinarith only [diskFromMiddle_norm y.1 y.2 h.le]⟩
  else sphereNorth

theorem middleWrite_val (y : ℝ × ℝ) (h : y.1*y.1 < 1) :
    (middleWrite y).val =
      (Complex.mk (diskFromMiddle y.1 y.2).1 (diskFromMiddle y.1 y.2).2,y.1) := by
  simp [middleWrite,h]

theorem middleRead_write (ψ₀ : ℝ) (y : ℝ × ℝ)
    (hx : y.1*y.1 < 1) (hψ : y.2-ψ₀ ∈ Ioo (-(Real.pi/2)) (Real.pi/2)) :
    middleRead ψ₀ (middleWrite y) = y := by
  have hxy : sphereXY (middleWrite y) = diskFromMiddle y.1 y.2 := by
    simp [sphereXY, middleWrite_val _ hx]
  have hr : 0 < Real.sqrt (1-y.1*y.1) := Real.sqrt_pos.2 (sub_pos.mpr hx)
  have hd : diskDot ψ₀ (diskFromMiddle y.1 y.2) =
      Real.sqrt (1-y.1*y.1)*Real.cos (y.2-ψ₀) := by
    unfold diskDot diskFromMiddle
    rw [Real.cos_sub]
    ring
  have hw : diskCross ψ₀ (diskFromMiddle y.1 y.2) =
      Real.sqrt (1-y.1*y.1)*Real.sin (y.2-ψ₀) := by
    unfold diskCross diskFromMiddle
    rw [Real.sin_sub]
    ring
  unfold middleRead
  rw [hxy,hd,hw,mul_div_mul_left _ _ hr.ne',← Real.tan_eq_sin_div_cos,
    Real.arctan_tan hψ.1 hψ.2]
  have hv := congrArg Prod.snd (middleWrite_val y hx)
  apply Prod.ext
  · exact hv
  · dsimp
    ring

theorem middleWrite_read (ψ₀ : ℝ) (p : AngularSphere)
    (hd : 0 < diskDot ψ₀ (sphereXY p)) : middleWrite (middleRead ψ₀ p) = p := by
  have hs := sphereXY_sq p
  have hx : p.val.2*p.val.2 < 1 := by
    have hh := diskDot_cross ψ₀ (sphereXY p)
    nlinarith [sq_nonneg (diskCross ψ₀ (sphereXY p)), sq_pos_of_pos hd]
  have hc := diskFromMiddle_from_disk_closed 1 ψ₀ (sphereXY p) (by norm_num)
    (by nlinarith [sq_nonneg p.val.2]) hd
  have hr : Real.sqrt (1-(middleFromDisk 1 ψ₀ (sphereXY p)).1 *
      (middleFromDisk 1 ψ₀ (sphereXY p)).1) = Real.sqrt (1-p.val.2*p.val.2) := by
    unfold middleFromDisk
    dsimp
    have ht := Real.sq_sqrt (show 0 ≤ 1-(sphereXY p).1*(sphereXY p).1-
        (sphereXY p).2*(sphereXY p).2 by nlinarith [sq_nonneg p.val.2])
    simp only [one_mul]
    congr 1
    nlinarith only [ht,hs]
  have he : diskFromMiddle p.val.2 (middleRead ψ₀ p).2 = sphereXY p := by
    have hfun : (middleRead ψ₀ p).2 = (middleFromDisk 1 ψ₀ (sphereXY p)).2 := rfl
    unfold diskFromMiddle at hc ⊢
    rw [hr] at hc
    rw [hfun]
    exact hc
  apply Subtype.ext
  rw [middleWrite_val _ hx]
  apply Prod.ext
  · apply Complex.ext
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
  · rfl

theorem sphereXY_continuous : Continuous sphereXY :=
  (Complex.continuous_re.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (Complex.continuous_im.comp (continuous_fst.comp continuous_subtype_val))

theorem diskDot_continuous (ψ : ℝ) : Continuous (diskDot ψ) := by
  unfold diskDot
  fun_prop

theorem diskCross_continuous (ψ : ℝ) : Continuous (diskCross ψ) := by
  unfold diskCross
  fun_prop

noncomputable def sphereMiddleChart (ψ₀ : ℝ) : PartialHomeomorph AngularSphere (ℝ × ℝ) where
  toFun := middleRead ψ₀
  invFun := middleWrite
  source := {p | 0 < diskDot ψ₀ (sphereXY p)}
  target := {y | y.1*y.1 < 1 ∧ y.2-ψ₀ ∈ Ioo (-(Real.pi/2)) (Real.pi/2)}
  map_source' := by
    intro p hp
    have hs := sphereXY_sq p
    have hh := diskDot_cross ψ₀ (sphereXY p)
    have hd : 0 < diskDot ψ₀ (sphereXY p) := hp
    exact ⟨by
      change p.val.2*p.val.2 < 1
      nlinarith [sq_nonneg (diskCross ψ₀ (sphereXY p)), sq_pos_of_pos hd],
      by
        simpa [middleRead] using Real.arctan_mem_Ioo
          (diskCross ψ₀ (sphereXY p) / diskDot ψ₀ (sphereXY p))⟩
  map_target' := by
    intro y hy
    have hh := middleRead_write ψ₀ y hy.1 hy.2
    have hw := middleWrite_val y hy.1
    change 0 < diskDot ψ₀ (sphereXY (middleWrite y))
    have hxy : sphereXY (middleWrite y) = diskFromMiddle y.1 y.2 := by
      simp [sphereXY,hw]
    rw [hxy]
    have hd : diskDot ψ₀ (diskFromMiddle y.1 y.2) =
        Real.sqrt (1-y.1*y.1) * Real.cos (y.2-ψ₀) := by
      unfold diskDot diskFromMiddle
      rw [Real.cos_sub]
      ring
    rw [hd]
    exact mul_pos (Real.sqrt_pos.2 (sub_pos.mpr hy.1)) (Real.cos_pos_of_mem_Ioo hy.2)
  left_inv' := by
    intro p hp
    exact middleWrite_read ψ₀ p hp
  right_inv' := by
    intro y hy
    exact middleRead_write ψ₀ y hy.1 hy.2
  open_source := isOpen_lt continuous_const ((diskDot_continuous ψ₀).comp sphereXY_continuous)
  open_target := (isOpen_lt (continuous_fst.mul continuous_fst) continuous_const).inter
    (isOpen_Ioo.preimage (continuous_snd.sub continuous_const))
  continuousOn_toFun := by
    intro p hp
    have hd : diskDot ψ₀ (sphereXY p) ≠ 0 := (show 0 < diskDot ψ₀ (sphereXY p) from hp).ne'
    have h : ContinuousAt (fun p : AngularSphere =>
        diskCross ψ₀ (sphereXY p) / diskDot ψ₀ (sphereXY p)) p :=
      ((diskCross_continuous ψ₀).comp sphereXY_continuous).continuousAt.div
        ((diskDot_continuous ψ₀).comp sphereXY_continuous).continuousAt hd
    exact ((continuous_snd.comp continuous_subtype_val).continuousAt.prodMk
      (continuousAt_const.add (Real.continuous_arctan.continuousAt.comp h))).continuousWithinAt
  continuousOn_invFun := by
    intro y hy
    have he : ∀ᶠ z in 𝓝 y, z.1*z.1 < 1 :=
      (isOpen_lt (continuous_fst.mul continuous_fst) continuous_const).mem_nhds hy.1
    have hc : ContinuousAt (fun z : ℝ × ℝ =>
        (Complex.mk (diskFromMiddle z.1 z.2).1 (diskFromMiddle z.1 z.2).2,z.1)) y := by
      have hc' : Continuous (fun z : ℝ × ℝ => diskFromMiddle z.1 z.2) := by
        unfold diskFromMiddle
        fun_prop
      exact ((Complex.equivRealProdCLM.symm.continuous.comp hc').prodMk
        continuous_fst).continuousAt
    have hv : ContinuousAt (fun z => (middleWrite z).val) y := by
      apply hc.congr_of_eventuallyEq
      filter_upwards [he] with z hz
      exact middleWrite_val _ hz
    exact (Topology.IsInducing.subtypeVal.continuousAt_iff).2 hv |>.continuousWithinAt

theorem sphereCharts_cover (p : AngularSphere) :
    (∃ ε : ℝ, ∃ hε : ε*ε=1, p ∈ (spherePoleChart ε hε).source) ∨
      ∃ ψ₀ : ℝ, p ∈ (sphereMiddleChart ψ₀).source := by
  by_cases h : p.val.2 = 0
  · right
    let z := p.val.1
    have hz : z ≠ 0 := by
      intro he
      have hp := p.property
      change ‖z‖ ^ 2 + p.val.2 ^ 2 = 1 at hp
      rw [he,h] at hp
      norm_num at hp
    refine ⟨Complex.arg z, ?_⟩
    change 0 < diskDot (Complex.arg z) (sphereXY p)
    have hc := Complex.norm_mul_cos_arg z
    have hs := Complex.norm_mul_sin_arg z
    change 0 < Real.cos (Complex.arg z) * z.re + Real.sin (Complex.arg z) * z.im
    rw [← hc, ← hs]
    have ht := Real.sin_sq_add_cos_sq (Complex.arg z)
    nlinarith [norm_pos_iff.mpr hz]
  · left
    exact spherePoleChart_covers p h

#print axioms sphereMiddleChart
#print axioms sphereCharts_cover
end KKM.KerrBolt
