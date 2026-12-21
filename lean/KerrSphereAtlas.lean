import KerrCollapsedExterior

open Set Filter
open scoped Topology
namespace KKM.KerrBolt

def sphereNorth : AngularSphere := ⟨(0,1), by norm_num⟩

noncomputable def poleInverse (ε : ℝ) (hε : ε*ε=1) (z : ℂ) : AngularSphere :=
  if h : ‖z‖ < 1 then
    ⟨(z, ε * Real.sqrt (1-‖z‖^2)), by
      dsimp
      rw [mul_pow, show ε^2=1 by nlinarith [hε], one_mul,
        Real.sq_sqrt (by nlinarith [norm_nonneg z])]
      ring⟩
  else sphereNorth

theorem poleInverse_val (ε : ℝ) (hε : ε*ε=1) (z : ℂ) (hz : ‖z‖ < 1) :
    (poleInverse ε hε z).val = (z, ε * Real.sqrt (1-‖z‖^2)) := by
  simp [poleInverse, hz]

noncomputable def spherePoleChart (ε : ℝ) (hε : ε*ε=1) :
    PartialHomeomorph AngularSphere ℂ where
  toFun p := p.val.1
  invFun := poleInverse ε hε
  source := {p | 0 < ε*p.val.2}
  target := {z | ‖z‖ < 1}
  map_source' := by
    intro p hp
    change ‖p.val.1‖ < 1
    have he := p.property
    have hn := norm_nonneg p.val.1
    have hp' : 0 < ε*p.val.2 := hp
    nlinarith [sq_pos_of_ne_zero (show p.val.2 ≠ 0 by intro h; simp [h] at hp')]
  map_target' := by
    intro z hz
    change 0 < ε * (poleInverse ε hε z).val.2
    rw [poleInverse_val _ _ _ hz]
    dsimp
    have hs : 0 < Real.sqrt (1-‖z‖^2) := Real.sqrt_pos.2 (by
      change ‖z‖ < 1 at hz
      nlinarith [norm_nonneg z])
    nlinarith [hε]
  left_inv' := by
    intro p hp
    have hn : ‖p.val.1‖ < 1 := by
      have he := p.property
      have hp' : 0 < ε*p.val.2 := hp
      nlinarith [norm_nonneg p.val.1,
        sq_pos_of_ne_zero (show p.val.2 ≠ 0 by intro h; simp [h] at hp')]
    apply Subtype.ext
    rw [poleInverse_val _ _ _ hn]
    apply Prod.ext
    · rfl
    · dsimp
      have hs := Real.sq_sqrt (show 0 ≤ 1-‖p.val.1‖^2 by
        nlinarith [norm_nonneg p.val.1])
      have hn' := Real.sqrt_nonneg (1-‖p.val.1‖^2)
      have hp' : 0 < ε*p.val.2 := hp
      have he := p.property
      rcases (mul_self_eq_one_iff.mp hε) with he' | he'
      · rw [he'] at hp' ⊢
        simp only [one_mul] at hp' ⊢
        nlinarith
      · rw [he'] at hp' ⊢
        simp only [neg_mul, one_mul] at hp' ⊢
        nlinarith
  right_inv' := by
    intro z hz
    exact congrArg Prod.fst (poleInverse_val _ _ _ hz)
  open_source := isOpen_lt continuous_const
    (continuous_const.mul (continuous_snd.comp continuous_subtype_val))
  open_target := isOpen_lt continuous_norm continuous_const
  continuousOn_toFun := (continuous_fst.comp continuous_subtype_val).continuousOn
  continuousOn_invFun := by
    intro z hz
    have hz' : ‖z‖ < 1 := hz
    have he : ∀ᶠ w in 𝓝 z, ‖w‖ < 1 :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds hz'
    have hc : Continuous (fun w : ℂ => (w, ε * Real.sqrt (1-‖w‖^2))) :=
      continuous_id.prodMk (continuous_const.mul ((continuous_const.sub (continuous_norm.pow 2)).sqrt))
    have hv : ContinuousAt (fun w => (poleInverse ε hε w).val) z := by
      apply hc.continuousAt.congr_of_eventuallyEq
      filter_upwards [he] with w hw
      exact poleInverse_val _ _ _ hw
    exact (Topology.IsInducing.subtypeVal.continuousAt_iff).2 hv |>.continuousWithinAt

theorem spherePoleChart_covers (p : AngularSphere) (hp : p.val.2 ≠ 0) :
    ∃ ε : ℝ, ∃ hε : ε*ε=1, p ∈ (spherePoleChart ε hε).source := by
  rcases lt_or_gt_of_ne hp with hn | hn
  · exact ⟨-1, by norm_num, by change 0 < (-1)*p.val.2; linarith⟩
  · exact ⟨1, by norm_num, by change 0 < 1*p.val.2; linarith⟩

#print axioms spherePoleChart
#print axioms spherePoleChart_covers
theorem diskFromMiddle_from_disk_closed (ε ψ₀ : ℝ) (z : ℝ × ℝ)
    (hε : ε*ε=1) (hz : z.1^2+z.2^2 ≤ 1) (hd : 0 < diskDot ψ₀ z) :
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


end KKM.KerrBolt
