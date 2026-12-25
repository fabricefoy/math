import BowditchTaper
import BowditchSlabCover

/-! A single smoothed and capped axial profile gives the finite slab taper. -/

open Filter Metric Set Real MeasureTheory
open scoped Topology ContDiff ENNReal

namespace KKM.BowditchSlabTaper

open BowditchFinite BowditchFreeFoot BowditchTubeVolume BowditchTaper BowditchSlabCover
  BowditchAnderson BowditchLimit BowditchVisual BowditchDistanceJets InterpolationTreeClipping

noncomputable section

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {g : Interpolation X} {μ : Measure X}

private theorem real_cosh_monotone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    cosh x ≤ cosh y := cosh_le_cosh.mpr (by rwa [abs_of_nonneg hx,abs_of_nonneg (hx.trans hxy)])

omit [MeasurableSpace X] [BorelSpace X] in
private theorem projection_oscillation_scaled (hs : ConstantSpeed g) {γ : ℝ → X} (hγ : Isometry γ)
    (hpi : LipschitzWith 1 (projectionCoord γ hγ)) (hline : LineComparison g γ hγ)
    {p z : X} (hz : dist p z ≤ 1) :
    |projectionCoord γ hγ z-projectionCoord γ hγ p| ≤ max (exp 1) (cosh 2)/cosh (lineRadius γ hγ p) := by
  let r := lineRadius γ hγ p
  by_cases hr : 2 ≤ r
  · apply (projection_oscillation_of_lineComparison hs γ hγ hpi.continuous hline hr hz).trans
    have H : cosh r ≤ cosh (r-1)*exp 1 := by
      rw [show cosh r = cosh (r-1)*cosh 1+sinh (r-1)*sinh 1 by rw [← cosh_add]; congr 1; ring]
      have h := exp_pos (-(r-1))
      rw [← cosh_sub_sinh] at h
      rw [← cosh_add_sinh]
      nlinarith only [mul_nonneg h.le (sinh_nonneg_iff.mpr zero_le_one)]
    apply (le_div_iff₀ (cosh_pos r)).mpr
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (cosh_pos (r-1))).mpr
    simpa only [one_mul,mul_comm] using H.trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (cosh_pos (r-1)).le)
  · have H := hpi.dist_le_mul z p
    rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_comm z p] at H
    refine (H.trans hz).trans ((le_div_iff₀ (cosh_pos r)).mpr ?_)
    rw [one_mul]
    exact (real_cosh_monotone dist_nonneg (le_of_not_ge hr)).trans (le_max_right _ _)

private theorem one_sub_exp_neg_ge {x : ℝ} (hx : 0 ≤ x) :
    x/(1+x) ≤ 1-exp (-x) := by
  rw [exp_neg]
  apply (div_le_iff₀ (by linarith only [hx] : 0 < 1+x)).mpr
  rw [sub_mul,one_mul]
  have H : (exp x)⁻¹*(1+x) ≤ 1 := by
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ (exp_pos x)).mpr (by simpa only [one_mul,add_comm] using add_one_le_exp x)
  linarith only [H]

private theorem exp_neg_le_inv_one_add {x : ℝ} (hx : 0 ≤ x) :
    exp (-x) ≤ (1+x)⁻¹ := by
  rw [exp_neg]
  exact inv_anti₀ (by linarith only [hx]) (by simpa only [add_comm] using add_one_le_exp x)

noncomputable def taperLength (ζ : ℝ) : ℝ := 2+8/ζ

noncomputable def taperRate (ζ C : ℝ) : ℝ :=
  min (exp (-taperLength ζ)) ((1/16:ℝ)/(C*max (exp 1) (cosh 2)))

noncomputable def taperRadius (ζ C : ℝ) : ℝ :=
  taperLength ζ+(taperRate ζ C*ζ/4)⁻¹

set_option maxHeartbeats 1800000 in
theorem hasSlabTapers_of_lineComparison (hs : ConstantSpeed g)
    (hpi : ∀ (γ : ℝ → X) (hγ : Isometry γ), LipschitzWith 1 (projectionCoord γ hγ))
    (hline : ∀ (γ : ℝ → X) (hγ : Isometry γ), LineComparison g γ hγ)
    {K : ℝ} (hK : 0 ≤ K) (hjets : SquaredChordComparison g K)
    {v B : ℝ} (hv : 0 < v) (hB : 0 ≤ B)
    (hfin : ∀ p, μ (closedBall p 2) ≠ ⊤) (hlo : ∀ p, v ≤ μ.real (closedBall p (1/2)))
    (hup : ∀ p, μ.real (closedBall p 2) ≤ B)
    {ζ : ℝ} (hζ : 0 < ζ) :
    let C := kernelAverageConstant K v B
    HasSlabTapers g ζ (taperRadius ζ C) (1+(taperRate ζ C)⁻¹) (exp (-taperRate ζ C)) := by
  let C := kernelAverageConstant K v B
  obtain ⟨hC,havg⟩ := kernelAverage_chord_jets hs hK hjets hv hB hfin hlo hup
  let D := max (exp 1) (cosh 2)
  have hD : 0 < D := (exp_pos _).trans_le (le_max_left _ _)
  let T := 2+8/ζ
  have hT : 2 ≤ T := le_add_of_nonneg_right (div_nonneg (by norm_num) hζ.le)
  let α := min (exp (-T)) ((1/16:ℝ)/(C*D))
  have hα : 0 < α := lt_min (exp_pos _) (div_pos (by norm_num) (mul_pos hC hD))
  have hα₀ : α ≤ exp (-T) := min_le_left _ _
  have hα₁ : C*(D*α) ≤ 1/16 := by
    have h := (le_div_iff₀ (mul_pos hC hD)).mp (min_le_right (exp (-T)) ((1/16:ℝ)/(C*D)))
    change α*(C*D) ≤ _ at h
    nlinarith only [h]
  have hαζ : 0 < α*ζ/4 := by positivity
  let R := T+(α*ζ/4)⁻¹
  let N := 1+α⁻¹
  let q := exp (-α)
  refine ⟨(one_le_two.trans hT).trans (le_add_of_nonneg_right (inv_nonneg.mpr hαζ.le)),
    by positivity,exp_pos _,exp_lt_one_iff.mpr (neg_lt_zero.mpr hα),?_⟩
  intro γ hγ G l a b u hab hl hu hG
  let proj := projectionCoord γ hγ
  let r := lineRadius γ hγ
  let M : ℝ := T+((G.image (fun p => ⌈r p⌉₊)).sup id : ℕ)
  have hMT : T ≤ M := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hG₀ (p : X) (hp : p ∈ G) : r p ≤ M := by
    have h := Finset.le_sup (f := id) (Finset.mem_image_of_mem (fun p => ⌈r p⌉₊) hp)
    have h' : (⌈r p⌉₊:ℝ) ≤ (((G.image fun p => ⌈r p⌉₊).sup id : ℕ) : ℝ) := by exact_mod_cast h
    dsimp [M]
    linarith only [Nat.le_ceil (r p),h',hT]
  let w (s : ℝ) := min (-exp (-M)) (α*(ζ/2+max (l-s) (s-u)))
  let φ (p : X) := w (proj p)
  let θ := kernelAverage μ φ
  have hw (s t : ℝ) : |w s-w t| ≤ α*|s-t| := by
    have he := abs_min_sub_min_le_max (-exp (-M)) (α*(ζ/2+max (l-s) (s-u)))
      (-exp (-M)) (α*(ζ/2+max (l-t) (t-u)))
    simp only [sub_self,abs_zero] at he
    apply he.trans (max_le (by positivity) ?_)
    rw [show α*(ζ/2+max (l-s) (s-u))-α*(ζ/2+max (l-t) (t-u)) =
      α*(max (l-s) (s-u)-max (l-t) (t-u)) by ring,abs_mul,abs_of_pos hα]
    apply mul_le_mul_of_nonneg_left _ hα.le
    have H := abs_max_sub_max_le_max (l-s) (s-u) (l-t) (t-u)
    rw [show l-s-(l-t) = -(s-t) by ring,show s-u-(t-u) = s-t by ring,abs_neg,max_self] at H
    exact H
  have hwcont : Continuous w := by dsimp [w]; fun_prop
  have hφ : Measurable φ := (hwcont.comp (hpi γ hγ).continuous).measurable
  let H := 1+α*(|ζ/2|+|(l-u)/2|)+exp (-M)
  have hH : 0 ≤ H := by positivity
  have hφb (p : X) : |φ p| ≤ H := by
    have hm : (l-u)/2 ≤ max (l-proj p) (proj p-u) := by
      linarith only [le_max_left (l-proj p) (proj p-u),le_max_right (l-proj p) (proj p-u)]
    have hlin := mul_le_mul_of_nonneg_left (add_le_add_left hm (ζ/2)) hα.le
    change |min (-exp (-M)) (α*(ζ/2+max (l-proj p) (proj p-u)))| ≤ H
    apply abs_le.mpr
    constructor
    · apply le_min
      · dsimp [H]
        linarith only [mul_nonneg hα.le (add_nonneg (abs_nonneg (ζ/2)) (abs_nonneg ((l-u)/2)))]
      · dsimp [H]
        have hh := mul_le_mul_of_nonneg_left (add_le_add (neg_abs_le (ζ/2)) (neg_abs_le ((l-u)/2))) hα.le
        linarith only [hlin,hh,exp_pos (-M)]
    · exact (min_le_left _ _).trans (le_trans (neg_nonpos.mpr (exp_pos _).le) hH)
  have hθ := continuous_kernelAverage hv hH hfin hlo hφ hφb
  have hconv : SegmentClosed (segment g) {p | 1-exp (-r p) ≤ exp (θ p)} := by
    apply tapered_sublevel γ hγ (hline γ hγ) hθ
    intro x y t ht _
    let p := g.point x y t
    let m := D*α/cosh (r p)
    have hm : 0 ≤ m := by positivity
    have hosci (z : X) (hz : z ∈ closedBall p 1) : |φ z-φ p| ≤ m := by
      refine (hw (proj z) (proj p)).trans ?_
      have hh := projection_oscillation_scaled hs hγ (hpi γ hγ) (hline γ hγ)
        (show dist p z ≤ 1 by rwa [dist_comm])
      change |proj z-proj p| ≤ D/cosh (r p) at hh
      exact (mul_le_mul_of_nonneg_left hh hα.le).trans_eq (by dsimp [m]; ring)
    obtain ⟨df,ddf,h₁,h₂,h₃,h₄⟩ := havg hφ hH hφb x y t ht hm hosci
    refine ⟨df,ddf,h₁,h₂,h₃.trans ?_,h₄.trans ?_⟩
    · change C * m * dist x y ≤ (1/16:ℝ)*dist x y/cosh (r p)
      dsimp only [m]
      rw [show C*(D*α/cosh (r p))*dist x y = (C*(D*α))*dist x y/cosh (r p) by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hα₁ dist_nonneg) (cosh_pos _).le
    · change C * m * dist x y^2 ≤ (1/16:ℝ)*dist x y^2/cosh (r p)
      dsimp only [m]
      rw [show C*(D*α/cosh (r p))*dist x y^2 = (C*(D*α))*dist x y^2/cosh (r p) by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hα₁ (sq_nonneg _)) (cosh_pos _).le
  have hclosed : IsClosed {p | 1-exp (-r p) ≤ exp (θ p)} :=
    isClosed_le (continuous_const.sub (continuous_exp.comp (lineRadius_lipschitz γ hγ).continuous.neg)) (continuous_exp.comp hθ)
  have hlarge {p z : X} (hp : T ≤ r p) (hz : z ∈ closedBall p 1) : |proj z-proj p| ≤ ζ/4 := by
    have H := projection_oscillation_of_lineComparison hs γ hγ (hpi γ hγ).continuous (hline γ hγ)
      (hT.trans hp) (show dist p z ≤ 1 by rwa [dist_comm])
    apply H.trans
    apply (div_le_iff₀ (cosh_pos (r p-1))).mpr
    have hh : r p/2 ≤ cosh (r p-1) := by
      rw [cosh_eq]
      linarith only [add_one_le_exp (r p-1),exp_pos (-(r p-1))]
    have hTT : 8/ζ ≤ r p := by dsimp [T] at hp; linarith only [hp]
    have hh' := mul_le_mul_of_nonneg_left (show 4/ζ ≤ cosh (r p-1) by linarith only [hh,hTT,show 8/ζ = 2*(4/ζ) by ring])
      (show 0 ≤ ζ/4 by positivity)
    rw [show ζ/4*(4/ζ) = 1 by field_simp] at hh'
    exact hh'
  have hgen : (G : Set X) ⊆ {p | 1-exp (-r p) ≤ exp (θ p)} := by
    intro p hp
    have hg := hG p hp
    change proj p ≤ l ∨ u ≤ proj p at hg
    change 1-exp (-r p) ≤ exp (θ p)
    by_cases hp' : T ≤ r p
    · have hθ₁ : -exp (-M) ≤ θ p := by
        apply (kernelAverage_bounds hv (hfin p) (hlo p) hφ hφb
          (l := -exp (-M)) (u := H) ?_ (fun z _ => (le_abs_self _).trans (hφb z))).1
        intro z hz
        have hh := abs_le.mp (hlarge hp' hz)
        apply le_min le_rfl
        apply (neg_nonpos.mpr (exp_pos (-M)).le).trans
        apply mul_nonneg hα.le
        rcases hg with hg | hg
        · linarith only [hg,hh.2,le_max_left (l-proj z) (proj z-u),hζ]
        · linarith only [hg,hh.1,le_max_right (l-proj z) (proj z-u),hζ]
      have hrM := exp_le_exp.mpr (neg_le_neg (hG₀ p hp))
      have H := add_one_le_exp (-exp (-M))
      exact (by linarith only [hrM,H] : 1-exp (-r p) ≤ exp (-exp (-M))).trans (exp_le_exp.mpr hθ₁)
    · have hθ₁ : -exp (-T) ≤ θ p := by
        apply (kernelAverage_bounds hv (hfin p) (hlo p) hφ hφb
          (l := -exp (-T)) (u := H) ?_ (fun z _ => (le_abs_self _).trans (hφb z))).1
        intro z hz
        have H := (hpi γ hγ).dist_le_mul z p
        rw [Real.dist_eq,NNReal.coe_one,one_mul] at H
        have hh := abs_le.mp (H.trans (show dist z p ≤ 1 from hz))
        apply le_min (neg_le_neg (exp_le_exp.mpr (neg_le_neg hMT)))
        have hm : -1 ≤ ζ/2+max (l-proj z) (proj z-u) := by
          rcases hg with hg | hg
          · linarith only [hg,hh.2,le_max_left (l-proj z) (proj z-u),hζ]
          · linarith only [hg,hh.1,le_max_right (l-proj z) (proj z-u),hζ]
        linarith only [mul_le_mul_of_nonneg_left hm hα.le,hα₀]
      have hrT := exp_le_exp.mpr (neg_le_neg (le_of_not_ge hp'))
      have H := add_one_le_exp (-exp (-T))
      exact (by linarith only [hrT,H] : 1-exp (-r p) ≤ exp (-exp (-T))).trans (exp_le_exp.mpr hθ₁)
  intro p hp
  have hF := closedHull_minimal hclosed hconv hgen hp.1
  change 1-exp (-r p) ≤ exp (θ p) at hF
  have hpproj : proj p ∈ Icc a b := hp.2
  let s := min (proj p-a) (b-proj p)
  have hs₀ : 0 ≤ s := le_min (sub_nonneg.mpr hpproj.1) (sub_nonneg.mpr hpproj.2)
  have hraw (z : X) {c : ℝ} (hc : |proj z-proj p| ≤ c) :
      φ z ≤ α*(c-ζ/2-s) := by
    have hh := abs_le.mp hc
    change min (-exp (-M)) (α*(ζ/2+max (l-proj z) (proj z-u))) ≤ _
    apply (min_le_right _ _).trans
    apply mul_le_mul_of_nonneg_left _ hα.le
    have h₁ : s ≤ proj p-a := min_le_left _ _
    have h₂ : s ≤ b-proj p := min_le_right _ _
    have hm : max (l-proj z) (proj z-u) ≤ c-ζ-s :=
      max_le (by linarith only [hl,hh.1,h₁]) (by linarith only [hu,hh.2,h₂])
    linarith only [hm]
  have hRp : r p ≤ R := by
    by_cases hp' : T ≤ r p
    · have hθ₂ : θ p ≤ -(α*ζ/4) := by
        apply (kernelAverage_bounds hv (hfin p) (hlo p) hφ hφb
          (l := -H) (u := -(α*ζ/4)) (fun z _ => (abs_le.mp (hφb z)).1) ?_).2
        intro z hz
        have hh := hraw z (hlarge hp' hz)
        linarith only [hh,mul_nonneg hα.le hs₀,
          show α*(ζ/4-ζ/2-s) = -(α*ζ/4)-α*s by ring]
      have hcap := hF.trans (exp_le_exp.mpr hθ₂)
      have ha := one_sub_exp_neg_ge hαζ.le
      have hp' := exp_neg_le_inv_one_add (lineRadius_nonneg γ hγ p)
      have hratio : (α*ζ/4)/(1+α*ζ/4) ≤ (1+r p)⁻¹ := by linarith only [hcap,ha,hp']
      have hm := (div_le_iff₀ (by linarith only [hαζ] : 0 < 1+α*ζ/4)).mp hratio
      rw [← div_eq_inv_mul] at hm
      have he := (le_div_iff₀ (by linarith only [lineRadius_nonneg γ hγ p] : 0 < 1+r p)).mp hm
      have hR' : r p ≤ (α*ζ/4)⁻¹ := by
        apply (mul_le_mul_right hαζ).mp
        rw [inv_mul_cancel₀ hαζ.ne']
        nlinarith only [he]
      exact hR'.trans (le_add_of_nonneg_left ((by norm_num : (0:ℝ) ≤ 2).trans hT))
    · exact (le_of_not_ge hp').trans (le_add_of_nonneg_right (inv_nonneg.mpr hαζ.le))
  refine ⟨hRp,fun n hn => ?_⟩
  change r p ≤ q^n
  have hθ₂ : θ p ≤ α*(1-s) := by
    apply (kernelAverage_bounds hv (hfin p) (hlo p) hφ hφb
      (l := -H) (u := α*(1-s)) (fun z _ => (abs_le.mp (hφb z)).1) ?_).2
    intro z hz
    have H := (hpi γ hγ).dist_le_mul z p
    rw [Real.dist_eq,NNReal.coe_one,one_mul] at H
    exact (hraw z (H.trans (show dist z p ≤ 1 from hz))).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hζ]) hα.le)
  have hs' : α*(1-s) ≤ -1-α*n := by
    change N+(n:ℝ) ≤ s at hn
    have hh := mul_le_mul_of_nonneg_left hn hα.le
    dsimp [N] at hh
    rw [mul_add,mul_add,mul_one,mul_inv_cancel₀ hα.ne'] at hh
    nlinarith only [hh,show α*(1-s) = α-α*s by ring]
  have hpow : exp (-α*(n:ℝ)) = q^n := by
    rw [mul_comm,exp_nat_mul]
  have hratio : r p/(1+r p) ≤ (1/2:ℝ)*q^n := by
    refine (one_sub_exp_neg_ge (lineRadius_nonneg γ hγ p)).trans (hF.trans ?_)
    calc
      _ ≤ exp (-1-α*n) := exp_le_exp.mpr (hθ₂.trans hs')
      _ = exp (-1)*q^n := by
        rw [show -1-α*(n:ℝ) = -1+(-α*(n:ℝ)) by ring,exp_add,hpow]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (exp_pos _).le _)
        rw [exp_neg]
        have h := add_one_le_exp (1:ℝ)
        rw [show (1:ℝ)+1 = 2 by norm_num] at h
        exact (inv_anti₀ (by norm_num) h).trans_eq (by norm_num)
  have hq₀ : 0 ≤ q := (exp_pos _).le
  have hq₁ : q ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hα.le)
  have hqr := pow_le_one₀ hq₀ hq₁ (n := n)
  have hr₁ : r p ≤ 1 := by
    have H := (div_le_iff₀ (by linarith only [lineRadius_nonneg γ hγ p] : 0 < 1+r p)).mp
      (hratio.trans (by linarith only [hqr] : (1/2:ℝ)*q^n ≤ 1/2))
    linarith only [H]
  have H := (div_le_iff₀ (by linarith only [lineRadius_nonneg γ hγ p] : 0 < 1+r p)).mp hratio
  exact H.trans (by nlinarith only [mul_nonneg (pow_nonneg hq₀ n) (sub_nonneg.mpr hr₁)])

end
end KKM.BowditchSlabTaper
