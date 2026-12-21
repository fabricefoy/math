import CubicHullCentroid

open Filter Metric Set
open scoped Topology InnerProductSpace

namespace KKM.CubicHullCurvatureReadout

open GaussLemma ShortGeodesicChart CubicHullChordAsymptotic CubicHullCentroid
open CubicHullHeightLimit CoordinateCurvature

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem eventually_vector_chord_error {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (hRad : ∀ Y, fderiv ℝ Γ 0 Y Y Y = 0) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ ab : E × E,
      ‖r⁻¹ • ab.1‖ ≤ R → ‖r⁻¹ • ab.2‖ ≤ R →
      ∀ t ∈ Icc (0 : ℝ) 1,
        let Y₀ := r⁻¹ • ab.1
        let Y₁ := r⁻¹ • ab.2
        let Δ := Y₁ - Y₀
        ‖(r ^ 2)⁻¹ • (r⁻¹ • g.segment ab t - ((1-t) • Y₀ + t • Y₁)) -
          (t * (1 - t) / 2) • (fderiv ℝ Γ 0 Y₀ Δ Δ)‖ ≤ C * r := by
  obtain ⟨C,hC,h⟩ := eventually_cubic_height_error_uniform g hΓ hzero hRad hR
  refine ⟨C,hC,?_⟩
  filter_upwards [h, self_mem_nhdsWithin] with r hr hrpos ab h₀ h₁ t ht
  dsimp only
  let Y₀ := r⁻¹ • ab.1
  let Y₁ := r⁻¹ • ab.2
  let Δ := Y₁ - Y₀
  let z := (r ^ 2)⁻¹ • (r⁻¹ • g.segment ab t - ((1-t) • Y₀ + t • Y₁)) -
    (t * (1 - t) / 2) • (fderiv ℝ Γ 0 Y₀ Δ Δ)
  change ‖z‖ ≤ C * r
  let l : E →L[ℝ] ℝ := innerSL ℝ z
  have hl : ‖l‖ = ‖z‖ := innerSL_apply_norm ℝ z
  have hz : l z = ‖z‖^2 := real_inner_self_eq_norm_sq z
  have heq : l z = cubicHeight l r (r⁻¹ • g.segment ab t) -
      ((1 - t) * cubicHeight l r Y₀ + t * cubicHeight l r Y₁ +
        t * (1 - t) * l (fderiv ℝ Γ 0 Y₀ Δ Δ) / 2) := by
    simp only [z,cubicHeight,map_sub,map_add,map_smul,smul_eq_mul]
    ring
  have hq := hr l ab h₀ h₁ t ht
  change |cubicHeight l r (r⁻¹ • g.segment ab t) -
      ((1 - t) * cubicHeight l r Y₀ + t * cubicHeight l r Y₁ +
        t * (1 - t) * l (fderiv ℝ Γ 0 Y₀ Δ Δ) / 2)| ≤ ‖l‖ * C * r at hq
  rw [← heq,hz,abs_of_nonneg (sq_nonneg _),hl] at hq
  rcases eq_or_lt_of_le (norm_nonneg z) with hz' | hz'
  · rw [← hz']
    exact mul_nonneg hC (le_of_lt hrpos)
  · apply le_of_mul_le_mul_left _ hz'
    simpa only [mul_assoc,pow_two] using hq

omit [CompleteSpace E] in
private theorem square_error (B : E →L[ℝ] E →L[ℝ] E) (x y : E) :
    ‖B x x - B y y‖ ≤ ‖B‖ * ‖x - y‖ * (‖x‖ + ‖y‖) := by
  have h : B x x - B y y = B (x-y) x + B y (x-y) := by
    simp only [map_sub,ContinuousLinearMap.sub_apply]
    abel
  rw [h]
  calc
    _ ≤ ‖B (x-y) x‖ + ‖B y (x-y)‖ := norm_add_le _ _
    _ ≤ ‖B‖ * ‖x-y‖ * ‖x‖ + ‖B‖ * ‖y‖ * ‖x-y‖ :=
      add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _)
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
/-- A two-stage centroid has a vector curvature expansion with linear
    error after division by the squared scale. -/
theorem centroid_vector_error {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (hRad : ∀ Y, fderiv ℝ Γ 0 Y Y Y = 0) (a b c : E) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
      let J := fderiv ℝ Γ (0 : E)
      let M := (1 / 2 : ℝ) • (b + c)
      let Q := (1 / 3 : ℝ) • (a + b + c)
      ‖(r ^ 2)⁻¹ • (r⁻¹ • centroid g a b c r - Q) -
        ((1 / 12 : ℝ) • (J b (c-b) (c-b)) + (1 / 9 : ℝ) • (J a (M-a) (M-a)))‖ ≤ C * r := by
  let R := ‖a‖ + ‖b‖ + ‖c‖
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hR₁ : ‖a‖ ≤ R := by dsimp [R]; linarith [norm_nonneg b,norm_nonneg c]
  have hR₂ : ‖b‖ ≤ R := by dsimp [R]; linarith [norm_nonneg a,norm_nonneg c]
  have hR₃ : ‖c‖ ≤ R := by dsimp [R]; linarith [norm_nonneg a,norm_nonneg b]
  obtain ⟨C,hC,hvec⟩ := eventually_vector_chord_error g hΓ hzero hRad hR
  obtain ⟨D,hD,_,_,haff⟩ := eventually_affine_chord_error g hΓ hzero hR
  let J := fderiv ℝ Γ (0 : E)
  let M₀ := (1 / 2 : ℝ) • (b + c)
  let Q := (1 / 3 : ℝ) • (a + b + c)
  let B := ‖J a‖ * D * (R + ‖a‖ + ‖M₀-a‖)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨C + (2 / 3) * C + (1 / 9) * B,by positivity,?_⟩
  filter_upwards [hvec,haff,Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r hv ha hr
  have hscale (x : E) : r⁻¹ • (r • x) = x := by
    rw [smul_smul,inv_mul_cancel₀ (ne_of_gt hr.1),one_smul]
  let mid := g.segment (r • b,r • c) (1 / 2)
  let M := r⁻¹ • mid
  let q := r⁻¹ • centroid g a b c r
  have hm := (ha (r • b,r • c) (by simpa only [hscale] using hR₂)
    (by simpa only [hscale] using hR₃)).2 (1/2) (by norm_num)
  have hMb : ‖M‖ ≤ R := hm.1
  have hMe : ‖M - M₀‖ ≤ D * r^2 := by
    have he : b + (1/2 : ℝ) • (c-b) = M₀ := by dsimp [M₀]; module
    simpa only [hscale,he] using hm.2.2.1
  let K := J b (c-b) (c-b)
  let L := J a (M-a) (M-a)
  let L₀ := J a (M₀-a) (M₀-a)
  let e₁ := (r^2)⁻¹ • (M-M₀) - (1/8 : ℝ) • K
  let e₂ := (r^2)⁻¹ • (q - ((1/3 : ℝ) • a + (2/3 : ℝ) • M)) - (1/9 : ℝ) • L
  have h₁ : ‖e₁‖ ≤ C * r := by
    have H := hv (r • b,r • c) (by simpa only [hscale] using hR₂)
      (by simpa only [hscale] using hR₃) (1/2) (by norm_num)
    have he : (1 - (1/2 : ℝ)) • b + (1/2 : ℝ) • c = M₀ := by dsimp [M₀]; module
    simpa only [hscale,he,show (1/2 : ℝ) * (1-1/2) / 2 = 1/8 by norm_num,e₁,M,mid,K,J] using H
  have h₂ : ‖e₂‖ ≤ C * r := by
    have H := hv (r • a,mid) (by simpa only [hscale] using hR₁) hMb (2/3) (by norm_num)
    simpa only [hscale,show (1:ℝ)-2/3 = 1/3 by norm_num,
      show (2/3 : ℝ) * (1/3) / 2 = 1/9 by norm_num,e₂,q,centroid,mid,M,L,J] using H
  have hdiff : ‖(M-a)-(M₀-a)‖ ≤ D * r^2 := by
    rw [show (M-a)-(M₀-a) = M-M₀ by abel]
    exact hMe
  have h₃ : ‖L-L₀‖ ≤ B * r := by
    calc
      _ ≤ ‖J a‖ * ‖(M-a)-(M₀-a)‖ * (‖M-a‖ + ‖M₀-a‖) := square_error _ _ _
      _ ≤ ‖J a‖ * (D * r^2) * (R + ‖a‖ + ‖M₀-a‖) := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add_right hMb _)
      _ = B * r^2 := by dsimp [B]; ring
      _ ≤ B * r := by
        apply mul_le_mul_of_nonneg_left _ hB
        nlinarith [mul_nonneg hr.1.le (sub_nonneg.mpr hr.2.le)]
  change ‖(r^2)⁻¹ • (q-Q) - ((1/12 : ℝ) • K + (1/9 : ℝ) • L₀)‖ ≤ _
  have he : (r^2)⁻¹ • (q-Q) - ((1/12 : ℝ) • K + (1/9 : ℝ) • L₀) =
      e₂ + (2/3 : ℝ) • e₁ + (1/9 : ℝ) • (L-L₀) := by
    dsimp [Q,e₁,e₂,M₀]
    module
  rw [he]
  calc
    _ ≤ ‖e₂‖ + ‖(2/3 : ℝ) • e₁‖ + ‖(1/9 : ℝ) • (L-L₀)‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ C*r + (2/3) * (C*r) + (1/9) * (B*r) := by
      simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/9)]
      gcongr
    _ = _ := by ring

omit [CompleteSpace E] in
private theorem centroid_coefficients {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (hΓ : DifferentiableAt ℝ Γ (0 : E)) (hzero : Γ 0 = 0)
    (hSym : ∀ᶠ x in 𝓝 (0 : E), ∀ u v, Γ x u v = Γ x v u)
    (hJ : ∀ Y, fderiv ℝ Γ 0 Y Y Y = 0) (a b : E) :
    let J := fderiv ℝ Γ (0 : E)
    let Ra := riemann Γ 0 a b a
    let Rb := riemann Γ 0 a b b
    (1/12 : ℝ) • J a (b-a) (b-a) = (1/18 : ℝ) • (Rb-Ra) ∧
    (1/9 : ℝ) • J a ((1/2 : ℝ) • b-a) ((1/2 : ℝ) • b-a) =
      (1/54 : ℝ) • Rb - (1/27 : ℝ) • Ra ∧
    (1/9 : ℝ) • J b ((1/2 : ℝ) • a-b) ((1/2 : ℝ) • a-b) =
      (1/27 : ℝ) • Rb - (1/54 : ℝ) • Ra := by
  dsimp only
  have ha (x y : ℝ) :
      fderiv ℝ Γ (0 : E) a (x • a+y • b) (x • a+y • b) =
        (2/3 * y : ℝ) • (x • riemann Γ 0 a b a + y • riemann Γ 0 a b b) := by
    rw [normal_christoffel_curvature hΓ hzero hSym hJ]
    simp only [riemann_add_middle,riemann_smul_middle,riemann_same,smul_zero,
      zero_add,riemann_add_last,riemann_smul_last,← smul_smul]
    module
  have hb (x y : ℝ) :
      fderiv ℝ Γ (0 : E) b (x • a+y • b) (x • a+y • b) =
        (-2/3 * x : ℝ) • (x • riemann Γ 0 a b a + y • riemann Γ 0 a b b) := by
    rw [normal_christoffel_curvature hΓ hzero hSym hJ]
    simp only [riemann_add_middle,riemann_smul_middle,riemann_same,smul_zero,
      add_zero,riemann_add_last,riemann_smul_last,riemann_swap Γ 0 b a a,riemann_swap Γ 0 b a b,
      smul_neg,← neg_add,← smul_smul,smul_neg,neg_smul]
    module
  refine ⟨?_,?_,?_⟩
  · rw [show b-a = (-1 : ℝ) • a + (1 : ℝ) • b by module,ha (-1) 1]
    module
  · rw [show (1/2 : ℝ) • b-a = (-1 : ℝ) • a + (1/2 : ℝ) • b by module,ha (-1) (1/2)]
    module
  · rw [show (1/2 : ℝ) • a-b = (1/2 : ℝ) • a + (-1 : ℝ) • b by module,hb (1/2) (-1)]
    module

set_option maxHeartbeats 2200000 in
/-- Centering the three two-stage averages gives the two vector curvature
    coefficients with an O(r) remainder after rescaling. -/
theorem centered_vector_readout {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (hSym : ∀ᶠ x in 𝓝 (0 : E), ∀ u v, Γ x u v = Γ x v u)
    (hRad : ∀ᶠ x in 𝓝 (0 : E), Γ x x x = 0) (a b : E) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
      let q₀ := r⁻¹ • centroid g 0 a b r
      let qₐ := r⁻¹ • centroid g a b 0 r
      let qᵦ := r⁻¹ • centroid g b 0 a r
      let mean := (1/3 : ℝ) • (q₀ + qₐ + qᵦ)
      ‖(r^2)⁻¹ • (qᵦ-mean) - (1/54 : ℝ) • riemann Γ 0 a b a‖ ≤ C*r ∧
      ‖(r^2)⁻¹ • (qₐ-mean) + (1/54 : ℝ) • riemann Γ 0 a b b‖ ≤ C*r := by
  have hd := hΓ.differentiableAt (by decide)
  have hJ := differentiated_radial_identity hd hzero hRad
  obtain ⟨C₀,hC₀,he₀⟩ := centroid_vector_error g hΓ hzero hJ 0 a b
  obtain ⟨Cₐ,hCₐ,heₐ⟩ := centroid_vector_error g hΓ hzero hJ a b 0
  obtain ⟨Cᵦ,hCᵦ,heᵦ⟩ := centroid_vector_error g hΓ hzero hJ b 0 a
  obtain ⟨ha₀,haₐ,haᵦ⟩ := centroid_coefficients hd hzero hSym hJ a b
  refine ⟨C₀+Cₐ+Cᵦ,by positivity,?_⟩
  filter_upwards [he₀,heₐ,heᵦ,self_mem_nhdsWithin] with r h₀ hₐ hᵦ hr
  have hr' : 0 < r := hr
  dsimp only at h₀ hₐ hᵦ ha₀ haₐ haᵦ ⊢
  let Ra := riemann Γ 0 a b a
  let Rb := riemann Γ 0 a b b
  let J := fderiv ℝ Γ (0 : E)
  let q₀ := r⁻¹ • centroid g 0 a b r
  let qₐ := r⁻¹ • centroid g a b 0 r
  let qᵦ := r⁻¹ • centroid g b 0 a r
  let Q := (1/3 : ℝ) • (a+b)
  let mean := (1/3 : ℝ) • (q₀+qₐ+qᵦ)
  let e₀ := (r^2)⁻¹ • (q₀-Q) - (1/18 : ℝ) • (Rb-Ra)
  let eₐ := (r^2)⁻¹ • (qₐ-Q) - ((1/54 : ℝ) • Rb - (1/27 : ℝ) • Ra)
  let eᵦ := (r^2)⁻¹ • (qᵦ-Q) - ((1/27 : ℝ) • Rb - (1/54 : ℝ) • Ra)
  have h₀' : ‖e₀‖ ≤ C₀*r := by
    simpa only [zero_add,sub_zero,map_zero,ContinuousLinearMap.zero_apply,smul_zero,add_zero,
      ha₀,e₀,q₀,Q,Ra,Rb] using h₀
  have hₐ' : ‖eₐ‖ ≤ Cₐ*r := by
    have hZ : J b (-b) (-b) = 0 := by
      simp only [map_neg,ContinuousLinearMap.neg_apply,neg_neg,J,hJ]
    simpa only [add_zero,zero_sub,show fderiv ℝ Γ 0 b (-b) (-b) = 0 from hZ,
      smul_zero,zero_add,haₐ,eₐ,qₐ,Q,Ra,Rb] using hₐ
  have hᵦ' : ‖eᵦ‖ ≤ Cᵦ*r := by
    simpa only [zero_add,add_zero,sub_zero,map_zero,ContinuousLinearMap.zero_apply,smul_zero,
      haᵦ,eᵦ,qᵦ,Q,Ra,Rb,add_comm b a] using hᵦ
  have hB : (r^2)⁻¹ • (qᵦ-mean) - (1/54 : ℝ) • Ra =
      (2/3 : ℝ) • eᵦ - (1/3 : ℝ) • eₐ - (1/3 : ℝ) • e₀ := by
    dsimp [mean,eᵦ,eₐ,e₀]
    module
  have hA : (r^2)⁻¹ • (qₐ-mean) + (1/54 : ℝ) • Rb =
      (2/3 : ℝ) • eₐ - (1/3 : ℝ) • eᵦ - (1/3 : ℝ) • e₀ := by
    dsimp [mean,eᵦ,eₐ,e₀]
    module
  have hBound (x y z : E) {Cx Cy Cz : ℝ} (hx : ‖x‖ ≤ Cx*r)
      (hy : ‖y‖ ≤ Cy*r) (hz : ‖z‖ ≤ Cz*r) :
      ‖(2/3 : ℝ) • x - (1/3 : ℝ) • y - (1/3 : ℝ) • z‖ ≤ (Cx+Cy+Cz)*r := by
    calc
      _ ≤ ‖(2/3 : ℝ) • x‖ + ‖(1/3 : ℝ) • y‖ + ‖(1/3 : ℝ) • z‖ :=
        (norm_sub_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
      _ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by
        simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3),
          abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/3)]
        exact add_le_add (add_le_add (mul_le_of_le_one_left (norm_nonneg _) (by norm_num))
          (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)))
          (mul_le_of_le_one_left (norm_nonneg _) (by norm_num))
      _ ≤ (Cx+Cy+Cz)*r := by linarith
  change ‖(r^2)⁻¹ • (qᵦ-mean) - (1/54 : ℝ) • Ra‖ ≤ _ ∧
    ‖(r^2)⁻¹ • (qₐ-mean) + (1/54 : ℝ) • Rb‖ ≤ _
  rw [hB,hA]
  exact ⟨(hBound _ _ _ hᵦ' hₐ' h₀').trans_eq (by ring),
    (hBound _ _ _ hₐ' hᵦ' h₀').trans_eq (by ring)⟩

/-- Applying a continuous linear projection gives the normal-curvature
    readout, with a constant proportional to the projection norm. -/
theorem centered_projected_readout {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (hSym : ∀ᶠ x in 𝓝 (0 : E), ∀ u v, Γ x u v = Γ x v u)
    (hRad : ∀ᶠ x in 𝓝 (0 : E), Γ x x x = 0) (a b : E) (P : E →L[ℝ] E) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
      let q₀ := r⁻¹ • centroid g 0 a b r
      let qₐ := r⁻¹ • centroid g a b 0 r
      let qᵦ := r⁻¹ • centroid g b 0 a r
      let mean := (1/3 : ℝ) • (q₀ + qₐ + qᵦ)
      ‖(r^2)⁻¹ • P (qᵦ-mean) - (1/54 : ℝ) • P (riemann Γ 0 a b a)‖ ≤ C*r ∧
      ‖(r^2)⁻¹ • P (qₐ-mean) + (1/54 : ℝ) • P (riemann Γ 0 a b b)‖ ≤ C*r := by
  obtain ⟨C,hC,h⟩ := centered_vector_readout g hΓ hzero hSym hRad a b
  refine ⟨‖P‖ * C,by positivity,?_⟩
  filter_upwards [h] with r hr
  dsimp only at hr ⊢
  have hb := (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left hr.1 (norm_nonneg P))
  have ha := (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left hr.2 (norm_nonneg P))
  exact ⟨by simpa only [map_sub,map_smul,mul_assoc] using hb,
    by simpa only [map_add,map_smul,mul_assoc] using ha⟩

end KKM.CubicHullCurvatureReadout
