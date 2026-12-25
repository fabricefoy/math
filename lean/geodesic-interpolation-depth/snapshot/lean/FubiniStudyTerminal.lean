import FubiniStudyFiber

/-! In the terminal chart the two reflected generators cannot both be
tight. The sign test uses the actual projective affine coordinates. -/

open Set Filter
open scoped InnerProductSpace LinearAlgebra.Projectivization Topology

namespace KKM.FubiniStudy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable def terminalLift (F : OrthonormalBasis (Fin 3) ℂ E) (y : ℝ) : UnitLift E :=
  normalizeLift (frameLift F 0 ((y : ℂ)*Complex.I)) (frameLift_ne_zero _ _ _)

theorem terminalLift_ray (F : OrthonormalBasis (Fin 3) ℂ E) (y : ℝ) :
    ray (terminalLift F y) = framePoint F 0 ((y : ℂ)*Complex.I) :=
  normalizeLift_ray _ _

private theorem terminal_chart_first (F : OrthonormalBasis (Fin 3) ℂ E) (y : ℝ)
    (z₁ z₂ : ℂ) :
    chartCoordinate (terminalLift F y : E) (F 1) (framePoint F z₁ z₂) =
      (‖frameLift F 0 ((y : ℂ)*Complex.I)‖ : ℂ) *
        (z₁/(1-(y : ℂ)*Complex.I*z₂)) := by
  rw [framePoint,chartCoordinate_raw,frameLift_coord_one]
  let X := frameLift F 0 ((y : ℂ)*Complex.I)
  change z₁ / ⟪((‖X‖⁻¹ : ℝ) : ℂ) • X,frameLift F z₁ z₂⟫_ℂ = _
  rw [inner_smul_left,show (starRingEnd ℂ) ((‖X‖⁻¹ : ℝ) : ℂ) = ((‖X‖⁻¹ : ℝ) : ℂ) from Complex.conj_ofReal _]
  dsimp only [X]
  rw [frameLift_inner]
  simp only [star_zero,zero_mul,add_zero,star_mul,Complex.star_def,Complex.conj_ofReal,
    Complex.conj_I,neg_mul,← sub_eq_add_neg,Complex.ofReal_inv]
  rw [div_mul_eq_div_div,div_inv_eq_mul]
  ring

private theorem terminal_den_re_pos {y : ℝ} {z : ℂ} (hy : |y| < 1) (hz : ‖z‖ < 1) :
    0 < (1-(y : ℂ)*Complex.I*z).re := by
  have hz' : |z.im| < 1 := (Complex.abs_im_le_norm _).trans_lt hz
  have hb : |y*z.im| < 1 := by
    rw [abs_mul]
    exact (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hz'.le (abs_nonneg y) :
      |y| * |z.im| ≤ |y|).trans_lt hy
  have h' := (abs_lt.mp hb).1
  simpa [Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im] using
    (show 0 < 1+y*z.im by linarith only [h'])

private theorem terminal_first_re (F : OrthonormalBasis (Fin 3) ℂ E) {y : ℝ} {a b : ℂ}
    :
    (chartCoordinate (terminalLift F y : E) (F 1) (framePoint F a b)).re =
      ‖frameLift F 0 ((y : ℂ)*Complex.I)‖ /
        Complex.normSq (1-(y : ℂ)*Complex.I*b) *
          (a.re-y*(a*star b).im) := by
  rw [terminal_chart_first]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.div_re,← add_div]
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.one_re,
    Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,mul_zero,zero_mul,sub_zero,
    zero_sub,add_zero,zero_add,mul_one,neg_mul,mul_neg,sub_neg_eq_add]
  ring

/-- The real generator and a conjugate pair that are strict at the
old support supply at most one tight generator at the terminal point. -/
theorem terminal_generators_at_most_one (F : OrthonormalBasis (Fin 3) ℂ E)
    {u v y : ℝ} {a b : ℂ} (hy : |y| < 1) (hv : |v| < 1) (hb : ‖b‖ < 1)
    (hu : u < 0) (ha : a.re < 0) :
    let G : Set (ℙ ℂ E) := {framePoint F (u : ℂ) (v : ℂ),framePoint F a b,framePoint F (star a) (star b)}
    ∀ p ∈ G, ∀ q ∈ G,
      (chartCoordinate (terminalLift F y : E) (F 1) p).re = 0 →
      (chartCoordinate (terminalLift F y : E) (F 1) q).re = 0 → p = q := by
  let X := frameLift F 0 ((y : ℂ)*Complex.I)
  have hX : 0 < ‖X‖ := norm_pos_iff.mpr (frameLift_ne_zero F _ _)
  have hd (z : ℂ) (hz : ‖z‖ < 1) : 0 < Complex.normSq (1-(y : ℂ)*Complex.I*z) := by
    rw [Complex.normSq_eq_norm_sq]
    apply sq_pos_of_pos
    apply norm_pos_iff.mpr
    intro he
    have h := terminal_den_re_pos hy hz
    rw [he,Complex.zero_re] at h
    exact (lt_irrefl _ h)
  have hvr : ‖(v : ℂ)‖ < 1 := by rwa [Complex.norm_real,Real.norm_eq_abs]
  have hbr : ‖star b‖ < 1 := by rwa [norm_star]
  have hreal : (chartCoordinate (terminalLift F y : E) (F 1) (framePoint F (u : ℂ) (v : ℂ))).re < 0 := by
    rw [terminal_first_re F]
    apply mul_neg_of_pos_of_neg (div_pos hX (hd _ hvr))
    simpa [Complex.star_def,Complex.mul_im] using hu
  have hpair : ¬((chartCoordinate (terminalLift F y : E) (F 1) (framePoint F a b)).re = 0 ∧
      (chartCoordinate (terminalLift F y : E) (F 1) (framePoint F (star a) (star b))).re = 0) := by
    rintro ⟨h₁,h₂⟩
    rw [terminal_first_re F] at h₁
    rw [terminal_first_re F] at h₂
    have h₁' := (mul_eq_zero.mp h₁).resolve_left (div_pos hX (hd _ hb)).ne'
    have h₂' := (mul_eq_zero.mp h₂).resolve_left (div_pos hX (hd _ hbr)).ne'
    have hsum : a.re-y*(a*star b).im + ((star a).re-y*((star a)*(star (star b))).im) < 0 := by
      simp only [Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.conj_conj,Complex.mul_im]
      linarith only [ha]
    rw [h₁',h₂',add_zero] at hsum
    exact (lt_irrefl _ hsum)
  intro G p hp q hq hp₀ hq₀
  simp only [G,mem_insert_iff,mem_singleton_iff] at hp hq
  rcases hp with rfl|rfl|rfl
  · exact (hreal.ne hp₀).elim
  · rcases hq with rfl|rfl|rfl
    · exact (hreal.ne hq₀).elim
    · rfl
    · exact (hpair ⟨hp₀,hq₀⟩).elim
  · rcases hq with rfl|rfl|rfl
    · exact (hreal.ne hq₀).elim
    · exact (hpair ⟨hq₀,hp₀⟩).elim
    · rfl

#print axioms terminal_generators_at_most_one

private theorem terminal_coordinates (F : OrthonormalBasis (Fin 3) ℂ E) (y : ℝ) :
    let q := (terminalLift F y : E)
    let n := ‖frameLift F 0 ((y : ℂ)*Complex.I)‖⁻¹
    ⟪F 0,q⟫_ℂ = (n : ℂ) ∧ ⟪F 1,q⟫_ℂ = 0 ∧
      ⟪F 2,q⟫_ℂ = (n : ℂ)*(y : ℂ)*Complex.I := by
  dsimp only
  change ⟪F 0,((_ : ℝ) : ℂ) • frameLift F 0 ((y : ℂ)*Complex.I)⟫_ℂ = _ ∧
    ⟪F 1,((_ : ℝ) : ℂ) • frameLift F 0 ((y : ℂ)*Complex.I)⟫_ℂ = _ ∧
    ⟪F 2,((_ : ℝ) : ℂ) • frameLift F 0 ((y : ℂ)*Complex.I)⟫_ℂ = _
  simp only [inner_smul_right,frameLift_zero_coord,frameLift_coord_one,frameLift_coord_two,
    mul_one,mul_zero,true_and,mul_assoc]

theorem terminalLift_orthogonal (F : OrthonormalBasis (Fin 3) ℂ E) (y : ℝ) :
    ⟪F 1,(terminalLift F y : E)⟫_ℂ = 0 := (terminal_coordinates F y).2.1

/-- At the maximum of the imaginary second axis, a short chord in
the hull must leave the complex slice. Inside the slice an incoming
direction would have to lie on the imaginary axis and continue past
the terminal point. -/
theorem terminal_chord_leaves_slice {Q : Set (ℙ ℂ E)}
    (F : OrthonormalBasis (Fin 3) ℂ E) {y : ℝ}
    (hsmall : ∀ p ∈ Q, fsDist (framePoint F 0 0) p < Real.pi/4)
    (hside : ∀ z : ℂ, framePoint F 0 z ∈ Q → z.re ≤ 0)
    (hmax : ∀ t : ℝ, framePoint F 0 ((t : ℂ)*Complex.I) ∈ Q → t ≤ y)
    (V : UnitLift E) (hV : ⟪(terminalLift F y : E),(V : E)⟫_ℂ = 0)
    {l r : ℝ} (hl : l < 0) (hr : 0 < r)
    (hchord : ∀ t ∈ Icc l r, ray (circleLift (terminalLift F y) V hV t) ∈ Q) :
    ⟪F 1,(V : E)⟫_ℂ ≠ 0 := by
  intro hA
  let q := terminalLift F y
  let a := ⟪F 0,(V : E)⟫_ℂ
  let b := ⟪F 2,(V : E)⟫_ℂ
  let n := ‖frameLift F 0 ((y : ℂ)*Complex.I)‖⁻¹
  let c (t : ℝ) := n*Real.cos t
  let D (t : ℝ) := (c t : ℂ)+(y : ℂ)*Complex.I*(Real.sin t : ℂ)*b
  let N (t : ℝ) := (y : ℂ)*Complex.I*(c t : ℂ)+(Real.sin t : ℂ)*b
  have hn : 0 < n := inv_pos.mpr (norm_pos_iff.mpr (frameLift_ne_zero F _ _))
  have ha : a = (y : ℂ)*Complex.I*b := by
    have h := hV
    change ⟪((n : ℂ) • frameLift F 0 ((y : ℂ)*Complex.I)),(V : E)⟫_ℂ = 0 at h
    rw [inner_smul_left,show (starRingEnd ℂ) (n : ℂ) = (n : ℂ) from Complex.conj_ofReal _] at h
    have h₀ := (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hn.ne')
    simp only [frameLift,inner_add_left,inner_smul_left,map_zero,zero_mul,add_zero,
      Complex.star_def,map_mul,Complex.conj_ofReal,Complex.conj_I,neg_mul] at h₀
    change a + (y : ℂ)*(-Complex.I)*b = 0 at h₀
    linear_combination h₀
  have hb : b ≠ 0 := by
    intro hb₀
    have ha₀ : a = 0 := by simp only [ha,hb₀,mul_zero]
    apply lift_ne_zero V
    apply F.repr.injective
    ext i
    rw [map_zero]
    simp only [OrthonormalBasis.repr_apply_apply,Pi.zero_apply]
    fin_cases i
    · exact ha₀
    · exact hA
    · exact hb₀
  let Z (t : ℝ) := circleLift q V hV t
  have hcoords (t : ℝ) : ⟪F 0,(Z t : E)⟫_ℂ = D t ∧
      ⟪F 1,(Z t : E)⟫_ℂ = 0 ∧ ⟪F 2,(Z t : E)⟫_ℂ = N t := by
    have hx₀ : ⟪F 0,(q : E)⟫_ℂ = (n : ℂ) := (terminal_coordinates F y).1
    have hx₁ : ⟪F 1,(q : E)⟫_ℂ = 0 := (terminal_coordinates F y).2.1
    have hx₂ : ⟪F 2,(q : E)⟫_ℂ = (n : ℂ)*(y : ℂ)*Complex.I := (terminal_coordinates F y).2.2
    change ⟪F 0,circle (q : E) V t⟫_ℂ = D t ∧
      ⟪F 1,circle (q : E) V t⟫_ℂ = 0 ∧ ⟪F 2,circle (q : E) V t⟫_ℂ = N t
    simp only [circle,inner_add_right,inner_smul_right,hA,hx₀,hx₁,hx₂,
      show ⟪F 0,(V : E)⟫_ℂ = _ from ha,show ⟪F 2,(V : E)⟫_ℂ = b from rfl,mul_zero,add_zero,
      true_and,D,N,c,Complex.ofReal_mul]
    exact ⟨by ring,by ring⟩
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (D t).re := by
    have hcont : Continuous D := by dsimp [D,c]; fun_prop
    have h₀ : 0 < (D 0).re := by simpa [D,c] using hn
    exact (Complex.continuous_re.comp hcont).continuousAt.tendsto.eventually_const_lt h₀
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hnear
  let e := min δ (min (-l) (min r (Real.pi/4))) / 2
  have he : 0 < e := half_pos (lt_min hδ (lt_min (neg_pos.mpr hl) (lt_min hr (by linarith [Real.pi_pos]))))
  have heb : e < δ := by dsimp [e]; linarith [min_le_left δ (min (-l) (min r (Real.pi/4)))]
  have hel : -e ∈ Icc l r := by
    have he' : e ≤ -l := by dsimp [e]; linarith [min_le_right δ (min (-l) (min r (Real.pi/4))),min_le_left (-l) (min r (Real.pi/4))]
    exact ⟨by linarith,by linarith⟩
  have her : e ∈ Icc l r := by
    have he' : e ≤ r := by
      dsimp [e]
      linarith [min_le_right δ (min (-l) (min r (Real.pi/4))),
        min_le_right (-l) (min r (Real.pi/4)),min_le_left r (Real.pi/4)]
    exact ⟨by linarith,he'⟩
  have hepi : e < Real.pi/2 := by
    dsimp [e]
    linarith [min_le_right δ (min (-l) (min r (Real.pi/4))),
      min_le_right (-l) (min r (Real.pi/4)),min_le_right r (Real.pi/4),Real.pi_pos]
  have hD (t : ℝ) (ht : |t| < δ) : 0 < (D t).re :=
    hball (by rwa [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs])
  have hDl : 0 < (D (-e)).re := hD _ (by rwa [abs_neg,abs_of_pos he])
  have hDr : 0 < (D e).re := hD _ (by rwa [abs_of_pos he])
  have hchart (t : ℝ) (ht : t ∈ Icc l r) :
      framePoint F 0 (N t / D t) ∈ Q := by
    have hp := hchord t ht
    have hq := hsmall _ hp
    rw [framePoint_origin] at hq
    have hh := framePoint_of_nonorthogonal F (ray (Z t)) (hq.trans (by linarith [Real.pi_pos]))
    rw [chartCoordinate_ray,chartCoordinate_ray,(hcoords t).1,(hcoords t).2.1,
      (hcoords t).2.2,zero_div] at hh
    exact hh ▸ hp
  have hnorm (t : ℝ) (ht : 0 < (D t).re) : 0 < Complex.normSq (D t) := by
    rw [Complex.normSq_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (fun h => ht.ne' (by simp [h])))
  have hformula (t : ℝ) : (N t/D t).re =
      (c t*Real.sin t*(1+y^2)*b.re)/Complex.normSq (D t) := by
    rw [Complex.div_re,← add_div]
    congr 1
    simp only [D,N,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
      sub_zero,zero_sub,add_zero,zero_add,mul_one]
    ring
  have hcPos : 0 < c e := mul_pos hn (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hepi⟩)
  have hcNeg : 0 < c (-e) := by simpa only [c,Real.cos_neg] using hcPos
  have hsPos : 0 < Real.sin e := Real.sin_pos_of_pos_of_lt_pi he (by linarith [Real.pi_pos])
  have hsNeg : Real.sin (-e) < 0 := by rw [Real.sin_neg]; exact neg_neg_of_pos hsPos
  have hs1 : 0 < 1+y^2 := by positivity
  have hleft := hside _ (hchart (-e) hel)
  have hright := hside _ (hchart e her)
  rw [hformula] at hleft hright
  have hr' := (div_le_iff₀ (hnorm _ hDr)).mp hright
  have hl' := (div_le_iff₀ (hnorm _ hDl)).mp hleft
  rw [zero_mul] at hr' hl'
  have hb₀ : b.re = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right hr' (mul_pos (mul_pos hcPos hsPos) hs1))
    (nonneg_of_mul_nonpos_left (by rwa [mul_comm]) (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hcNeg hsNeg) hs1))
  have hbim : b.im ≠ 0 := fun he => hb (Complex.ext hb₀ he)
  have htest (t : ℝ) (ht : t ∈ Icc l r) (hd : 0 < (D t).re)
      (hs : 0 < Real.sin t*b.im) : False := by
    let R := c t-y*Real.sin t*b.im
    let M := y*c t+Real.sin t*b.im
    have hD' : D t = (R : ℂ) := by
      apply Complex.ext <;> simp [D,R,hb₀,Complex.mul_re,Complex.mul_im,sub_eq_add_neg]
    have hN' : N t = (M : ℂ)*Complex.I := by
      apply Complex.ext <;> simp [N,M,hb₀,Complex.mul_re,Complex.mul_im,mul_comm,mul_assoc]
    have hR : 0 < R := by rwa [hD',Complex.ofReal_re] at hd
    have he' : N t / D t = (((M/R : ℝ) : ℂ)*Complex.I) := by
      rw [hD',hN',Complex.ofReal_div]; ring
    have hmax' := hmax (M/R) (he' ▸ hchart t ht)
    have ht' := (div_le_iff₀ hR).mp hmax'
    dsimp only [M,R] at ht'
    nlinarith only [ht',mul_pos hs hs1]
  rcases lt_or_gt_of_ne hbim with hn'|hp'
  · exact htest (-e) hel hDl (mul_pos_of_neg_of_neg hsNeg hn')
  · exact htest e her hDr (mul_pos hsPos hp')

#print axioms terminal_chord_leaves_slice

/-- The constant first-coordinate normal is transported to the terminal
point along the imaginary second axis. -/
theorem terminal_axis_support {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    (F : OrthonormalBasis (Fin 3) ℂ E) {y : ℝ} (hy : 0 < y)
    (h₀ : framePoint F 0 0 ∈ Q) (hyQ : framePoint F 0 ((y : ℂ)*Complex.I) ∈ Q)
    (hreflect : ∀ z₁ z₂, framePoint F z₁ z₂ ∈ Q → framePoint F (star z₁) (star z₂) ∈ Q)
    (hs : Supports Q (F 0) (F 1)) :
    Supports Q (terminalLift F y : E) (F 1) := by
  let x := frameUnit F 0
  let w : UnitLift E := ⟨Complex.I • F 2,by rw [norm_smul,Complex.norm_I,F.orthonormal.1 2,one_mul]⟩
  have h₀₂ : ⟪F 0,F 2⟫_ℂ = 0 := by
    simp only [orthonormal_iff_ite.mp F.orthonormal,if_neg (show (0 : Fin 3) ≠ 2 by decide)]
  have h₂₁ : ⟪F 2,F 1⟫_ℂ = 0 := by
    simp only [orthonormal_iff_ite.mp F.orthonormal,if_neg (show (2 : Fin 3) ≠ 1 by decide)]
  have h₁₂ : ⟪F 1,F 2⟫_ℂ = 0 := by
    simp only [orthonormal_iff_ite.mp F.orthonormal,if_neg (show (1 : Fin 3) ≠ 2 by decide)]
  have h₂₂ : ⟪F 2,F 2⟫_ℂ = 1 := by simp only [orthonormal_iff_ite.mp F.orthonormal,if_pos rfl,ite_true]
  have h₀₁ : ⟪F 0,F 1⟫_ℂ = 0 := by
    simp only [orthonormal_iff_ite.mp F.orthonormal,if_neg (show (0 : Fin 3) ≠ 1 by decide)]
  have hw : ⟪(x : E),(w : E)⟫_ℂ = 0 := by
    change ⟪F 0,Complex.I • F 2⟫_ℂ = 0
    rw [inner_smul_right,h₀₂,mul_zero]
  have hwp : ⟪(w : E),F 1⟫_ℂ = 0 := by
    change ⟪Complex.I • F 2,F 1⟫_ℂ = 0
    rw [inner_smul_left,h₂₁,mul_zero]
  let T := Real.arctan y
  have hT : 0 < T := by simpa only [Real.arctan_zero] using Real.arctan_lt_arctan hy
  have hT' : T < Real.pi/2 := Real.arctan_lt_pi_div_two y
  have hc (t : ℝ) (ht : t ∈ Icc (-T) T) : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hchart (t : ℝ) (ht : t ∈ Icc (-T) T) :
      framePoint F 0 ((Real.tan t : ℂ)*Complex.I) = ray (circleLift x w hw t) := by
    have h := frame_circle_coords F hw (hc t ht).ne'
    change framePoint F ((Real.tan t : ℂ)*⟪F 1,Complex.I • F 2⟫_ℂ)
      ((Real.tan t : ℂ)*⟪F 2,Complex.I • F 2⟫_ℂ) = _ at h
    simpa only [inner_smul_right,h₁₂,h₂₂,mul_zero,mul_one] using h
  have hTq : ray (circleLift x w hw T) ∈ Q := by
    rw [← hchart T ⟨by linarith,le_rfl⟩,show Real.tan T = y from Real.tan_arctan _]
    exact hyQ
  have hx : ray x ∈ Q := framePoint_origin F ▸ h₀
  have hZ (t : ℝ) (ht : t ∈ Icc (-T) T) : ray (circleLift x w hw t) ∈ Q := by
    by_cases he : 0 ≤ t
    · exact hQ x w hw hT hT' hx hTq t ⟨he,ht.2⟩
    · have ht' : -t ∈ Icc 0 T := ⟨by linarith,by linarith [ht.1]⟩
      have hR := hQ x w hw hT hT' hx hTq (-t) ht'
      rw [← hchart (-t) ⟨by linarith [ht'.1],ht'.2⟩] at hR
      have hZ' := hreflect _ _ hR
      rw [← hchart t ht]
      have hstar : star ((Real.tan (-t) : ℂ)*Complex.I) = (Real.tan t : ℂ)*Complex.I := by
        rw [Real.tan_neg]
        apply Complex.ext <;>
          simp only [Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.mul_re,Complex.mul_im,
            Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
            sub_zero,zero_sub,add_zero,zero_add,mul_one,neg_zero,neg_neg]
      simpa only [star_zero,hstar] using hZ' 
  have hn : Supports Q (circle (x : E) w T) (F 1) := by
    have hs' : Supports Q (x : E) (F 1+((0 : ℂ)*Complex.I) • (w : E)) := by simpa using hs
    have hh := supports_parallel_midpoint_forward hQ hw h₀₁ hwp 0 hT hT hZ hs'
    simpa only [parallelNormal,Complex.ofReal_zero,zero_mul,zero_smul,add_zero] using hh
  have hct := hc T ⟨by linarith,le_rfl⟩
  let X := frameLift F 0 ((y : ℂ)*Complex.I)
  have hscale : circle (x : E) w T = (Real.cos T : ℂ) • X := by
    have htan : Real.sin T = Real.cos T*y := by
      have ht : Real.tan T = y := Real.tan_arctan _
      rw [Real.tan_eq_sin_div_cos,div_eq_iff hct.ne'] at ht
      linarith only [ht]
    change circle (F 0) (Complex.I • F 2) T = (Real.cos T : ℂ) • X
    rw [circle,htan,Complex.ofReal_mul]
    simp only [X,frameLift,zero_smul,add_zero,smul_add,smul_smul,mul_assoc]
  have hN : Real.cos T * ‖X‖ = 1 := by
    have hnorm := (circleLift x w hw T).2
    change ‖circle (x : E) w T‖ = 1 at hnorm
    rwa [hscale,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hct] at hnorm
  have hunit : (terminalLift F y : E) = circle (x : E) w T := by
    rw [hscale]
    change ((‖X‖⁻¹ : ℝ) : ℂ) • X = (Real.cos T : ℂ) • X
    rw [← one_div,show 1/‖X‖ = Real.cos T from
      (div_eq_iff (norm_ne_zero_iff.mpr (frameLift_ne_zero F _ _))).mpr hN.symm]
  exact hunit.symm ▸ hn

noncomputable local instance : MetricSpace (ℙ ℂ E) := metricSpace

/-- With the first real supporting face recentered, the reflected
triple yields a contradiction to closedness of the actual finite hull. -/
theorem recentered_reflected_hull_not_closed
    (F : OrthonormalBasis (Fin 3) ℂ E) (o : ℙ ℂ E) {ρ u v : ℝ} {a b : ℂ}
    (hρ : 4*ρ < Real.pi/2) :
    let G : Set (ℙ ℂ E) := {framePoint F (u : ℂ) (v : ℂ),framePoint F a b,framePoint F (star a) (star b)}
    let H := HullStageDescent.hull chordInterp G
    (∀ p ∈ H, fsDist o p ≤ ρ) →
    framePoint F 0 0 ∈ H →
    (∀ z₁ z₂, framePoint F z₁ z₂ ∈ H → framePoint F (star z₁) (star z₂) ∈ H) →
    (∀ x y : ℝ, framePoint F (x : ℂ) (y : ℂ) ∈ H → x ≤ 0) →
    (∀ y : ℝ, framePoint F 0 (y : ℂ) ∈ H → y ≤ 0) →
    (∀ x y : ℝ, framePoint F (x : ℂ) (y : ℂ) ∈ H →
      framePoint F (-x : ℝ) (-y : ℝ) ∈ H → x = 0 ∧ y = 0) →
    (∀ z₁ z₂, framePoint F z₁ z₂ ∈ G → (mirrorCoordinates z₁ z₂).1 < 0) →
    ¬ IsClosed H := by
  intro G H htrap h₀ hreflect hreal hface hext hG hclosed
  have hQ : ShortConvex H := chordHull_shortConvex _
  have hsmall (p : ℙ ℂ E) (hp : p ∈ H) : fsDist (framePoint F 0 0) p < Real.pi/4 := by
    have hh := fsDist_triangle (framePoint F 0 0) o p
    rw [fsDist_comm (framePoint F 0 0) o] at hh
    linarith [htrap _ h₀,htrap p hp]
  have hGsub : G ⊆ H := fun p hp => mem_iUnion.mpr ⟨0,hp⟩
  obtain ⟨hstrict,y,hy,hyH⟩ := reflected_hull_first_contact F o hρ htrap h₀ hreflect hreal hext hG
  obtain ⟨T,hT,htH,htmax⟩ := imaginary_axis_terminal F hclosed hsmall hyH
  have hT₀ := hy.trans_le hT
  let q := terminalLift F T
  have hq : ray q ∈ H := (terminalLift_ray F T).symm ▸ htH
  have hqG : ray q ∉ G := by
    intro he
    have h := hstrict _ he
    rw [terminalLift_ray] at h
    rw [(framePoint_coords F _ _).1,Complex.zero_re] at h
    exact (lt_irrefl _ h)
  have hs₀ := reflected_support_from_real_slice hQ F h₀ hsmall hreflect hreal
  have hsQ := terminal_axis_support hQ F hT₀ h₀ htH hreflect hs₀
  have hside (z : ℂ) (hz : framePoint F 0 z ∈ H) : z.re ≤ 0 := by
    have hd := mirrorDenominator_re_pos (framePoint_small_coords F (hsmall _ hz))
    have hm := mirror_frame_mem hQ F hz (hreflect _ _ hz) hd
    have hf : (mirrorCoordinates 0 z).1 = 0 := by simp [mirrorCoordinates]
    rw [hf,Complex.ofReal_zero] at hm
    have hh := hface _ hm
    rw [mirror_slice_second z hd] at hh
    exact nonpos_of_mul_nonpos_left hh (by positivity)
  have hTsmall : |T| < 1 := by
    have hh := framePoint_small_coords F (hsmall _ htH)
    rw [norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,sq_abs] at hh
    exact abs_lt.mpr ⟨by nlinarith only [hh,sq_nonneg (T+1)],by nlinarith only [hh,sq_nonneg (T-1)]⟩
  have huv : framePoint F (u : ℂ) (v : ℂ) ∈ G := by simp [G]
  have hab : framePoint F a b ∈ G := by simp [G]
  have hv : |v| < 1 := by
    have h := framePoint_small_coords F (hsmall _ (hGsub huv))
    have hv₂ : ‖(v : ℂ)‖^2 < 1 := by linarith only [h,sq_nonneg ‖(u : ℂ)‖]
    have hv₁ : ‖(v : ℂ)‖ < 1 := (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hv₂)
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hv₁
  have hb₂ : ‖b‖^2 < 1 := by linarith only [framePoint_small_coords F (hsmall _ (hGsub hab)),sq_nonneg ‖a‖]
  have hb : ‖b‖ < 1 := (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hb₂)
  have hu' := hstrict _ huv
  have ha' := hstrict _ hab
  rw [(framePoint_coords F _ _).1,Complex.ofReal_re] at hu'
  rw [(framePoint_coords F _ _).1] at ha'
  have hone := terminal_generators_at_most_one F hTsmall hv hb hu' ha'
  have hblock (W : UnitLift E) (hw : ⟪(q : E),(W : E)⟫_ℂ = 0) {l r : ℝ}
      (hl : l < 0) (hr : 0 < r) (_ : -(Real.pi/2) < l) (_ : r < Real.pi/2)
      (hchord : ∀ t ∈ Icc l r, ray (circleLift q W hw t) ∈ H) : ⟪F 1,(W : E)⟫_ℂ ≠ 0 :=
    terminal_chord_leaves_slice F hsmall hside htmax W hw hl hr hchord
  exact terminal_signed_descent_not_in_hull hQ hρ htrap hGsub hq hqG
    (terminalLift_orthogonal F T) hsQ hblock hone hq

#print axioms terminal_axis_support
#print axioms recentered_reflected_hull_not_closed

end KKM.FubiniStudy
