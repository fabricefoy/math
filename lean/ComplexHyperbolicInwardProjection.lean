import ComplexInwardProjectionAlgebra
import ComplexHyperbolicFanBoundary

open Set Filter Complex
open scoped Topology ComplexConjugate InnerProductSpace unitInterval

namespace KKM.ComplexHyperbolicInwardProjection

open ComplexHyperbolic ComplexInwardProjectionAlgebra
noncomputable section

local notation "E" => EuclideanSpace ℂ (Fin 2)
noncomputable local instance : MetricSpace (Point E) := metricSpace

def base : NegativeUnit E := ⟨(1,0),by simp [pair]⟩

def coord (p : Point E) : V := fun i => (chartValue base p).2 i

def vector (z : V) : E := (EuclideanSpace.equiv (Fin 2) ℂ).symm z

private theorem vector_apply (z : V) (i : Fin 2) : vector z i = z i := rfl

def lift (z : V) : Lift E := (1,vector z)

theorem pair_lifts (z w : V) :
    -pair (lift z) (lift w) = 1 - (z 0 * conj (w 0) + z 1 * conj (w 1)) := by
  simp only [lift,pair,PiLp.inner_apply,Fin.sum_univ_two,RCLike.inner_apply,vector_apply,
    map_one,mul_one]
  ring

private theorem chart_horizontal (p : Point E) : (chartValue base p).1 = 0 := by
  have h := chartValue_horizontal base p
  simpa [base,pair] using h

private theorem chart_rep (p : Point E) : base.1 + chartValue base p = lift (coord p) := by
  apply Prod.ext
  · change 1 + (chartValue base p).1 = 1
    rw [chart_horizontal,add_zero]
  · change 0 + (chartValue base p).2 = vector (coord p)
    rw [zero_add]
    rfl

theorem coord_unit (p : Point E) : InBall (coord p) := by
  have h : (pair (chartValue base p) (chartValue base p)).re < 1 := (affineCoord base p).2.2
  rw [pair_self,Complex.ofReal_re,chart_horizontal,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,
    PiLp.norm_sq_eq_of_L2] at h
  rw [Fin.sum_univ_two] at h
  simpa only [InBall,coord,Complex.normSq_eq_norm_sq] using h

private theorem affine_value_components (Y : Lift E) (hY : Y.1 ≠ 0) (i : Fin 2) :
    (affineVector base Y).2 i = Y.2 i / Y.1 := by
  rw [affineVector]
  simp [base,pair,div_eq_inv_mul,mul_comm]

private theorem coord_of_repr {Q : Set (Point E)} {Y : Lift E} (hY : Y.1 ≠ 0)
    (h : RepresentsIn Q Y) :
    (fun i => Y.2 i / Y.1) ∈ coord '' Q := by
  obtain ⟨P,k,hk,rfl,hP⟩ := h
  refine ⟨point P,hP,?_⟩
  funext i
  rw [← affine_value_components _ hY, affineVector_smul _ hk]
  exact congrArg (fun W : Lift E => W.2 i) (affineCoord_point base P)

private theorem repr_of_coord {Q : Set (Point E)} {z : V} (hz : z ∈ coord '' Q) :
    RepresentsIn Q (lift z) := by
  obtain ⟨p,hp,rfl⟩ := hz
  rw [← chart_rep]
  exact representsIn_affine base hp

private theorem coord_inj : Function.Injective coord := by
  intro p q h
  apply (affineChart base).injective
  apply Subtype.ext
  apply Prod.ext
  · exact (chart_horizontal p).trans (chart_horizontal q).symm
  · exact (EuclideanSpace.equiv (Fin 2) ℂ).injective h

private theorem coord_base : coord (point base) = 0 := by
  funext j
  simp [coord,chartValue_self]

private theorem mix_components (z w : V) (a b : ℝ) :
    let D := (1 : ℂ) - (z 0 * conj (w 0) + z 1 * conj (w 1))
    (phaseMix (lift z) (lift w) a b).1 = a + b*D ∧
      ∀ i, (phaseMix (lift z) (lift w) a b).2 i = (a : ℂ)*z i + (b : ℂ)*D*w i := by
  intro D
  have he : -pair (lift z) (lift w) = D := pair_lifts z w
  unfold phaseMix
  rw [he]
  exact ⟨by change (a : ℂ)*1 + (b*D)*1 = _; simp,fun _ => rfl⟩

private theorem radial_mem {Q : Set (Point E)} (hQ : ChordConvex Q) (hA : point base ∈ Q)
    {z : V} (hz : z ∈ coord '' Q) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    (t : ℂ) • z ∈ coord '' Q := by
  have h₀ : (0 : V) ∈ coord '' Q := ⟨point base,hA,coord_base⟩
  have h := phaseMix_mem Q hQ (repr_of_coord h₀) (repr_of_coord hz) (sub_pos.mpr ht') ht
  have hm := mix_components (0 : V) z (1-t) t
  dsimp only at hm
  have ha : (phaseMix (lift 0) (lift z) (1-t) t).1 = 1 := by
    rw [hm.1]
    simp
  have hp := coord_of_repr (by rw [ha]; exact one_ne_zero) h
  rwa [show (fun i => (phaseMix (lift 0) (lift z) (1-t) t).2 i /
      (phaseMix (lift 0) (lift z) (1-t) t).1) = (t : ℂ) • z from
    funext fun i => by rw [ha,hm.2 i]; simp] at hp

private theorem real_pair_segment {Q : Set (Point E)} (hQ : ChordConvex Q)
    {z w : V} (hz : z ∈ coord '' Q) (hw : w ∈ coord '' Q)
    (him : (z 0 * conj (w 0) + z 1 * conj (w 1)).im = 0)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ((1-t : ℝ) : ℂ) • z + (t : ℂ) • w ∈ coord '' Q := by
  let D := 1 - (z 0 * conj (w 0) + z 1 * conj (w 1))
  have hre : 0 < D.re := by
    have h := norm_inner_le_norm (𝕜 := ℂ) (vector w) (vector z)
    have hn (v : V) (hv : v ∈ coord '' Q) : ‖vector v‖ < 1 := by
      obtain ⟨p,_,rfl⟩ := hv
      have hc := coord_unit p
      rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num),PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
      simp only [InBall,Complex.normSq_eq_norm_sq] at hc
      simpa only [vector_apply,coord,one_pow] using hc
    have hp : ‖vector w‖*‖vector z‖ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hn w hw).le) (hn z hz)
    have hi := (Complex.re_le_norm ⟪vector w,vector z⟫_ℂ).trans_lt (h.trans_lt hp)
    simp only [PiLp.inner_apply,Fin.sum_univ_two,RCLike.inner_apply,vector_apply] at hi
    change 0 < (1 - _ : ℂ).re
    rw [Complex.sub_re,Complex.one_re]
    simpa only [mul_comm] using sub_pos.mpr hi
  have hD : D = (D.re : ℂ) := Complex.ext rfl (by simp [D,him])
  have htd : 0 < t / D.re := div_pos ht hre
  have h := phaseMix_mem Q hQ (repr_of_coord hz) (repr_of_coord hw) (sub_pos.mpr ht') htd
  have hm := mix_components z w (1-t) (t/D.re)
  change _ = ((1-t : ℝ) : ℂ) + ((t/D.re : ℝ) : ℂ) * D ∧ _ at hm
  have hc : ((t/D.re : ℝ) : ℂ) * D = (t : ℂ) := by
    calc
      _ = ((t/D.re : ℝ) : ℂ) * (D.re : ℂ) := congrArg (fun k : ℂ => ((t/D.re : ℝ) : ℂ) * k) hD
      _ = _ := by rw [← ofReal_mul,div_mul_cancel₀ _ hre.ne']

  have ha : (phaseMix (lift z) (lift w) (1-t) (t/D.re)).1 = 1 := by
    rw [hm.1,hc]
    push_cast
    ring
  have hp := coord_of_repr (by rw [ha]; exact one_ne_zero) h
  rwa [show (fun i => (phaseMix (lift z) (lift w) (1-t) (t/D.re)).2 i /
      (phaseMix (lift z) (lift w) (1-t) (t/D.re)).1) =
      ((1-t : ℝ) : ℂ) • z + (t : ℂ) • w from funext fun i => by
    rw [ha,hm.2 i]
    change _ = ((1-t : ℝ) : ℂ)*z i + (t : ℂ)*w i
    have he : (1 : ℂ) - (z 0 * conj (w 0) + z 1 * conj (w 1)) = D := rfl
    rw [he,hc,div_one]] at hp

private theorem half_phase_coordinate (D z : ℂ) (hD : 0 < D.re) :
    ((‖D‖ : ℂ)*z + D*conj z)/((‖D‖ : ℂ)+D) =
      ((z.re + (D.im / (‖D‖+D.re))*z.im : ℝ) : ℂ) := by
  have hr : 0 < ‖D‖+D.re := add_pos_of_nonneg_of_pos (norm_nonneg _) hD
  have hne : (‖D‖ : ℂ)+D ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    exact hr.ne' (by simpa only [add_re,ofReal_re,zero_re] using he)
  apply (div_eq_iff hne).mpr
  have e₁ : D.im / (‖D‖+D.re) * (‖D‖+D.re) = D.im := div_mul_cancel₀ _ hr.ne'
  have e₂ : D.im / (‖D‖+D.re) * D.im = ‖D‖-D.re := by
    rw [div_mul_eq_mul_div,div_eq_iff hr.ne',← sq]
    have h := Complex.sq_norm D
    rw [Complex.normSq_apply] at h
    nlinarith only [h]
  apply Complex.ext
  · simp only [add_re,mul_re,ofReal_re,ofReal_im,conj_re,conj_im,zero_mul,sub_zero]
    linear_combination -z.im * e₁
  · simp only [add_im,mul_im,ofReal_re,ofReal_im,conj_re,conj_im,zero_mul,add_zero]
    linear_combination -z.im * e₂

private theorem point_of_scaled {X Y : NegativeUnit E} {k : ℂ}
    (h : X.1 = k • Y.1) : point X = point Y :=
  Subtype.ext ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨k,h.symm⟩)

/-- A normalized midpoint between conjugate coordinate vectors has the
real projection formula. -/
theorem midpoint_coord_formula {p q : Point E} (hconj : coord q = fun i => conj (coord p i)) :
    coord (chordFraction p q ⟨1/2,by norm_num,by norm_num⟩) =
      fun i => (projection (coord p) i : ℂ) := by
  let z := coord p
  let w := coord q
  have hw (i : Fin 2) : w i = conj (z i) := congrFun hconj i
  let D := (1 : ℂ) - (z 0)^2 - (z 1)^2
  have hd : -pair (lift z) (lift w) = D := by
    rw [pair_lifts,hw,hw,conj_conj,conj_conj]
    dsimp [D]
    ring
  have hD : 0 < D.re := by
    have hsum := coord_unit p
    change normSq (z 0) + normSq (z 1) < 1 at hsum
    rw [Complex.normSq_apply,Complex.normSq_apply] at hsum
    change 0 < ((1 : ℂ) - (z 0)^2 - (z 1)^2).re
    simp only [pow_two,sub_re,one_re,mul_re]
    nlinarith [sq_nonneg (z 0).im,sq_nonneg (z 1).im]
  by_cases he : p = q
  · have hi (i : Fin 2) : (z i).im = 0 := by
      have h := congrArg Complex.im (hw i)
      rw [show w i = z i by simp [w,z,he],conj_im] at h
      linarith
    rw [he,chordFraction_self,← he]
    funext i
    exact Complex.ext (by simp [projection,show coord p i = z i from rfl,hi i]) (hi i)
  let X := chartUnitLift base p
  let Y := chartUnitLift base q
  obtain ⟨m,hm,hX⟩ := chartUnitLift_positive_rep base p
  obtain ⟨n,hn,hY⟩ := chartUnitLift_positive_rep base q
  rw [chart_rep] at hX hY
  have hXX := X.property
  have hYY := Y.property
  change pair X.1 X.1 = -1 at hXX
  change pair Y.1 Y.1 = -1 at hYY
  change X.1 = (m : ℂ) • lift z at hX
  change Y.1 = (n : ℂ) • lift w at hY
  have hnorm : pair (lift w) (lift w) = pair (lift z) (lift z) := by
    apply neg_injective
    rw [pair_lifts,pair_lifts,hw,hw,conj_conj,conj_conj]
    ring
  have hmn : m = n := by
    have h₁ := congrArg Complex.re hXX
    have h₂ := congrArg Complex.re hYY
    rw [hX,pair_smul_left,pair_smul_right,conj_ofReal] at h₁
    rw [hY,pair_smul_left,pair_smul_right,conj_ofReal,hnorm] at h₂
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.neg_re,Complex.one_re] at h₁ h₂
    have hne : (pair (lift z) (lift z)).re ≠ 0 := by
      intro hh
      simp [hh] at h₁
    have hs : m*m = n*n := by
      apply mul_right_cancel₀ hne
      linear_combination h₁ - h₂
    nlinarith
  let c := D / (‖D‖ : ℂ)
  have hDn : 0 < ‖D‖ := norm_pos_iff.mpr (fun h => hD.ne' (by rw [h,zero_re]))
  have hc : ‖c‖ = 1 := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self hDn.ne']
  have hcc : c * conj c = 1 := by rw [mul_conj,Complex.normSq_eq_norm_sq,hc]; norm_num
  let Z : NegativeUnit E := ⟨c • Y.1,by
    rw [pair_smul_left,pair_smul_right,Y.property,mul_neg,mul_one,mul_neg,hcc]⟩
  have hZ : point Z = q := (point_of_scaled (show Z.1 = c • Y.1 from rfl)).trans (point_chartUnitLift base q)
  have hXp : point X = p := point_chartUnitLift base p
  have hPair : pair Z.1 X.1 = -((m*m*‖D‖ : ℝ) : ℂ) := by
    change pair (c • Y.1) X.1 = _
    rw [pair_smul_left,hX,hY,pair_smul_left,pair_smul_right,conj_ofReal,← hmn,
      pair_conj (lift z) (lift w)]
    have hp : pair (lift z) (lift w) = -D := neg_eq_iff_eq_neg.mp hd
    rw [hp,map_neg,mul_neg,mul_neg,mul_neg,neg_inj]
    have hcm : c * conj D = (‖D‖ : ℂ) := by
      dsimp only [c]
      rw [div_mul_eq_mul_div,mul_conj,← ofReal_div,Complex.normSq_eq_norm_sq,pow_two,
        mul_div_cancel_right₀ _ hDn.ne']
    rw [show c * ((m : ℂ)*((m : ℂ)*conj D)) = (m : ℂ)*(m : ℂ)*(c*conj D) by ring,
      hcm,ofReal_mul,ofReal_mul]
  obtain ⟨U,hu,ho,hline⟩ := minimizing_lift_at_aligned_endpoint X Z
    (by simpa only [hXp,hZ] using he)
    (by simp only [hPair,neg_im,ofReal_im,neg_zero])
    (by rw [hPair,neg_re,ofReal_re]; exact neg_neg_of_pos (by positivity))
  let L := dist p q
  have hL : 0 < L := dist_pos.mpr he
  change lineLift X U hu ho (dist (point X) (point Z)) = Z at hline
  rw [hXp,hZ] at hline
  let t : I := ⟨1/2,by norm_num,by norm_num⟩
  let s := L / 2
  have hs : (t : ℝ)*L = s := by dsimp [t,s]; ring
  have hf := chordFraction_of_line X hu ho hL.le t
  rw [hXp,hline,hZ,hs] at hf
  have hzline : line X.1 U L = Z.1 := congrArg Subtype.val hline
  have hmix : line X.1 U s =
      ((Real.sinh s / Real.sinh L : ℝ) : ℂ) • (X.1 + Z.1) := by
    rw [line_eq_positive_mix _ _ hL,hzline,show L-s = s by dsimp [s]; ring,smul_add]
  let k := ((Real.sinh s / Real.sinh L : ℝ) : ℂ) * (m : ℂ)
  have hmix' : (lineLift X U hu ho s).1 = k • (lift z + c • lift w) := by
    change line X.1 U s = _
    rw [hmix,hX,show Z.1 = c • Y.1 from rfl,hY,← hmn]
    simp only [k,smul_add,smul_smul]
    congr 1 <;> congr 1 <;> ring
  have hk : k ≠ 0 := mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (div_ne_zero (Real.sinh_pos_iff.mpr (by dsimp [s]; linarith)).ne'
      (Real.sinh_pos_iff.mpr hL).ne')) (Complex.ofReal_ne_zero.mpr hm.ne')
  have hfirst : (lift z + c • lift w).1 ≠ 0 := by
    intro h
    apply chartScale_ne base (lineLift X U hu ho s)
    rw [hmix',chartScale_smul]
    have hd' : chartScale base.1 (lift z + c • lift w) = 0 := by simp [base,chartScale,pair,h]
    rw [hd',mul_zero]
  funext i
  change coord (chordFraction p q t) i = _
  change (chartValue base (chordFraction p q t)).2 i = _
  have hcoord : chartValue base (point (lineLift X U hu ho s)) =
      affineVector base (lineLift X U hu ho s).1 := affineCoord_point _ _
  rw [hf,hcoord,hmix',affineVector_smul _ hk,affine_value_components _ hfirst]
  change (vector z + c • vector w) i / (1 + c*1) = _
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,vector_apply,mul_one]
  rw [hw]
  dsimp only [c]
  have hden : (‖D‖ : ℂ)+D ≠ 0 := by
    intro e'
    apply (add_pos_of_nonneg_of_pos (norm_nonneg D) hD).ne'
    simpa only [add_re,ofReal_re,zero_re] using congrArg Complex.re e'
  calc
    _ = ((‖D‖ : ℂ)*z i + D*conj (z i))/((‖D‖ : ℂ)+D) := by
      field_simp [Complex.ofReal_ne_zero.mpr hDn.ne',hden]
      <;> ring
    _ = _ := by
      rw [half_phase_coordinate _ _ hD]
      rfl

private theorem reflected_inBall (p : Point E) : InBall (fun i => conj (coord p i)) := by
  simpa only [InBall,Complex.normSq_conj] using coord_unit p

private theorem negative_lift (z : V) (hz : InBall z) : (pair (lift z) (lift z)).re < 0 := by
  rw [pair_self,Complex.ofReal_re]
  change ‖vector z‖^2 - ‖(1 : ℂ)‖^2 < 0
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, vector_apply,vector_apply,norm_one,one_pow]
  exact sub_neg.mpr (by simpa only [InBall,Complex.normSq_eq_norm_sq] using hz)

/-- Complex conjugation in the centered unit ball. -/
def reflect (p : Point E) : Point E :=
  point (normalizeNegative (lift (fun i => conj (coord p i))) (negative_lift _ (reflected_inBall p)))

theorem coord_reflect (p : Point E) : coord (reflect p) = fun i => conj (coord p i) := by
  let w := fun i => conj (coord p i)
  let P := normalizeNegative (lift w) (negative_lift _ (reflected_inBall p))
  change coord (point P) = w
  have hP := normalizeNegative_val (lift w) (negative_lift _ (reflected_inBall p))
  have h : RepresentsIn ({point P} : Set (Point E)) (lift w) := by
    let k : ℂ := (Real.sqrt (-(pair (lift w) (lift w)).re) : ℝ)
    have hk : k ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (neg_pos.mpr (negative_lift _ (reflected_inBall p)))).ne'
    refine ⟨P,k,hk,?_,by simp⟩
    symm
    change k • P.1 = lift w
    rw [hP,smul_smul,mul_inv_cancel₀ hk,one_smul]
  have hw := coord_of_repr (show (lift w).1 ≠ 0 from one_ne_zero) h
  obtain ⟨q,hq,he⟩ := hw
  rw [mem_singleton_iff.mp hq] at he
  simpa [lift,vector_apply] using he

/-- The actual midpoint of a point and its reflection. -/
def project (p : Point E) : Point E :=
  chordFraction p (reflect p) ⟨1/2,by norm_num,by norm_num⟩

theorem coord_project (p : Point E) :
    coord (project p) = fun i => (projection (coord p) i : ℂ) :=
  midpoint_coord_formula (coord_reflect p)

private def firstCoordinate : Lift E →L[ℂ] ℂ :=
  (PiLp.proj 2 (fun _ : Fin 2 => ℂ) 0).comp (ContinuousLinearMap.snd ℂ ℂ E)

private theorem coord_phase {Q : Set (Point E)} (hQ : ChordConvex Q)
    (hs : ∀ p ∈ Q, (coord p 0).re ≤ 0)
    {z w : V} (hz : z ∈ coord '' Q) (hw : w ∈ coord '' Q) (hre : (z 0).re = 0) :
    (((1 : ℂ) - (z 0 * conj (w 0) + z 1 * conj (w 1))) * (w 0 - z 0)).re ≤ 0 := by
  obtain ⟨p,hp,rfl⟩ := hz
  obtain ⟨q,hq,rfl⟩ := hw
  have hpair : pair (chartValue base p) (chartValue base q) =
      coord p 0 * conj (coord q 0) + coord p 1 * conj (coord q 1) := by
    simp only [pair,chart_horizontal,map_zero,mul_zero,sub_zero,PiLp.inner_apply,Fin.sum_univ_two,
      RCLike.inner_apply,coord]
  have hf (p : Point E) : firstCoordinate (chartValue base p) = coord p 0 := rfl
  have he := signed_contact_pairing Q hQ base firstCoordinate (by rfl)
    (fun p hp => by simpa only [hf] using hs p hp) hp hq (by simpa only [hf] using hre)
  simpa only [hpair,hf] using he

/-- At a tight point with inward projection, the origin is the only
point in the conjugation-invariant convex set projecting to the origin. -/
theorem inward_projection_fiber {Q : Set (Point E)} (hQ : ChordConvex Q)
    (h₀ : point base ∈ Q) (hconj : MapsTo reflect Q Q)
    (hside : ∀ p ∈ Q, (∀ i, (coord p i).im = 0) → (coord p 0).re ≤ 0)
    {p : Point E} (hp : p ∈ Q) (ht : (coord p 0).re = 0)
    (hin : (coord (project p) 0).re < 0) :
    {q ∈ Q | project q = point base} = {point base} := by
  let S := coord '' Q
  have hS (z : V) (hz : z ∈ S) : InBall z := by
    obtain ⟨q,_,rfl⟩ := hz
    exact coord_unit q
  have hS₀ : (0 : V) ∈ S := ⟨point base,h₀,coord_base⟩
  have hSr (z : V) (hz : z ∈ S) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
      (t : ℂ) • z ∈ S := radial_mem hQ h₀ hz ht ht'
  have hSc (z : V) (hz : z ∈ S) : (fun i => conj (z i)) ∈ S := by
    obtain ⟨q,hq,rfl⟩ := hz
    exact ⟨reflect q,hconj hq,coord_reflect q⟩
  have hs (z : V) (hz : z ∈ S) : projection z 0 ≤ 0 := by
    obtain ⟨q,hq,rfl⟩ := hz
    have hP : project q ∈ Q := chordConvex_iff_segmentClosed.mp hQ _ hq _ (hconj hq) _
    have he := hside _ hP (by simp [coord_project])
    simpa [coord_project] using he
  have hr := real_support_of_projection hSr hs
  have hseg (z : V) (hz : z ∈ S) (w : V) (hw : w ∈ S)
      (hi : (z 0 * conj (w 0) + z 1 * conj (w 1)).im = 0)
      (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
      ((1-t : ℝ) : ℂ) • z + (t : ℂ) • w ∈ S :=
    real_pair_segment hQ hz hw hi ht ht'
  have hin' : projection (coord p) 0 < 0 := by simpa only [coord_project,ofReal_re] using hin
  have hzero := zero_fiber_of_inward_contact hS hS₀ hSr hSc hs
    (fun _ hz _ hw => coord_phase hQ (fun q hq => hr _ ⟨q,hq,rfl⟩) hz hw) hseg (mem_image_of_mem _ hp) ht hin'
  ext q
  constructor
  · intro hq
    have hqS : coord q ∈ S := mem_image_of_mem _ hq.1
    have hq₀ : projection (coord q) = 0 := by
      funext i
      have he := congrArg (fun p : Point E => (coord p i).re) hq.2
      simpa only [coord_project,coord_base,ofReal_re,Pi.zero_apply,zero_re] using he
    have h : coord q ∈ ({0} : Set V) := hzero ▸ ⟨hqS,hq₀⟩
    exact mem_singleton_iff.mpr (coord_inj ((mem_singleton_iff.mp h).trans coord_base.symm))
  · rintro rfl
    refine ⟨h₀,?_⟩
    apply coord_inj
    simp [coord_project,coord_base,projection]
    rfl

#print axioms midpoint_coord_formula
#print axioms inward_projection_fiber

end

end KKM.ComplexHyperbolicInwardProjection
