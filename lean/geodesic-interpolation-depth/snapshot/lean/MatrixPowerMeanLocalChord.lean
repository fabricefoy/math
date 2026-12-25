import MatrixPowerMeanCurvature
import MatrixPowerMeanLowerGraph
import AffineSubchord

/-! The two-endpoint problem for the actual height connection in the
upper half-plane chart. -/

open Set Filter Matrix
open scoped Topology unitInterval InnerProductSpace

namespace KKM.MatrixPowerMeanLocalChord

noncomputable section

open MatrixPowerMean2 MatrixPowerMeanWeights MatrixPowerMeanChord
open MatrixPowerMeanCurvature MatrixPowerMeanLowerGraph ShortGeodesicChart CovariantJacobi

private abbrev J := Icc (0 : ℝ) 1

private theorem uniqueJ {t : ℝ} (ht : t ∈ J) : UniqueDiffWithinAt ℝ J t :=
  uniqueDiffOn_Icc zero_lt_one t ht

private theorem constantJ {f : ℝ → ℝ}
    (hf : ∀ t ∈ J, HasDerivWithinAt f 0 J t) {t : ℝ} (ht : t ∈ J) :
    f t = f 0 :=
  constant_of_derivWithin_zero (fun x hx => (hf x hx).differentiableWithinAt)
    (fun x hx => (hf x (mem_Icc_of_Ico hx)).derivWithin (uniqueJ (mem_Icc_of_Ico hx))) t ht

private theorem scalar_zero {a : ℝ} {f g : ℝ → ℝ}
    (hf : ∀ t ∈ J, HasDerivWithinAt f (g t) J t)
    (hg : ∀ t ∈ J, HasDerivWithinAt g (a^2*f t) J t)
    (h0 : f 0 = 0) (h1 : f 1 = 0) {t : ℝ} (ht : t ∈ J) : f t = 0 := by
  have hmul (t : ℝ) (ht : t ∈ J) :
      HasDerivWithinAt (fun x => f x*g x) (g t*g t+f t*(a^2*f t)) J t :=
    (hf t ht).mul (hg t ht)
  have hmon : MonotoneOn (fun x => f x*g x) J := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hmul x hx).continuousWithinAt)
    · intro x hx
      exact ((hmul x (interior_subset hx)).hasDerivAt (mem_interior_iff_mem_nhds.mp hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [((hmul x (interior_subset hx)).hasDerivAt (mem_interior_iff_mem_nhds.mp hx)).deriv]
      nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg (f x))]
  have hz (x : ℝ) (hx : x ∈ J) : f x*g x = 0 := by
    have hl := hmon (left_mem_Icc.mpr zero_le_one) hx hx.1
    have hu := hmon hx (right_mem_Icc.mpr zero_le_one) hx.2
    simp only [h0,h1,zero_mul] at hl hu
    exact le_antisymm hu hl
  have hg0 (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : g x = 0 := by
    have hmem := Ioo_subset_Icc_self hx
    have he := (hmul x hmem).derivWithin (uniqueJ hmem)
    rw [derivWithin_congr (fun y hy => hz y hy) (hz x hmem), derivWithin_const _ _] at he
    change 0 = _ at he
    nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg (f x))]
  have hdiff : DifferentiableOn ℝ f J := fun x hx => (hf x hx).differentiableWithinAt
  have hmono : MonotoneOn f J := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hdiff.continuousOn
    · intro x hx
      exact (hdiff x (interior_subset hx)).mono interior_subset
    · intro x hx
      rw [interior_Icc] at hx
      rw [((hf x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv, hg0 x hx]
  exact le_antisymm (h1 ▸ hmono ht (right_mem_Icc.mpr zero_le_one) ht.2)
    (h0 ▸ hmono (left_mem_Icc.mpr zero_le_one) ht ht.1)

private theorem scalar_boundary {a : ℝ} {f g : ℝ → ℝ}
    (hf : ∀ t ∈ J, HasDerivWithinAt f (g t) J t)
    (hg : ∀ t ∈ J, HasDerivWithinAt g (a^2*f t) J t) {t : ℝ} (ht : t ∈ J) :
    f t = weight a (1-t)*f 0 + weight a t*f 1 := by
  let F := fun x => weight a (1-x)*f 0 + weight a x*f 1
  let G := fun x => -(deriv (weight a) (1-x))*f 0 + deriv (weight a) x*f 1
  have hin (x : ℝ) : HasDerivAt (fun t : ℝ => 1-t) (-1) x := by
    simpa using (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)
  have hw (x : ℝ) : HasDerivAt (weight a) (deriv (weight a) x) x :=
    (MatrixPowerMeanWeights.hasDerivAt_weight a x).deriv ▸
      MatrixPowerMeanWeights.hasDerivAt_weight a x
  have hd (x : ℝ) : HasDerivAt F (G x) x := by
    simpa [F,G,Function.comp_def] using
      ((((hw (1-x)).comp x (hin x)).mul_const (f 0)).add ((hw x).mul_const (f 1)))
  have hd' (x : ℝ) : HasDerivAt G (a^2*F x) x := by
    convert ((((hasDerivAt_deriv_weight a (1-x)).comp x (hin x)).neg.mul_const (f 0)).add
      ((hasDerivAt_deriv_weight a x).mul_const (f 1))) using 1
    dsimp [F]
    ring
  have h := scalar_zero (a := a)
    (fun x hx => (hf x hx).sub (hd x).hasDerivWithinAt)
    (fun x hx => by convert (hg x hx).sub (hd' x).hasDerivWithinAt using 1; ring)
    (by simp [F]) (by simp [F]) ht
  exact sub_eq_zero.mp h

private def x : Coord × Coord →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ Coord Coord)
private def y : Coord × Coord →L[ℝ] ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
    (ContinuousLinearMap.fst ℝ Coord Coord)
private def h : Coord × Coord →L[ℝ] ℝ :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
    (ContinuousLinearMap.fst ℝ Coord Coord)
private def u : Coord × Coord →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ Coord Coord)
private def v : Coord × Coord →L[ℝ] ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
    (ContinuousLinearMap.snd ℝ Coord Coord)
private def b : Coord × Coord →L[ℝ] ℝ :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
    (ContinuousLinearMap.snd ℝ Coord Coord)

def toPoint (p : Coord) : Point := (halfPlaneMatrix p.1 p.2.1,p.2.2)
def fromPoint (p : Point) : Coord :=
  ((halfPlaneCoordinates p.1).1,(halfPlaneCoordinates p.1).2,p.2)

theorem fromPoint_toPoint {p : Coord} (hp : p.2.1 ≠ 0) : fromPoint (toPoint p) = p := by
  simp [fromPoint,toPoint,halfPlaneCoordinates_matrix _ hp]

private theorem weight_half {k : ℝ} (hk : 0 ≤ k) :
    weight k (1/2) = (2*Real.cosh (k/2))⁻¹ := by
  rcases hk.eq_or_lt with rfl | hk
  · norm_num [Real.cosh_zero]
  · rw [weight,if_neg hk.ne', show k*(1/2)=k/2 by ring,
      show Real.sinh k = 2*Real.sinh (k/2)*Real.cosh (k/2) by
        simpa only [show 2*(k/2)=k by ring] using Real.sinh_two_mul (k/2)]
    have hs : Real.sinh (k/2) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
    have hc : Real.cosh (k/2) ≠ 0 := (Real.cosh_pos _).ne'
    field_simp [hs,hc]
    ring

/-- Every positive-height-coordinate spray solution on the unit interval
is the exact normalized interpolation between its endpoints. -/
theorem spray_eq_chord (s : ℝ) (q : ℝ → Coord × Coord)
    (hq : ∀ t ∈ J, HasDerivWithinAt q (spray (christoffelAcceleration (symbols (s^2))) (q t)) J t)
    (hy : ∀ t ∈ J, 0 < (q t).1.2.1) (t : I) :
    toPoint (q t).1 = chord s (toPoint (q 0).1) (toPoint (q 1).1) t := by
  let X := x ∘ q
  let Y := y ∘ q
  let H := h ∘ q
  let U := u ∘ q
  let V := v ∘ q
  let B := b ∘ q
  let S := fun t => (U t^2+V t^2)/Y t^2
  have hx (t) (ht : t ∈ J) : HasDerivWithinAt X (U t) J t :=
    x.hasFDerivAt.comp_hasDerivWithinAt t (hq t ht)
  have hy' (t) (ht : t ∈ J) : HasDerivWithinAt Y (V t) J t :=
    y.hasFDerivAt.comp_hasDerivWithinAt t (hq t ht)
  have hh (t) (ht : t ∈ J) : HasDerivWithinAt H (B t) J t :=
    h.hasFDerivAt.comp_hasDerivWithinAt t (hq t ht)
  have hu (t) (ht : t ∈ J) : HasDerivWithinAt U (2*U t*V t/Y t) J t := by
    convert u.hasFDerivAt.comp_hasDerivWithinAt t (hq t ht) using 1
    simp [spray,U,V,Y,u,v,y]
    simpa only [Prod.eta] using congrArg (fun p : Coord => p.1) (acceleration_components (s^2) (q t).1 (q t).2).symm
  have hv (t) (ht : t ∈ J) : HasDerivWithinAt V ((V t^2-U t^2)/Y t) J t := by
    convert v.hasFDerivAt.comp_hasDerivWithinAt t (hq t ht) using 1
    simp [spray,U,V,Y,u,v,y]
    simpa only [Prod.eta] using congrArg (fun p : Coord => p.2.1) (acceleration_components (s^2) (q t).1 (q t).2).symm
  have hb (t) (ht : t ∈ J) : HasDerivWithinAt B (s^2*H t*S t) J t := by
    convert b.hasFDerivAt.comp_hasDerivWithinAt t (hq t ht) using 1
    simp [spray,H,S,U,V,Y,u,v,y,h,b]
    simpa only [Prod.eta] using congrArg (fun p : Coord => p.2.2) (acceleration_components (s^2) (q t).1 (q t).2).symm
  have hn (t) (ht : t ∈ J) : Y t ≠ 0 := (hy t ht).ne'
  have hs (t) (ht : t ∈ J) : S t = S 0 := by
    apply constantJ _ ht
    intro z hz
    convert (((hu z hz).pow 2).add ((hv z hz).pow 2)).div
      ((hy' z hz).pow 2) (pow_ne_zero _ (hn z hz)) using 1
    dsimp [S]
    field_simp [hn z hz]
    ring
  let k := Real.sqrt (S 0)
  have hk : k^2 = S 0 := Real.sq_sqrt (by dsimp [S]; positivity)
  have he (t) (ht : t ∈ J) : S t = k^2 := (hs t ht).trans hk.symm
  let a := fun t => 1/Y t
  let a' := fun t => -V t/Y t^2
  let d := fun t => U t/Y t
  let e := fun t => 2*X t*d t+V t+X t^2*a' t
  have ha (t) (ht : t ∈ J) : HasDerivWithinAt a (a' t) J t := by
    simpa [a,a',one_div] using (hy' t ht).inv (hn t ht)
  have ha' (t) (ht : t ∈ J) : HasDerivWithinAt a' (S t*a t) J t := by
    convert (hv t ht).neg.div ((hy' t ht).pow 2) (pow_ne_zero _ (hn t ht)) using 1
    dsimp [S,a]
    field_simp [hn t ht]
    ring
  have hd (t) (ht : t ∈ J) : HasDerivWithinAt d (-U t*a' t) J t := by
    convert (hu t ht).div (hy' t ht) (hn t ht) using 1
    dsimp [a']
    field_simp [hn t ht]
    ring
  let P := fun t => halfPlaneMatrix (X t) (Y t)
  have h11 (t) (ht : t ∈ J) : P t 1 1 = weight k (1-t)*P 0 1 1+weight k t*P 1 1 1 := by
    simpa [P,halfPlaneMatrix,a] using scalar_boundary ha (fun z hz => he z hz ▸ ha' z hz) ht
  have h01 (t) (ht : t ∈ J) : P t 0 1 = weight k (1-t)*P 0 0 1+weight k t*P 1 0 1 := by
    have eq (z : ℝ) : P z 0 1 = X z*a z := by simp [P,halfPlaneMatrix,a,div_eq_mul_inv]
    simp only [eq]
    apply scalar_boundary (g := fun z => d z+X z*a' z) _ _ ht
    · intro z hz
      convert (hx z hz).mul (ha z hz) using 1
      simp [d,a,div_eq_mul_inv]
    · intro z hz
      convert (hd z hz).add ((hx z hz).mul (ha' z hz)) using 1
      rw [he z hz]
      ring
  have h00 (t) (ht : t ∈ J) : P t 0 0 = weight k (1-t)*P 0 0 0+weight k t*P 1 0 0 := by
    have eq (z : ℝ) (hz : z ∈ J) : P z 0 0 = X z^2*a z+Y z := by
      simp [P,halfPlaneMatrix,a]
      field_simp [hn z hz]
      ring
    rw [eq t ht,eq 0 (left_mem_Icc.mpr zero_le_one),eq 1 (right_mem_Icc.mpr zero_le_one)]
    apply scalar_boundary (g := e) _ _ ht
    · intro z hz
      convert (((hx z hz).pow 2).mul (ha z hz)).add (hy' z hz) using 1
      simp [e,d,a,div_eq_mul_inv]
      ring
    · intro z hz
      have ha0 := hasDerivWithinAt_const z J (2 : ℝ)
      convert (((ha0.mul (hx z hz)).mul (hd z hz)).add (hv z hz)).add
        (((hx z hz).pow 2).mul (ha' z hz)) using 1
      dsimp [e,d,S,a,a']
      rw [← he z hz]
      dsimp [S]
      field_simp [hn z hz]
      ring
  have hP (t) (ht : t ∈ J) : P t = weight k (1-t) • P 0+weight k t • P 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact h00 t ht
    · exact h01 t ht
    · simpa [P,halfPlaneMatrix] using h01 t ht
    · exact h11 t ht
  have hdlen : chordLength (P 0) (P 1) = k := by
    have hm := hP (1/2) (by norm_num)
    rw [show (1:ℝ)-1/2=1/2 by norm_num,weight_half (Real.sqrt_nonneg _),← smul_add] at hm
    have hdet := congrArg Matrix.det hm
    rw [Matrix.det_smul,Fintype.card_fin,halfPlaneMatrix_det _ (hn _ (by norm_num))] at hdet
    have hcos : 2*Real.cosh (k/2) ≠ 0 := by positivity
    have hsum : (P 0+P 1).det = (2*Real.cosh (k/2))^2 := by
      field_simp [hcos] at hdet
      linarith
    rw [chordLength,hsum,show ((2*Real.cosh (k/2))^2-4)/4 = Real.sinh (k/2)^2 by
      rw [mul_pow,Real.cosh_sq]; ring,
      Real.sqrt_sq (Real.sinh_nonneg_iff.mpr (by dsimp [k]; positivity)),Real.arsinh_sinh]
    ring
  have hh' (t) (ht : t ∈ J) : HasDerivWithinAt B ((|s| * k)^2*H t) J t := by
    convert hb t ht using 1
    rw [he t ht,mul_pow,sq_abs]
    ring
  change (P t,H t) = (baseChord (P 0) (P 1) t,heightChord s (chordLength (P 0) (P 1)) (H 0) (H 1) t)
  rw [baseChord, heightChord, hdlen, ← hP t t.property, ← scalar_boundary hh hh' t.property]

/-- Every pair of actual positive matrices admits a phase solution on
the full affine parameter interval. No closeness of the endpoints is needed. -/
theorem exists_matrixChord_phase (s : ℝ) (A B : PositiveMatrix) :
    ∃ q : ℝ → Coord × Coord,
      (∀ t, HasDerivAt q (spray (christoffelAcceleration (symbols (s^2))) (q t)) t) ∧
      (∀ t, 0 < (q t).1.2.1) ∧
      ∀ t : I, toPoint (q t).1 = chord s (chart s A) (chart s B) t := by
  obtain ⟨F,hF⟩ := frame_coordinates A.2 B.2
  let p := Real.log (F.eigenvalues 0)
  let r := Real.log (F.eigenvalues 1)
  let l := (p-r)/2
  let d := |F.G.det|
  have hd : 0 < d := abs_pos.mpr F.det_ne
  let C := fun t => fromPoint (unitLine F.G t,(0:ℝ))
  have hsheet (t : ℝ) : (unitLine F.G t).PosDef ∧ (unitLine F.G t).det = 1 :=
    unitLine_posDef_det F.G F.det_ne t
  have hbase (t : ℝ) :
      halfPlaneMatrix (C t).1 (C t).2.1 = unitLine F.G t :=
    halfPlaneMatrix_coordinates (hsheet t).1 (hsheet t).2
  have hy (t : ℝ) : 0 < (C t).2.1 :=
    inv_pos.mpr (baseEntry_pos (hsheet t).1)
  have h0 := hF 1 0
  have h1 := hF 1 1
  rw [powerMean_one A.2 B.2 (left_mem_Icc.mpr zero_le_one)] at h0
  rw [powerMean_one A.2 B.2 (right_mem_Icc.mpr zero_le_one)] at h1
  have ha : chart s A = (unitLine F.G 0,heightValue s d) := by
    simp only [sub_zero,one_smul,zero_smul,add_zero] at h0
    exact Prod.ext (by simpa [longitude] using h0.1)
      (by simpa [logRadius,d] using congrArg (heightValue s) h0.2)
  have hb : chart s B = (unitLine F.G l,heightValue s (d*Real.exp ((p+r)/2))) := by
    simp only [sub_self,zero_smul,one_smul,zero_add] at h1
    exact Prod.ext (by simpa [longitude,l,p,r] using h1.1)
      (by simpa [logRadius,d,p,r] using congrArg (heightValue s) h1.2)
  suffices he : ∃ q : ℝ → Coord × Coord,
      (∀ t, HasDerivAt q (spray (christoffelAcceleration (symbols (s^2))) (q t)) t) ∧
      (∀ t, 0 < (q t).1.2.1) ∧ toPoint (q 0).1 = chart s A ∧ toPoint (q 1).1 = chart s B by
    obtain ⟨q,hq,hy',ha',hb'⟩ := he
    refine ⟨q,hq,hy',fun t => ?_⟩
    simpa only [ha',hb'] using spray_eq_chord s q
      (fun t _ => (hq t).hasDerivWithinAt) (fun t _ => hy' t) t
  by_cases hpr : p = r
  · let a := heightValue s d
    let b := heightValue s (d*Real.exp ((p+r)/2))
    let q : ℝ → Coord × Coord := fun t => (((C 0).1,(C 0).2.1,a+t*(b-a)),(0,0,b-a))
    refine ⟨q,fun t => ?_,fun _ => hy 0,?_,?_⟩
    · have heq := ((hasDerivAt_const t (C 0).1).prodMk
          ((hasDerivAt_const t (C 0).2.1).prodMk (((hasDerivAt_id t).mul_const (b-a)).const_add a))).prodMk
          (hasDerivAt_const t ((0,0,b-a) : Coord))
      simpa [q,spray,acceleration_components,id_eq] using heq
    · simp [q,toPoint,hbase,ha,a]
    · have hl : l = 0 := by simp [l,hpr]
      simp [q,toPoint,hbase,hb,hl,a,b]
  · let H := heightProfile s d p r
    have hleft : heightValue s d = H 0 := by
      simpa [longitude,logRadius,H] using
        (heightProfile_eq_actual s d p r hd hpr (left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))).symm
    have hright : heightValue s (d*Real.exp ((p+r)/2)) = H l := by
      simpa [longitude,logRadius,H,l] using
        (heightProfile_eq_actual s d p r hd hpr (right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))).symm
    let γ : ℝ → Coord := fun t => ((C t).1,(C t).2.1,H t)
    let scale := (ContinuousLinearMap.fst ℝ Coord Coord).prod
      (l • ContinuousLinearMap.snd ℝ Coord Coord)
    let q : ℝ → Coord × Coord := fun t => scale (γ (l*t), deriv γ (l*t))
    refine ⟨q,fun t => ?_,fun t => hy (l*t),?_,?_⟩
    · have hg : HasDerivAt (fun z => (γ z,deriv γ z))
          (spray (christoffelAcceleration (symbols (s^2))) (γ (l*t),deriv γ (l*t))) (l*t) :=
        unitLine_height_solution F.G F.det_ne s d p r (l*t)
      have hlin := (hasDerivAt_id t).const_mul l
      have heq := scale.hasFDerivAt.comp_hasDerivAt t (hg.scomp t hlin)
      convert heq using 1
      simp [q,scale,Function.comp_def,spray,christoffelAcceleration,smul_smul,← smul_neg,pow_two]
    · simp [q,scale,γ,ha,toPoint,hbase,hleft]
    · simp [q,scale,γ,hb,toPoint,hbase,hright]

private theorem acceleration_quadratic (s : ℝ) (p v : Coord) (k : ℝ) :
      christoffelAcceleration (symbols (s^2)) (p,k • v) =
        k^2 • christoffelAcceleration (symbols (s^2)) (p,v) := by
  simp only [christoffelAcceleration,map_smul,ContinuousLinearMap.smul_apply,
      smul_smul,← smul_neg,pow_two]

/-- Every affine subinterval of the model spray is the matrix chord
between its own endpoints. The order of the endpoint times is arbitrary. -/
theorem spray_subinterval_eq_chord (s : ℝ) (q : ℝ → Coord × Coord)
    (hq : ∀ t ∈ J, HasDerivWithinAt q (spray (christoffelAcceleration (symbols (s^2))) (q t)) J t)
    (hy : ∀ t ∈ J, 0 < (q t).1.2.1) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (t : I) :
    toPoint (q (a+(b-a)*(t:ℝ))).1 = chord s (toPoint (q a).1) (toPoint (q b).1) t := by
  have hqp := AffineSubchord.affine_path_derivative (acceleration_quadratic s) hq ha hb
  have hpos (u : ℝ) (hu : u ∈ J) : 0 < (AffineSubchord.affinePhase q a b u).1.2.1 := by
    apply hy
    have hm := convex_Icc (𝕜 := ℝ) (0 : ℝ) 1 ha hb (sub_nonneg.mpr hu.2) hu.1
      (show 1-u+u=1 by ring)
    convert hm using 1
    simp only [smul_eq_mul]
    ring
  simpa [AffineSubchord.affinePhase] using
    spray_eq_chord s (AffineSubchord.affinePhase q a b) hqp hpos t

/-- In a neighborhood of any point of the upper half-plane, the short
exponential selects exactly the determinant-height interpolation. -/
theorem exists_matching_shortExponential (s : ℝ) {p : Coord} (hp : 0 < p.2.1) :
    ∃ g : ShortExponential (christoffelAcceleration (symbols (s^2))) p,
      ∀ ab ∈ g.segmentDomain, ∀ t : I,
        toPoint (g.segment ab t) = chord s (toPoint ab.1) (toPoint ab.2) t := by
  obtain ⟨g⟩ := exists_christoffel_shortExponential
    ((symbols_contDiffAt (s^2) hp.ne').of_le (by norm_num))
  let U : Set Coord := {x | 0 < x.2.1}
  have hU : U ∈ 𝓝 p := (isOpen_lt continuous_const continuous_snd.fst).mem_nhds hp
  have hnear := g.stays_near U hU
  have hs : g.source ∈ 𝓝 (p,(0 : Coord)) := g.source_open.mem_nhds g.rest_mem
  obtain ⟨W,hW,hWo,hWp⟩ := mem_nhds_iff.mp (inter_mem hs hnear)
  let g' : ShortExponential (christoffelAcceleration (symbols (s^2))) p :=
    { source := W
      source_open := hWo
      rest_mem := hWp
      path := g.path
      initial := fun z hz => g.initial z (hW hz).1
      follows := fun z hz => g.follows z (hW hz).1
      continuous_path := g.continuous_path.mono (Set.prod_mono (fun _ hz => (hW hz).1) Subset.rfl)
      stays_near := g.stays_near
      stationary := fun x hx => g.stationary x (hW hx).1
      endpoint_strict := g.endpoint_strict }
  refine ⟨g',fun ab hab t => ?_⟩
  let z := g'.endpointChart.symm ab
  have hz : z ∈ W := hab.1.2
  have he := spray_eq_chord s (g.path z) (g.follows z (hW hz).1) (hW hz).2 t
  change toPoint (g'.segment ab t) =
    chord s (toPoint (g'.segment ab 0)) (toPoint (g'.segment ab 1)) t at he
  rwa [g'.segment_zero hab,g'.segment_one hab] at he

/-- Whenever the endpoints of an affine window enter the local
endpoint chart, its entire phase, including velocity at both ends,
agrees with the selected short phase. -/
theorem selected_phase_eq_window {s : ℝ} {p : Coord}
    (g : ShortExponential (christoffelAcceleration (symbols (s^2))) p)
    (hg : ∀ ab ∈ g.segmentDomain, ∀ t : I,
      toPoint (g.segment ab t) = chord s (toPoint ab.1) (toPoint ab.2) t)
    (q : ℝ → Coord × Coord)
    (hq : ∀ t ∈ J, HasDerivWithinAt q (spray (christoffelAcceleration (symbols (s^2))) (q t)) J t)
    (hy : ∀ t ∈ J, 0 < (q t).1.2.1) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J)
    (hab : ((q a).1,(q b).1) ∈ g.segmentDomain) :
    EqOn (g.path (g.endpointChart.symm ((q a).1,(q b).1))) (AffineSubchord.affinePhase q a b) J := by
  let z := g.endpointChart.symm ((q a).1,(q b).1)
  let f := AffineSubchord.affinePhase q a b
  have hz : z ∈ g.source := hab.1.2
  have hf := AffineSubchord.affine_path_derivative (acceleration_quadratic s) hq ha hb
  have he : EqOn (fun t => (g.path z t).1) (fun t => (f t).1) J := by
    intro t ht
    let t' : I := ⟨t,ht⟩
    have e := (hg _ hab t').trans (spray_subinterval_eq_chord s q hq hy ha hb t').symm
    have hm := convex_Icc (𝕜 := ℝ) (0 : ℝ) 1 ha hb (sub_nonneg.mpr ht.2) ht.1
      (show 1-t+t=1 by ring)
    have ht' : a+(b-a)*t ∈ J := by
      convert hm using 1
      simp only [smul_eq_mul]
      ring
    have hft : 0 < (f t).1.2.1 := hy _ ht'
    change toPoint (g.path z t).1 = toPoint (f t).1 at e
    have hinv := congrArg (fun P : Point => P.1 1 1) e
    change ((g.path z t).1.2.1)⁻¹ = ((f t).1.2.1)⁻¹ at hinv
    have hgt : (g.path z t).1.2.1 ≠ 0 := (inv_injective hinv) ▸ hft.ne'
    simpa only [fromPoint_toPoint hgt,fromPoint_toPoint hft.ne'] using congrArg fromPoint e
  intro t ht
  have h₁ := (ContinuousLinearMap.fst ℝ Coord Coord).hasFDerivAt.comp_hasDerivWithinAt t
    (g.follows z hz t ht)
  have h₂ := (ContinuousLinearMap.fst ℝ Coord Coord).hasFDerivAt.comp_hasDerivWithinAt t (hf t ht)
  change HasDerivWithinAt (fun t => (g.path z t).1) (g.path z t).2 J t at h₁
  change HasDerivWithinAt (fun t => (f t).1) (f t).2 J t at h₂
  exact Prod.ext (he ht)
    (((h₁.congr (fun t ht => (he ht).symm) (he ht).symm).derivWithin (uniqueJ ht)).symm.trans
      (h₂.derivWithin (uniqueJ ht)))

/-- Windows with endpoints tending to the same point enter the local
endpoint chart with initial phases tending to rest. This works also when
the center is a terminal time of the original chord. -/
theorem eventually_window_phase_mem {s : ℝ} {p : Coord}
    (g : ShortExponential (christoffelAcceleration (symbols (s^2))) p)
    {γ : ℝ → Coord} {t : ℝ} (hγ : ContinuousAt γ t) (hp : γ t = p)
    {U : Set (Coord × Coord)} (hU : U ∈ 𝓝 (p,(0 : Coord))) :
    ∀ᶠ ab : ℝ × ℝ in 𝓝 (t,t), (γ ab.1,γ ab.2) ∈ g.segmentDomain ∧
      g.endpointChart.symm (γ ab.1,γ ab.2) ∈ U := by
  obtain ⟨V,hVU,hV,hpV⟩ := mem_nhds_iff.mp hU
  let W := g.segmentDomain ∩ (g.endpointChart.target ∩ g.endpointChart.symm ⁻¹' V)
  have hW : IsOpen W := g.segmentDomain_open.inter (g.endpointChart.isOpen_inter_preimage_symm hV)
  have hRest : g.endpointChart.symm (p,p) = (p,0) := by
    have he := g.endpointChart.left_inv g.endpointChart_rest_mem
    rwa [g.endpointChart_apply,g.endpoint_at_rest] at he
  have hW' : (p,p) ∈ W := by
    refine ⟨g.segmentDomain_base,g.endpointChart_base_mem,?_⟩
    change g.endpointChart.symm (p,p) ∈ V
    rwa [hRest]
  have hγ' : ContinuousAt (fun ab : ℝ × ℝ => (γ ab.1,γ ab.2)) (t,t) :=
    (hγ.comp continuous_fst.continuousAt).prodMk (hγ.comp continuous_snd.continuousAt)
  have h := hγ'.preimage_mem_nhds (show W ∈ 𝓝 (γ t,γ t) by rw [hp]; exact hW.mem_nhds hW')
  filter_upwards [h] with ab hab
  exact ⟨hab.1,hVU hab.2.2⟩

/-- The selected short segment and the matrix power means have exactly
the same trace in determinant-height coordinates. Their time parameters
need not agree. -/
theorem exists_matching_mean_trace (s : ℝ) {p : Coord} (hp : 0 < p.2.1) :
    ∃ g : ShortExponential (christoffelAcceleration (symbols (s^2))) p,
      ∀ (A B : PositiveMatrix)
        (_hab : (fromPoint (chart s A),fromPoint (chart s B)) ∈ g.segmentDomain),
        range (fun t : I => toPoint
          (g.segment (fromPoint (chart s A),fromPoint (chart s B)) t)) =
          (fun t => coordinates s (powerMean A.2 B.2 s t)) '' Icc (0:ℝ) 1 := by
  obtain ⟨g,hg⟩ := exists_matching_shortExponential s hp
  refine ⟨g,fun A B hab => ?_⟩
  have hsheet (M : PositiveMatrix) : toPoint (fromPoint (chart s M)) = chart s M := by
    have hmem : (chart s M).1 ∈ baseTrap {M} :=
      ⟨M.1,subset_convexHull ℝ _ ⟨M,by simp,rfl⟩,rfl⟩
    exact Prod.ext (halfPlaneMatrix_coordinates (positive_baseTrap hmem) (det_baseTrap hmem)) rfl
  have he := funext fun t => hg _ hab t
  rw [he,hsheet A,hsheet B]
  exact chord_image_eq_powerMean A.2 B.2 s

/-- The closure of the actual means hull, read in upper half-plane and
height coordinates. The positivity condition singles out the intended sheet. -/
def upperHull (s : ℝ) (G : Set PositiveMatrix) : Set Coord :=
  {p | 0 < p.2.1 ∧ toPoint p ∈ closedChartHull s G}

theorem shortExponential_closedHull {G : Set PositiveMatrix} (hG : G.Finite)
    (hne : G.Nonempty) {s : ℝ} (hs : |s| ≤ 1) {p : Coord}
    (g : ShortExponential (christoffelAcceleration (symbols (s^2))) p)
    (hg : ∀ ab ∈ g.segmentDomain, ∀ t : I,
      toPoint (g.segment ab t) = chord s (toPoint ab.1) (toPoint ab.2) t) :
    ∀ ab ∈ g.segmentDomain, ab.1 ∈ upperHull s G → ab.2 ∈ upperHull s G →
      ∀ t ∈ Icc (0 : ℝ) 1, g.segment ab t ∈ upperHull s G := by
  obtain ⟨m,M,hm,hQ,hseg,hbounds,_⟩ := closedChartHull_lower_graph hG hne hs
  intro ab hab ha hb t ht
  have he := hg ab hab ⟨t,ht⟩
  have hmem := hseg _ ha.2 _ hb.2 ⟨t,ht⟩
  rw [← he] at hmem
  have hd := baseEntry_pos (positive_baseTrap (hbounds _ hmem).1)
  refine ⟨?_,hmem⟩
  change 0 < (halfPlaneMatrix (g.segment ab t).1 (g.segment ab t).2.1) 1 1 at hd
  simpa [halfPlaneMatrix,inv_pos] using hd

theorem exists_shortExponential_closedHull {G : Set PositiveMatrix} (hG : G.Finite)
    (hne : G.Nonempty) {s : ℝ} (hs : |s| ≤ 1) {p : Coord} (hp : 0 < p.2.1) :
    ∃ g : ShortExponential (christoffelAcceleration (symbols (s^2))) p,
      ∀ ab ∈ g.segmentDomain, ab.1 ∈ upperHull s G → ab.2 ∈ upperHull s G →
        ∀ t ∈ Icc (0 : ℝ) 1, g.segment ab t ∈ upperHull s G := by
  obtain ⟨g,hg⟩ := exists_matching_shortExponential s hp
  exact ⟨g,shortExponential_closedHull hG hne hs g hg⟩

/-- The local cone theorem now applies to the actual closed matrix-mean
hull. At every base point one can use all sufficiently short phases. -/
theorem exists_shortExponential_hull_cones {G : Set PositiveMatrix} (hG : G.Finite)
    (hne : G.Nonempty) {s : ℝ} (hs : |s| ≤ 1) {p : Coord} (hp : 0 < p.2.1) :
    ∃ g : ShortExponential (christoffelAcceleration (symbols (s^2))) p,
      ∀ᶠ z in 𝓝 (p,(0 : Coord)), z ∈ g.source ∧
        ((∀ t ∈ Icc (0 : ℝ) 1, (g.path z t).1 ∈ upperHull s G) →
          ∃ P : ParallelJacobi.ParallelFrame
            (fun t => symbols (s^2) (g.path z t).1 (g.path z t).2),
            ∀ a ∈ Ioo (0 : ℝ) 1, ∀ L : Coord →L[ℝ] ℝ,
              (∀ w ∈ TangentChord.tangentCone (upperHull s G) (g.path z a).1, 0 ≤ L w) →
              ∀ b ∈ Ioc (0 : ℝ) 1,
                ∀ w ∈ TangentChord.tangentCone (upperHull s G) (g.path z b).1,
                  0 ≤ L (P.P a (P.Q b w))) := by
  obtain ⟨g,hg⟩ := exists_shortExponential_closedHull hG hne hs hp
  refine ⟨g,?_⟩
  have hΓ := symbols_contDiffAt (s^2) hp.ne'
  filter_upwards [MatrixPowerMeanJoin.short_chord_inward_transport g hΓ
    (Filter.Eventually.of_forall (symbols_symm (s^2)))] with z hz
  exact ⟨hz.1, hz.2 _ hg⟩

/-- Characteristic inward covector for the rising orientation. This
formula is invariant under nonzero rescaling of the chord velocity. -/
def characteristic (T W : Coord) : ℝ :=
  W.2.2-T.2.2*((T.1*W.1+T.2.1*W.2.1)/(T.1^2+T.2.1^2))

/-- On an actual solution of the height connection the characteristic
covector is constant on parallel vectors, including at both endpoints. -/
theorem characteristic_parallel (s : ℝ) (q : ℝ → Coord × Coord)
    (hq : ∀ t ∈ J, HasDerivWithinAt q (spray (christoffelAcceleration (symbols (s^2))) (q t)) J t)
    (hy : ∀ t ∈ J, 0 < (q t).1.2.1)
    (hs : ∀ t ∈ J, (q t).2.1^2+(q t).2.2.1^2 ≠ 0)
    (P : ParallelJacobi.ParallelFrame (fun t => symbols (s^2) (q t).1 (q t).2))
    (W : Coord) (t : ℝ) (ht : t ∈ J) :
    characteristic (q t).2 (P.P t W) = characteristic (q 0).2 W := by
  let f : ℝ → Coord × Coord := fun z => ((q z).2, P.P z W)
  have hvel (z : ℝ) (hz : z ∈ J) :
      HasDerivWithinAt f
        (christoffelAcceleration (symbols (s^2)) (q z),-symbols (s^2) (q z).1 (q z).2 (P.P z W))
        J z := by
    refine ((ContinuousLinearMap.snd ℝ Coord Coord).hasFDerivAt.comp_hasDerivWithinAt z
      (hq z hz)).prodMk ?_
    simpa only [ContinuousLinearMap.neg_apply,ContinuousLinearMap.comp_apply,map_zero,add_zero] using
      (P.Pderiv z hz).clm_apply (hasDerivWithinAt_const z J W)
  let U := x ∘ f
  let V := y ∘ f
  let B := h ∘ f
  let D := u ∘ f
  let E := v ∘ f
  let F := b ∘ f
  let Y := y ∘ q
  let H := h ∘ q
  let N := fun z => U z*D z+V z*E z
  let S := fun z => U z^2+V z^2
  have hc (z : ℝ) (hz : z ∈ J) :
      HasDerivWithinAt (fun z => characteristic (q z).2 (P.P z W)) 0 J z := by
    have heq := acceleration_components (s^2) (q z).1 (q z).2
    have hSym := symbols_apply (s^2) (q z).1 (q z).2 (P.P z W)
    have hul : HasDerivWithinAt U (2*U z*V z/Y z) J z := by
      convert x.hasFDerivAt.comp_hasDerivWithinAt z (hvel z hz) using 1
      rcases hqz : q z with ⟨p,T⟩
      simp [hqz] at heq
      simp [U,V,Y,x,y,f,hqz,heq]
    have hvl : HasDerivWithinAt V ((V z^2-U z^2)/Y z) J z := by
      convert y.hasFDerivAt.comp_hasDerivWithinAt z (hvel z hz) using 1
      rcases hqz : q z with ⟨p,T⟩
      simp [hqz] at heq
      simp [U,V,Y,x,y,f,hqz,heq]
    have hbl : HasDerivWithinAt B (s^2*H z*(S z/Y z^2)) J z := by
      convert h.hasFDerivAt.comp_hasDerivWithinAt z (hvel z hz) using 1
      rcases hqz : q z with ⟨p,T⟩
      simp [hqz] at heq
      simp [H,S,U,V,Y,x,y,h,f,hqz,heq]
    have hdl : HasDerivWithinAt D ((U z*E z+V z*D z)/Y z) J z := by
      convert u.hasFDerivAt.comp_hasDerivWithinAt z (hvel z hz) using 1
      simp [U,V,Y,D,E,x,y,u,v,f,hSym]
      ring
    have hel : HasDerivWithinAt E ((V z*E z-U z*D z)/Y z) J z := by
      convert v.hasFDerivAt.comp_hasDerivWithinAt z (hvel z hz) using 1
      simp [U,V,Y,D,E,x,y,u,v,f,hSym]
      ring
    have hfl : HasDerivWithinAt F (s^2*H z*N z/Y z^2) J z := by
      convert b.hasFDerivAt.comp_hasDerivWithinAt z (hvel z hz) using 1
      simp [N,H,U,V,Y,D,E,x,y,h,u,v,b,f,hSym]
      ring
    have hfraction : HasDerivWithinAt (fun z => N z/S z) 0 J z := by
      convert ((hul.mul hdl).add (hvl.mul hel)).div ((hul.pow 2).add (hvl.pow 2)) (hs z hz) using 1
      dsimp only [N,S]
      field_simp [(hy z hz).ne',show Y z ≠ 0 from (hy z hz).ne']
      ring
    convert hfl.sub (hbl.mul hfraction) using 1
    have hn : S z ≠ 0 := hs z hz
    have hY : Y z ≠ 0 := (hy z hz).ne'
    field_simp [hn,hY]
    ring
  have h0 := constantJ hc ht
  simpa [P.P₀] using h0

/-- Affine height has a nondecreasing slope whenever the height source
(s^2 h\) is nonnegative. This includes power zero with arbitrary height. -/
theorem height_velocity_monotone (s : ℝ) (q : ℝ → Coord × Coord)
    (hq : ∀ t ∈ J, HasDerivWithinAt q (spray (christoffelAcceleration (symbols (s^2))) (q t)) J t)
    (hpos : ∀ t ∈ J, 0 ≤ s^2*(q t).1.2.2) :
    MonotoneOn (fun t => (q t).2.2.2) J := by
  have hd (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt (b ∘ q)
      (s^2*(q t).1.2.2 * (((q t).2.1^2+(q t).2.2.1^2)/(q t).1.2.1^2)) J t := by
    convert b.hasFDerivAt.comp_hasDerivWithinAt t (hq t ht) using 1
    simp [spray,b]
    simpa only [Prod.eta] using congrArg (fun p : Coord => p.2.2)
      (acceleration_components (s^2) (q t).1 (q t).2).symm
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x hx => (hd x hx).continuousWithinAt)
  · intro x hx
    exact (hd x (interior_subset hx)).differentiableWithinAt.mono interior_subset
  · intro x hx
    rw [((hd x (interior_subset hx)).hasDerivAt (mem_interior_iff_mem_nhds.mp hx)).deriv]
    exact mul_nonneg (hpos x (interior_subset hx)) (by positivity)

theorem characteristic_smul {r : ℝ} (hr : r ≠ 0) (T W : Coord) :
    characteristic (r • T) W = characteristic T W := by
  by_cases hT : T.1^2+T.2.1^2 = 0
  · have hs : (r*T.1)^2+(r*T.2.1)^2 = 0 := by
      rw [mul_pow,mul_pow,← mul_add,hT,mul_zero]
    simp [characteristic,smul_eq_mul,hT,hs]
  · have hs : (r*T.1)^2+(r*T.2.1)^2 = r^2*(T.1^2+T.2.1^2) := by ring
    simp only [characteristic,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,hs]
    field_simp [hr,hT]
    ring

/-- The characteristic covector as a continuous linear functional. -/
def characteristicCLM (T : Coord) : Coord →L[ℝ] ℝ :=
  let L := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let M := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let X := L
  let Y := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp M
  let Z := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp M
  Z - ((T.1^2+T.2.1^2)⁻¹ : ℝ) • (T.2.2 • (T.1 • X+T.2.1 • Y))

@[simp] theorem characteristicCLM_apply (T W : Coord) :
    characteristicCLM T W = characteristic T W := by
  simp [characteristicCLM,characteristic,div_eq_mul_inv]
  ring

/-- For a short matrix-hull chord, the characteristic covector that is
inward at one interior point is inward all the way to the terminal cone. -/
theorem shortExponential_characteristic_support {G : Set PositiveMatrix}
    {s : ℝ} {p : Coord} (hp : 0 < p.2.1)
    (g : ShortExponential (christoffelAcceleration (symbols (s^2))) p)
    (hseg : ∀ ab ∈ g.segmentDomain, ab.1 ∈ upperHull s G → ab.2 ∈ upperHull s G →
      ∀ t ∈ J, g.segment ab t ∈ upperHull s G) :
      ∀ᶠ z in 𝓝 (p,(0 : Coord)), z ∈ g.source ∧
      ((∀ t ∈ J, (g.path z t).1 ∈ upperHull s G) →
        (∀ t ∈ J, (g.path z t).2.1^2+(g.path z t).2.2.1^2 ≠ 0) →
        ∀ a ∈ Ioo (0 : ℝ) 1,
          (∀ w ∈ TangentChord.tangentCone (upperHull s G) (g.path z a).1,
            0 ≤ characteristic (g.path z a).2 w) →
          ∀ b ∈ Ioc (0 : ℝ) 1, ∀ w ∈ TangentChord.tangentCone (upperHull s G) (g.path z b).1,
            0 ≤ characteristic (g.path z b).2 w) := by
  have hΓ := symbols_contDiffAt (s^2) hp.ne'
  filter_upwards [MatrixPowerMeanJoin.short_chord_inward_transport g hΓ
    (Eventually.of_forall (symbols_symm (s^2)))] with z hz
  refine ⟨hz.1,?_⟩
  intro hpath hspeed a ha ha' b hb w hw
  obtain ⟨P,hP⟩ := hz.2 _ hseg hpath
  have hb' : b ∈ J := ⟨hb.1.le,hb.2⟩
  have he := hP a ha (characteristicCLM (g.path z a).2) (by simpa using ha') b hb w hw
  simp only [characteristicCLM_apply] at he
  have hpar (t : ℝ) (ht : t ∈ J) :=
    characteristic_parallel s (g.path z) (g.follows z hz.1)
      (fun t ht => (hpath t ht).1) hspeed P (P.Q b w) t ht
  rwa [hpar a ⟨ha.1.le,ha.2.le⟩,← hpar b hb',P.PQ b hb' w] at he

theorem exists_shortExponential_characteristic_support {G : Set PositiveMatrix}
    (hG : G.Finite) (hne : G.Nonempty) {s : ℝ} (hs : |s| ≤ 1) {p : Coord} (hp : 0 < p.2.1) :
    ∃ g : ShortExponential (christoffelAcceleration (symbols (s^2))) p,
      ∀ᶠ z in 𝓝 (p,(0 : Coord)), z ∈ g.source ∧
        ((∀ t ∈ J, (g.path z t).1 ∈ upperHull s G) →
        (∀ t ∈ J, (g.path z t).2.1^2+(g.path z t).2.2.1^2 ≠ 0) →
        ∀ a ∈ Ioo (0 : ℝ) 1,
          (∀ w ∈ TangentChord.tangentCone (upperHull s G) (g.path z a).1,
            0 ≤ characteristic (g.path z a).2 w) →
          ∀ b ∈ Ioc (0 : ℝ) 1, ∀ w ∈ TangentChord.tangentCone (upperHull s G) (g.path z b).1,
            0 ≤ characteristic (g.path z b).2 w) := by
  obtain ⟨g,hg⟩ := exists_shortExponential_closedHull hG hne hs hp
  exact ⟨g,shortExponential_characteristic_support hp g hg⟩

/-- Inwardness of the characteristic covector on the actual chart cone. -/
def Supported (Q : Set Coord) (q : Coord × Coord) : Prop :=
  ∀ w ∈ TangentChord.tangentCone Q q.1, 0 ≤ characteristic q.2 w

private theorem window_support {s : ℝ} {G : Set PositiveMatrix} (hG : G.Finite)
    (hne : G.Nonempty) (hs : |s| ≤ 1) (q : ℝ → Coord × Coord)
    (hq : ∀ t, HasDerivAt q (spray (christoffelAcceleration (symbols (s^2))) (q t)) t)
    (hpath : ∀ t ∈ J, (q t).1 ∈ upperHull s G)
    (hspeed : ∀ t ∈ J, (q t).2.1^2+(q t).2.2.1^2 ≠ 0) {c : ℝ} (hc : c ∈ Ioc 0 1) :
    ∃ a b : ℝ, a ∈ J ∧ b ∈ J ∧ a < c ∧ c ≤ b ∧ (c < 1 → c < b) ∧
      ∀ x ∈ Ioo a b, Supported (upperHull s G) (q x) →
        ∀ y ∈ Ioc a b, Supported (upperHull s G) (q y) := by
  have hc' : c ∈ J := ⟨hc.1.le,hc.2⟩
  have hp := (hpath c hc').1
  obtain ⟨g,hg⟩ := exists_matching_shortExponential s hp
  have hseg := shortExponential_closedHull hG hne hs g hg
  have hsup := shortExponential_characteristic_support hp g hseg
  let γ := fun t => (q t).1
  have hγ : ContinuousAt γ c := (hq c).continuousAt.fst
  have hwin := eventually_window_phase_mem g hγ rfl hsup
  obtain ⟨δ,hδ,hwin⟩ := Metric.mem_nhds_iff.mp hwin
  let a := c-min δ c/2
  let b := min 1 (c+δ/2)
  have ha_lt : a < c := sub_lt_self _ (half_pos (lt_min hδ hc.1))
  have ha0 : 0 ≤ a := by dsimp [a]; linarith [min_le_right δ c,hc.1]
  have hb1 : b ≤ 1 := min_le_left _ _
  have hcb : c ≤ b := le_min hc.2 (by linarith)
  have hab_lt : a < b := ha_lt.trans_le hcb
  have ha : a ∈ J := ⟨ha0,ha_lt.le.trans hc.2⟩
  have hb : b ∈ J := ⟨hc.1.le.trans hcb,hb1⟩
  have hw : (a,b) ∈ Metric.ball (c,c) δ := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
    exact ⟨abs_lt.mpr ⟨by dsimp [a]; linarith [min_le_left δ c],by linarith⟩,
      abs_lt.mpr ⟨by linarith,by dsimp [b]; linarith [min_le_right (1:ℝ) (c+δ/2)]⟩⟩
  let z := g.endpointChart.symm ((q a).1,(q b).1)
  have hlocal := (hwin hw).2
  have he := selected_phase_eq_window g hg q (fun t _ => (hq t).hasDerivWithinAt)
    (fun t ht => (hpath t ht).1) ha hb (hwin hw).1
  let time := fun t : ℝ => a+(b-a)*t
  have htime (t : ℝ) (ht : t ∈ J) : time t ∈ J := by
    refine ⟨?_,?_⟩
    · dsimp [time]
      exact add_nonneg ha0 (mul_nonneg (sub_nonneg.mpr hab_lt.le) ht.1)
    · apply le_trans _ hb1
      dsimp [time]
      nlinarith [mul_nonneg (sub_nonneg.mpr hab_lt.le) (sub_nonneg.mpr ht.2)]
  have hpos (t : ℝ) (ht : t ∈ J) : (g.path z t).1 ∈ upperHull s G := by
    rw [he ht]
    exact hpath _ (htime t ht)
  have hvel (t : ℝ) (ht : t ∈ J) : (g.path z t).2.1^2+(g.path z t).2.2.1^2 ≠ 0 := by
    rw [he ht]
    change ((b-a)*(q (time t)).2.1)^2+((b-a)*(q (time t)).2.2.1)^2 ≠ 0
    rw [mul_pow,mul_pow,← mul_add]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hab_lt.ne')) (hspeed _ (htime t ht))
  have hChar (t : ℝ) (ht : t ∈ J) :
      Supported (upperHull s G) (g.path z t) ↔ Supported (upperHull s G) (q (time t)) := by
    rw [he ht]
    simp only [Supported,AffineSubchord.affinePhase,Prod.fst,Prod.snd,time,
      characteristic_smul (sub_ne_zero.mpr hab_lt.ne')]
  refine ⟨a,b,ha,hb,ha_lt,hcb,fun h => lt_min h (by linarith),?_⟩
  intro x hx hsx y hy
  let α := (x-a)/(b-a)
  let β := (y-a)/(b-a)
  have hd : 0 < b-a := sub_pos.mpr hab_lt
  have hα : α ∈ Ioo 0 1 := ⟨div_pos (sub_pos.mpr hx.1) hd, (div_lt_one hd).mpr (by linarith [hx.2])⟩
  have hβ : β ∈ Ioc 0 1 := ⟨div_pos (sub_pos.mpr hy.1) hd, (div_le_one hd).mpr (by linarith [hy.2])⟩
  have ex : time α = x := by dsimp [time,α]; field_simp [hd.ne']
  have ey : time β = y := by dsimp [time,β]; field_simp [hd.ne']
  have hx' := (hChar α ⟨hα.1.le,hα.2.le⟩).2 (ex ▸ hsx)
  exact ey ▸ (hChar β ⟨hβ.1.le,hβ.2⟩).1 (hlocal.2 hpos hvel α hα hx' β hβ)

/-- Short-window transport preserves inwardness on the entire generating
chord, including the terminal time, even at a singular terminal cone. -/
theorem full_chord_characteristic_support {G : Set PositiveMatrix} (hG : G.Finite)
    (hne : G.Nonempty) {s : ℝ} (hs : |s| ≤ 1) (q : ℝ → Coord × Coord)
    (hq : ∀ t, HasDerivAt q (spray (christoffelAcceleration (symbols (s^2))) (q t)) t)
    (hpath : ∀ t ∈ J, (q t).1 ∈ upperHull s G)
    (hspeed : ∀ t ∈ J, (q t).2.1^2+(q t).2.2.1^2 ≠ 0) {x : ℝ} (hx : x ∈ Ioo 0 1)
    (hsx : Supported (upperHull s G) (q x)) :
    ∀ y ∈ Ioc 0 1, Supported (upperHull s G) (q y) := by
  let S := {t | Supported (upperHull s G) (q t)}
  let K := Ioo (0 : ℝ) 1
  have hwin (c : ℝ) (hc : c ∈ Ioc 0 1) := window_support hG hne hs q hq hpath hspeed hc
  have hloc (c : ℝ) (hc : c ∈ K) :
      ∃ a b, c ∈ Ioo a b ∧ Ioo a b ⊆ K ∧ ∀ t ∈ Ioo a b, t ∈ S ↔ c ∈ S := by
    obtain ⟨a,b,ha,hb,hac,hcb,hcb',hw⟩ := hwin c ⟨hc.1,hc.2.le⟩
    refine ⟨a,b,⟨hac,hcb' hc.2⟩,fun t ht => ⟨ha.1.trans_lt ht.1,ht.2.trans_le hb.2⟩,?_⟩
    intro t ht
    exact ⟨fun h => hw t ht h c ⟨hac,(hcb' hc.2).le⟩,
      fun h => hw c ⟨hac,hcb' hc.2⟩ h t ⟨ht.1,ht.2.le⟩⟩
  have hOpen : IsOpen (K ∩ S) := by
    rw [isOpen_iff_mem_nhds]
    intro c hc
    obtain ⟨a,b,hc',hK,hS⟩ := hloc c hc.1
    exact mem_of_superset (isOpen_Ioo.mem_nhds hc') (fun t ht => ⟨hK ht,(hS t ht).2 hc.2⟩)
  have hOpen' : IsOpen (K ∩ Sᶜ) := by
    rw [isOpen_iff_mem_nhds]
    intro c hc
    obtain ⟨a,b,hc',hK,hS⟩ := hloc c hc.1
    exact mem_of_superset (isOpen_Ioo.mem_nhds hc') (fun t ht => ⟨hK ht,fun h => hc.2 ((hS t ht).1 h)⟩)
  have hall (y : ℝ) (hy : y ∈ K) : y ∈ S := by
    by_contra hy'
    have hcover : K ⊆ (K ∩ S) ∪ (K ∩ Sᶜ) := fun z hz => by
      by_cases h : z ∈ S
      · exact Or.inl ⟨hz,h⟩
      · exact Or.inr ⟨hz,h⟩
    obtain ⟨z,_,hz,hz'⟩ := (convex_Ioo (𝕜 := ℝ) 0 1).isPreconnected
      _ _ hOpen hOpen' hcover ⟨x,hx,hx,hsx⟩ ⟨y,hy,hy,hy'⟩
    exact hz'.2 hz.2
  intro y hy
  rcases hy.2.eq_or_lt with rfl | hy'
  · obtain ⟨a,b,ha,hb,ha1,hb1,_,hw⟩ := hwin 1 ⟨zero_lt_one,le_rfl⟩
    have he : b = 1 := le_antisymm hb.2 hb1
    subst b
    have hm : (a+1)/2 ∈ Ioo a 1 := ⟨by linarith,by linarith⟩
    exact hw _ hm (hall _ ⟨ha.1.trans_lt hm.1,hm.2⟩) 1 ⟨ha1,le_rfl⟩
  · exact hall y ⟨hy.1,hy'⟩

/-- An inward characteristic support forces the height to be lowest
in the fiber, even at a singular endpoint. -/
theorem height_isLowest_of_characteristic {G : Set PositiveMatrix} (hG : G.Finite)
    (hne : G.Nonempty) {s : ℝ} (hs : |s| ≤ 1) {p T : Coord} (hp : p ∈ upperHull s G)
    (hL : ∀ w ∈ TangentChord.tangentCone (upperHull s G) p, 0 ≤ characteristic T w) :
    IsLeast (fiber (closedChartHull s G) (toPoint p).1) p.2.2 := by
  obtain ⟨m,M,hm,hQ,hseg,_⟩ := closedChartHull_lower_graph hG hne hs
  refine ⟨hp.2,?_⟩
  intro z hz
  let P := (toPoint p).1
  have hdet : P.det = 1 := halfPlaneMatrix_det _ hp.1.ne'
  have hd : chordLength P P = 0 := by
    rw [chordLength, ← two_smul ℝ P, Matrix.det_smul, Fintype.card_fin, hdet]
    norm_num
  let γ : ℝ → Coord := fun t => (p.1,p.2.1,p.2.2+t*(z-p.2.2))
  have hγ : HasDerivAt γ (0,0,z-p.2.2) 0 := by
    simpa [γ] using (hasDerivAt_const (0:ℝ) p.1).prodMk
      ((hasDerivAt_const (0:ℝ) p.2.1).prodMk
        (((hasDerivAt_id (0:ℝ)).mul_const (z-p.2.2)).const_add p.2.2))
  have hγmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ upperHull s G := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds]
      with t ht ht'
    let t' : I := ⟨t, ht.le, ht'.le⟩
    have hmem := hseg (toPoint p) hp.2 (P,z) hz t'
    have he : chord s (toPoint p) (P,z) t' = toPoint (γ t) := by
      change (baseChord P P t,heightChord s (chordLength P P) p.2.2 z t) = (P,p.2.2+t*(z-p.2.2))
      simp only [baseChord,heightChord,hd,mul_zero,weight_zero_length,← add_smul,
        sub_add_cancel,one_smul]
      congr 1
      ring
    exact ⟨hp.1,he ▸ hmem⟩
  have hv : ((0,0,z-p.2.2) : Coord) ∈ TangentChord.tangentCone (upperHull s G) p :=
    subset_closure ⟨γ,by simp [γ],hγ,hγmem⟩
  have := hL _ hv
  simpa [characteristic,sub_nonneg] using this

/-- The signed singular join excludes every transverse older short chord
in the actual matrix hull. -/
theorem exists_shortExponential_hull_joins {G : Set PositiveMatrix} (hG : G.Finite)
    (hne : G.Nonempty) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) {p : Coord} (hp : 0 < p.2.1) :
    ∃ g : ShortExponential (christoffelAcceleration (symbols (s^2))) p,
      ∀ᶠ z in 𝓝 (p,(0 : Coord)), z ∈ g.source ∧
        ((∀ t ∈ J, (g.path z t).1 ∈ upperHull s G) →
          ∀ t ∈ Ioo (0 : ℝ) 1,
            let q := (g.path z t).1
            let T := (g.path z t).2
            ∃ hq : 0 < q.2.1, let e := frame q hq.ne'
            ∀ (ξ : Base →L[ℝ] ℝ) (a : ℝ) (u : Base),
              0 < a → ‖u‖ = 1 →
              (∀ v, ξ v = a*⟪u,v⟫_ℝ) →
              (∀ v ∈ TangentChord.tangentCone (upperHull s G) q,
                0 ≤ MatrixPowerMeanJoin.inward ξ (e v)) →
              e.symm (-u,-a) ∈ TangentChord.tangentCone (upperHull s G) q →
              MatrixPowerMeanJoin.inward ξ (e T) = 0 →
              e T = ⟪u,(e T).1⟫_ℝ • (u,a)) := by
  have hs' : |s| ≤ 1 := abs_le.mpr ⟨hs.1.le,hs.2.le⟩
  obtain ⟨g,hg⟩ := exists_shortExponential_closedHull hG hne hs' hp
  refine ⟨g,?_⟩
  filter_upwards [MatrixPowerMeanCurvature.short_chord_singular_join_collinear hs hp g] with z hz
  exact ⟨hz.1, hz.2 _ hg⟩


end
end KKM.MatrixPowerMeanLocalChord

#print axioms KKM.MatrixPowerMeanLocalChord.spray_eq_chord
#print axioms KKM.MatrixPowerMeanLocalChord.exists_matching_shortExponential
#print axioms KKM.MatrixPowerMeanLocalChord.exists_shortExponential_closedHull

#print axioms KKM.MatrixPowerMeanLocalChord.exists_shortExponential_hull_cones

#print axioms KKM.MatrixPowerMeanLocalChord.characteristic_parallel
#print axioms KKM.MatrixPowerMeanLocalChord.exists_shortExponential_hull_joins

#print axioms KKM.MatrixPowerMeanLocalChord.exists_matching_mean_trace

#print axioms KKM.MatrixPowerMeanLocalChord.exists_shortExponential_characteristic_support

#print axioms KKM.MatrixPowerMeanLocalChord.spray_subinterval_eq_chord

#print axioms KKM.MatrixPowerMeanLocalChord.height_velocity_monotone
#print axioms KKM.MatrixPowerMeanLocalChord.characteristic_smul

#print axioms KKM.MatrixPowerMeanLocalChord.exists_matrixChord_phase

#print axioms KKM.MatrixPowerMeanLocalChord.selected_phase_eq_window

#print axioms KKM.MatrixPowerMeanLocalChord.eventually_window_phase_mem

#print axioms KKM.MatrixPowerMeanLocalChord.height_isLowest_of_characteristic

#print axioms KKM.MatrixPowerMeanLocalChord.full_chord_characteristic_support
