import QuarticFinslerSpray
import QuarticFinslerThickness

/-! Matching the three frozen spray terms with the two-stage height. -/

noncomputable section
open Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff

namespace KKM.QuarticFinslerThickness

def planeVector (x y : ℝ) : Point := ![x,y,0]

@[simp] theorem planeVector_zero (x y : ℝ) : planeVector x y 0 = x := rfl
@[simp] theorem planeVector_one (x y : ℝ) : planeVector x y 1 = y := rfl
@[simp] theorem planeVector_two (x y : ℝ) : planeVector x y 2 = 0 := rfl

private theorem planeVector_ne_zero {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) : planeVector x y ≠ 0 := by
  intro he
  rcases h with hx | hy
  · exact hx (congrFun he 0)
  · exact hy (congrFun he 1)

theorem quarticRatio_plane (x y : ℝ) : quarticRatio (planeVector x y) = planarRatio x y := by
  simp [quarticRatio,sqSpeed,planarRatio,Fin.sum_univ_three]

def apex : Point := planeVector 0 1

def leftEdge (s : ℝ) : Point := planeVector 0 (1-s)

def rightEdge (u : ℝ) : Point := planeVector u (1-u)

/-- The normalized horizontal straight-chord point has exactly the desired
barycentric projection before perturbation. -/
theorem nominal_projection (z : Plane) {t : ℝ} (ht : t ∈ Icc (1/2 : ℝ) (3/5)) :
    let X := (1-t) • leftEdge (z.1/(1-t)) + t • rightEdge (z.2/t)
    (1-(X 0+X 1),X 0) = z := by
  have h₀ : 1-t ≠ 0 := by linarith [ht.2]
  have h₁ : t ≠ 0 := by linarith [ht.1]
  apply Prod.ext
  · simp [leftEdge,rightEdge,Pi.smul_apply,smul_eq_mul]
    field_simp [h₀,h₁]
    ring
  · simp [leftEdge,rightEdge,Pi.smul_apply,smul_eq_mul]
    field_simp [h₁]

theorem leadingHeight_eq_frozenSprays (a : ℝ) {z : Plane} {t : ℝ} (hu : 0 < z.2/t) :
    leadingHeight a z t =
      (1-t)*(z.1/(1-t))*(1-z.1/(1-t))*quarticSpray a 0 (planeVector 0 (-1)) 2 +
      t*(z.2/t)*(1-z.2/t)*quarticSpray a 0 (planeVector 1 (-1)) 2 +
      t*(1-t)*quarticSpray a 0 (rightEdge (z.2/t)-leftEdge (z.1/(1-t))) 2 := by
  have hdelta : rightEdge (z.2/t)-leftEdge (z.1/(1-t)) =
      planeVector (z.2/t) (z.1/(1-t)-z.2/t) := by
    ext i; fin_cases i
    · change z.2/t-0 = z.2/t; ring
    · change (1-z.2/t)-(1-z.1/(1-t)) = z.1/(1-t)-z.2/t; ring
    · change (0 : ℝ)-0=0; simp
  rw [hdelta,
      quarticSpray_origin_horizontal a (planeVector_ne_zero (Or.inr (by norm_num))) rfl,
      quarticSpray_origin_horizontal a (planeVector_ne_zero (Or.inl (by norm_num))) rfl,
      quarticSpray_origin_horizontal a (planeVector_ne_zero (Or.inl hu.ne')) rfl]
  simp only [if_true, quarticRatio_plane]
  unfold leadingHeight
  norm_num [show planarRatio 0 (-1) = 1 by norm_num [planarRatio],
    show planarRatio 1 (-1) = -2 by norm_num [planarRatio]]
  ring

/-- The quantitative conclusion for any checked family of actual chords
meeting the indicated estimates in the normalized chart. -/
theorem lower_bound_of_projected_family {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    {ρ : ℝ} (hρ : 0 < ρ) {H₂ : Set Ambient} {F : Plane × ℝ → Plane × ℝ}
    (hF : ContinuousOn F (closedBall centroid ρ ×ˢ Icc (1/2) (3/5)))
    (hLip : ∀ t ∈ Icc (1/2 : ℝ) (3/5), LipschitzOnWith (1/2 : ℝ≥0)
      (fun z => (F (z,t)).1-z) (closedBall centroid ρ))
    (hsmall : ∀ t ∈ Icc (1/2 : ℝ) (3/5), ‖(F (centroid,t)).1-centroid‖ ≤ ρ/4)
    (h₀ : ∀ z ∈ closedBall centroid ρ, |leadingHeight 1 z (1/2)| < 1/30)
    (h₁ : ∀ z ∈ closedBall centroid ρ, |leadingHeight 1 z (3/5)+4/15| < 1/30)
    (he : ∀ z ∈ closedBall centroid ρ, ∀ t ∈ ({1/2,3/5} : Set ℝ),
      |(F (z,t)).2-leadingHeight a z t| ≤ a/30)
    (himage : MapsTo F (closedBall centroid ρ ×ˢ Icc (1/2) (3/5)) (normalized r '' H₂)) :
    ENNReal.ofReal (a*ρ^2*r^4/960) ≤ content3 H₂ :=
  content3_lower ha.le hρ.le hr.le
    (physicalBox_subset ha hρ hr hF hLip hsmall h₀ h₁ he himage)


/-- A smooth normalized two-join family gives the uniform estimate needed for the
explicit box. The condition in `hstage` is the geometric realization input. -/
theorem lower_bound_of_smooth_family {a : ℝ} (ha : 0 < a)
    (H₂ : ℝ → Set Ambient) (F : ℝ × (Plane × ℝ) → Plane × ℝ)
    (hF : ∀ q ∈ closedBall centroid boxRadius ×ˢ Icc (1/2 : ℝ) (3/5),
      ContDiffAt ℝ 2 F (0,q))
    (hzero : ∀ t ∈ Icc (1/2 : ℝ) (3/5), ∀ z, F (0,(z,t)) = (z,leadingHeight a z t))
    (hstage : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < r → MapsTo (fun q => F (r,q))
      (closedBall centroid boxRadius ×ˢ Icc (1/2 : ℝ) (3/5)) (normalized r '' H₂ r)) :
    ∀ᶠ r in 𝓝 (0 : ℝ), 0 < r →
      ENNReal.ofReal (a*r^4/9600000000000) ≤ content3 (H₂ r) := by
  let S := closedBall centroid boxRadius
  let T := Icc (1/2 : ℝ) (3/5)
  let W := ℝ × (Plane × ℝ)
  let e (q : W) := (F q).1-q.2.1
  let L : Plane →L[ℝ] W := (ContinuousLinearMap.inr ℝ ℝ (Plane × ℝ)).comp
    (ContinuousLinearMap.inl ℝ Plane ℝ)
  let B (q : W) := (fderiv ℝ e q).comp L
  have hK : IsCompact (S ×ˢ T) := (isCompact_closedBall centroid boxRadius).prod isCompact_Icc
  have hρ : 0 < boxRadius := by norm_num [boxRadius]
  have he (q : Plane × ℝ) (hq : q ∈ S ×ˢ T) : ContDiffAt ℝ 2 e (0,q) :=
    (hF q hq).fst.sub ((contDiff_snd.fst : ContDiff ℝ 2 fun x : W => x.2.1).contDiffAt)
  have hslice (p : W) (hp : ContDiffAt ℝ 1 e p) :
      HasFDerivAt (fun z => e (p.1,(z,p.2.2))) (B p) p.2.1 := by
    have hl : HasFDerivAt (fun z : Plane => (p.1,(z,p.2.2))) L p.2.1 := by
      have hl' := L.hasFDerivAt (x := p.2.1)
      have hc : HasFDerivAt (fun _ : Plane => ((p.1,(0,p.2.2)) : W))
          (0 : Plane →L[ℝ] W) p.2.1 := hasFDerivAt_const _ _
      convert hl'.add hc using 1
      · funext z
        change (p.1,(z,p.2.2)) = (0,(z,0))+(p.1,(0,p.2.2))
        simp
      · simp
    exact (hp.differentiableAt (by norm_num)).hasFDerivAt.comp p.2.1 hl
  have hnear : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ q ∈ S ×ˢ T,
      ContDiffAt ℝ 1 F (r,q) ∧ ContDiffAt ℝ 1 e (r,q) ∧
      ‖B (r,q)‖ < 1/2 ∧ ‖e (r,q)‖ < boxRadius/4 ∧
      |(F (r,q)).2-leadingHeight a q.1 q.2| < a/30 := by
    apply hK.eventually_forall_of_forall_eventually
    intro q hq
    have he₁ : ContDiffAt ℝ 1 e (0,q) := (he q hq).of_le (by norm_num)
    have he₀ : e (0,q) = 0 := by simp [e,hzero q.2 hq.2 q.1]
    have hB₀ : B (0,q) = 0 := by
      have H := hslice (0,q) he₁
      have hconst : (fun z => e (0,(z,q.2))) = fun _ => (0 : Plane) := by
        funext z; simp [e,hzero q.2 hq.2 z]
      rw [hconst] at H
      exact H.unique (hasFDerivAt_const _ _)
    have hDc : ContDiffAt ℝ 1 (fderiv ℝ e) (0,q) := (he q hq).fderiv_right (by norm_num)
    have hBc : ContinuousAt (fun p : W => ‖B p‖) (0,q) := by
      exact ((continuous_id.clm_comp (g := fun M : W →L[ℝ] Plane => M)
        (f := fun _ => L) continuous_const).continuousAt.comp hDc.continuousAt).norm
    have hpc : ContinuousAt (fun p : W => leadingHeight a p.2.1 p.2.2) (0,q) := by
      obtain ⟨_,hu⟩ := edge_fractions_interior (by norm_num [boxRadius]) hq.1 hq.2
      have ht₀ : q.2 ≠ 0 := by linarith [hq.2.1]
      have ht₁ : 1-q.2 ≠ 0 := by linarith [hq.2.2]
      have hs : ContinuousAt (fun p : W => p.2.1.1/(1-p.2.2)) (0,q) :=
        (continuousAt_snd.fst.fst).div (continuousAt_const.sub continuousAt_snd.snd) ht₁
      have hu' : ContinuousAt (fun p : W => p.2.1.2/p.2.2) (0,q) :=
        (continuousAt_snd.fst.snd).div (continuousAt_snd.snd) ht₀
      have hp : ContinuousAt (fun p : W => planarRatio (p.2.1.2/p.2.2)
          (p.2.1.1/(1-p.2.2)-p.2.1.2/p.2.2)) (0,q) := by
        unfold planarRatio
        exact (((hu'.pow 4).sub ((continuousAt_const.mul (hu'.pow 2)).mul
          ((hs.sub hu').pow 2))).add ((hs.sub hu').pow 4)).div
          ((hu'.pow 2).add ((hs.sub hu').pow 2))
          ((add_pos_of_pos_of_nonneg (sq_pos_of_pos hu.1) (sq_nonneg _)).ne')
      unfold leadingHeight
      have ht : ContinuousAt (fun p : W => p.2.2) (0,q) := continuousAt_snd.snd
      have htc : ContinuousAt (fun p : W => 1-p.2.2) (0,q) := continuousAt_const.sub ht
      exact continuousAt_const.mul (((htc.mul hs).mul (continuousAt_const.sub hs)).sub
        (((continuousAt_const.mul ht).mul hu').mul (continuousAt_const.sub hu')) |>.add
          ((ht.mul htc).mul hp))
    have hHc : ContinuousAt (fun p : W => |(F p).2-leadingHeight a p.2.1 p.2.2|) (0,q) :=
      ((hF q hq).continuousAt.snd.sub hpc).abs
    have hb : ∀ᶠ p in 𝓝 (0,q), ‖B p‖ < 1/2 := hBc (Iio_mem_nhds (by change ‖B (0,q)‖ < 1/2; rw [hB₀,norm_zero]; norm_num))
    have hx : ∀ᶠ p in 𝓝 (0,q), ‖e p‖ < boxRadius/4 :=
      he₁.continuousAt.norm (Iio_mem_nhds (by change ‖e (0,q)‖ < boxRadius/4; rw [he₀,norm_zero]; positivity))
    have hy : ∀ᶠ p in 𝓝 (0,q), |(F p).2-leadingHeight a p.2.1 p.2.2| < a/30 :=
      hHc (Iio_mem_nhds (by
        change |(F (0,(q.1,q.2))).2-leadingHeight a q.1 q.2| < a/30
        rw [hzero q.2 hq.2 q.1]
        simp [ha]))
    filter_upwards [(hF q hq).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num) |>.eventually (by norm_num),
      he₁.eventually (by norm_num),hb,hx,hy] with p hf he hb hx hy
    exact ⟨hf,he,hb,hx,hy⟩
  filter_upwards [hnear,hstage] with r hr hs hpos
  have hF' : ContinuousOn (fun q => F (r,q)) (S ×ˢ T) := by
    intro q hq
    exact ((hr q hq).1.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hLip (t : ℝ) (ht : t ∈ T) : LipschitzOnWith (1/2 : ℝ≥0)
      (fun z => (F (r,(z,t))).1-z) S := by
    apply (convex_closedBall centroid boxRadius).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    · intro z hz
      exact (hslice (r,(z,t)) (hr (z,t) ⟨hz,ht⟩).2.1).differentiableAt
    · intro z hz
      rw [(hslice (r,(z,t)) (hr (z,t) ⟨hz,ht⟩).2.1).fderiv]
      exact_mod_cast (hr (z,t) ⟨hz,ht⟩).2.2.1.le
  have hx (t : ℝ) (ht : t ∈ T) : ‖(F (r,(centroid,t))).1-centroid‖ ≤ boxRadius/4 :=
    (hr (centroid,t) ⟨mem_closedBall_self hρ.le,ht⟩).2.2.2.1.le
  have hy (z : Plane) (hz : z ∈ S) (t : ℝ) (ht : t ∈ ({1/2,3/5} : Set ℝ)) :
      |(F (r,(z,t))).2-leadingHeight a z t| ≤ a/30 := by
    have ht' : t ∈ T := by rcases (by simpa using ht : t = 1/2 ∨ t = 3/5) with rfl | rfl <;> norm_num [T]
    exact (hr (z,t) ⟨hz,ht'⟩).2.2.2.2.le
  have H := lower_bound_of_projected_family ha hpos hρ hF' hLip hx
    numeric_box_controls.1 numeric_box_controls.2 hy (hs hpos)
  convert H using 2
  unfold boxRadius
  ring

end KKM.QuarticFinslerThickness
