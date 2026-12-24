import InterpolationTriangleComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Scalar comparison and endpoint indices for the radial Jacobi equation. -/

open Filter Metric Set Real
open scoped unitInterval InnerProductSpace Topology

namespace KKM.InterpolationTreeClipping

noncomputable section

private abbrev J := Icc (0 : ℝ) 1
private abbrev J₀ := Ioo (0 : ℝ) 1
private theorem zeroJ : (0 : ℝ) ∈ J := ⟨le_rfl, zero_le_one⟩
private theorem oneJ : (1 : ℝ) ∈ J := ⟨zero_le_one, le_rfl⟩

/-- Integrating a lower bound for the second derivative of the squared
distance gives the Euclidean vertex comparison. -/
theorem euclidean_vertex_of_second {f df ddf : ℝ → ℝ} (L : ℝ)
    (hc : ContinuousOn f J)
    (hd : ∀ s ∈ J₀, HasDerivAt f (df s) s)
    (hdd : ∀ s ∈ J₀, HasDerivAt df (ddf s) s)
    (hb : ∀ s ∈ J₀, 2*L^2 ≤ ddf s) (t : I) :
    f t ≤ (1-(t:ℝ))*f 0+(t:ℝ)*f 1-(1-(t:ℝ))*(t:ℝ)*L^2 := by
  let G (s : ℝ) := f s - L^2*s^2
  have hp (s : ℝ) : HasDerivAt (fun u : ℝ => L^2*u^2) (2*L^2*s) s := by
    convert ((hasDerivAt_id s).pow 2).const_mul (L^2) using 1
    simp [id]; ring
  have hG : ConvexOn ℝ J G := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
      (f' := fun s => df s-2*L^2*s) (f'' := fun s => ddf s-2*L^2)
      (hc.sub (continuous_const.mul (continuous_id.pow 2)).continuousOn)
    · rw [interior_Icc]
      exact fun s hs => ((hd s hs).sub (hp s)).hasDerivWithinAt
    · rw [interior_Icc]
      intro s hs
      simpa only [id_eq,mul_one] using
        ((hdd s hs).sub ((hasDerivAt_id s).const_mul (2*L^2))).hasDerivWithinAt
          (s := J₀)
    · rw [interior_Icc]
      exact fun s hs => sub_nonneg.mpr (hb s hs)
  have H := hG.2 zeroJ oneJ (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,G,zero_pow (by decide : (2:ℕ) ≠ 0),
    one_pow,sub_zero] at H
  nlinarith only [H]

/-- Comparison for the two point boundary problem, via the sign of the
Wronskian with the positive solution cosh. -/
private theorem nonnegative_of_second_le {f df ddf : ℝ → ℝ} {k : ℝ}
    (hc : ContinuousOn f J) (hd : ∀ s ∈ J₀, HasDerivAt f (df s) s)
    (hdd : ∀ s ∈ J₀, HasDerivAt df (ddf s) s)
    (hb : ∀ s ∈ J₀, ddf s ≤ k^2*f s) (h0 : 0 ≤ f 0) (h1 : 0 ≤ f 1) :
    ∀ t ∈ J, 0 ≤ f t := by
  let w (s : ℝ) := cosh (k*s)
  let dw (s : ℝ) := k*sinh (k*s)
  let W (s : ℝ) := df s*w s-f s*dw s
  have hw (s : ℝ) : 0 < w s := cosh_pos _
  have hw' (s : ℝ) : HasDerivAt w (dw s) s := by
    simpa only [w,dw,id_eq,one_mul,mul_one,mul_comm] using ((hasDerivAt_id s).const_mul k).cosh
  have hww (s : ℝ) : HasDerivAt dw (k^2*w s) s := by
    simpa [w,dw,id,pow_two,mul_assoc,mul_comm,mul_left_comm] using
      (((hasDerivAt_id s).const_mul k).sinh.const_mul k)
  have hW (s : ℝ) (hs : s ∈ J₀) : HasDerivAt W ((ddf s-k^2*f s)*w s) s := by
    convert ((hdd s hs).mul (hw' s)).sub ((hd s hs).mul (hww s)) using 1
    ring
  have hanti : AntitoneOn W J₀ := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo 0 1)
      (fun s hs => (hW s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hW s (interior_subset hs)).hasDerivWithinAt)
    exact fun s hs => mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hb s (interior_subset hs))) (hw s).le
  let Q (s : ℝ) := f s/w s
  have hQ : ContinuousOn Q J := hc.div (by unfold w; fun_prop) (fun s _ => (hw s).ne')
  have hQ' (s : ℝ) (hs : s ∈ J₀) : HasDerivAt Q (W s/(w s)^2) s :=
    (hd s hs).div (hw' s) (hw s).ne'
  intro t ht
  rcases ht.1.eq_or_lt with h | h0t
  · rwa [← h]
  rcases ht.2.eq_or_lt with h | ht1
  · rwa [h]
  refine le_of_not_gt (fun hneg => ?_)
  have hQt : Q t < 0 := div_neg_of_neg_of_pos hneg (hw t)
  have hQ0 : 0 ≤ Q 0 := div_nonneg h0 (hw 0).le
  have hQ1 : 0 ≤ Q 1 := div_nonneg h1 (hw 1).le
  obtain ⟨a,ha,ha'⟩ := exists_hasDerivAt_eq_slope Q (fun s => W s/(w s)^2) h0t
    (hQ.mono (Icc_subset_Icc_right ht.2)) (fun s hs => hQ' s ⟨hs.1,hs.2.trans ht1⟩)
  obtain ⟨b,hb,hb'⟩ := exists_hasDerivAt_eq_slope Q (fun s => W s/(w s)^2) ht1
    (hQ.mono (Icc_subset_Icc_left ht.1)) (fun s hs => hQ' s ⟨h0t.trans hs.1,hs.2⟩)
  rw [sub_zero] at ha'
  have hWa : W a < 0 := by
    have H := ha'.trans_lt (div_neg_of_neg_of_pos (sub_neg.mpr (hQt.trans_le hQ0)) h0t)
    simpa only [zero_mul] using (div_lt_iff₀ (sq_pos_of_pos (hw a))).mp H
  have hWb : 0 < W b := by
    have H := (div_pos (sub_pos.mpr (hQt.trans_le hQ1)) (sub_pos.mpr ht1)).trans_eq hb'.symm
    simpa only [zero_mul] using (lt_div_iff₀ (sq_pos_of_pos (hw b))).mp H
  exact (not_lt_of_ge
    (hanti ⟨ha.1,ha.2.trans ht1⟩ ⟨h0t.trans hb.1,hb.2⟩ (ha.2.trans hb.1).le))
    (hWa.trans hWb)

open private profileDerivative hasDerivAt_profile hasDerivAt_profileDerivative profile_endpoints
  from InterpolationTriangleComparison

/-- The upper cosh comparison from its scalar differential inequality. -/
theorem cosh_le_hyperbolic_profile_of_second {C dC ddC : ℝ → ℝ} {A B L : ℝ}
    (hL : 0 < L) (hc : ContinuousOn C J)
    (hd : ∀ s ∈ J₀, HasDerivAt C (dC s) s)
    (hdd : ∀ s ∈ J₀, HasDerivAt dC (ddC s) s)
    (hb : ∀ s ∈ J₀, L^2*C s ≤ ddC s)
    (h0 : C 0 = cosh A) (h1 : C 1 = cosh B) (t : I) :
    C t ≤ hyperbolicProfile A B L t := by
  have hp := profile_endpoints (a := A) (b := B) hL
  have hpcont : ContinuousOn (hyperbolicProfile A B L) J :=
    fun s _ => (hasDerivAt_profile A B L s).continuousAt.continuousWithinAt
  exact sub_nonneg.mp (nonnegative_of_second_le (hpcont.sub hc)
    (fun s hs => (hasDerivAt_profile A B L s).sub (hd s hs))
    (fun s hs => (hasDerivAt_profileDerivative A B L s).sub (hdd s hs))
    (fun s hs => by linarith only [hb s hs])
    (by rw [h0,hp.1,sub_self]) (by rw [h1,hp.2,sub_self]) t t.2)

/-- The hyperbolic vertex comparison in cosh coordinates. -/
theorem hyperbolic_profile_le_of_second {C dC ddC : ℝ → ℝ} {A B L : ℝ} (hL : 0 < L)
    (hc : ContinuousOn C J) (hd : ∀ s ∈ J₀, HasDerivAt C (dC s) s)
    (hdd : ∀ s ∈ J₀, HasDerivAt dC (ddC s) s)
    (hb : ∀ s ∈ J₀, ddC s ≤ L^2*C s)
    (h0 : C 0 = cosh A) (h1 : C 1 = cosh B) (t : I) :
    hyperbolicProfile A B L t ≤ C t := by
  have H : ∀ t ∈ J, 0 ≤ C t - hyperbolicProfile A B L t := by
    have hp := profile_endpoints (a := A) (b := B) hL
    exact nonnegative_of_second_le
      (hc.sub (fun s _ => (hasDerivAt_profile A B L s).continuousAt.continuousWithinAt))
      (fun s hs => (hd s hs).sub (hasDerivAt_profile A B L s))
      (fun s hs => (hdd s hs).sub (hasDerivAt_profileDerivative A B L s))
      (fun s hs => by linarith only [hb s hs])
      (by rw [h0,hp.1,sub_self]) (by rw [h1,hp.2,sub_self])
  exact sub_nonneg.mp (H t t.2)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The nonpositive curvature index bound, with zero initial endpoint. -/
theorem jacobi_endpoint_index_ge {a : ℝ → E →L[ℝ] E} {j dj : ℝ → E}
    (hj₀ : j 0 = 0)
    (hj : ∀ t ∈ J, HasDerivWithinAt j (dj t) J t)
    (hdj : ∀ t ∈ J, HasDerivWithinAt dj (-(a t (j t))) J t)
    (ha : ∀ t ∈ J, ∀ u, ⟪a t u,u⟫_ℝ ≤ 0) :
    ‖j 1‖^2 ≤ ⟪dj 1,j 1⟫_ℝ := by
  let u := j 1
  let G (t : ℝ) := ⟪dj t,j t⟫_ℝ - 2*⟪j t,u⟫_ℝ+t*‖u‖^2
  have h (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt G
      (⟪-(a t (j t)),j t⟫_ℝ+⟪dj t,dj t⟫_ℝ - 2*⟪dj t,u⟫_ℝ+‖u‖^2) J t := by
    have H := (((hdj t ht).inner ℝ (hj t ht)).sub
      (((hj t ht).inner ℝ (hasDerivWithinAt_const t J u)).const_mul 2)).add
        (((hasDerivAt_id t).mul_const (‖u‖^2)).hasDerivWithinAt (s := J))
    simpa only [G,inner_zero_right,zero_add,add_zero,id_eq,one_mul,add_comm] using H
  have hm : MonotoneOn G J := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t ht => (h t ht).continuousWithinAt) (fun t ht => (h t (interior_subset ht)).mono interior_subset)
    intro t ht
    have H := sq_nonneg ‖dj t-u‖
    rw [norm_sub_sq_real] at H
    rw [inner_neg_left,real_inner_self_eq_norm_sq]
    linarith only [H,ha t (interior_subset ht) (j t)]
  have H := hm zeroJ oneJ zero_le_one
  simp only [G,u,hj₀,inner_zero_left,inner_zero_right,mul_zero,zero_mul,sub_zero,add_zero,one_mul,
    real_inner_self_eq_norm_sq] at H
  linarith only [H]

/-- The trial field with the model's sinh profile gives the sharp upper
bound for the endpoint index. -/
theorem jacobi_endpoint_index_le_hyperbolic {c : ℝ} (hc : 0 < c)
    {a : ℝ → E →L[ℝ] E} {j dj : ℝ → E} (hj₀ : j 0 = 0)
    (hj : ∀ t ∈ J, HasDerivWithinAt j (dj t) J t)
    (hdj : ∀ t ∈ J, HasDerivWithinAt dj (-(a t (j t))) J t)
    (hs : ∀ t ∈ J, ∀ u v, ⟪a t u,v⟫_ℝ = ⟪u,a t v⟫_ℝ)
    (ha : ∀ t ∈ J, ∀ u, -c^2*‖u‖^2 ≤ ⟪a t u,u⟫_ℝ ∧ ⟪a t u,u⟫_ℝ ≤ 0) :
    ⟪dj 1,j 1⟫_ℝ ≤ (c*cosh c/sinh c)*‖j 1‖^2 := by
  let u := j 1
  let w (t : ℝ) := sinh (c*t)/sinh c
  let dw (t : ℝ) := c*cosh (c*t)/sinh c
  let z (t : ℝ) := w t • u
  let dz (t : ℝ) := dw t • u
  let f (t : ℝ) := ⟪dj t,(2:ℝ) • z t-j t⟫_ℝ
  let df (t : ℝ) := ⟪-(a t (j t)),(2:ℝ) • z t-j t⟫_ℝ+⟪dj t,(2:ℝ) • dz t-dj t⟫_ℝ
  let F (t : ℝ) := w t*dw t*‖u‖^2-f t
  have hw (t : ℝ) : HasDerivAt w (dw t) t := by
    simpa [w,dw,id,mul_comm] using (((hasDerivAt_id t).const_mul c).sinh.div_const (sinh c))
  have hdw (t : ℝ) : HasDerivAt dw (c^2*w t) t := by
    convert ((((hasDerivAt_id t).const_mul c).cosh.const_mul c).div_const (sinh c)) using 1
    simp only [w,id_eq,one_mul,div_mul_eq_mul_div]
    ring
  have hF (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt F
      ((‖dz t‖^2+c^2*‖z t‖^2)-df t) J t := by
    have hz := ((hw t).smul_const u).hasDerivWithinAt (s := J)
    have hfd := (hdj t ht).inner ℝ ((hz.const_smul 2).sub (hj t ht))
    have hg := ((((hw t).mul (hdw t)).mul_const (‖u‖^2)).hasDerivWithinAt (s := J)).sub hfd
    have H : HasDerivWithinAt F ((dw t*dw t+w t*(c^2*w t))*‖u‖^2-df t) J t := by
      simpa only [F,f,df,z,dz,two_nsmul,two_smul,add_comm] using hg
    convert H using 1
    simp only [z,dz,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  have hn (t : ℝ) (ht : t ∈ J) : df t ≤ ‖dz t‖^2+c^2*‖z t‖^2 := by
    have h₁ := (ha t ht (z t-j t)).2
    have h₂ := (ha t ht (z t)).1
    have h₃ := sq_nonneg ‖dj t-dz t‖
    rw [norm_sub_sq_real] at h₃
    simp only [map_sub,inner_sub_left,inner_sub_right] at h₁
    rw [hs t ht (z t) (j t), ← real_inner_comm (z t) (a t (j t))] at h₁
    simp only [df,inner_neg_left,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    linear_combination h₁+h₂+h₃
  have hm : MonotoneOn F J := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t ht => (hF t ht).continuousWithinAt)
      (fun t ht => (hF t (interior_subset ht)).mono interior_subset)
    exact fun t ht => sub_nonneg.mpr (hn t (interior_subset ht))
  have hsinh : sinh c ≠ 0 := (sinh_pos_iff.mpr hc).ne'
  have H := hm zeroJ oneJ zero_le_one
  have h₀ : F 0 = 0 := by
    simp [F,w,f,z,hj₀]
  have h₁ : F 1 = c*cosh c/sinh c*‖j 1‖^2-⟪dj 1,j 1⟫_ℝ := by
    simp [F,w,dw,f,z,u,hsinh,two_smul]
  rw [h₀,h₁] at H
  exact sub_nonneg.mp H

open private modelAcosh_nonneg modelAcosh_mono modelAcosh_cosh profile_bounds from InterpolationTriangleComparison

/-- The nonflat vertex inequality follows from the differential comparison
for cosh of the distance. -/
theorem hyperbolic_vertex_of_second {r dC ddC : ℝ → ℝ} {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L)
    (hc : ContinuousOn r J) (hr : ∀ s ∈ J, 0 ≤ r s)
    (htri₁ : r 0 ≤ r 1+L) (htri₂ : L ≤ r 0+r 1)
    (hd : ∀ s ∈ J₀, HasDerivAt (fun t => cosh (κ*r t)) (dC s) s)
    (hdd : ∀ s ∈ J₀, HasDerivAt dC (ddC s) s)
    (hb : ∀ s ∈ J₀, ddC s ≤ (κ*L)^2*cosh (κ*r s)) (t : I) :
    hyperbolicModelSq (κ^2) (r 0) (r 1) L t ≤ r t ^ 2 := by
  let A := κ*r 0
  let B := κ*r 1
  let l := κ*L
  have ha : 0 ≤ A := mul_nonneg hκ.le (hr 0 zeroJ)
  have hB : 0 ≤ B := mul_nonneg hκ.le (hr 1 oneJ)
  have hl : 0 < l := mul_pos hκ hL
  have h₁ : A ≤ B+l := by dsimp [A,B,l]; rw [← mul_add]; gcongr
  have h₂ : l ≤ A+B := by dsimp [A,B,l]; rw [← mul_add]; gcongr
  have hp := (profile_bounds ha hB hl (le_max_left A B) (le_max_right A B) h₁ h₂ t.2).1
  have H := hyperbolic_profile_le_of_second hl ((continuous_cosh.comp_continuousOn
    (continuousOn_const.mul hc))) hd hdd hb rfl rfl t
  have hm := modelAcosh_mono hp H
  change modelAcosh (hyperbolicProfile A B l t) ≤ modelAcosh (cosh (κ*r t)) at hm
  rw [modelAcosh_cosh (mul_nonneg hκ.le (hr t t.2))] at hm
  have hdiv : modelAcosh (hyperbolicProfile A B l t)/κ ≤ r t :=
    (div_le_iff₀ hκ).mpr (by simpa only [mul_comm] using hm)
  unfold hyperbolicModelSq
  rw [sqrt_sq hκ.le,← div_pow]
  exact pow_le_pow_left₀ (div_nonneg (modelAcosh_nonneg _) hκ.le) hdiv 2

/-- A twice differentiable radius with the two radial index inequalities
has the two distance profiles used in vertex comparison. -/
theorem comparisons_of_radius_second {r dr ddr : ℝ → ℝ} {κ L : ℝ} (hκ : 0 < κ)
    (hc : ContinuousOn r J)
    (hd : ∀ s ∈ J₀, HasDerivAt r (dr s) s)
    (hdd : ∀ s ∈ J₀, HasDerivAt dr (ddr s) s)
    (hb₀ : ∀ s ∈ J₀, 2*L^2 ≤ 2*((dr s)^2+r s*ddr s))
    (hb₁ : ∀ s ∈ J₀, κ^2*cosh (κ*r s)*(dr s)^2+κ*sinh (κ*r s)*ddr s ≤
      (κ*L)^2*cosh (κ*r s)) (t : I) (hr : ∀ s ∈ J, 0 ≤ r s)
    (htri₁ : r 0 ≤ r 1+L) (htri₂ : L ≤ r 0+r 1) :
    r t ^ 2 ≤ euclideanModelSq (r 0) (r 1) L t ∧
      (0 < L → hyperbolicModelSq (κ^2) (r 0) (r 1) L t ≤ r t ^ 2) := by
  constructor
  · exact euclidean_vertex_of_second L (hc.pow 2)
      (fun s hs => by simpa [pow_one] using (hd s hs).pow 2)
      (fun s hs => by convert (((hd s hs).mul (hdd s hs)).const_mul 2) using 1
                      <;> ring)
      hb₀ t
  · intro hL
    have H (s : ℝ) (hs : s ∈ J₀) : HasDerivAt (fun u => cosh (κ*r u))
        (κ*sinh (κ*r s)*dr s) s := by
      convert ((hd s hs).const_mul κ).cosh using 1
      ring
    have H₂ (s : ℝ) (hs : s ∈ J₀) : HasDerivAt (fun u => κ*sinh (κ*r u)*dr u)
        (κ^2*cosh (κ*r s)*(dr s)^2+κ*sinh (κ*r s)*ddr s) s := by
      convert ((((hd s hs).const_mul κ).sinh.const_mul κ).mul (hdd s hs)) using 1
      ring
    exact hyperbolic_vertex_of_second hκ hL hc hr htri₁ htri₂ H H₂ hb₁ t

/-- When the vertex lies on the side, absolute value accounts for the
nonsmooth radius. Its square and its cosh still have exact model profiles. -/
theorem comparisons_of_vertex_on_segment {t₀ : I} {L κ : ℝ} (hL : 0 ≤ L) (hκ : 0 < κ)
    (t : I) :
    (|(t:ℝ)-t₀| *L)^2 ≤ euclideanModelSq (|(0:ℝ)-t₀| *L) (|1-(t₀:ℝ)| *L) L t ∧
      (0 < L → hyperbolicModelSq (κ^2) (|(0:ℝ)-t₀| *L) (|1-(t₀:ℝ)| *L) L t ≤
        (|(t:ℝ)-t₀| *L)^2) := by
  constructor
  · unfold euclideanModelSq
    simp only [mul_pow,sq_abs]
    ring_nf
    exact le_rfl
  · intro hL'
    let r (s : ℝ) := |s-(t₀:ℝ)| *L
    let l := κ*L
    have hC : (fun s => cosh (κ*r s)) = fun s => cosh (l*(s-(t₀:ℝ))) := by
      funext s
      rw [show κ*r s = |l*(s-(t₀:ℝ))| by
        simp only [r,l,abs_mul,abs_of_nonneg (mul_nonneg hκ.le hL)]
        ring]
      exact cosh_abs _
    have hd (s : ℝ) (_ : s ∈ J₀) : HasDerivAt (fun u => cosh (κ*r u))
        (l*sinh (l*(s-(t₀:ℝ)))) s := by
      rw [hC]
      simpa only [id_eq,mul_one,one_mul,mul_comm] using
        (((hasDerivAt_id s).sub_const (t₀:ℝ)).const_mul l).cosh
    have hdd (s : ℝ) (_ : s ∈ J₀) : HasDerivAt (fun u => l*sinh (l*(u-(t₀:ℝ))))
        (l^2*cosh (κ*r s)) s := by
      rw [congrFun hC s]
      convert ((((hasDerivAt_id s).sub_const (t₀:ℝ)).const_mul l).sinh.const_mul l) using 1
      simp only [id_eq,mul_one,one_mul]
      ring
    apply hyperbolic_vertex_of_second hκ hL' (r := r)
      (((continuous_id.sub continuous_const).abs.mul continuous_const).continuousOn)
      (fun s _ => mul_nonneg (abs_nonneg _) hL) ?_ ?_ hd hdd (fun _ _ => le_rfl) t
    · have h₀ : |0-(t₀:ℝ)| = (t₀:ℝ) := by rw [zero_sub,abs_neg,abs_of_nonneg t₀.2.1]
      have h₁ : |1-(t₀:ℝ)| = 1-(t₀:ℝ) := abs_of_nonneg (sub_nonneg.mpr t₀.2.2)
      dsimp only [r]
      rw [h₀,h₁]
      nlinarith only [mul_le_mul_of_nonneg_right t₀.2.2 hL]
    · have h₀ : |0-(t₀:ℝ)| = (t₀:ℝ) := by rw [zero_sub,abs_neg,abs_of_nonneg t₀.2.1]
      have h₁ : |1-(t₀:ℝ)| = 1-(t₀:ℝ) := abs_of_nonneg (sub_nonneg.mpr t₀.2.2)
      dsimp only [r]
      rw [h₀,h₁,← add_mul]
      simp

/-- Square completion against the sinh trial field gives the endpoint
index lower bound under a negative curvature upper bound. -/
theorem jacobi_endpoint_index_ge_hyperbolic {c : ℝ} (hc : 0 < c)
    {a : ℝ → E →L[ℝ] E} {j dj : ℝ → E} (hj₀ : j 0 = 0)
    (hj : ∀ t ∈ J, HasDerivWithinAt j (dj t) J t)
    (hdj : ∀ t ∈ J, HasDerivWithinAt dj (-(a t (j t))) J t)
    (ha : ∀ t ∈ J, ⟪a t (j t),j t⟫_ℝ ≤ -c^2*‖j t‖^2) :
    (c*cosh c/sinh c)*‖j 1‖^2 ≤ ⟪dj 1,j 1⟫_ℝ := by
  let u := j 1
  let w (t : ℝ) := sinh (c*t)/sinh c
  let dw (t : ℝ) := c*cosh (c*t)/sinh c
  let z (t : ℝ) := w t • u
  let dz (t : ℝ) := dw t • u
  let F (t : ℝ) := ⟪dj t,j t⟫_ℝ - 2*⟪j t,dz t⟫_ℝ + ⟪z t,dz t⟫_ℝ
  have hw (t : ℝ) : HasDerivAt w (dw t) t := by
    simpa [w,dw,id,mul_comm] using (((hasDerivAt_id t).const_mul c).sinh.div_const (sinh c))
  have hdw (t : ℝ) : HasDerivAt dw (c^2*w t) t := by
    convert ((((hasDerivAt_id t).const_mul c).cosh.const_mul c).div_const (sinh c)) using 1
    simp only [w,id_eq,one_mul,div_mul_eq_mul_div]
    ring
  have hF (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt F
      (‖dj t-dz t‖^2 + c^2*‖j t-z t‖^2 -
        (⟪a t (j t),j t⟫_ℝ+c^2*‖j t‖^2)) J t := by
    have hz := ((hw t).smul_const u).hasDerivWithinAt (s := J)
    have hdz := ((hdw t).smul_const u).hasDerivWithinAt (s := J)
    rw [mul_smul] at hdz
    convert (((hdj t ht).inner ℝ (hj t ht)).sub
      (((hj t ht).inner ℝ hdz).const_mul 2)).add (hz.inner ℝ hdz) using 1
    simp only [norm_sub_sq_real,inner_neg_left,real_inner_self_eq_norm_sq,
      real_inner_smul_right,z,dz]
    ring
  have hm : MonotoneOn F J := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t ht => (hF t ht).continuousWithinAt)
      (fun t ht => (hF t (interior_subset ht)).mono interior_subset)
    intro t ht
    have h := ha t (interior_subset ht)
    have hn := add_nonneg (sq_nonneg ‖dj t-dz t‖) (mul_nonneg (sq_nonneg c) (sq_nonneg ‖j t-z t‖))
    linarith only [h, hn]
  have hsinh : sinh c ≠ 0 := (sinh_pos_iff.mpr hc).ne'
  have H := hm zeroJ oneJ zero_le_one
  have h₀ : F 0 = 0 := by simp [F,z,w,hj₀]
  have h₁ : F 1 = ⟪dj 1,j 1⟫_ℝ-(c*cosh c/sinh c)*‖j 1‖^2 := by
    simp [F,z,dz,w,dw,u,hsinh,real_inner_smul_right,real_inner_self_eq_norm_sq]
    ring
  rw [h₀,h₁] at H
  exact sub_nonneg.mp H

/-- Separate the radial linear component before applying the hyperbolic
trial bound to the transverse field. -/
theorem jacobi_endpoint_index_split {c : ℝ} (hc : 0 < c)
    {a : ℝ → E →L[ℝ] E} {j dj : ℝ → E} {e : E}
    (he : ‖e‖ = 1) (hker : ∀ t ∈ J, a t e = 0)
    (hj₀ : j 0 = 0) (hj : ∀ t ∈ J, HasDerivWithinAt j (dj t) J t)
    (hdj : ∀ t ∈ J, HasDerivWithinAt dj (-(a t (j t))) J t)
    (hs : ∀ t ∈ J, ∀ v w, ⟪a t v,w⟫_ℝ = ⟪v,a t w⟫_ℝ)
    (ha : ∀ t ∈ J, ∀ v, -c^2*‖v‖^2 ≤ ⟪a t v,v⟫_ℝ ∧ ⟪a t v,v⟫_ℝ ≤ 0) :
    let b := ⟪j 1,e⟫_ℝ
    ‖j 1‖^2 ≤ ⟪dj 1,j 1⟫_ℝ ∧
      ⟪dj 1,j 1⟫_ℝ ≤ b^2 + (c*cosh c/sinh c)*(‖j 1‖^2-b^2) := by
  let b := ⟪j 1,e⟫_ℝ
  let u := ⟪dj 0,e⟫_ℝ
  have hc' (t : ℝ) (ht : t ∈ J) :
      HasDerivWithinAt (fun s => ⟪dj s,e⟫_ℝ) 0 J t := by
    simpa only [inner_zero_right,zero_add,inner_neg_left,hs t ht (j t) e,hker t ht,neg_zero]
      using (hdj t ht).inner ℝ (hasDerivWithinAt_const t J e)
  have heq_of_zero {F : ℝ → ℝ} (h : ∀ t ∈ J, HasDerivWithinAt F 0 J t) {t : ℝ} (ht : t ∈ J) :
      F t = F 0 := by
    have H := norm_image_sub_le_of_norm_deriv_le_segment' h (fun _ _ => le_rfl) t ht
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [norm_zero,zero_mul] using H))
  have hu (t : ℝ) (ht : t ∈ J) : ⟪dj t,e⟫_ℝ = u := heq_of_zero hc' ht
  have hf (t : ℝ) (ht : t ∈ J) :
      HasDerivWithinAt (fun s => ⟪j s,e⟫_ℝ-s*u) 0 J t := by
    have H := ((hj t ht).inner ℝ (hasDerivWithinAt_const t J e)).sub
      (((hasDerivAt_id t).mul_const u).hasDerivWithinAt (s := J))
    simpa only [inner_zero_right,zero_add,add_zero,id_eq,one_mul,hu t ht,sub_self] using H
  have hbu : b = u := by
    simpa only [b,hj₀,inner_zero_left,zero_mul,sub_zero,one_mul,sub_eq_zero] using heq_of_zero hf oneJ
  let z (t : ℝ) := j t-(t*b) • e
  let dz (t : ℝ) := dj t-b • e
  have hz0 : z 0 = 0 := by simp [z,hj₀]
  have hz (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt z (dz t) J t := by
    simpa only [z,dz,id_eq,one_mul] using (hj t ht).sub
      ((((hasDerivAt_id t).mul_const b).smul_const e).hasDerivWithinAt (s := J))
  have hdz (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt dz (-(a t (z t))) J t := by
    simpa only [z,dz,map_sub,map_smul,hker t ht,smul_zero,sub_zero] using
      (hdj t ht).sub (hasDerivWithinAt_const t J (b • e))
  have H := jacobi_endpoint_index_le_hyperbolic hc hz0 hz hdz hs ha
  have hee : ⟪e,e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,he]; norm_num
  have hi : ⟪dz 1,z 1⟫_ℝ = ⟪dj 1,j 1⟫_ℝ-b^2 := by
    simp only [dz,z,one_mul,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      hee,mul_one,hu 1 oneJ,← hbu,real_inner_comm e (j 1)]
    rw [show ⟪e,j 1⟫_ℝ = b from real_inner_comm _ _]
    ring
  have hh : ‖z 1‖^2 = ‖j 1‖^2-b^2 := by
    simp only [z,one_mul,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,he,one_pow,mul_one,
      sq_abs,real_inner_smul_right]
    rw [← show b = ⟪j 1,e⟫_ℝ from rfl]
    ring
  rw [hi,hh] at H
  exact ⟨jacobi_endpoint_index_ge hj₀ hj hdj (fun t ht v => (ha t ht v).2),by linarith only [H]⟩

/-- Separate the radial linear component before applying the hyperbolic lower
index bound to the transverse field. -/
theorem jacobi_endpoint_index_split_lower {c : ℝ} (hc : 0 < c)
    {a : ℝ → E →L[ℝ] E} {j dj : ℝ → E} {e : E}
    (he : ‖e‖ = 1) (hker : ∀ t ∈ J, a t e = 0)
    (hj₀ : j 0 = 0) (hj : ∀ t ∈ J, HasDerivWithinAt j (dj t) J t)
    (hdj : ∀ t ∈ J, HasDerivWithinAt dj (-(a t (j t))) J t)
    (hs : ∀ t ∈ J, ∀ v w, ⟪a t v,w⟫_ℝ = ⟪v,a t w⟫_ℝ)
    (ha : ∀ t ∈ J, ∀ v, ⟪v,e⟫_ℝ = 0 → ⟪a t v,v⟫_ℝ ≤ -c^2*‖v‖^2) :
    let b := ⟪j 1,e⟫_ℝ
    b^2 + (c*cosh c/sinh c)*(‖j 1‖^2-b^2) ≤ ⟪dj 1,j 1⟫_ℝ := by
  let b := ⟪j 1,e⟫_ℝ
  let u := ⟪dj 0,e⟫_ℝ
  have hc' (t : ℝ) (ht : t ∈ J) :
      HasDerivWithinAt (fun s => ⟪dj s,e⟫_ℝ) 0 J t := by
    simpa only [inner_zero_right,zero_add,inner_neg_left,hs t ht (j t) e,hker t ht,neg_zero]
      using (hdj t ht).inner ℝ (hasDerivWithinAt_const t J e)
  have heq_of_zero {F : ℝ → ℝ} (h : ∀ t ∈ J, HasDerivWithinAt F 0 J t) {t : ℝ} (ht : t ∈ J) :
      F t = F 0 := by
    have H := norm_image_sub_le_of_norm_deriv_le_segment' h (fun _ _ => le_rfl) t ht
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [norm_zero,zero_mul] using H))
  have hu (t : ℝ) (ht : t ∈ J) : ⟪dj t,e⟫_ℝ = u := heq_of_zero hc' ht
  have hf (t : ℝ) (ht : t ∈ J) :
      HasDerivWithinAt (fun s => ⟪j s,e⟫_ℝ-s*u) 0 J t := by
    have H := ((hj t ht).inner ℝ (hasDerivWithinAt_const t J e)).sub
      (((hasDerivAt_id t).mul_const u).hasDerivWithinAt (s := J))
    simpa only [inner_zero_right,zero_add,add_zero,id_eq,one_mul,hu t ht,sub_self] using H
  have hbu : b = u := by
    simpa only [b,hj₀,inner_zero_left,zero_mul,sub_zero,one_mul,sub_eq_zero] using heq_of_zero hf oneJ
  let z (t : ℝ) := j t-(t*b) • e
  let dz (t : ℝ) := dj t-b • e
  have hz0 : z 0 = 0 := by simp [z,hj₀]
  have hz (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt z (dz t) J t := by
    simpa only [z,dz,id_eq,one_mul] using (hj t ht).sub
      ((((hasDerivAt_id t).mul_const b).smul_const e).hasDerivWithinAt (s := J))
  have hdz (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt dz (-(a t (z t))) J t := by
    simpa only [z,dz,map_sub,map_smul,hker t ht,smul_zero,sub_zero] using
      (hdj t ht).sub (hasDerivWithinAt_const t J (b • e))
  have hee : ⟪e,e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,he]; norm_num
  have hi : ⟪dz 1,z 1⟫_ℝ = ⟪dj 1,j 1⟫_ℝ-b^2 := by
    simp only [dz,z,one_mul,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      hee,mul_one,hu 1 oneJ,← hbu,real_inner_comm e (j 1)]
    rw [show ⟪e,j 1⟫_ℝ = b from real_inner_comm _ _]
    ring
  have hh : ‖z 1‖^2 = ‖j 1‖^2-b^2 := by
    simp only [z,one_mul,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,he,one_pow,mul_one,
      sq_abs,real_inner_smul_right]
    rw [← show b = ⟪j 1,e⟫_ℝ from rfl]
    ring
  have horth (t : ℝ) (ht : t ∈ J) : ⟪z t,e⟫_ℝ = 0 := by
    have hf' := heq_of_zero hf ht
    simp only [hj₀,inner_zero_left,zero_mul,sub_zero] at hf'
    simp only [z,inner_sub_left,real_inner_smul_left,hee,mul_one,hbu]
    exact hf'
  have H := jacobi_endpoint_index_ge_hyperbolic hc hz0 hz hdz
    (fun t ht => ha t ht (z t) (horth t ht))
  rw [hi,hh] at H
  linarith only [H]

end
end KKM.InterpolationTreeClipping
