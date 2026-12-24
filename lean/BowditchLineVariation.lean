import BowditchFreeFoot
import BowditchFootImplicit

/-! Endpoint data for a normal variation with a moving minimizing foot. -/

open Filter Real Set
open scoped Topology ContDiff InnerProductSpace unitInterval

namespace KKM.BowditchFreeFoot

open BowditchVisual BowditchDistanceJets BowditchFinite BowditchTubeVolume InterpolationTreeClipping

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {X : Type*} [MetricSpace X] {g : Interpolation X}

/-- The first and second variations before taking curvature comparisons.
The fields are expressed in a parallel frame on the unit parameter interval
of the normal segment. -/
def FreeFootVariation (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : Interpolation X) (γ : ℝ → X) (hγ : Isometry γ) : Prop :=
  ∀ (a b : X) (t : ℝ), t ∈ Ioo (0:ℝ) 1 → 0 < lineRadius γ hγ (g.point a b t) →
    let r (s : ℝ) := lineRadius γ hγ (g.point a b s)
    ∃ (dr : ℝ → ℝ) (ddr dp : ℝ) (A : ℝ → E →L[ℝ] E) (j dj : ℝ → E),
      (∀ᶠ s in 𝓝 t, HasDerivAt r (dr s) s) ∧ HasDerivAt dr ddr t ∧
      HasDerivAt (fun s => projectionCoord γ hγ (g.point a b s)) dp t ∧
      (∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt j (dj s) (Icc (0:ℝ) 1) s) ∧
      (∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt dj (-(A s (j s))) (Icc (0:ℝ) 1) s) ∧
      (∀ s ∈ Icc (0:ℝ) 1, ⟪A s (j s),j s⟫_ℝ ≤ -(r t)^2*‖j s‖^2) ∧
      ⟪dj 0,j 0⟫_ℝ = 0 ∧ ‖j 0‖ = |dp| ∧
      ‖j 1‖^2 = dist a b^2-(dr t)^2 ∧ ⟪dj 1,j 1⟫_ℝ = r t*ddr

include E in
theorem lineComparison_of_freeFootVariation {γ : ℝ → X} {hγ : Isometry γ}
    (hvar : FreeFootVariation E g γ hγ) : LineComparison g γ hγ := by
  intro a b t ht hr
  obtain ⟨dr,ddr,dp,A,j,dj,hr',hr'',hp,hj,hdj,hsec,hzero,hinit,hfinal,hindex⟩ := hvar a b t ht hr
  let R := lineRadius γ hγ (g.point a b t)
  have hR : 0 < R := hr
  have H := free_foot_index_and_growth hzero hj hdj hsec
  rw [hfinal,hindex] at H
  have hI := H.1
  change (R*sinh R/cosh R)*(dist a b^2-(dr t)^2) ≤ R*ddr at hI
  have hI' : (sinh R/cosh R)*(dist a b^2-(dr t)^2) ≤ ddr := by
    apply (mul_le_mul_left hR).mp
    convert hI using 1
    ring
  rw [hinit] at H
  have hnorm : ‖j 1‖ ≤ dist a b := by
    apply (sq_le_sq₀ (norm_nonneg _) dist_nonneg).mp
    rw [hfinal]
    exact sub_le_self _ (sq_nonneg _)
  have hproj : |dp| ≤ dist a b/cosh R := by
    apply (le_div_iff₀ (cosh_pos R)).mpr
    rw [mul_comm]
    exact H.2.trans hnorm
  exact ⟨⟨dr,ddr,hr',hr'',hI'⟩,⟨dp,hp,hproj⟩⟩

open private line_dist from BowditchNegativeComparison

/-- Along a unit speed line the fixed-point squared-distance Hessian is at
least two, even when the foot and the point coincide. -/
theorem line_squared_second (hc : LowerSquareComparison g)
    {K : ℝ} (hjets : SquaredChordComparison g K) (γ : ℝ → X) (hγ : Isometry γ)
    (p : X) (s : ℝ) :
    let f (t : ℝ) := dist (γ t) p^2
    ∃ ddf : ℝ, HasDerivAt (deriv f) ddf s ∧ 2 ≤ ddf := by
  let a := γ (s-1)
  let b := γ (s+1)
  let F (t : ℝ) := dist (g.point a b t) p^2
  have hd : dist a b = 2 := by
    dsimp [a,b]
    rw [line_dist hγ,show s-1-(s+1) = -2 by ring]
    norm_num
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : g.point a b t = γ (s-1+2*t) := by
    refine interp_eq_of_distances hc (t := ⟨t,ht⟩) ?_ ?_
    · change dist (γ (s-1+2*t)) a = t*dist a b
      rw [hd,show a = γ (s-1) from rfl,line_dist hγ,
        show s-1+2*t-(s-1) = 2*t by ring,abs_of_nonneg (mul_nonneg zero_le_two ht.1)]
      ring
    · change dist (γ (s-1+2*t)) b = (1-t)*dist a b
      rw [hd,show b = γ (s+1) from rfl,line_dist hγ,
        show s-1+2*t-(s+1) = -(2*(1-t)) by ring,abs_neg,abs_of_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr ht.2))]
      ring
  obtain ⟨df,ddf,hf,hff,hlo,_⟩ := hjets a b p (1/2) (by norm_num)
  have hf : ∀ᶠ t in 𝓝 (1/2:ℝ), HasDerivAt F (df t) t := hf
  let u (t : ℝ) := (t-s+1)/2
  have hu (t : ℝ) : HasDerivAt u (1/2) t := by
    simpa only [u,sub_zero,add_zero] using (((hasDerivAt_id t).sub_const s).add_const 1).div_const 2
  have hus : u s = 1/2 := by simp [u]
  have H : ∀ᶠ t in 𝓝 s, HasDerivAt (fun z => dist (γ z) p^2) (df (u t)/2) t := by
    have hT := hu s
    have htend : Tendsto u (𝓝 s) (𝓝 (1/2:ℝ)) := hus ▸ hT.continuousAt
    filter_upwards [htend.eventually hf,htend.eventually (Ioo_mem_nhds
      (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1/2:ℝ) < 1))] with t ht hu'
    apply ((ht.comp t (hu t)).congr_deriv (by ring)).congr_of_eventuallyEq
    filter_upwards [(hu t).continuousAt (Ioo_mem_nhds hu'.1 hu'.2)] with z hz
    have hzc : u z ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hz
    simp only [Function.comp_apply,F,he _ hzc,show s-1+2*u z = z by dsimp [u]; ring]
  have HE : deriv (fun z => dist (γ z) p^2) =ᶠ[𝓝 s] fun t => df (u t)/2 :=
    H.mono fun _ ht => ht.deriv
  have hD : HasDerivAt df ddf (u s) := hus.symm ▸ hff
  have h := (((hD.comp s (hu s)).div_const 2).congr_deriv (by ring :
    ddf*(1/2)/2 = ddf/4)).congr_of_eventuallyEq HE
  rw [hd] at hlo
  exact ⟨ddf/4,h,by linarith only [hlo]⟩

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

/-- The implicit step with the actual nearest coordinate, given joint
regularity of the squared distance in the varying endpoint coordinates. -/
theorem contDiffAt_projection_of_joint_distance {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (hc : LowerSquareComparison g) {K : ℝ} (hjets : SquaredChordComparison g K)
    (γ : ℝ → X) (hγ : Isometry γ) (hπ : Continuous (projectionCoord γ hγ))
    {c : P → X} {p : P} (hcont : ContinuousAt c p)
    (hjoint : ∀ᶠ z in 𝓝 (p,projectionCoord γ hγ (c p)),
      ContDiffAt ℝ (n+1) (fun v : P × ℝ => dist (γ v.2) (c v.1)^2) z) :
    ContDiffAt ℝ n (fun x => projectionCoord γ hγ (c x)) p := by
  let proj : P → ℝ := fun x => projectionCoord γ hγ (c x)
  let F (v : P × ℝ) := dist (γ v.2) (c v.1)^2
  let D (v : P × ℝ) := fderiv ℝ F v (0,1)
  have hπc : ContinuousAt proj p := hπ.continuousAt.comp hcont
  have hD : ContDiffAt ℝ n D (p,proj p) :=
    (hjoint.self_of_nhds.fderiv_right le_rfl).clm_apply contDiffAt_const
  have he (z : P × ℝ) (hz : ContDiffAt ℝ (n+1) F z) :
      D z = deriv (fun s => dist (γ s) (c z.1)^2) z.2 := by
    have hF := (hz.differentiableAt (hn.trans le_self_add)).hasFDerivAt
    have hf : HasDerivAt (fun s : ℝ => (z.1,s)) (0,1) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    exact (hF.comp_hasDerivAt z.2 hf).deriv.symm
  have hz : ∀ᶠ z in 𝓝 p, D (z,proj z) = 0 := by
    have H := continuousAt_id.prodMk hπc
    filter_upwards [H.eventually hjoint] with z hz
    have hh := he _ hz
    dsimp only [id_eq,Prod.fst,Prod.snd] at hh
    rw [hh]
    apply IsLocalMin.deriv_eq_zero
    exact IsMinOn.isLocalMin (s := univ) (fun s _ =>
      pow_le_pow_left₀ dist_nonneg (projection_min γ hγ (c z) s) 2) (by simp)
  have hd := (hD.differentiableAt hn).hasFDerivAt
  apply contDiffAt_foot_of_critical_equation hn hπc hD hz hd
  have he' : (fun s : ℝ => D (p,s)) =ᶠ[𝓝 (proj p)]
      deriv (fun s => dist (γ s) (c p)^2) := by
    have H : ContinuousAt (fun s : ℝ => (p,s)) (proj p) := continuousAt_const.prodMk continuousAt_id
    filter_upwards [H.eventually hjoint] with s hs
    exact he _ hs
  obtain ⟨ddf,hddf,hpos⟩ := line_squared_second hc hjets γ hγ (c p) (proj p)
  have ha := (hddf.congr_of_eventuallyEq he').deriv
  have hf : HasDerivAt (fun s : ℝ => (p,s)) (0,1) (proj p) :=
    (hasDerivAt_const (proj p) p).prodMk (hasDerivAt_id (proj p))
  have hb := (hd.comp_hasDerivAt (proj p) hf).deriv
  change deriv (fun s => D (p,s)) (proj p) = _ at hb
  rw [← hb,ha]
  linarith only [hpos]

end
end KKM.BowditchFreeFoot
