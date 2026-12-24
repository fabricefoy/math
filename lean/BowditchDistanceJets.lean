import BowditchFinite

/-! Distance derivatives along chords of a pinched normal atlas. -/

open Filter Metric Set Real
open scoped Topology ContDiff InnerProductSpace unitInterval

namespace KKM.BowditchDistanceJets

open GaussLemma ParallelJacobi CovariantJacobi CoordinateCurvature RadialJacobiIsometry
  ShortGeodesicChart JacobiChartChange InterpolationRauch InterpolationTreeClipping
  BowditchVisual BowditchNormalNegative

noncomputable section

variable {X : Type*} [MetricSpace X]

/-- Lower bound for the transverse Hessian of distance along the selected chords. -/
def RadialChordComparison (g : Interpolation X) : Prop :=
  ∀ (x y b : X) (t : ℝ), t ∈ Ioo (0:ℝ) 1 → 0 < dist (g.point x y t) b →
    ∃ dr : ℝ → ℝ, ∃ ddr : ℝ,
      (∀ᶠ s in 𝓝 t, HasDerivAt (fun u => dist (g.point x y u) b) (dr s) s) ∧
      HasDerivAt dr ddr t ∧ dist x y ^ 2-(dr t)^2 ≤ ddr

/-- Upper and lower bounds for twice the endpoint index, which is the
second derivative of the squared distance along a chord. -/
def SquaredChordComparison (g : Interpolation X) (K : ℝ) : Prop :=
  ∀ (x y b : X) (t : ℝ), t ∈ Ioo (0:ℝ) 1 →
    ∃ df : ℝ → ℝ, ∃ ddf : ℝ,
      (∀ᶠ s in 𝓝 t, HasDerivAt (fun u => dist (g.point x y u) b ^ 2) (df s) s) ∧
      HasDerivAt df ddf t ∧ 2*dist x y ^ 2 ≤ ddf ∧
      ddf ≤ 2*(1+K*dist (g.point x y t) b ^ 2/3)*dist x y ^ 2

open ManifoldLength CartanHadamardNormalAtlas
open private normal_ray_speed_sq from HadamardAtlasComparison

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (A : MetricAtlas ι E X)

private abbrev J := Icc (0:ℝ) 1

theorem normal_atlas_distance_jets (i : X → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hcenter : ∀ p, (A.chart (i p)).symm 0 = p) (hneg : NormalAtlasAtMostNegOne A i)
    (hzero : NormalAtlasNonpositive A i) {K : ℝ} (hK : 0 ≤ K)
    (hpinch : SectionalBoundsOn A i univ K) :
    let g := interpolation_of_global_normal_atlas A i hi hcenter hzero
    RadialChordComparison g ∧ SquaredChordComparison g K := by
  let g := interpolation_of_global_normal_atlas A i hi hcenter hzero
  have jets (x y b : X) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    (∃ df : ℝ → ℝ, ∃ ddf : ℝ,
      (∀ᶠ s in 𝓝 t, HasDerivAt (fun u => dist (g.point x y u) b ^ 2) (df s) s) ∧
      HasDerivAt df ddf t ∧ 2*dist x y ^ 2 ≤ ddf ∧
        ddf ≤ 2*(1+K*dist (g.point x y t) b ^ 2/3)*dist x y ^ 2)
    ∧ (0 < dist (g.point x y t) b →
       ∃ dr : ℝ → ℝ, ∃ ddr : ℝ,
         (∀ᶠ s in 𝓝 t, HasDerivAt (fun u => dist (g.point x y u) b) (dr s) s) ∧
         HasDerivAt dr ddr t ∧ dist x y ^ 2-(dr t)^2 ≤ ddr) := by
    let c := A.chart (i x)
    let e := A.chart (i b)
    let m := A.metric (i b)
    let F : E → E := e ∘ c.symm
    let u := c y
    let γ := fun s : ℝ => c.symm (s • u)
    let ph := fun s : ℝ => phaseChange F (normalRay u s)
    let q := fun s : ℝ => (ph s).1
    let v := fun s : ℝ => (ph s).2
    have hdom : m.domain = univ := (A.domain (i b)).trans (hi b).target
    have hq (s : ℝ) (_ : s ∈ J) : q s = e (γ s) := rfl
    have hlen (s : ℝ) (hs : s ∈ J) : ‖q s‖ = dist (γ s) b := by
      rw [hq s hs]
      simpa only [hcenter,dist_comm b (γ s)] using (hi b).radialDistance (γ s)
    have hspeed (s : ℝ) : m.g (q s) (v s) (v s) = dist x y^2 := by
      have hh := A.overlap (i x) (i b) (s • u) (by simp [(hi x).target])
        (by simp [(hi b).source]) u u
      change m.g (q s) (v s) (v s) = (A.metric (i x)).g (s • u) u u at hh
      rw [hh]
      have hn : ‖u‖ = dist x y := by simpa only [hcenter] using (hi x).radialDistance y
      rw [← hn]
      exact normal_ray_speed_sq A (hi x) u s
    have hphase (s : ℝ) :
        HasDerivAt ph (v s,-m.Γ (q s) (v s) (v s)) s := by
      let z := normalRay u s
      have hz : ContDiffAt ℝ 2 F z.1 :=
        A.smooth (i x) (i b) z.1 (by simp [(hi x).target]) (by simp [(hi b).source])
      have hd : HasDerivAt (normalRay u) (u,0) s := by
        simpa only [normalRay,id_eq,one_smul] using
          (((hasDerivAt_id s).smul_const u).prodMk (hasDerivAt_const s u))
      have hj := (phaseChange_differentiableAt hz).hasFDerivAt.comp_hasDerivAt s hd
      have hv := covariant_phase_overlap A (i := i x) (j := i b) (z := z)
        (by simp [(hi x).target]) (by simp [(hi b).source]) (u,0)
      have h₁ := congrArg Prod.fst hv
      have h₂ := congrArg Prod.snd hv
      change (fderiv ℝ (phaseChange F) z (u,0)).1 = v s at h₁
      change (fderiv ℝ (phaseChange F) z (u,0)).2+
        m.Γ (q s) (v s) (fderiv ℝ (phaseChange F) z (u,0)).1 =
        fderiv ℝ F z.1 (0+(A.metric (i x)).Γ z.1 z.2 u) at h₂
      change _ = fderiv ℝ F z.1 (0+(A.metric (i x)).Γ (s • u) u u) at h₂
      rw [h₁,(hi x).radial s u,add_zero,map_zero] at h₂
      have he : fderiv ℝ (phaseChange F) z (u,0) = (v s,-m.Γ (q s) (v s) (v s)) :=
        Prod.ext h₁ (eq_neg_of_add_eq_zero_left h₂)
      exact hj.congr_deriv he
    have hq' (s : ℝ) : HasDerivAt q (v s) s :=
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt s (hphase s)
    have hv' (s : ℝ) : HasDerivAt v (-m.Γ (q s) (v s) (v s)) s :=
      (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt s (hphase s)
    let df := fun s : ℝ => 2*m.g (q s) (q s) (v s)
    let ddf := fun s : ℝ => 2*m.g (q s) (v s+m.Γ (q s) (q s) (v s)) (v s)
    have hdf (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
        HasDerivAt (fun s => dist (γ s) b^2) (df s) s := by
      have h := (hq' s).norm_sq
      change HasDerivAt (fun t => ‖q t‖^2) (2*⟪q s,v s⟫_ℝ) s at h
      rw [← normal_gauss m hdom (hi b).metricZero (hi b).radial] at h
      apply h.congr_of_eventuallyEq
      filter_upwards [Icc_mem_nhds hs.1 hs.2] with z hz
      exact congrArg (·^2) ((hlen z hz).symm)
    have hddf (s : ℝ) : HasDerivAt df (ddf s) s := by
      have h := m.pairing_deriv (hq' s).hasDerivWithinAt (by simp [hdom])
        (hq' s).hasDerivWithinAt (hv' s).hasDerivWithinAt (S := univ)
      rw [hasDerivWithinAt_univ] at h
      have ht := m.torsion_free (q s) (by simp [hdom]) (v s) (q s)
      change m.Γ (q s) (v s) (q s) = _ at ht
      simpa only [df,ddf,q,v,ht,neg_add_cancel,map_zero,ContinuousLinearMap.zero_apply,add_zero]
        using h.const_mul 2


    have hcontγ : Continuous γ := by
      have hc : Continuous c.symm := by
        apply continuous_iff_continuousAt.mpr
        intro q
        exact (c.continuousOn_symm q (by simp [c,(hi x).target])).continuousAt
          (by simp [c,(hi x).target])
      exact hc.comp (continuous_id.smul continuous_const)

    let r (s : ℝ) := dist (γ s) b
    have hrt : ‖q t‖ = r t := hlen t (Ioo_subset_Icc_self ht)
    have hev : ∀ᶠ s in 𝓝 t, s ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhds ht.1 ht.2
    have hdf' : ∀ᶠ s in 𝓝 t, HasDerivAt (fun u => r u^2) (df s) s :=
      hev.mono hdf
    constructor
    · have hlow := normal_metric_hessian_ge m hdom (hi b).smoothSymbols (hi b).metricZero
        (hi b).radial (q t) (v t) (fun s _ z => hzero b (s • q t) (q t) z)
      have hhigh := normal_metric_hessian_le m hdom (hi b).smoothMetric (hi b).smoothSymbols
        (hi b).metricZero (hi b).radial hK (q t) (v t)
        (fun s _ z => hpinch b (mem_univ b) (s • q t) (mem_univ _) (q t) z)
      rw [hspeed] at hlow
      rw [hspeed,hrt] at hhigh
      exact ⟨df,ddf t,hdf',hddf t,by dsimp [ddf]; linarith only [hlow],
        by change ddf t ≤ 2*(1+K*r t^2/3)*dist x y^2; dsimp [ddf]; linarith only [hhigh]⟩
    · intro hp
      change 0 < r t at hp
      let dr (s : ℝ) := df s/(2*r s)
      let ddr := (ddf t/2-(dr t)^2)/r t
      have hpos : ∀ᶠ s in 𝓝 t, 0 < r s := (hcontγ.dist continuous_const).continuousAt.eventually
        (Ioi_mem_nhds hp)
      have hr' : ∀ᶠ s in 𝓝 t, HasDerivAt r (dr s) s := by
        filter_upwards [hdf',hpos] with s hds hps
        have habs (u : ℝ) : |r u| = r u := abs_of_nonneg dist_nonneg
        simpa only [sqrt_sq_eq_abs,habs,dr] using hds.sqrt (pow_ne_zero 2 hps.ne')
      have hr'' : HasDerivAt dr ddr t := by
        convert (hddf t).div ((mem_of_mem_nhds hr').const_mul 2)
          (mul_ne_zero (by norm_num) hp.ne') using 1
        dsimp only [dr,ddr]
        field_simp
        ring
      have h := normal_metric_hessian_ge_hyperbolic m hdom (hi b).smoothMetric
        (hi b).smoothSymbols (hi b).metricZero (hi b).radial (q t) (v t) (hrt.symm ▸ hp)
        (fun s _ z => hneg b (s • q t) (q t) z)
      dsimp only at h
      have hdreq : m.g (q t) (q t) (v t)/r t = dr t := by
        dsimp only [dr,df]
        field_simp
        ring
      rw [hspeed,hrt,hdreq] at h
      have hddf_eq : m.g (q t) (v t + m.Γ (q t) (q t) (v t)) (v t) = ddf t/2 := by
        dsimp only [ddf]
        ring
      rw [hddf_eq] at h
      have hdvel : |dr t| ≤ dist x y := by
        have hslope := (mem_of_mem_nhds hr').tendsto_slope_zero_right
        have H : Tendsto (fun s => |s⁻¹ • (r (t+s)-r t)|)
            (𝓝[>] (0:ℝ)) (𝓝 |dr t|) :=
          continuous_abs.continuousAt.tendsto.comp hslope
        apply le_of_tendsto H
        filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),nhdsWithin_le_nhds
          (Iio_mem_nhds (show (0:ℝ) < 1-t by linarith [ht.2]))] with s hs hs'
        have hs₀ : 0 < s := hs
        have ht' : t+s ∈ J := ⟨by linarith [ht.1],by linarith [show s < 1-t from hs']⟩
        have hd : dist (γ (t+s)) (γ t) = s*dist x y := by
          have HH := normal_ray_dist A (hi x) u ht'.1 ht.1.le
          change dist (γ (t+s)) (γ t) = |t+s-t| * ‖u‖ at HH
          rw [add_sub_cancel_left,abs_of_pos hs₀] at HH
          have hu : ‖u‖ = dist x y := by simpa only [hcenter] using (hi x).radialDistance y
          rwa [hu] at HH
        have H' := dist_dist_dist_le_right b (γ (t+s)) (γ t)
        rw [Real.dist_eq,hd,dist_comm b (γ (t+s)),dist_comm b (γ t)] at H'
        rw [smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hs₀)]
        exact (mul_le_mul_of_nonneg_left H' (inv_nonneg.mpr hs₀.le)).trans_eq
          (by rw [← mul_assoc,inv_mul_cancel₀ hs₀.ne',one_mul])
      have hv := (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mpr hdvel
      rw [sq_abs] at hv
      have hsinh : 0 < sinh (r t) := sinh_pos_iff.mpr hp
      have hratio : r t ≤ r t*cosh (r t)/sinh (r t) := by
        apply (le_div_iff₀ hsinh).mpr
        have he := exp_pos (-(r t))
        rw [← cosh_sub_sinh] at he
        nlinarith only [mul_nonneg hp.le he.le]
      have H := mul_le_mul_of_nonneg_right hratio (sub_nonneg.mpr hv)
      refine ⟨dr,ddr,hr',hr'',(le_div_iff₀ hp).mpr ?_⟩
      linarith only [H,h]
  exact ⟨fun x y b t ht => (jets x y b t ht).2,fun x y b t ht => (jets x y b t ht).1⟩

theorem constructed_distance_jets [CompleteSpace X] [SimplyConnectedSpace X]
    (hsm : SmoothTransitions A)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
    (hsec : OriginalAtMostNegOne A) (hd : ∀ x y, dist x y = A.pathLengthDistance x y)
    {K : ℝ} (hK : 0 ≤ K) (hpinch : OriginalSectionalBoundsOn (A := A) univ K) :
    let g := constructedInterpolation A hsm hg hΓ (original_nonpositive_of_negOne A hsec) hd
    RadialChordComparison g ∧ SquaredChordComparison g K := by
  let hn := original_nonpositive_of_negOne A hsec
  let G := constructedExponentialChart A hsm hΓ hn hd
  let h₂ (i x) (hx : x ∈ (A.chart i).target) : ContDiffAt ℝ 2 (A.metric i).Γ x :=
    (hΓ i x hx).of_le (WithTop.coe_le_coe.mpr le_top)
  exact normal_atlas_distance_jets _ Sum.inr (normalAtlasData hsm G hg h₂ hd)
    (fun p => (G p).center) (normalAtlas_negOne A hsm G hg h₂ hsec)
    (normalAtlas_nonpositive hsm G hg h₂ hn) hK (normalAtlas_sectionalBounds hsm G hg h₂ hpinch)

end
end KKM.BowditchDistanceJets
