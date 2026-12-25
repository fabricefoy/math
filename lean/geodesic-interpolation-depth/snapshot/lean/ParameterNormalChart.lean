import ShortSegmentMinimization

/-! Local endpoint charts for a smooth family of metric connections. Parameters
are frozen along each geodesic in the family. -/

open Filter Metric Set
open scoped Topology

namespace KKM.ParameterNormalChart

open ShortGeodesicChart GaussLemma VariationalFlow HullInterpolation

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private def fiber : E →L[ℝ] P × E := (0 : E →L[ℝ] P).prod (ContinuousLinearMap.id ℝ E)

private theorem fiber_apply (v : E) : (fiber : E →L[ℝ] P × E) v = (0,v) := rfl

/-- This connection operator has zero parameter acceleration. Its spatial
component is the connection of the current member of the family. -/
noncomputable def liftSymbols :
    (E →L[ℝ] E →L[ℝ] E) →L[ℝ] (P × E) →L[ℝ] (P × E) →L[ℝ] (P × E) :=
  let proj := ContinuousLinearMap.snd ℝ P E
  let pre := (ContinuousLinearMap.compL ℝ (P × E) E E).flip proj
  let post := (ContinuousLinearMap.compL ℝ (P × E) E (P × E) fiber).comp pre
  (ContinuousLinearMap.compL ℝ (P × E) (E →L[ℝ] E) ((P × E) →L[ℝ] (P × E)) post).comp
    ((ContinuousLinearMap.compL ℝ (P × E) E (E →L[ℝ] E)).flip proj)

@[simp] theorem liftSymbols_apply (B : E →L[ℝ] E →L[ℝ] E) (u v : P × E) :
    liftSymbols B u v = (0, B u.2 v.2) := rfl

noncomputable def symbols (m : P → MetricConnection E) (x : P × E) :
    (P × E) →L[ℝ] (P × E) →L[ℝ] (P × E) :=
  liftSymbols ((m x.1).Γ x.2)

theorem symbols_smooth {m : P → MetricConnection E} {x : P × E}
    (h : ContDiffAt ℝ 2 (fun z : P × E => (m z.1).Γ z.2) x) :
    ContDiffAt ℝ 2 (symbols m) x := by
  have hc : ContDiffAt ℝ 2 (fun B : E →L[ℝ] E →L[ℝ] E =>
      (liftSymbols (P := P)) B) ((m x.1).Γ x.2) :=
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] E)
      (F := (P × E) →L[ℝ] (P × E) →L[ℝ] (P × E)) liftSymbols).contDiffAt
  exact hc.comp x h

private theorem eq_at_zero_of_deriv_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} (hf : ∀ t ∈ Icc 0 (1 : ℝ), HasDerivWithinAt f 0 (Icc 0 1) t)
    {t : ℝ} (ht : t ∈ Icc 0 1) : f t = f 0 := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hf
    (fun _ _ => (norm_zero : ‖(0 : V)‖ = 0).le) t ht
  simpa only [zero_mul,norm_le_zero_iff,sub_eq_zero] using h

/-- The parameter component of an augmented phase follows a straight line. -/
theorem parameter_path {m : P → MetricConnection E} {c : P × E}
    (g : ShortExponential (christoffelAcceleration (symbols m)) c)
    {z : (P × E) × (P × E)} (hz : z ∈ g.source)
    {t : ℝ} (ht : t ∈ Icc 0 (1 : ℝ)) :
    (g.path z t).2.1 = z.2.1 ∧ (g.path z t).1.1 = z.1.1+t • z.2.1 := by
  let F := P × E
  let p := ContinuousLinearMap.fst ℝ P E
  let v := p.comp (ContinuousLinearMap.snd ℝ F F)
  let x := p.comp (ContinuousLinearMap.fst ℝ F F)
  have hv (r : ℝ) (hr : r ∈ Icc 0 (1 : ℝ)) :
      HasDerivWithinAt (fun s => (g.path z s).2.1) 0 (Icc 0 1) r := by
    have hh := v.hasFDerivAt.comp_hasDerivWithinAt r (g.follows z hz r hr)
    simpa [v,p,spray,christoffelAcceleration,symbols] using hh
  have hV (r : ℝ) (hr : r ∈ Icc 0 (1 : ℝ)) : (g.path z r).2.1 = z.2.1 :=
    (eq_at_zero_of_deriv_zero hv hr).trans (congrArg (fun w : F × F => w.2.1) (g.initial z hz))
  have hd (r : ℝ) (hr : r ∈ Icc 0 (1 : ℝ)) :
      HasDerivWithinAt (fun s => (g.path z s).1.1-s • z.2.1) 0 (Icc 0 1) r := by
    have hh := x.hasFDerivAt.comp_hasDerivWithinAt r (g.follows z hz r hr)
    have hx : HasDerivWithinAt (fun s => (g.path z s).1.1) z.2.1 (Icc 0 1) r := by
      change HasDerivWithinAt (fun s => (g.path z s).1.1) (g.path z r).2.1 (Icc 0 1) r at hh
      rwa [hV r hr] at hh
    simpa only [one_smul,id_eq,sub_self] using
      hx.sub (((hasDerivAt_id r).smul_const z.2.1).hasDerivWithinAt)
  have he := eq_at_zero_of_deriv_zero hd ht
  change (g.path z t).1.1-t • z.2.1 = (g.path z 0).1.1-0 • z.2.1 at he
  rw [zero_smul,sub_zero,g.initial z hz] at he
  exact ⟨hV t ht,sub_eq_iff_eq_add.mp he⟩

def totalDomain (m : P → MetricConnection E) : Set (P × E) :=
  {z | z.2 ∈ (m z.1).domain}

private theorem fiber_geodesic {m : P → MetricConnection E} {c : P × E}
    (g : ShortExponential (christoffelAcceleration (symbols m)) c)
    {b : P} {x u : E} (hz : ((b,x),(0,u)) ∈ g.source)
    (hstay : ∀ t ∈ Icc 0 (1 : ℝ), (g.path ((b,x),(0,u)) t).1 ∈ totalDomain m) :
    let q (t : ℝ) := (g.path ((b,x),(0,u)) t).1.2
    let v (t : ℝ) := (g.path ((b,x),(0,u)) t).2.2
    (∀ t ∈ Icc 0 (1 : ℝ), q t ∈ (m b).domain) ∧
    (∀ t ∈ Icc 0 (1 : ℝ), HasDerivWithinAt q (v t) (Icc 0 1) t) ∧
    ∀ t ∈ Icc 0 (1 : ℝ), HasDerivWithinAt v (-(m b).Γ (q t) (v t) (v t)) (Icc 0 1) t := by
  let F := P × E
  let p := ContinuousLinearMap.snd ℝ P E
  let Q := p.comp (ContinuousLinearMap.fst ℝ F F)
  let V := p.comp (ContinuousLinearMap.snd ℝ F F)
  have hb (t) (ht : t ∈ Icc 0 (1 : ℝ)) :
      (g.path ((b,x),(0,u)) t).1.1 = b := by
    simpa using (parameter_path g hz ht).2
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have h := hstay t ht
    change (g.path ((b,x),(0,u)) t).1.2 ∈ (m (g.path ((b,x),(0,u)) t).1.1).domain at h
    rwa [hb t ht] at h
  · intro t ht
    exact Q.hasFDerivAt.comp_hasDerivWithinAt t (g.follows _ hz t ht)
  · intro t ht
    have h := V.hasFDerivAt.comp_hasDerivWithinAt t (g.follows _ hz t ht)
    simpa [V,p,spray,christoffelAcceleration,symbols,hb t ht] using h

private theorem total_quadratic (m : P → MetricConnection E) (p v : P × E) (r : ℝ) :
    christoffelAcceleration (symbols m) (p, r • v) =
      r^2 • christoffelAcceleration (symbols m) (p,v) := by
  simp only [christoffelAcceleration,map_smul,ContinuousLinearMap.smul_apply,
    smul_smul,smul_neg,pow_two]

set_option maxHeartbeats 1500000 in
/-- Gauss's identity for the velocity derivative on each parameter slice of
one common endpoint chart. -/
theorem fiber_pair_gauss [CompleteSpace P] [CompleteSpace E]
    {m : P → MetricConnection E} {c : P × E}
    (g : ShortExponential (christoffelAcceleration (symbols m)) c)
    (hΓ : ContDiffAt ℝ 2 (fun z : P × E => (m z.1).Γ z.2) c)
    (hdom : totalDomain m ∈ 𝓝 c) :
    ∃ V : Set ((P × E) × (P × E)), IsOpen V ∧ (c,0) ∈ V ∧
      V ⊆ g.source ∧ ∃ D : ((P × E) × (P × E)) → E →L[ℝ] E,
        ContinuousOn D V ∧
        ∀ (b : P) (x u : E), ((b,x),(0,u)) ∈ V →
          let exp := fun w : E => (g.endpoint ((b,x),(0,w))).2
          HasFDerivAt exp (D ((b,x),(0,u))) u ∧
          ∀ w, (m b).g (exp u) (D ((b,x),(0,u)) u) (D ((b,x),(0,u)) w) =
            (m b).g x u w := by
  let F := P × E
  let A := christoffelAcceleration (symbols m)
  have hV₂ := christoffel_spray_contDiffAt (symbols_smooth hΓ)
  obtain ⟨U,hUo,hU₀,hUs,hspr,J,hJ,hJc⟩ := shortExponential_differentiable g hV₂
  have hrad : ∀ᶠ z in 𝓝 (c,(0 : F)), ∀ t ∈ Icc 0 (1 : ℝ),
      g.endpoint (z.1,t • z.2) = (g.path z t).1 := by
    filter_upwards [AffineSubchord.short_geodesic_affine_data g (total_quadratic m)
      ((hV₂.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).exists_lipschitzOnWith)] with z hz t ht
    have hh := (hz.2 0 ⟨le_rfl,zero_le_one⟩ t ht).2.2 (show (1 : ℝ) ∈ Icc 0 1 by simp)
    simpa [AffineSubchord.affinePhase,ShortExponential.endpoint,g.initial _ hz.1] using
      congrArg Prod.fst hh
  obtain ⟨V,hVsub,hVo,hV₀⟩ := _root_.eventually_nhds_iff.mp
    ((show ∀ᶠ z in 𝓝 (c,(0 : F)), z ∈ U from hUo.mem_nhds hU₀).and
      (hrad.and (g.stays_near (totalDomain m) hdom)))
  have ht1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  let a := ContinuousLinearMap.fst ℝ F F
  let d := ContinuousLinearMap.snd ℝ F F
  let f := ContinuousLinearMap.snd ℝ P E
  let Q := f.comp a
  let W := f.comp d
  let inj : F →L[ℝ] F × F := (0 : F →L[ℝ] F).prod (ContinuousLinearMap.id ℝ F)
  let inc := inj.comp (fiber : E →L[ℝ] F)
  let DF (z : F × F) := a.comp ((J z 1).comp inj)
  let D (z : F × F) := Q.comp ((J z 1).comp inc)
  have hDc : ContinuousOn D V :=
    continuousOn_const.clm_comp (((hJc 1 ht1).mono (fun z hz => (hVsub z hz).1)).clm_comp
      continuousOn_const)
  refine ⟨V,hVo,hV₀,fun z hz => hUs (hVsub z hz).1,D,hDc,?_⟩
  intro b x u hz
  let z : F × F := ((b,x),(0,u))
  have hzU := (hVsub z hz).1
  have hi : HasFDerivAt (fun w : F => (z.1,w)) inj z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  have hE : HasFDerivAt (fun w => g.endpoint (z.1,w)) (DF z) z.2 :=
    a.hasFDerivAt.comp _ (((hJ z hzU).2 1 ht1).2.comp _ hi)
  have hfib : HasFDerivAt (fun w : E => ((0 : P),w)) fiber u :=
    show HasFDerivAt (fun w : E => (fiber : E →L[ℝ] P × E) w) fiber u from
      (fiber : E →L[ℝ] P × E).hasFDerivAt
  have hF : HasFDerivAt (fun w : E => (g.endpoint ((b,x),(0,w))).2) (D z) u :=
    f.hasFDerivAt.comp _ (hE.comp u hfib)
  refine ⟨hF,fun w => ?_⟩
  let curve (s : ℝ) : F × F := (z.1,(0,u+s • w))
  let q (s t : ℝ) := (g.path (curve s) t).1.2
  let v (s t : ℝ) := (g.path (curve s) t).2.2
  let Y (t : ℝ) := Q (J z t (inc w))
  let Z (t : ℝ) := W (J z t (inc w))
  have hc : HasDerivAt curve (inc w) 0 := by
    have h : HasDerivAt (fun s : ℝ => u+s • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add u
    exact (hasDerivAt_const (0 : ℝ) z.1).prodMk
      ((fiber (P := P)).hasFDerivAt.comp_hasDerivAt 0 h)
  have hcz : curve 0 = z := by simp [curve,z]
  have hw : ∀ᶠ s in 𝓝 (0 : ℝ), curve s ∈ V :=
    hc.continuousAt.tendsto.eventually (hcz ▸ hVo.mem_nhds hz)
  have hphase (t : ℝ) (ht : t ∈ Icc 0 (1 : ℝ)) :
      HasDerivAt (fun s => g.path (curve s) t) (J z t (inc w)) 0 :=
    (show HasFDerivAt (fun z => g.path z t) (J z t) (curve 0) by
      rw [hcz]; exact ((hJ z hzU).2 t ht).2).comp_hasDerivAt 0 hc
  have hY (t : ℝ) (ht : t ∈ Icc 0 (1 : ℝ)) :
      HasDerivAt (fun s => q s t) (Y t) 0 := Q.hasFDerivAt.comp_hasDerivAt 0 (hphase t ht)
  have hZ (t : ℝ) (ht : t ∈ Icc 0 (1 : ℝ)) :
      HasDerivAt (fun s => v s t) (Z t) 0 := W.hasFDerivAt.comp_hasDerivAt 0 (hphase t ht)
  have hYt (t : ℝ) (ht : t ∈ Icc 0 (1 : ℝ)) :
      HasDerivWithinAt Y (Z t) (Icc 0 1) t := by
    let ζ := g.path z t
    have hSpr : HasFDerivAt (spray A) (fderiv ℝ (spray A) ζ) ζ :=
      (hspr z hzU t ht).hasFDerivAt
    have he := (Q.hasFDerivAt.comp ζ hSpr).unique
      (show HasFDerivAt (Q ∘ spray A) W ζ from W.hasFDerivAt)
    have hd := (ContinuousLinearMap.apply ℝ (F × F) (inc w)).hasFDerivAt.comp_hasDerivWithinAt t
      (((hJ z hzU).2 t ht).1)
    convert Q.hasFDerivAt.comp_hasDerivWithinAt t hd using 1
    exact (congrArg (fun L : (F × F) →L[ℝ] E => L (J z t (inc w))) he).symm
  have hpoint : ∀ᶠ s in 𝓝 (0 : ℝ), q s 0 = x :=
    hw.mono fun s hs => congrArg Q (g.initial _ (hUs (hVsub _ hs).1))
  have hvel : ∀ᶠ s in 𝓝 (0 : ℝ), v s 0 = u+s • w :=
    hw.mono fun s hs => congrArg W (g.initial _ (hUs (hVsub _ hs).1))
  have hgeo := hw.mono fun s hs =>
    fiber_geodesic g (hUs (hVsub (curve s) hs).1) (hVsub (curve s) hs).2.2
  have hg := gauss_pairing (m := m b) hpoint hvel hgeo hY hZ hYt ht1
  have hu := shortExponential_endpoint_radial g (hUs hzU) hE (hVsub z hz).2.1
  have he : inc u = inj z.2 := rfl
  change (m b).g (g.endpoint z).2 (D z u) (D z w) = _
  rw [show D z u = (g.path z 1).2.2 by
    change f (a (J z 1 (inc u))) = _
    rw [he]
    exact congrArg f hu]
  simpa only [q,v,hcz,one_mul,ShortExponential.endpoint,Y,D,ContinuousLinearMap.comp_apply] using hg

private theorem inverse_on_slice [CompleteSpace P] [CompleteSpace E] {m : P → MetricConnection E} {c : P × E}
    (g : ShortExponential (christoffelAcceleration (symbols m)) c)
    {b : P} {x y : E} (h : ((b,x),(b,y)) ∈ g.endpointChart.target)
    (hs : g.endpointChart.symm ((b,x),(b,y)) ∈ g.source) :
    let z := g.endpointChart.symm ((b,x),(b,y))
    z.1 = (b,x) ∧ z.2.1 = 0 ∧ g.endpoint z = (b,y) := by
  intro z
  have hzy : g.endpoint z = (b,y) := congrArg Prod.snd (g.endpointChart.right_inv h)
  have hz : z.1 = (b,x) := g.inverse_initial_position h
  have hp := (parameter_path g hs (show (1 : ℝ) ∈ Icc 0 1 by simp)).2
  change (g.endpoint z).1 = z.1.1 + (1 : ℝ) • z.2.1 at hp
  rw [hzy,hz,one_smul] at hp
  exact ⟨hz, (add_eq_left.mp hp.symm),hzy⟩

/-- The spatial logarithm taken from the inverse of the augmented endpoint map. -/
noncomputable def sliceLog [CompleteSpace P] [CompleteSpace E] {m : P → MetricConnection E} {c : P × E}
    (g : ShortExponential (christoffelAcceleration (symbols m)) c) (b : P) (x y : E) : E :=
  (g.endpointChart.symm ((b,x),(b,y))).2.2

set_option maxHeartbeats 1500000 in
/-- One normal coordinate radius works for nearby parameters, with a
radial energy based at any point in the spatial ball. -/
theorem exists_uniform_radialEnergy [CompleteSpace P] [CompleteSpace E]
    {m : P → MetricConnection E} {b₀ : P} {x₀ : E}
    (g : ShortExponential (christoffelAcceleration (symbols m)) (b₀,x₀))
    (hΓ : ContDiffAt ℝ 2 (fun z : P × E => (m z.1).Γ z.2) (b₀,x₀))
    (hdom : totalDomain m ∈ 𝓝 (b₀,x₀)) :
    ∃ R > (0 : ℝ), ∀ b ∈ closedBall b₀ R,
      closedBall x₀ R ⊆ (m b).domain ∧
      ∀ x ∈ closedBall x₀ R, ∃ radial : E → E, ContinuousOn radial (closedBall x₀ R) ∧
        ∀ y ∈ closedBall x₀ R,
          ((b,x),(b,y)) ∈ g.segmentDomain ∧
          let energy := fun q => (m b).g x (sliceLog g b x q) (sliceLog g b x q)
          HasFDerivAt energy ((2 : ℝ) • (m b).g y (radial y)) y ∧
          (m b).g y (radial y) (radial y) = energy y := by
  let c : P × E := (b₀,x₀)
  obtain ⟨V,hVo,hV₀,hVs,D,hDc,hD⟩ := fiber_pair_gauss g hΓ hdom
  have hz₀ := g.endpointChart.left_inv g.endpointChart_rest_mem
  rw [g.endpointChart_apply,g.endpoint_at_rest] at hz₀
  have hi := (g.endpointChart.continuousOn_symm (c,c) g.endpointChart_base_mem).continuousAt
    (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)
  have hiv : ∀ᶠ ab in 𝓝 (c,c), g.endpointChart.symm ab ∈ V := by
    exact hi.tendsto.eventually (hz₀.symm ▸ hVo.mem_nhds hV₀)
  have hid := (endpointInverse_contDiffAt g (christoffel_spray_contDiffAt (symbols_smooth hΓ))).eventually
    (by norm_num)
  have hseg := g.segmentDomain_open.mem_nhds g.segmentDomain_base
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp
    (show ∀ᶠ ab in 𝓝 (c,c), ab ∈ g.segmentDomain ∧ g.endpointChart.symm ab ∈ V ∧
      ContDiffAt ℝ 1 g.endpointChart.symm ab from (show ∀ᶠ ab in 𝓝 (c,c), ab ∈ g.segmentDomain from hseg).and
        (hiv.and hid))
  obtain ⟨σ,hσ,hσsub⟩ := Metric.mem_nhds_iff.mp hdom
  let R := min (ρ/2) (σ/2)
  have hRρ : R < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  have hRσ : R < σ := (min_le_right _ _).trans_lt (half_lt_self hσ)
  have hb' (b : P) (hb : b ∈ closedBall b₀ R) (x : E) (hx : x ∈ closedBall x₀ R) : (b,x) ∈ ball c σ := by
    change max (dist b b₀) (dist x x₀) < σ
    exact (max_le_iff.mpr ⟨hb,hx⟩).trans_lt hRσ
  refine ⟨R,lt_min (half_pos hρ) (half_pos hσ),fun b hb => ⟨?_,?_⟩⟩
  · exact fun x hx => hσsub (hb' b hb x hx)
  intro x hx
  let inv (q : E) := g.endpointChart.symm ((b,x),(b,q))
  let log := sliceLog g b x
  let radial (q : E) := D (inv q) (log q)
  have hh (y : E) (hy : y ∈ closedBall x₀ R) :
      ((b,x),(b,y)) ∈ g.segmentDomain ∧ inv y ∈ V ∧
        ContDiffAt ℝ 1 g.endpointChart.symm ((b,x),(b,y)) := by
    apply hball
    change max (max (dist b b₀) (dist x x₀)) (max (dist b b₀) (dist y x₀)) < ρ
    exact (max_le_iff.mpr ⟨max_le_iff.mpr ⟨hb,hx⟩,max_le_iff.mpr ⟨hb,hy⟩⟩).trans_lt hRρ
  have hpair : Continuous (fun q : E => ((b,x),(b,q))) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hpairD : ContDiff ℝ 1 (fun q : E => ((b,x),(b,q))) :=
    contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  have hinvc : ContinuousOn inv (closedBall x₀ R) :=
    g.endpointChart.continuousOn_symm.comp hpair.continuousOn
      (fun y hy => (hh y hy).1.1.1)
  have hlogc : ContinuousOn log (closedBall x₀ R) :=
    continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn hinvc)
  refine ⟨radial,(hDc.comp hinvc (fun y hy => (hh y hy).2.1)).clm_apply hlogc,?_⟩
  intro y hy
  obtain ⟨hs,hV,hId⟩ := hh y hy
  have hrep {q : E} (hq : ((b,x),(b,q)) ∈ g.endpointChart.target) (hqs : inv q ∈ g.source) :
      inv q = ((b,x),(0,log q)) ∧ g.endpoint (inv q) = (b,q) := by
    obtain ⟨h₁,h₂,h₃⟩ := inverse_on_slice g hq hqs
    exact ⟨Prod.ext h₁ (Prod.ext h₂ rfl),h₃⟩
  obtain ⟨hrep₀,hrep₁⟩ := hrep hs.1.1 (hVs hV)
  have hDy := hD b x (log y) (hrep₀ ▸ hV)
  rw [← hrep₀] at hDy
  let DL := fderiv ℝ log y
  have hDL : HasFDerivAt log DL y := by
    have hc : ContDiffAt ℝ 1 log y :=
      contDiffAt_snd.comp y (contDiffAt_snd.comp y (hId.comp y hpairD.contDiffAt))
    exact (hc.differentiableAt (by norm_num)).hasFDerivAt
  let exp (w : E) := (g.endpoint ((b,x),(0,w))).2
  have heq : (fun q : E => q) =ᶠ[𝓝 y] exp ∘ log := by
    have h₁ := hpair.continuousAt.tendsto.eventually
      (g.endpointChart.open_target.mem_nhds hs.1.1)
    have h₂ : ContinuousAt inv y :=
      ContinuousAt.comp' (g := g.endpointChart.symm) (f := fun q : E => ((b,x),(b,q)))
        hId.continuousAt hpair.continuousAt
    filter_upwards [h₁,h₂.tendsto.eventually (hVo.mem_nhds hV)] with q hq hqV
    obtain ⟨hq₁,hq₂⟩ := hrep hq (hVs hqV)
    exact (congrArg Prod.snd (hq₁ ▸ hq₂)).symm
  have hExp : exp (log y) = y := congrArg Prod.snd (hrep₀ ▸ hrep₁)
  have hcomp := hDy.1.comp y hDL
  have hright (w : E) : D (inv y) (DL w) = w :=
    congrArg (fun L : E →L[ℝ] E => L w)
      ((hcomp.congr_of_eventuallyEq heq).unique (hasFDerivAt_id y))
  have hGauss (w : E) : (m b).g y (radial y) w = (m b).g x (log y) (DL w) := by
    have h := hDy.2 (DL w)
    change (m b).g (exp (log y)) (radial y) (D (inv y) (DL w)) = _
      at h
    rw [hExp,hright] at h
    exact h
  refine ⟨hs, ?_, ?_⟩
  · have h := (((m b).g x).hasFDerivAt.comp y hDL).clm_apply hDL
    convert h using 1
    ext w
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,Function.comp_apply]
    rw [hGauss w, (m b).symmetric x (hσsub (hb' b hb x hx)) (DL w) (log y)]
    ring
  · have h := hDy.2 (log y)
    change (m b).g (exp (log y)) (radial y) (radial y) = _
      at h
    rwa [hExp] at h


/-- The same endpoint map recovers every unit-time affine chord whose
augmented phase stays sufficiently close to the resting phase. -/
theorem exists_uniform_phase_recovery [CompleteSpace P] [CompleteSpace E]
    {m : P → MetricConnection E} {b₀ : P} {x₀ : E}
    (g : ShortExponential (christoffelAcceleration (symbols m)) (b₀,x₀))
    (hΓ : ContDiffAt ℝ 2 (fun z : P × E => (m z.1).Γ z.2) (b₀,x₀)) :
    ∃ τ > (0 : ℝ), ∀ (b : P) (q v : ℝ → E),
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt q (v t) (Icc 0 1) t) →
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt v (-(m b).Γ (q t) (v t) (v t)) (Icc 0 1) t) →
      (∀ t ∈ Icc (0 : ℝ) 1, ((b,q t),((0 : P),v t)) ∈ ball ((b₀,x₀),0) τ) →
      v 0 = sliceLog g b (q 0) (q 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          q t = (g.path (g.endpointChart.symm ((b,q 0),(b,q 1))) t).1.2 := by
  let c : P × E := (b₀,x₀)
  let A := christoffelAcceleration (symbols m)
  have hsmooth := christoffel_spray_contDiffAt (symbols_smooth hΓ)
  obtain ⟨K,U,hU,hL⟩ := (hsmooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).exists_lipschitzOnWith
  obtain ⟨τ,hτ,hτU⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hU (inter_mem (g.source_open.mem_nhds g.rest_mem)
      (inter_mem (g.endpointChart.open_source.mem_nhds g.endpointChart_rest_mem)
        (shortExponential_phase_stays_near g hU))))
  refine ⟨τ,hτ,fun b q v hq hv hnear => ?_⟩
  let phase (t : ℝ) : (P × E) × (P × E) := ((b,q t),(0,v t))
  have hseed := hτU (hnear 0 (by simp))
  have hout := g.follows _ hseed.2.1
  have hin (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt phase (spray A (phase t)) (Icc 0 1) t := by
    simpa [A,spray,christoffelAcceleration,phase,symbols] using
      ((hasDerivWithinAt_const t (Icc 0 1) b).prodMk (hq t ht)).prodMk
        ((hasDerivWithinAt_const t (Icc 0 1) (0 : P)).prodMk (hv t ht))
  have heq : EqOn (g.path (phase 0)) phase (Icc 0 1) := by
    apply ODE_solution_unique_of_mem_Icc_right
      (v := fun _ => spray A) (s := fun _ => U) (K := K)
      (fun _ _ => hL)
      (fun t ht => (hout t ht).continuousWithinAt)
      (fun t ht => (hout t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht => hseed.2.2.2 t (Ico_subset_Icc_self ht))
      (fun t ht => (hin t ht).continuousWithinAt)
      (fun t ht => (hin t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht => (hτU (hnear t (Ico_subset_Icc_self ht))).1)
    exact g.initial _ hseed.2.1
  have hpair : g.endpointChart (phase 0) = ((b,q 0),(b,q 1)) := by
    rw [g.endpointChart_apply, ShortExponential.endpoint, heq (by simp : (1 : ℝ) ∈ Icc 0 1)]
  have hi := g.endpointChart.left_inv (show phase 0 ∈ g.endpointChart.source from hseed.2.2.1)
  rw [hpair] at hi
  refine ⟨congrArg (fun z => z.2.2) hi.symm,fun t ht => ?_⟩
  rw [hi]
  exact (congrArg (fun z => z.1.2) (heq ht)).symm


set_option maxHeartbeats 1500000 in
@[simp] theorem sliceLog_self [CompleteSpace P] [CompleteSpace E]
    {m : P → MetricConnection E} {c : P × E}
    (g : ShortExponential (christoffelAcceleration (symbols m)) c)
    {b : P} {x : E} (h : ((b,x),(b,x)) ∈ g.segmentDomain) :
    sliceLog g b x x = 0 := by
  have hh := g.endpointChart.left_inv h.2.1
  rw [g.endpointChart_apply, ShortExponential.endpoint, g.stationary (b,x) h.2.2 1 (by simp)] at hh
  exact congrArg (fun z => z.2.2) hh

/-- A spatial endpoint chart and its radial energy on a ball. The recovery
clause identifies any affine chord with small position and velocity in that
ball with the chart chord, on the whole unit interval. -/
def SpatialChart [CompleteSpace P] [CompleteSpace E] (m : P → MetricConnection E)
    (b : P) (x₀ : E) (r : ℝ) : Prop :=
  ∃ (c : P × E) (g : ShortExponential (christoffelAcceleration (symbols m)) c),
    closedBall x₀ r ⊆ (m b).domain ∧
    (∀ x ∈ closedBall x₀ r, ∃ radial : E → E, ContinuousOn radial (closedBall x₀ r) ∧
      ∀ y ∈ closedBall x₀ r, ((b,x),(b,y)) ∈ g.segmentDomain ∧
        let energy := fun q => (m b).g x (sliceLog g b x q) (sliceLog g b x q)
        HasFDerivAt energy ((2 : ℝ) • (m b).g y (radial y)) y ∧
        (m b).g y (radial y) (radial y) = energy y) ∧
    (∀ q v : ℝ → E,
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt q (v t) (Icc 0 1) t) →
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt v (-(m b).Γ (q t) (v t) (v t)) (Icc 0 1) t) →
      (∀ t ∈ Icc (0 : ℝ) 1, q t ∈ closedBall x₀ r ∧ ‖v t‖ ≤ r) →
      v 0 = sliceLog g b (q 0) (q 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          q t = (g.path (g.endpointChart.symm ((b,q 0),(b,q 1))) t).1.2)

set_option maxHeartbeats 1500000 in
/-- A compact parameter set admits one common radius, also valid for
parameters close to the set. The center in the spatial coordinates is fixed. -/
theorem exists_uniform_spatialChart [CompleteSpace P] [CompleteSpace E]
    {m : P → MetricConnection E} {K : Set P} (hK : IsCompact K) (x₀ : E)
    (hΓ : ∀ b ∈ K, ContDiffAt ℝ 2 (fun z : P × E => (m z.1).Γ z.2) (b,x₀))
    (hdom : ∀ b ∈ K, totalDomain m ∈ 𝓝 (b,x₀)) :
    ∃ r > (0 : ℝ), ∀ k ∈ K, ∀ b ∈ closedBall k r, SpatialChart m b x₀ r := by
  let good (r : ℝ) (k : P) := ∀ b ∈ closedBall k r, SpatialChart m b x₀ r
  have hh (k : P) (hk : k ∈ K) : ∀ᶠ z : ℝ × P in 𝓝 (0,k), good z.1 z.2 := by
    obtain ⟨g⟩ := exists_christoffel_shortExponential
      ((symbols_smooth (hΓ k hk)).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
    obtain ⟨R,hR,hrad⟩ := exists_uniform_radialEnergy g (hΓ k hk) (hdom k hk)
    obtain ⟨τ,hτ,hphase⟩ := exists_uniform_phase_recovery g (hΓ k hk)
    let σ := min (R/3) (τ/3)
    have hσ : 0 < σ := lt_min (by positivity) (by positivity)
    apply Filter.Eventually.mono (show ∀ᶠ w : ℝ × P in 𝓝 (0,k), w ∈ ball (0,k) σ from
      ball_mem_nhds (0,k) hσ)
    intro w hw b hb
    have hw' : max (dist w.1 0) (dist w.2 k) < σ := hw
    have hw₁ : |w.1| < σ := by simpa [Real.dist_eq] using (max_lt_iff.mp hw').1
    have hw₂ : dist w.2 k < σ := (max_lt_iff.mp hw').2
    have hwr : w.1 ≤ |w.1| := le_abs_self _
    have hb' : dist b k ≤ w.1 + dist w.2 k := (dist_triangle ..).trans
      (add_le_add_right hb _)
    have hσR : σ ≤ R/3 := min_le_left _ _
    have hστ : σ ≤ τ/3 := min_le_right _ _
    obtain ⟨hsub,hchart⟩ := hrad b (show b ∈ closedBall k R by
      change dist b k ≤ R
      linarith)
    have hsmall : closedBall x₀ w.1 ⊆ closedBall x₀ R :=
      closedBall_subset_closedBall (by linarith)
    refine ⟨(k,x₀),g,hsmall.trans hsub,?_,?_⟩
    · intro x hx
      obtain ⟨radial,hr,he⟩ := hchart x (hsmall hx)
      exact ⟨radial,hr.mono hsmall,fun y hy => he y (hsmall hy)⟩
    · intro q v hq hv hn
      apply hphase b q v hq hv
      intro t ht
      obtain ⟨hp,hv⟩ := hn t ht
      change dist (q t) x₀ ≤ w.1 at hp
      change max (max (dist b k) (dist (q t) x₀)) (max (dist (0 : P) 0) (dist (v t) 0)) < τ
      simp only [dist_self,dist_zero_right,max_lt_iff]
      exact ⟨⟨by linarith,by linarith⟩,hτ,by linarith⟩
  have h := hK.eventually_forall_of_forall_eventually hh
  obtain ⟨ε,hε,hεsub⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨ε/2,half_pos hε,hεsub ?_⟩
  rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hε)]
  exact half_lt_self hε

end KKM.ParameterNormalChart
