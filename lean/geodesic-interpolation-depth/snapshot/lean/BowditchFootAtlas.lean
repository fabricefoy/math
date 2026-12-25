import BowditchEndpointVariation
import BowditchFreeFootEndpoints

/-! Normal variation along the continuously differentiable nearest-point branch. -/

open Filter Set Metric Real
open scoped Topology ContDiff unitInterval InnerProductSpace

namespace KKM.BowditchProjectionSmooth

open BowditchJointEndpoint BowditchVisual BowditchDistanceJets BowditchFinite BowditchNormalNegative
  BowditchTubeVolume InterpolationTreeClipping ManifoldLength CartanHadamardNormalAtlas
  CartanHadamardGlobalFlow CartanHadamardTrajectory ShortGeodesicChart GaussLemma CovariantJacobi
  ParallelJacobi RadialJacobiIsometry CoordinateCurvature InterpolationRauch

noncomputable section

variable {X E ι : Type*} [MetricSpace X] [CompleteSpace X] [SimplyConnectedSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (A : MetricAtlas ι E X) (hsm : SmoothTransitions A)
  (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
  (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
  (hsec : OriginalAtMostNegOne A) (hd : ∀ x y, dist x y = A.pathLengthDistance x y)

private abbrev S₁ := Icc (0 : ℝ) 1
private theorem zeroI : (0 : ℝ) ∈ S₁ := ⟨le_rfl,zero_le_one⟩
private theorem oneI : (1 : ℝ) ∈ S₁ := ⟨zero_le_one,le_rfl⟩

omit [CompleteSpace X] [SimplyConnectedSpace X] [FiniteDimensional ℝ E] in
private theorem gamma₁ {ι' : Type*} (B : MetricAtlas ι' E X)
    (hΓ' : ∀ i x, x ∈ (B.chart i).target → ContDiffAt ℝ ∞ (B.metric i).Γ x)
    (i : ι') (x : E) (hx : x ∈ (B.chart i).target) : ContDiffAt ℝ 1 (B.metric i).Γ x :=
  (hΓ' i x hx).of_le (WithTop.coe_le_coe.mpr le_top)

omit [FiniteDimensional ℝ E] in
private theorem phaseFst {Z : ℝ → E × E} {z : E × E} {t : ℝ}
    (h : HasDerivAt Z z t) : HasDerivAt (fun u => (Z u).1) z.1 t :=
  (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t h

omit [FiniteDimensional ℝ E] in
private theorem phaseSnd {Z : ℝ → E × E} {z : E × E} {t : ℝ}
    (h : HasDerivAt Z z t) : HasDerivAt (fun u => (Z u).2) z.2 t :=
  (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t h

include hsm hg hΓ hd in
private theorem forward_geodesic_distances (hn : OriginalNonpositive A)
    (p : X) (i : ι) (hp : p ∈ (A.chart i).source) (v : E) :
    let x := geodesic hd (gamma₁ A hΓ) p i hp v
    let ℓ := dist p (x 1)
    ∀ s ∈ S₁, dist (x s) p = s*ℓ ∧ dist (x s) (x 1) = (1-s)*ℓ := by
  let x := geodesic hd (gamma₁ A hΓ) p i hp v
  let ℓ := dist p (x 1)
  let L := Real.sqrt ((A.metric i).g (A.chart i p) v v)
  have hloc := (geodesic_spec hd (gamma₁ A hΓ) p i hp v).2.2
  have hnrm : 0 ≤ ((A.metric i).g (A.chart i p) v v) := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (A.positive i _ ((A.chart i).map_source hp) v hv).le
  have hℓ : ℓ = L := by
    have H := initial_exponential_dist_sq A hsm hg hΓ hn hd i p hp v
    change dist (x 1) p ^ 2 = _ at H
    rw [dist_comm,← Real.sq_sqrt hnrm] at H
    exact (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp H
  dsimp only
  intro s hs
  have h₁ : dist (x s) p = s*ℓ := by
    have H := initial_exponential_dist_sq A hsm hg hΓ hn hd i p hp (s • v)
    have hscale := geodesic_scale hd (gamma₁ A hΓ) p i hp v hs.1
      (show (1:ℝ) ∈ Ici 0 by norm_num)
    change x (s*1) = exponential hd (gamma₁ A hΓ) p i hp (s • v) at hscale
    rw [mul_one] at hscale
    rw [← hscale] at H
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul] at H
    rw [← Real.sq_sqrt hnrm] at H
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg hs.1 dist_nonneg)).mp
    change dist (x s) p ^ 2 = (s*ℓ)^2
    rw [hℓ,mul_pow,H]
    dsimp only [L]
    ring
  have h₂ := dist_le_of_local_right (x := x) (a := s) (b := 1) (L := L)
    (fun u hu => (hloc u (hs.1.trans hu.1)).continuousAt.continuousWithinAt)
    (fun u hu => (hloc u (hs.1.trans hu.1)).dist_right hd (Real.sqrt_nonneg _)) hs.2
  rw [← hℓ,mul_comm] at h₂
  refine ⟨h₁,le_antisymm h₂ ?_⟩
  have h := dist_triangle p (x s) (x 1)
  rw [dist_comm p (x s),h₁] at h
  change ℓ ≤ _ at h
  nlinarith only [h]

include hsm hg hΓ hd in
private theorem chord_phase (hn : OriginalNonpositive A) {g : Interpolation X}
    (hc : LowerSquareComparison g) (i : ι) (hs : (A.chart i).source = univ)
    (a b : X) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    let m := A.metric i
    let V := chartPhase A i (g.point a b)
    HasDerivAt V (spray (christoffelAcceleration m.Γ) (V t)) t ∧
      m.g (V t).1 (V t).2 (V t).2 = dist a b^2 := by
  let c := A.chart i
  let m := A.metric i
  have ha : a ∈ c.source := by rw [hs]; trivial
  obtain ⟨G,e,_,hG⟩ := exists_exponentialChart_in A hsm hΓ hn hd a i ha
  let v := e (G.chart.chart b)
  let x := geodesic hd (gamma₁ A hΓ) a i ha v
  let V := chartPhase A i x
  have hend : x 1 = b := (hG _).symm.trans (G.chart.chart.left_inv (G.source.symm ▸ mem_univ _))
  have he : g.point a b =ᶠ[𝓝 t] x := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    have hu' : u ∈ S₁ := Ioo_subset_Icc_self hu
    have H := forward_geodesic_distances A hsm hg hΓ hd hn a i ha v u hu'
    change dist (x u) a = u*dist a (x 1) ∧ dist (x u) (x 1) = (1-u)*dist a (x 1) at H
    rw [hend] at H
    exact interp_eq_of_distances hc (t := ⟨u,hu'⟩) H.1 H.2
  have heV : chartPhase A i (g.point a b) =ᶠ[𝓝 t] V := by
    filter_upwards [he.eventuallyEq_nhds] with s h
    have h' : (fun u => c (g.point a b u)) =ᶠ[𝓝 s] fun u => c (x u) :=
      h.mono fun u hu => congrArg c hu
    exact Prod.ext h'.self_of_nhds h'.deriv_eq
  have hAt (s : ℝ) (hs' : s ∈ S₁) := ((geodesic_spec hd (gamma₁ A hΓ) a i ha v).2.2 s hs'.1).phase_at
    i (show x s ∈ c.source by rw [hs]; trivial)
  change HasDerivAt _ _ t ∧ _
  rw [heV.self_of_nhds]
  refine ⟨(hAt t (Ioo_subset_Icc_self ht)).1.congr_of_eventuallyEq heV,?_⟩
  have hspeed := m.geodesic_speed_sq (q := fun u => (V u).1) (u := fun u => (V u).2)
    (fun u _ => by rw [A.domain i]; exact c.map_source (by rw [hs]; trivial))
    (fun u hu => (phaseFst (hAt u hu).1).hasDerivWithinAt)
    (fun u hu => (phaseSnd (hAt u hu).1).hasDerivWithinAt) (ht := Ioo_subset_Icc_self ht)
  have h0 : V 0 = (c a,v) := (geodesic_spec hd (gamma₁ A hΓ) a i ha v).2.1
  have hdist := initial_exponential_dist_sq A hsm hg hΓ hn hd i a ha v
  change dist (x 1) a ^ 2 = _ at hdist
  rw [hend,dist_comm] at hdist
  exact hspeed.trans (show m.g (V 0).1 (V 0).2 (V 0).2 = _ by rw [h0]; exact hdist.symm)

open private line_dist from BowditchNegativeComparison in
include hsm hg hΓ hd in
private theorem line_phase (hn : OriginalNonpositive A) {g : Interpolation X}
    (hc : LowerSquareComparison g) (i : ι) (hs : (A.chart i).source = univ)
    (γ : ℝ → X) (hγ : Isometry γ) (t : ℝ) :
    let m := A.metric i
    let V := chartPhase A i γ
    HasDerivAt V (spray (christoffelAcceleration m.Γ) (V t)) t ∧
      m.g (V t).1 (V t).2 (V t).2 = 1 := by
  let a := γ (t-1)
  let b := γ (t+1)
  let m := A.metric i
  let c := A.chart i
  let φ (s : ℝ) := (s-t+1)/2
  have hφ (s : ℝ) : HasDerivAt φ (1/2) s := by
    simpa only [φ,id_eq] using (((hasDerivAt_id s).sub_const t).add_const 1).div_const 2
  have hφt : φ t = 1/2 := by simp [φ]
  let x := g.point a b
  let Q := chartPhase A i x
  let V := chartPhase A i γ
  have hdist : dist a b = 2 := by
    dsimp only [a,b]
    rw [line_dist hγ,show t-1-(t+1) = -2 by ring]
    norm_num
  have hEq : γ =ᶠ[𝓝 t] fun s => x (φ s) := by
    filter_upwards [Ioo_mem_nhds (show t-1 < t by linarith) (show t < t+1 by linarith)] with s hs'
    have hmem : φ s ∈ S₁ := ⟨by dsimp [φ]; linarith only [hs'.1],by dsimp [φ]; linarith only [hs'.2]⟩
    symm
    apply interp_eq_of_distances hc (t := ⟨φ s,hmem⟩)
    · change dist (γ s) (γ (t-1)) = φ s*dist a b
      rw [hdist,line_dist hγ,abs_of_nonneg (by linarith only [hs'.1])]
      dsimp [φ]; ring
    · change dist (γ s) (γ (t+1)) = (1-φ s)*dist a b
      rw [hdist,line_dist hγ,abs_of_nonpos (by linarith only [hs'.2])]
      dsimp [φ]; ring
  have hQ (s : ℝ) (hs' : s ∈ Ioo (0:ℝ) 1) :=
    chord_phase A hsm hg hΓ hd hn hc i hs a b s hs'
  have hφmem : φ t ∈ Ioo (0:ℝ) 1 := by rw [hφt]; norm_num
  let P (s : ℝ) := ((Q (φ s)).1,(1/2 : ℝ) • (Q (φ s)).2)
  have he : V =ᶠ[𝓝 t] P := by
    filter_upwards [hEq.eventuallyEq_nhds,(hφ t).continuousAt (Ioo_mem_nhds hφmem.1 hφmem.2)] with s hs' hm
    have H := ((phaseFst (hQ (φ s) hm).1).scomp s (hφ s)).congr_of_eventuallyEq
      (hs'.mono fun _ hu => congrArg c hu)
    exact Prod.ext (congrArg c hs'.self_of_nhds) H.deriv
  change HasDerivAt V (spray (christoffelAcceleration m.Γ) (V t)) t ∧
    m.g (V t).1 (V t).2 (V t).2 = _
  rw [he.self_of_nhds]
  refine ⟨?_,?_⟩
  · have hq := ((phaseFst (hQ (φ t) hφmem).1).scomp t (hφ t))
    have hv := ((phaseSnd (hQ (φ t) hφmem).1).scomp t (hφ t)).const_smul (1/2 : ℝ)
    exact (by
      simpa only [P,Function.comp_def,spray,christoffelAcceleration,map_smul,
        ContinuousLinearMap.smul_apply,smul_neg,smul_smul] using hq.prodMk hv :
        HasDerivAt P (spray (christoffelAcceleration m.Γ) (P t)) t
      ).congr_of_eventuallyEq he
  · have H := (hQ (φ t) hφmem).2
    change m.g (Q (φ t)).1 (Q (φ t)).2 (Q (φ t)).2 = _ at H
    change m.g (Q (φ t)).1 ((1/2 : ℝ) • (Q (φ t)).2) ((1/2 : ℝ) • (Q (φ t)).2) = _
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,H,hdist]
    norm_num

local notation "hn" => (original_nonpositive_of_negOne A hsec)
local notation "g₀" => (constructedInterpolation A hsm hg hΓ hn hd)

set_option maxHeartbeats 1400000 in
/-- Vary the endpoints independently in one normal chart, then restrict to
the C¹ projection branch. Only its first derivative enters the Jacobi field. -/
theorem constructed_freeFootJacobiIdentities {K : ℝ} (hK : 0 ≤ K)
    (hpinch : OriginalSectionalBoundsOn (A := A) univ K)
    (γ : ℝ → X) (hγ : Isometry γ) : FreeFootJacobiIdentities E g₀ γ hγ := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro a b t ht hrt
  let x := (g₀).point a b
  let p := fun u => projectionCoord γ hγ (x u)
  let r := fun u => lineRadius γ hγ (x u)
  let G := constructedExponentialChart A hsm hΓ hn hd
  let B := extend hsm fun q => (G q).chart
  let i : ι ⊕ X := Sum.inr (γ (p t))
  let c := B.chart i
  let m := B.metric i
  have hΓ₂ j z hz := (hΓ j z hz).of_le (WithTop.coe_le_coe.mpr le_top : (2 : WithTop ℕ∞) ≤ ∞)
  let nd := normalAtlasData hsm G hg hΓ₂ hd
  have hi : NormalAtlasData B i := nd _
  have hdom : m.domain = univ := (B.domain i).trans hi.target
  have hsrc (q : X) : q ∈ c.source := by rw [hi.source]; trivial
  have hcl (x : X) : c.symm (c x) = x := c.left_inv (hsrc x)
  have htrg (z : E) : z ∈ c.target := by rw [hi.target]; trivial
  have hsmB : SmoothTransitions B := extend_smooth hsm _
  have hgB (j : ι ⊕ X) (z : E) (hz : z ∈ (B.chart j).target) : ContDiffAt ℝ 2 (B.metric j).g z := by
    cases j with
    | inl j => exact hg j z hz
    | inr q => exact (nd q).smoothMetric.contDiffAt
  have hΓB (j : ι ⊕ X) (z : E) (hz : z ∈ (B.chart j).target) : ContDiffAt ℝ ∞ (B.metric j).Γ z := by
    cases j with
    | inl j => exact hΓ j z hz
    | inr q => exact (G q).chart.connection_smooth hΓ hz
  have hnB : OriginalNonpositive B := by
    intro j z hz v w
    cases j with
    | inl j => exact hn j z hz v w
    | inr q => exact normalAtlas_nonpositive hsm G hg hΓ₂ hn q z v w
  have hdB : ∀ q u, dist q u = B.pathLengthDistance q u :=
    A.dist_eq_pathLengthDistance_of_chart_extension B Sum.inl
      (extend_old_chart hsm _) (extend_old_metric hsm _) hd
  have hc := (constructed_visual_geometry A hsm hg hΓ hn hd).2
  let Q := chartPhase B i γ
  let Xp := chartPhase B i x
  have hQc (s : ℝ) : c.symm (Q s).1 = γ s := hcl _
  have hXc (s : ℝ) : c.symm (Xp s).1 = x s := hcl _
  have hQ (u : ℝ) : HasDerivAt Q (spray (christoffelAcceleration m.Γ) (Q u)) u ∧
      m.g (Q u).1 (Q u).2 (Q u).2 = 1 :=
    line_phase B hsmB hgB hΓB hdB hnB hc i hi.source γ hγ u
  have hX (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
      HasDerivAt Xp (spray (christoffelAcceleration m.Γ) (Xp u)) u ∧
      m.g (Xp u).1 (Xp u).2 (Xp u).2 = dist a b^2 :=
    chord_phase B hsmB hgB hΓB hdB hnB hc i hi.source a b u hu
  have hz₀ : (Q (p t)).1 = 0 := by
    change c (γ (p t)) = 0
    rw [← show c.symm 0 = γ (p t) from (G _).center,c.right_inv (htrg 0)]
  let w := ((Q (p t)).1,(Xp t).1)
  obtain ⟨ψ,hψ,hψfit⟩ := joint_endpoint_phase B hsmB hΓB hnB hdB i i (htrg w.1) (htrg w.2)
  let R := ‖ψ w‖ + 1
  let geo := fun z : E × E => geodesic hdB (gamma₁ B hΓB) (c.symm z.1) i (hsrc _) z.2
  let F := fun z => chartPhase B i (geo z)
  obtain ⟨D,hF,hF0,hD⟩ := global_normal_flow_variation hdB hΓB i hi (G _).expands R (by dsimp [R]; positivity)
  change (∀ z s, s ∈ S₁ → HasDerivAt (F z) (spray (christoffelAcceleration m.Γ) (F z s)) s) at hF
  change (∀ z, F z 0 = z) at hF0
  have hfit : ∀ᶠ v in 𝓝 w, ContDiffAt ℝ 1 ψ v ∧ ‖ψ v‖ < R ∧
      (F (ψ v) 0).1 = v.1 ∧ (F (ψ v) 1).1 = v.2 ∧
      ∀ s ∈ S₁, m.g (F (ψ v) s).1 (F (ψ v) s).2 (F (ψ v) s).2 =
        dist (c.symm v.1) (c.symm v.2)^2 := by
    have hR : ‖ψ w‖ < R := by dsimp [R]; linarith
    have H := (hψ.of_le (show (1:WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).eventually (by simp)
    filter_upwards [H,hψfit,hψ.continuousAt.norm (Iio_mem_nhds hR)] with v hv hp hnorm
    have hf₁ : geo (ψ v) 1 = c.symm v.2 := hp.2 (htrg _)
    refine ⟨hv,hnorm,by rw [hF0,hp.1],?_,?_⟩
    · change c (geo (ψ v) 1) = v.2
      rw [hf₁,c.right_inv (htrg _)]
    · intro s hs
      have H := m.geodesic_speed_sq (q := fun u => (F (ψ v) u).1) (u := fun u => (F (ψ v) u).2)
        (fun _ _ => by simp [hdom]) (fun u hu => (phaseFst (hF (ψ v) u hu)).hasDerivWithinAt)
        (fun u hu => (phaseSnd (hF (ψ v) u hu)).hasDerivWithinAt) (ht := hs)
      have hdist := initial_exponential_dist_sq B hsmB hgB hΓB hnB hdB i (c.symm (ψ v).1) (hsrc _) (ψ v).2
      change dist (geo (ψ v) 1) (c.symm (ψ v).1)^2 = _ at hdist
      rw [hf₁,c.right_inv (htrg _),hp.1,dist_comm] at hdist
      dsimp only at H
      rw [hF0,hp.1] at H
      exact H.trans hdist.symm
  have hJac (z : E × E) (hz : ‖z‖ < R) (d : E × E) :
      IsCovariantJacobi m.Γ (F z) (toCovariant m.Γ (F z) (fun s => D z s d)) := by
    apply (phaseJacobi_iff_covariant_on (S := S₁) (fun s hs => (hF z s hs).hasDerivWithinAt)
      (fun s _ => ((hΓB i (F z s).1 (htrg _))).differentiableAt (by simp))
      (fun _ _ => Eventually.of_forall (fun y => m.torsion_free y (by simp [hdom]))) _).mp
    intro s hs
    exact (ContinuousLinearMap.apply ℝ (E × E) d).hasFDerivAt.comp_hasDerivWithinAt s ((hD z hz s hs).1)
  have hfirst {τ : ℝ} {v : ℝ → E × E} {dv : E × E} (hv : HasDerivAt v dv τ)
      (hnear : ∀ᶠ u in 𝓝 τ, ContDiffAt ℝ 1 ψ (v u) ∧ ‖ψ (v u)‖ < R ∧
        (F (ψ (v u)) 0).1 = (v u).1 ∧ (F (ψ (v u)) 1).1 = (v u).2 ∧
        ∀ s ∈ S₁, m.g (F (ψ (v u)) s).1 (F (ψ (v u)) s).2 (F (ψ (v u)) s).2 =
          dist (c.symm (v u).1) (c.symm (v u).2)^2) :
      HasDerivAt (fun u => dist (c.symm (v u).1) (c.symm (v u).2)^2)
        (2*(m.g (F (ψ (v τ)) 1).1 (F (ψ (v τ)) 1).2 dv.2 -
          m.g (F (ψ (v τ)) 0).1 (F (ψ (v τ)) 0).2 dv.1)) τ := by
    let z := ψ (v τ)
    let d := fderiv ℝ ψ (v τ) dv
    have hh := hnear.self_of_nhds
    have hp : HasDerivAt (ψ ∘ v) d τ := (hh.1.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt τ hv
    have J (s : ℝ) (hs : s ∈ S₁) := (hD z hh.2.1 s hs).2
    have he₀ : HasDerivAt (fun u => (v u).1) (D z 0 d).1 τ :=
      (phaseFst ((J 0 zeroI).comp_hasDerivAt τ hp)).congr_of_eventuallyEq (hnear.mono fun _ h => h.2.2.1.symm)
    have he₁ : HasDerivAt (fun u => (v u).2) (D z 1 d).1 τ :=
      (phaseFst ((J 1 oneI).comp_hasDerivAt τ hp)).congr_of_eventuallyEq (hnear.mono fun _ h => h.2.2.2.1.symm)
    have H := phase_first_variation m hp (z := z) rfl (fun _ _ => by simp [hdom])
      (fun s hs => (hF z s hs).hasDerivWithinAt) J (hJac z hh.2.1 d)
      (fun s hs => hnear.mono (fun _ h => (h.2.2.2.2 s hs).symm))
    rw [he₀.unique (phaseFst hv),he₁.unique (phaseSnd hv)] at H
    exact H

  obtain ⟨hr',hr'',hp'⟩ := constructed_line_chord_jets A hsm hg hΓ hsec hd hK hpinch γ hγ a b t ht hrt
  let W (u : ℝ) := ((Q (p u)).1,(Xp u).1)
  have hW : HasDerivAt W (deriv p t • (Q (p t)).2,(Xp t).2) t :=
    ((phaseFst (hQ (p t)).1).scomp t hp').prodMk (phaseFst (hX t ht).1)
  have hxcont : ContinuousAt x t := ((g₀).continuousOn a b t ⟨ht.1.le,ht.2.le⟩).continuousAt
    (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)
  have hpos : ∀ᶠ u in 𝓝 t, 0 < r u := ((lineRadius_lipschitz γ hγ).continuous.continuousAt.comp
    hxcont) (Ioi_mem_nhds hrt)
  have hpnear : ∀ᶠ u in 𝓝 t, HasDerivAt p (deriv p u) u := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2,hpos] with u hu hr
    exact (constructed_line_chord_jets A hsm hg hΓ hsec hd hK hpinch γ hγ a b u hu hr).2.2
  let α := ψ ∘ W
  let z := α t
  let d := fderiv ℝ ψ w (deriv p t • (Q (p t)).2,(Xp t).2)
  have hα : HasDerivAt α d t :=
    (hfit.self_of_nhds.1.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt t hW
  have hzw : ‖z‖ < R := hfit.self_of_nhds.2.1
  let Y := toCovariant m.Γ (F z) (fun s => D z s d)
  have hY : IsCovariantJacobi m.Γ (F z) Y := hJac z hzw d
  have hαfit := hW.continuousAt.eventually hfit
  have hpair : ∀ᶠ u in 𝓝 t,
      m.g (F (α u) 0).1 (F (α u) 0).2 (Q (p u)).2 = 0 ∧
      m.g (F (α u) 1).1 (F (α u) 1).2 (Xp u).2 = r u*deriv r u := by
    filter_upwards [hW.continuousAt.eventually (eventually_eventually_nhds.mpr hfit),
      Ioo_mem_nhds ht.1 ht.2,hpnear,hr'] with u hw hu hpu hru
    let Z (s : ℝ) := ((Q s).1,(Xp u).1)
    have hZ : HasDerivAt Z ((Q (p u)).2,0) (p u) :=
      (phaseFst (hQ (p u)).1).prodMk (hasDerivAt_const (p u) (Xp u).1)
    have hMin := hfirst hZ (hZ.continuousAt.eventually hw)
    have hMin' : HasDerivAt (fun s => dist (γ s) (x u)^2)
        (2*(0-m.g (F (α u) 0).1 (F (α u) 0).2 (Q (p u)).2)) (p u) := by
      simpa only [Z,hQc, hXc,map_zero,ContinuousLinearMap.zero_apply] using hMin
    have hMin0 : IsLocalMin (fun s => dist (γ s) (x u)^2) (p u) := by
      apply (IsMinOn.isLocalMin (s := univ) _ (by simp))
      intro s _
      show dist (γ (p u)) (x u)^2 ≤ dist (γ s) (x u)^2
      exact pow_le_pow_left₀ dist_nonneg (projection_min γ hγ (x u) s) 2
    have hzero : m.g (F (α u) 0).1 (F (α u) 0).2 (Q (p u)).2 = 0 := by
      linarith only [hMin'.deriv,hMin0.deriv_eq_zero]
    refine ⟨hzero,?_⟩
    have hWu : HasDerivAt W (deriv p u • (Q (p u)).2,(Xp u).2) u :=
      ((phaseFst (hQ (p u)).1).scomp u hpu).prodMk (phaseFst (hX u hu).1)
    have H := hfirst hWu (hWu.continuousAt.eventually hw)
    have hf : HasDerivAt (fun s => (r s)^2)
        (2*(m.g (F (α u) 1).1 (F (α u) 1).2 (Xp u).2 -
          m.g (F (α u) 0).1 (F (α u) 0).2 (deriv p u • (Q (p u)).2))) u := by
      simpa only [W,hQc,hXc,r,lineRadius,dist_comm (γ _)] using H
    have h := hf.unique (hru.pow 2)
    rw [map_smul,smul_eq_mul,hzero,mul_zero,sub_zero] at h
    change _ = 2 * r u ^ (2 - 1) * deriv r u at h
    norm_num at h
    linarith only [h]
  have hDα (s : ℝ) (hs : s ∈ S₁) :
      HasDerivAt (fun u => F (α u) s) (D z s d) t := by
    have H : HasFDerivAt (fun v => F v s) (D z s) z := (hD z hzw s hs).2
    exact H.comp_hasDerivAt t hα
  have hY₀ : (Y 0).1 = deriv p t • (Q (p t)).2 := by
    have H : HasDerivAt (fun u => (W u).1) (D z 0 d).1 t :=
      (phaseFst (hDα 0 zeroI)).congr_of_eventuallyEq (hαfit.mono fun _ h => h.2.2.1.symm)
    exact H.unique hW.fst
  have hY₁ : (Y 1).1 = (Xp t).2 := by
    have H : HasDerivAt (fun u => (W u).2) (D z 1 d).1 t :=
      (phaseFst (hDα 1 oneI)).congr_of_eventuallyEq (hαfit.mono fun _ h => h.2.2.2.1.symm)
    exact H.unique hW.snd
  have hpos₀ : (F z 0).1 = (Q (p t)).1 := hαfit.self_of_nhds.2.2.1
  have hpos₁ : (F z 1).1 = (Xp t).1 := hαfit.self_of_nhds.2.2.2.1
  have hJv₀ : m.g (F z 0).1 (F z 0).2 (Y 0).1 = 0 := by
    rw [hY₀,map_smul,hpair.self_of_nhds.1,smul_zero]
  have hJv₁ : m.g (F z 1).1 (F z 1).2 (Y 1).1 = r t*deriv r t := by
    rw [hY₁]; exact hpair.self_of_nhds.2
  have hpair0 : m.g (F z 0).1 (Y 0).2 (Y 0).1 = 0 := by
    have hV := (phaseSnd (hQ (p t)).1).scomp t hp'
    have H := m.pairing_deriv (phaseFst (hDα 0 zeroI)).hasDerivWithinAt
      (by simp [hdom] : (F z 0).1 ∈ m.domain)
      (phaseSnd (hDα 0 zeroI)).hasDerivWithinAt (S := univ) hV.hasDerivWithinAt
    rw [hasDerivWithinAt_univ] at H
    have hder := H.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq (hpair.mono fun _ h => h.1))
    have hcov : (D z 0 d).2 + m.Γ (F z 0).1 (D z 0 d).1 (F z 0).2 = (Y 0).2 := by
      rw [show (D z 0 d).1 = (Y 0).1 from rfl]
      rw [m.torsion_free _ (by simp [hdom])]
      rfl
    change m.g (F z 0).1 _ (Q (p t)).2 + m.g (F z 0).1 (F z 0).2
      (deriv p t • -(m.Γ (Q (p t)).1 (Q (p t)).2 (Q (p t)).2) +
       m.Γ (F z 0).1 (D z 0 d).1 (Q (p t)).2) = 0 at hder
    rw [hcov,show (D z 0 d).1 = (Y 0).1 from rfl,hY₀,hpos₀,map_smul,
      ContinuousLinearMap.smul_apply,smul_neg,neg_add_cancel,map_zero,add_zero] at hder
    rw [hY₀,hpos₀,map_smul,hder,smul_zero]
  have hpair1 : m.g (F z 1).1 (Y 1).2 (Y 1).1 = r t*deriv (deriv r) t+(deriv r t)^2 := by
    have H := m.pairing_deriv (phaseFst (hDα 1 oneI)).hasDerivWithinAt
      (by simp [hdom] : (F z 1).1 ∈ m.domain)
      (phaseSnd (hDα 1 oneI)).hasDerivWithinAt (S := univ) (phaseSnd (hX t ht).1).hasDerivWithinAt
    rw [hasDerivWithinAt_univ] at H
    have hder := H.unique (((hr'.self_of_nhds).mul hr'').congr_of_eventuallyEq (hpair.mono fun _ h => h.2))
    have hcov : (D z 1 d).2 + m.Γ (F z 1).1 (D z 1 d).1 (F z 1).2 = (Y 1).2 := by
      rw [show (D z 1 d).1 = (Y 1).1 from rfl]
      rw [m.torsion_free _ (by simp [hdom])]
      rfl
    change m.g (F z 1).1 _ (Xp t).2 + m.g (F z 1).1 (F z 1).2
      (-(m.Γ (Xp t).1 (Xp t).2 (Xp t).2) + m.Γ (F z 1).1 (D z 1 d).1 (Xp t).2) = _ at hder
    rw [hcov,show (D z 1 d).1 = (Y 1).1 from rfl,hY₁,hpos₁,neg_add_cancel,map_zero,add_zero] at hder
    rw [hY₁,hpos₁]
    linarith only [hder]
  let V := F z
  have hV (s : ℝ) (hs : s ∈ S₁) :
      HasDerivWithinAt V (spray (christoffelAcceleration m.Γ) (V s)) S₁ s :=
    (hF z s hs).hasDerivWithinAt
  have hv0 : m.g (V 0).1 (V 0).2 (V 0).2 = (r t)^2 := by
    have H := hαfit.self_of_nhds.2.2.2.2 0 zeroI
    simpa only [W,hQc,hXc,r,lineRadius,dist_comm (γ _)] using H
  have hC : ContinuousOn (fun s => m.Γ (V s).1 (V s).2) S₁ := by
    have hf : ContinuousOn V S₁ := fun s hs => (hV s hs).continuousWithinAt
    exact (hi.smoothSymbols.continuous.comp_continuousOn (continuous_fst.comp_continuousOn hf)).clm_apply
      (continuous_snd.comp_continuousOn hf)
  obtain ⟨P⟩ := exists_parallelFrame hC
  have hbase : (V 0).1 = 0 := hpos₀.trans hz₀
  have hm (s : ℝ) (hs : s ∈ S₁) (u v : E) :
      m.g (V s).1 (P.P s u) (P.P s v) = ⟪u,v⟫_ℝ := by
    rw [parallel_metric P hV (fun _ _ => by simp [hdom]) u v hs, hbase,hi.metricZero]
  have hpv (s : ℝ) (hs : s ∈ S₁) : P.P s (V 0).2 = (V s).2 := parallel_velocity P hV hs
  let C := fun s => (P.Q s).comp ((curvatureOperator m.Γ (V s).1 (V s).2).comp (P.P s))
  let J := fun s => P.Q s (Y s).1
  let DJ := fun s => P.Q s (Y s).2
  have hEq (s : ℝ) (hs : s ∈ S₁) : HasDerivWithinAt J (DJ s) S₁ s ∧
      HasDerivWithinAt DJ (-(C s (J s))) S₁ s := by
    simpa only [C,J,DJ,one_pow,one_smul,neg_smul,neg_one_smul] using
      jacobi_in_parallel_frame P hY (U := fun s => (V s).2) (l := 1)
        (fun _ _ => (one_smul ℝ _).symm) s hs
  have hinner (s : ℝ) (hs : s ∈ S₁) (u v : E) :
      ⟪P.Q s u,P.Q s v⟫_ℝ = m.g (V s).1 u v := by
    rw [← hm s hs, P.PQ s hs, P.PQ s hs]
  have hCpair (s : ℝ) (hs : s ∈ S₁) (u v : E) : ⟪C s u,v⟫_ℝ =
      m.g (V s).1 (curvatureOperator m.Γ (V s).1 (V s).2 (P.P s u)) (P.P s v) := by
    rw [← hm s hs]
    simp only [C,ContinuousLinearMap.comp_apply,P.PQ s hs]
  have hself (s : ℝ) (hs : s ∈ S₁) (u v : E) : ⟪C s u,v⟫_ℝ = ⟪u,C s v⟫_ℝ := by
    rw [← real_inner_comm u (C s v),hCpair s hs,hCpair s hs]
    exact (riemann_jacobi_self_adjoint m (by simp [hdom]) hi.smoothMetric.contDiffAt
      (hi.smoothSymbols.differentiable (by norm_num) _) (V s).2 (P.P s u) (P.P s v)).trans
      (m.symmetric _ (by simp [hdom]) _ _)
  let e := (r t)⁻¹ • (V 0).2
  have hVnorm : ‖(V 0).2‖ = r t := by
    apply (sq_eq_sq₀ (norm_nonneg _) hrt.le).mp
    rw [← real_inner_self_eq_norm_sq,← hi.metricZero,← hbase,hv0]
  have he : ‖e‖ = 1 := by
    rw [show e = (r t)⁻¹ • (V 0).2 from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      hVnorm,inv_mul_cancel₀ hrt.ne']
  have hker (s : ℝ) (hs : s ∈ S₁) : C s e = 0 := by
    change P.Q s (curvatureOperator m.Γ (V s).1 (V s).2 (P.P s ((r t)⁻¹ • (V 0).2))) = 0
    rw [map_smul,hpv s hs,map_smul,← riemann_jacobi,riemann_same,smul_zero,map_zero]
  have hform (s : ℝ) (hs : s ∈ S₁) (u : E) (hu : ⟪u,e⟫_ℝ = 0) :
      ⟪C s u,u⟫_ℝ ≤ -(r t)^2*‖u‖^2 := by
    have horth : ⟪(V 0).2,u⟫_ℝ = 0 := by
      rw [show e = (r t)⁻¹ • (V 0).2 from rfl,real_inner_smul_right,mul_eq_zero] at hu
      exact (real_inner_comm _ _).trans (hu.resolve_left (inv_ne_zero hrt.ne'))
    rw [hCpair s hs]
    have H := normalAtlas_negOne A hsm G hg hΓ₂ hsec (γ (p t)) (V s).1 (V s).2 (P.P s u)
    change m.g (V s).1 (curvatureOperator m.Γ (V s).1 (V s).2 (P.P s u)) (P.P s u) ≤
      -(m.g (V s).1 (V s).2 (V s).2*m.g (V s).1 (P.P s u) (P.P s u)-
      (m.g (V s).1 (V s).2 (P.P s u))^2) at H
    rw [← hpv s hs,hm s hs,hm s hs,hm s hs,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
      hVnorm,horth,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] at H
    rw [hpv s hs] at H
    simpa only [neg_mul] using H
  have hrad (s : ℝ) (hs : s ∈ S₁) : ⟪J s,e⟫_ℝ = (r t)⁻¹*m.g (V s).1 (V s).2 (Y s).1 := by
    rw [← hm s hs,show J s = P.Q s (Y s).1 from rfl,P.PQ s hs,
      show e = (r t)⁻¹ • (V 0).2 from rfl,map_smul,hpv s hs,map_smul,smul_eq_mul,
      m.symmetric _ (by simp [hdom])]
  have hj₀ : ⟪J 0,e⟫_ℝ = 0 := by rw [hrad 0 zeroI,hJv₀,mul_zero]
  have hj₁ : ⟪J 1,e⟫_ℝ = deriv r t := by
    rw [hrad 1 oneI,hJv₁,← mul_assoc,inv_mul_cancel₀ hrt.ne',one_mul]
  have hnorm0 : ‖J 0‖ = |deriv p t| := by
    apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,show J 0 = P.Q 0 (Y 0).1 from rfl,
      hinner 0 zeroI,hpos₀,hY₀]
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,(hQ (p t)).2,sq_abs]
    ring
  have hnorm1 : ‖J 1‖^2 = dist a b^2 := by
    rw [← real_inner_self_eq_norm_sq,show J 1 = P.Q 1 (Y 1).1 from rfl,
      hinner 1 oneI,hpos₁,hY₁,(hX t ht).2]
  obtain ⟨j,dj,hj⟩ := transverse_freeFoot_endpoints C J DJ e (r t) (deriv r t)
    (deriv (deriv r) t) (deriv p t) (dist a b) he (fun s hs => (hEq s hs).1)
    (fun s hs => (hEq s hs).2) hker hself hform hj₀ hj₁
    ((hinner 0 zeroI _ _).trans hpair0) hnorm0 hnorm1 ((hinner 1 oneI _ _).trans hpair1)
  exact ⟨C,j,dj,hj⟩

end
end KKM.BowditchProjectionSmooth
