import CubicHullChordExclusion
import EinsteinRepeatedAmbientHull

/-! Finite-stage nonattainment and ambient transfer for the cubic hull test. -/

open Filter Metric Set
open scoped Topology InnerProductSpace unitInterval

namespace KKM.CubicHullTheorem

open ShortGeodesicChart HullInterpolation CoordinateCurvature
open CubicHullHeightLimit CubicHullCentroid CubicHullChordExclusion
open ManifoldLength GaussLemma VariationalFlow

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [ProperSpace E]

omit [FiniteDimensional ℝ E] in
private theorem eventually_competitor_beats_generators
    {Γ : E → E →L[ℝ] E →L[ℝ] E} (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (c : Coordinates E) (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (hSym : ∀ᶠ X in 𝓝 (0 : E), ∀ V W, Γ X V W = Γ X W V)
    (hRad : ∀ᶠ X in 𝓝 (0 : E), Γ X X X = 0)
    (a b : E) (hxa : c.x a = 1) (hya : c.y a = 0) (hxb : c.x b = 0) (hyb : c.y b = 1)
    (hna : c.normal a = 0) (hnb : c.normal b = 0) (hha : c.height a = 0) (hhb : c.height b = 0)
    (hplane : ∀ X : E, X - c.normal X = c.x X • a + c.y X • b)
    {ε : ℝ} (hε : 0 ≤ ε) :
    let u := c.height (riemann Γ 0 a b a) / 3
    let v := c.height (riemann Γ 0 a b b) / 3
    ε * (‖a‖ + ‖b‖)^2 < max ((v-u)/18) (max (-v/18) (u/18)) →
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ p ∈ radialGenerators r a b,
      ¬ IsMaxOn (fun x => objective c r u v ε (r⁻¹ • x))
        (closure (shortHull g (radialGenerators r a b))) p := by
  intro u v hgap
  let R := ‖a‖ + ‖b‖
  obtain ⟨h₀,h₁,h₂⟩ := centroid_corrected_limits g c hΓ hzero hSym hRad a b
    hxa hya hxb hyb hna hnb hha hhb hplane
  have hm := centroid_mem_closed_hull g hΓ.continuousAt a b
  have hvia (P : ℝ → E) (z : ℝ)
      (hP : ∀ᶠ r : ℝ in 𝓝[>] 0, P r ∈ closure (shortHull g (radialGenerators r a b)))
      (hz : Tendsto (fun r : ℝ => c.correctedHeight r u v (r⁻¹ • P r)) (𝓝[>] 0) (𝓝 z))
      (h : ε * R^2 < z) :
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ p ∈ closure (shortHull g (radialGenerators r a b)),
        ε * R^2 < objective c r u v ε (r⁻¹ • p) := by
    filter_upwards [hP,hz.eventually (Ioi_mem_nhds h)] with r hp hr
    refine ⟨P r,hp,hr.trans_le ?_⟩
    unfold objective
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  have htest : ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ p ∈ closure (shortHull g (radialGenerators r a b)),
      ε * R^2 < objective c r u v ε (r⁻¹ • p) := by
    rcases lt_max_iff.mp hgap with h | h
    · exact hvia _ _ (hm.mono fun _ hi => hi.1) h₀ h
    · rcases lt_max_iff.mp h with h | h
      · exact hvia _ _ (hm.mono fun _ hi => hi.2.1) h₁ h
      · exact hvia _ _ (hm.mono fun _ hi => hi.2.2) h₂ h
  filter_upwards [htest,self_mem_nhdsWithin] with r h hr
  obtain ⟨p,hp,hval⟩ := h
  have hpos : 0 < r := hr
  have hs (d : E) : r⁻¹ • (r • d) = d := by
    rw [smul_smul,inv_mul_cancel₀ hpos.ne',one_smul]
  have hle (x : E) (hx : x ∈ radialGenerators r a b) :
      objective c r u v ε (r⁻¹ • x) ≤ ε * R^2 := by
    rcases (show x = 0 ∨ x = r • a ∨ x = r • b by simpa [radialGenerators] using hx) with rfl | rfl | rfl
    · simpa [objective,Coordinates.correctedHeight] using
        (show 0 ≤ ε * R^2 by positivity)
    · simpa [hs,objective,Coordinates.correctedHeight,hha,hna,hya] using mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ R)).mpr
          (le_add_of_nonneg_right (norm_nonneg b))) hε
    · simpa [hs,objective,Coordinates.correctedHeight,hhb,hnb,hxb] using mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ R)).mpr
          (le_add_of_nonneg_left (norm_nonneg a))) hε
  intro x hx hmax
  exact (not_lt_of_ge ((hmax hp).trans (hle x hx))) hval

/-- Finite-stage nonattainment for small radial triples in the short chart,
with an explicit chord-extreme witness in the compact closure. -/
theorem eventually_shortHull_nonclosed
    {Γ : E → E →L[ℝ] E →L[ℝ] E} (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (c : Coordinates E) (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (hSym : ∀ᶠ X in 𝓝 (0 : E), ∀ V W, Γ X V W = Γ X W V)
    (hRad : ∀ᶠ X in 𝓝 (0 : E), Γ X X X = 0)
    (a b : E) (hxa : c.x a = 1) (hya : c.y a = 0) (hxb : c.x b = 0) (hyb : c.y b = 1)
    (hna : c.normal a = 0) (hnb : c.normal b = 0) (hha : c.height a = 0) (hhb : c.height b = 0)
    (hplane : ∀ X : E, X - c.normal X = c.x X • a + c.y X • b)
    (hcurv : c.height (riemann Γ 0 a b a) ≠ 0 ∨ c.height (riemann Γ 0 a b b) ≠ 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let H := shortHull g (radialGenerators r a b)
      let Q := closure H
      IsCompact Q ∧ ¬ IsClosed H ∧ ∃ p ∈ Q, p ∉ H ∧
        ∀ ab : E × E, ab.1 ∈ Q → ab.2 ∈ Q → ab.1 ≠ ab.2 →
          ∀ t ∈ Ioo (0 : ℝ) 1, g.segment ab t ≠ p := by
  let u := c.height (riemann Γ 0 a b a) / 3
  let v := c.height (riemann Γ 0 a b b) / 3
  let k := if 0 ≤ (v-u)*u*v then (1 : ℝ) else -1
  let d : Coordinates E := { c with height := k • c.height }
  let U := d.height (riemann Γ 0 a b a) / 3
  let V := d.height (riemann Γ 0 a b b) / 3
  let R := ‖a‖ + ‖b‖
  have hU : U = k*u := by simp [U,u,d,smul_eq_mul,mul_div_assoc]
  have hV : V = k*v := by simp [V,v,d,smul_eq_mul,mul_div_assoc]
  have hk : k ≠ 0 := by dsimp [k]; split <;> norm_num
  have hsign : 0 ≤ (V-U)*U*V := by
    rw [hU,hV]
    dsimp [k]
    split_ifs with h
    · simpa using h
    · have hp : 0 ≤ -((v-u)*u*v) := neg_nonneg.mpr (le_of_not_ge h)
      convert hp using 1
      ring
  have hUV : U ≠ 0 ∨ V ≠ 0 := by
    rw [hU,hV]
    exact hcurv.imp (fun h => mul_ne_zero hk (div_ne_zero h (by norm_num)))
      (fun h => mul_ne_zero hk (div_ne_zero h (by norm_num)))
  obtain ⟨ε,hε,hgap⟩ := exists_localizing_weight hUV R
  have hda : d.height a = 0 := by simp [d,hha]
  have hdb : d.height b = 0 := by simp [d,hhb]
  have hmax := eventually_exists_maximizer g d hΓ.continuousAt a b U V ε
  have hno := eventually_maximizers_exclude_open_chords g d hΓ hzero hSym hRad a b
    hxa hya hxb hyb hna hnb hda hdb hplane hε hsign hgap
  have hgen := eventually_competitor_beats_generators g d hΓ hzero hSym hRad a b
    hxa hya hxb hyb hna hnb hda hdb hplane hε.le hgap
  have htrap := eventually_radial_hull_trap g hΓ.continuousAt
    (show 0 ≤ R by positivity) (le_add_of_nonneg_right (norm_nonneg b)) (le_add_of_nonneg_left (norm_nonneg a))
  filter_upwards [hmax,hno,hgen,htrap,self_mem_nhdsWithin] with r hm hn hg ht hr
  obtain ⟨p,hp,hmaxp⟩ := hm
  let H := shortHull g (radialGenerators r a b)
  let Q := closure H
  have hpos : 0 < r := hr
  have hball : Q ⊆ closedBall (0 : E) (r*R) := by
    intro x hx
    have hs : r • (r⁻¹ • x) = x := by rw [smul_smul,mul_inv_cancel₀ hpos.ne',one_smul]
    rw [mem_closedBall,dist_zero_right]
    calc
      ‖x‖ = ‖r • (r⁻¹ • x)‖ := congrArg norm hs.symm
      _ = r * ‖r⁻¹ • x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ht.1 x hx) hpos.le
  have hext (ab : E × E) (h₀ : ab.1 ∈ Q) (h₁ : ab.2 ∈ Q) (hne : ab.1 ≠ ab.2)
      (t : ℝ) (htt : t ∈ Ioo (0 : ℝ) 1) : g.segment ab t ≠ p :=
    fun he => hn ab h₀ h₁ hne t htt (he.symm ▸ hmaxp)
  have homit : p ∉ H := GibbonsHawkingFamily.outside_hull_of_no_chord g _ _
    (fun h => hg p h hmaxp) (fun x hx y hy => (ht.2 (x,y) hx hy).1)
    (fun x hx y hy => hext (x,y) hx hy)
  refine ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hball, ?_, p,hp,homit,hext⟩
  intro hc
  apply homit
  change p ∈ shortHull g (radialGenerators r a b)
  rwa [← hc.closure_eq]

section Ambient

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]

omit [FiniteDimensional ℝ E] [ProperSpace E] in
/-- Transport the specified omitted extreme point to the ambient minimizing hull. -/
theorem ambient_hull_transfer_point (A : MetricAtlas ι E M) (i : ι)
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) (0 : E))
    (G : Set E) (hcompact : IsCompact (closure (shortHull g G)))
    (hdom : closure (shortHull g G) ⊆ (A.chart i).target)
    (hseg : ∀ ab : E × E, ab.1 ∈ closure (shortHull g G) → ab.2 ∈ closure (shortHull g G) →
      ab ∈ g.segmentDomain ∧ ∀ t ∈ Icc 0 1, g.segment ab t ∈ closure (shortHull g G))
    (hagree : ∀ ab : E × E, ab.1 ∈ closure (shortHull g G) → ab.2 ∈ closure (shortHull g G) →
      let F := (A.chart i).symm
      ∃ C : AffineChord A (F ab.1) (F ab.2), C.Minimizing ∧
        EqOn C.pos (F ∘ g.segment ab) times ∧
        ∀ D : AffineChord A (F ab.1) (F ab.2), D.Minimizing → EqOn D.pos C.pos times)
    {p : E} (hp : p ∈ closure (shortHull g G)) (homit : p ∉ shortHull g G)
    (hno : ∀ ab : E × E, ab.1 ∈ closure (shortHull g G) → ab.2 ∈ closure (shortHull g G) →
      ab.1 ≠ ab.2 → ∀ t ∈ Ioo (0 : ℝ) 1, g.segment ab t ≠ p) :
    let H := EinsteinRepeatedAmbientHull.hull A ((A.chart i).symm '' G)
    IsCompact (closure H) ∧ ¬ IsClosed H ∧
    (A.chart i).symm p ∈ closure H ∧ (A.chart i).symm p ∉ H ∧
    (∀ x ∈ closure H, ∀ y ∈ closure H, x ≠ y →
      ∀ D : AffineChord A x y, D.Minimizing → ∀ t ∈ Ioo (0 : ℝ) 1,
        D.pos t ≠ (A.chart i).symm p) ∧
    closure H = (A.chart i).symm '' closure (shortHull g G) := by
  classical
  let F := (A.chart i).symm
  let Q := closure (shortHull g G)
  let S := shortHull g G
  let interp := fun a b : E => fun t : I =>
    if (a,b) ∈ g.segmentDomain then g.segment (a,b) t else a
  let stage := HullStageDescent.stage interp G
  have hstage (n : ℕ) : EinsteinRepeatedAmbientHull.stage A (F '' G) n = F '' stage n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hmem (x : E) (hx : x ∈ stage n) : x ∈ Q :=
        subset_closure (mem_iUnion.mpr ⟨n,hx⟩)
      apply Subset.antisymm
      · intro x hx
        rcases hx with hx | ⟨a,ha,b,hb,D,hD,t,ht,rfl⟩
        · obtain ⟨y,hy,rfl⟩ := show x ∈ F '' stage n from ih ▸ hx
          exact ⟨y,Or.inl hy,rfl⟩
        · rw [ih] at ha hb
          obtain ⟨a,ha,rfl⟩ := ha
          obtain ⟨b,hb,rfl⟩ := hb
          let s : I := ⟨t,ht⟩
          have haQ := hmem a ha
          have hbQ := hmem b hb
          obtain ⟨C,_,hC,huniq⟩ := hagree (a,b) haQ hbQ
          exact ⟨g.segment (a,b) t,Or.inr ⟨a,ha,b,hb,s,if_pos (hseg (a,b) haQ hbQ).1⟩,
            ((huniq D hD ht).trans (hC ht)).symm⟩
      · rintro _ ⟨x,hx,rfl⟩
        rcases hx with hx | ⟨a,ha,b,hb,s,hs⟩
        · exact Or.inl (ih.symm ▸ mem_image_of_mem F hx)
        · have haQ := hmem a ha
          have hbQ := hmem b hb
          change (if (a,b) ∈ g.segmentDomain then g.segment (a,b) s else a) = x at hs
          rw [if_pos (hseg (a,b) haQ hbQ).1] at hs
          obtain ⟨C,hmin,hC,_⟩ := hagree (a,b) haQ hbQ
          exact Or.inr ⟨F a,ih.symm ▸ mem_image_of_mem F ha,
            F b,ih.symm ▸ mem_image_of_mem F hb,C,hmin,s,s.property,
            (hC s.property).trans (congrArg F hs)⟩
  have hHull : EinsteinRepeatedAmbientHull.hull A (F '' G) = F '' S := by
    change (⋃ n, EinsteinRepeatedAmbientHull.stage A (F '' G) n) = F '' ⋃ n, stage n
    simp only [hstage,image_iUnion]
  have hcont : ContinuousOn F Q := (A.chart i).continuousOn_symm.mono hdom
  have hC : IsCompact (F '' Q) := hcompact.image_of_continuousOn hcont
  have hClosure : closure (F '' S) = F '' Q := by
    apply Subset.antisymm
    · exact closure_minimal (image_mono subset_closure) hC.isClosed
    · rintro _ ⟨x,hx,rfl⟩
      exact (hcont x hx).mono subset_closure |>.mem_closure hx (mapsTo_image _ _)
  have hmiss : F p ∉ F '' S := by
    rintro ⟨x,hx,hEq⟩
    have hx' := (A.chart i).symm.injOn (hdom (subset_closure hx)) (hdom hp) hEq
    exact homit (hx' ▸ hx)
  dsimp only
  rw [hHull,hClosure]
  refine ⟨hC,?_,mem_image_of_mem F hp,hmiss,?_,rfl⟩
  · intro hclosed
    exact hmiss (hclosed.closure_eq ▸ (hClosure.symm ▸ mem_image_of_mem F hp))
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hne D hD t ht hEq
    obtain ⟨C,_,hCpos,huniq⟩ := hagree (x,y) hx hy
    have hti := Ioo_subset_Icc_self ht
    have he := ((huniq D hD hti).trans (hCpos hti)).symm.trans hEq
    exact hno (x,y) hx hy (fun h => hne (congrArg F h)) t ht
      ((A.chart i).symm.injOn (hdom ((hseg (x,y) hx hy).2 t hti)) (hdom hp) he)

omit [FiniteDimensional ℝ E] [ProperSpace E] in
/-- Transport the short hull and an omitted extreme point to the ambient minimizing hull. -/
theorem ambient_hull_transfer (A : MetricAtlas ι E M) (i : ι)
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) (0 : E))
    (G : Set E) (hcompact : IsCompact (closure (shortHull g G)))
    (hdom : closure (shortHull g G) ⊆ (A.chart i).target)
    (hseg : ∀ ab : E × E, ab.1 ∈ closure (shortHull g G) → ab.2 ∈ closure (shortHull g G) →
      ab ∈ g.segmentDomain ∧ ∀ t ∈ Icc 0 1, g.segment ab t ∈ closure (shortHull g G))
    (hagree : ∀ ab : E × E, ab.1 ∈ closure (shortHull g G) → ab.2 ∈ closure (shortHull g G) →
      let F := (A.chart i).symm
      ∃ C : AffineChord A (F ab.1) (F ab.2), C.Minimizing ∧
        EqOn C.pos (F ∘ g.segment ab) times ∧
        ∀ D : AffineChord A (F ab.1) (F ab.2), D.Minimizing → EqOn D.pos C.pos times)
    {p : E} (hp : p ∈ closure (shortHull g G)) (homit : p ∉ shortHull g G)
    (hno : ∀ ab : E × E, ab.1 ∈ closure (shortHull g G) → ab.2 ∈ closure (shortHull g G) →
      ab.1 ≠ ab.2 → ∀ t ∈ Ioo (0 : ℝ) 1, g.segment ab t ≠ p) :
    let H := EinsteinRepeatedAmbientHull.hull A ((A.chart i).symm '' G)
    (IsCompact (closure H) ∧ ¬ IsClosed H ∧
      ∃ q ∈ closure H, q ∉ H ∧
        ∀ x ∈ closure H, ∀ y ∈ closure H, x ≠ y →
          ∀ D : AffineChord A x y, D.Minimizing → ∀ t ∈ Ioo (0 : ℝ) 1, D.pos t ≠ q) ∧
    closure H = (A.chart i).symm '' closure (shortHull g G) := by
  obtain ⟨hc,hnc,hq,ho,he,hcl⟩ :=
    ambient_hull_transfer_point A i g G hcompact hdom hseg hagree hp homit hno
  exact ⟨⟨hc,hnc,(A.chart i).symm p,hq,ho,he⟩,hcl⟩

/-- The cubic three-point test for ambient minimizing segments.
The atlas chart is centered and normal, with regularity and normalization
as in the coordinate theorem. Ambient competitors may leave the chart. -/
theorem eventually_ambientHull_nonclosed (A : MetricAtlas ι E M) (i : ι)
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ 0) (hzero : (A.metric i).Γ 0 = 0)
    (hRad : ∀ᶠ X in 𝓝 (0 : E), (A.metric i).Γ X X X = 0)
    (hcenter : (0 : E) ∈ (A.chart i).target)
    (hmetric : ∀ X : E, (A.metric i).g 0 X X = ‖X‖^2)
    (c : Coordinates E) (a b : E)
    (hxa : c.x a = 1) (hya : c.y a = 0) (hxb : c.x b = 0) (hyb : c.y b = 1)
    (hna : c.normal a = 0) (hnb : c.normal b = 0) (hha : c.height a = 0) (hhb : c.height b = 0)
    (hplane : ∀ X : E, X - c.normal X = c.x X • a + c.y X • b)
    (hcurv : c.height (riemann (A.metric i).Γ 0 a b a) ≠ 0 ∨
      c.height (riemann (A.metric i).Γ 0 a b b) ≠ 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let H := EinsteinRepeatedAmbientHull.hull A ((A.chart i).symm '' radialGenerators r a b)
      IsCompact (closure H) ∧ ¬ IsClosed H ∧
        ∃ q ∈ closure H, q ∉ H ∧
          ∀ x ∈ closure H, ∀ y ∈ closure H, x ≠ y →
            ∀ D : AffineChord A x y, D.Minimizing → ∀ t ∈ Ioo (0 : ℝ) 1, D.pos t ≠ q := by
  let m := A.metric i
  have hmOpen : IsOpen m.domain := A.domain i ▸ (A.chart i).open_target
  have hm0 : (0 : E) ∈ m.domain := A.domain i ▸ hcenter
  have hsym : ∀ᶠ X in 𝓝 (0 : E), ∀ V W, m.Γ X V W = m.Γ X W V :=
    eventually_of_mem (hmOpen.mem_nhds hm0) fun _ hx => m.torsion_free _ hx
  have hH := eventually_shortHull_nonclosed g c hΓ hzero hsym hRad a b
    hxa hya hxb hyb hna hnb hha hhb hplane hcurv
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp (eventually_ambient_chords g hΓ hcenter hmetric)
  let R := ‖a‖ + ‖b‖
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r * R < ρ := by
    have h : ContinuousAt (fun r : ℝ => r * R) 0 := by fun_prop
    exact nhdsWithin_le_nhds (h.tendsto.eventually (Iio_mem_nhds (by simpa using hρ)))
  have ht := eventually_radial_hull_trap g hΓ.continuousAt
    (show 0 ≤ R by positivity) (le_add_of_nonneg_right (norm_nonneg b)) (le_add_of_nonneg_left (norm_nonneg a))
  filter_upwards [hH,ht,hsmall,self_mem_nhdsWithin] with r h ht hrs hri
  obtain ⟨hcompact,_,p,hp,homit,hno⟩ := h
  let G := radialGenerators r a b
  let Q := closure (shortHull g G)
  have hrp : 0 < r := hri
  have hn (x : E) (hx : x ∈ Q) : dist x 0 < ρ := by
    have hs : r • (r⁻¹ • x) = x := by rw [smul_smul,mul_inv_cancel₀ hrp.ne',one_smul]
    rw [dist_zero_right]
    calc
      ‖x‖ = ‖r • (r⁻¹ • x)‖ := congrArg norm hs.symm
      _ = r * ‖r⁻¹ • x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrp]
      _ ≤ r * R := mul_le_mul_of_nonneg_left (ht.1 x hx) hrp.le
      _ < ρ := hrs
  have hab (ab : E × E) (h₀ : ab.1 ∈ Q) (h₁ : ab.2 ∈ Q) : ab ∈ ball (0,0) ρ := by
    change max (dist ab.1 0) (dist ab.2 0) < ρ
    exact max_lt_iff.mpr ⟨hn _ h₀,hn _ h₁⟩
  refine (ambient_hull_transfer A i g G hcompact (fun x hx => (hball (hab (x,x) hx hx)).1)
    ht.2 ?_ hp homit hno).1
  intro ab h₀ h₁
  obtain ⟨_,_,C,hC,hpos,_,_,huniq⟩ := hball (hab ab h₀ h₁)
  exact ⟨C,hC,hpos,huniq⟩

end Ambient

/-- Dual coordinates of an oblique generator pair. The height can be any
continuous covector vanishing on the two generators. -/
def generatorCoordinates (a b : E) (height : E →L[ℝ] ℝ) : Coordinates E :=
  let k := ⟪a,b⟫_ℝ / ⟪a,a⟫_ℝ
  let B := b - k • a
  let y := (⟪B,B⟫_ℝ)⁻¹ • innerSL ℝ B
  let x := (⟪a,a⟫_ℝ)⁻¹ • innerSL ℝ a - k • y
  ⟨x,y,ContinuousLinearMap.id ℝ E - (x.smulRight a + y.smulRight b),height⟩

omit [CompleteSpace E] [FiniteDimensional ℝ E] [ProperSpace E] in
theorem generatorCoordinates_spec (a b : E) (height : E →L[ℝ] ℝ) (ha : a ≠ 0)
    (hb : ∀ k : ℝ, b ≠ k • a) :
    let c := generatorCoordinates a b height
    c.x a = 1 ∧ c.y a = 0 ∧ c.x b = 0 ∧ c.y b = 1 ∧
    c.normal a = 0 ∧ c.normal b = 0 ∧
    ∀ X, X - c.normal X = c.x X • a + c.y X • b := by
  let k := ⟪a,b⟫_ℝ / ⟪a,a⟫_ℝ
  let B := b - k • a
  let c := generatorCoordinates a b height
  have haa : ⟪a,a⟫_ℝ ≠ 0 := by rwa [real_inner_self_eq_norm_sq,pow_ne_zero_iff two_ne_zero,norm_ne_zero_iff]
  have hB : B ≠ 0 := fun h => hb k (sub_eq_zero.mp h)
  have hBB : ⟪B,B⟫_ℝ ≠ 0 := by rwa [real_inner_self_eq_norm_sq,pow_ne_zero_iff two_ne_zero,norm_ne_zero_iff]
  have hab : ⟪a,b⟫_ℝ = k * ⟪a,a⟫_ℝ := by dsimp [k]; field_simp
  have hBa : ⟪B,a⟫_ℝ = 0 := by
    simp only [B,inner_sub_left,real_inner_smul_left]
    rw [real_inner_comm a b,hab,sub_self]
  have hBb : ⟪B,b⟫_ℝ = ⟪B,B⟫_ℝ := by
    calc
      ⟪B,b⟫_ℝ = ⟪B,b⟫_ℝ - k * ⟪B,a⟫_ℝ := by rw [hBa,mul_zero,sub_zero]
      _ = ⟪B,B⟫_ℝ := by
        change ⟪B,b⟫_ℝ - k * ⟪B,a⟫_ℝ = ⟪B,b-k • a⟫_ℝ
        rw [inner_sub_right,real_inner_smul_right]
  have hya : c.y a = 0 := by change (⟪B,B⟫_ℝ)⁻¹ * ⟪B,a⟫_ℝ = 0; rw [hBa,mul_zero]
  have hyb : c.y b = 1 := by
    change (⟪B,B⟫_ℝ)⁻¹ * ⟪B,b⟫_ℝ = 1
    rw [hBb,inv_mul_cancel₀ hBB]
  have hxa : c.x a = 1 := by
    change (⟪a,a⟫_ℝ)⁻¹ * ⟪a,a⟫_ℝ - k * c.y a = 1
    rw [hya,mul_zero,sub_zero,inv_mul_cancel₀ haa]
  have hxb : c.x b = 0 := by
    change (⟪a,a⟫_ℝ)⁻¹ * ⟪a,b⟫_ℝ - k * c.y b = 0
    rw [hyb,mul_one,hab]
    field_simp
  have hc (X : E) : c.normal X = X - (c.x X • a + c.y X • b) := rfl
  change c.x a = 1 ∧ c.y a = 0 ∧ c.x b = 0 ∧ c.y b = 1 ∧
    c.normal a = 0 ∧ c.normal b = 0 ∧ _
  exact ⟨hxa,hya,hxb,hyb,
    by simp [hc,hxa,hya],by simp [hc,hxb,hyb],fun X => by rw [hc,sub_sub_cancel]⟩

section Ambient

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]

/-- An arbitrary independent pair is allowed in the pointwise cubic
test. A covector witnessing curvature transverse to its plane can be
chosen from the nonzero normal projection. -/
theorem eventually_ambientHull_nonclosed_of_transverse (A : MetricAtlas ι E M) (i : ι)
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ 0) (hzero : (A.metric i).Γ 0 = 0)
    (hRad : ∀ᶠ X in 𝓝 (0 : E), (A.metric i).Γ X X X = 0)
    (hcenter : (0 : E) ∈ (A.chart i).target)
    (hmetric : ∀ X : E, (A.metric i).g 0 X X = ‖X‖^2)
    (a b : E) (ha : a ≠ 0) (hb : ∀ k : ℝ, b ≠ k • a)
    (hn : ∃ height : E →L[ℝ] ℝ, height a = 0 ∧ height b = 0 ∧
      (height (riemann (A.metric i).Γ 0 a b a) ≠ 0 ∨
        height (riemann (A.metric i).Γ 0 a b b) ≠ 0)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let H := EinsteinRepeatedAmbientHull.hull A ((A.chart i).symm '' radialGenerators r a b)
      IsCompact (closure H) ∧ ¬ IsClosed H ∧
        ∃ q ∈ closure H, q ∉ H ∧
          ∀ x ∈ closure H, ∀ y ∈ closure H, x ≠ y →
            ∀ D : AffineChord A x y, D.Minimizing → ∀ t ∈ Ioo (0 : ℝ) 1, D.pos t ≠ q := by
  obtain ⟨height,hha,hhb,hcurv⟩ := hn
  obtain ⟨hxa,hya,hxb,hyb,hna,hnb,hplane⟩ := generatorCoordinates_spec a b height ha hb
  exact eventually_ambientHull_nonclosed A i g hΓ hzero hRad hcenter hmetric
    (generatorCoordinates a b height) a b hxa hya hxb hyb hna hnb hha hhb hplane hcurv

end Ambient

omit [CompleteSpace E] [FiniteDimensional ℝ E] [ProperSpace E] in
/-- The normal-coordinate ray is the actual geodesic starting at the
center. In particular, its unit-time endpoint is the coordinate vector. -/
theorem eventually_normal_radial_endpoint
    {Γ : E → E →L[ℝ] E →L[ℝ] E} (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (hRad : ∀ᶠ X in 𝓝 (0 : E), Γ X X X = 0) :
    ∀ᶠ v : E in 𝓝 0, (0,v) ∈ g.source ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      g.path (0,v) t = (t • v,v) := by
  obtain ⟨K,S,hS,hL⟩ :=
    ((christoffel_spray_contDiffAt hΓ).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).exists_lipschitzOnWith
  have hS' : ∀ᶠ z in 𝓝 ((0,0) : E × E), z ∈ S := hS
  have hf : Tendsto (Prod.fst : E × E → E) (𝓝 ((0,0) : E × E)) (𝓝 (0 : E)) :=
    continuous_fst.continuousAt
  have hR' : ∀ᶠ z : E × E in 𝓝 ((0,0) : E × E), Γ z.1 z.1 z.1 = 0 := hf.eventually hRad
  obtain ⟨R,hR,hRS⟩ := Metric.mem_nhds_iff.mp (hS'.and hR')
  have hnear : Tendsto (fun v : E => ((0 : E),v)) (𝓝 0) (𝓝 ((0,0) : E × E)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hnear.eventually (g.source_open.mem_nhds g.rest_mem),
    hnear.eventually (shortExponential_phase_stays_near g hS),ball_mem_nhds (0 : E) hR]
    with v hv hg hvR
  have hball (t : ℝ) (ht : t ∈ Icc 0 1) : (t • v,v) ∈ ball ((0,0) : E × E) R := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right,dist_zero_right]
    have h := show ‖v‖ < R by simpa only [mem_ball,dist_zero_right] using hvR
    exact ⟨(by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt h),h⟩
  have hline (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun s : ℝ => (s • v,v))
        (spray (christoffelAcceleration Γ) (t • v,v)) (Icc 0 1) t := by
    have ha : Γ (t • v) v v = 0 := by
      by_cases h : t = 0
      · simp [h,hzero]
      · have he := (hRS (hball t ht)).2
        change Γ (t • v) (t • v) (t • v) = 0 at he
        simp only [map_smul,ContinuousLinearMap.smul_apply,smul_smul] at he
        exact (smul_eq_zero.mp he).resolve_left (mul_ne_zero h h)
    have hder := ((hasDerivAt_id t).smul_const v).prodMk (hasDerivAt_const t v)
    simpa only [spray,christoffelAcceleration,ha,neg_zero,id_eq,one_smul] using hder.hasDerivWithinAt
  refine ⟨hv,?_⟩
  apply ODE_solution_unique_of_mem_Icc_right
    (v := fun _ => spray (christoffelAcceleration Γ)) (s := fun _ => S) (K := K)
    (fun _ _ => hL)
    (fun t ht => (g.follows _ hv t ht).continuousWithinAt)
    (fun t ht => (g.follows _ hv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => hg t (Ico_subset_Icc_self ht))
    (fun t ht => (hline t ht).continuousWithinAt)
    (fun t ht => (hline t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => (hRS (hball t (Ico_subset_Icc_self ht))).1)
  rw [g.initial _ hv,zero_smul]

section ExponentialGenerators

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]

/-- The pointwise theorem with its two-plane hypothesis and its actual
radial exponential generators. -/
theorem eventually_ambient_exponential_hull_nonclosed (A : MetricAtlas ι E M) (i : ι)
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ 0) (hzero : (A.metric i).Γ 0 = 0)
    (hRad : ∀ᶠ X in 𝓝 (0 : E), (A.metric i).Γ X X X = 0)
    (hcenter : (0 : E) ∈ (A.chart i).target)
    (hmetric : ∀ X : E, (A.metric i).g 0 X X = ‖X‖^2)
    (a b : E) (ha : a ≠ 0) (hb : ∀ k : ℝ, b ≠ k • a)
    (hcurv : let L := Submodule.span ℝ ({a,b} : Set E)
      riemann (A.metric i).Γ 0 a b a ∉ L ∨ riemann (A.metric i).Γ 0 a b b ∉ L) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let exp := fun v : E => (A.chart i).symm (g.endpoint (0,v))
      let H := EinsteinRepeatedAmbientHull.hull A ({exp 0,exp (r • a),exp (r • b)} : Set M)
      IsCompact (closure H) ∧ ¬ IsClosed H ∧
        ∃ q ∈ closure H, q ∉ H ∧
          ∀ x ∈ closure H, ∀ y ∈ closure H, x ≠ y →
            ∀ D : AffineChord A x y, D.Minimizing → ∀ t ∈ Ioo (0 : ℝ) 1, D.pos t ≠ q := by
  let c := generatorCoordinates a b (0 : E →L[ℝ] ℝ)
  let L := Submodule.span ℝ ({a,b} : Set E)
  obtain ⟨_,_,_,_,hna,hnb,hplane⟩ := generatorCoordinates_spec a b 0 ha hb
  change c.normal a = 0 at hna
  change c.normal b = 0 at hnb
  change ∀ X, X - c.normal X = c.x X • a + c.y X • b at hplane
  have hsep (z : E) (hz : z ∉ L) :
      ∃ f : E →L[ℝ] ℝ, f a = 0 ∧ f b = 0 ∧ f z ≠ 0 := by
    let f := (innerSL ℝ (c.normal z)).comp c.normal
    refine ⟨f,by simp [f,hna],by simp [f,hnb],?_⟩
    have hn : c.normal z ≠ 0 := by
      intro he
      apply hz
      have hsum : z = c.x z • a + c.y z • b := by simpa only [he,sub_zero] using hplane z
      exact Submodule.mem_span_pair.mpr ⟨c.x z,c.y z,hsum.symm⟩
    simpa only [f,ContinuousLinearMap.comp_apply,innerSL_apply,real_inner_self_eq_norm_sq] using
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))
  have hTest : ∃ f : E →L[ℝ] ℝ, f a = 0 ∧ f b = 0 ∧
      (f (riemann (A.metric i).Γ 0 a b a) ≠ 0 ∨ f (riemann (A.metric i).Γ 0 a b b) ≠ 0) := by
    rcases hcurv with hc | hc
    · obtain ⟨f,hfa,hfb,hf⟩ := hsep _ hc
      exact ⟨f,hfa,hfb,Or.inl hf⟩
    · obtain ⟨f,hfa,hfb,hf⟩ := hsep _ hc
      exact ⟨f,hfa,hfb,Or.inr hf⟩
  have h := eventually_ambientHull_nonclosed_of_transverse A i g hΓ hzero hRad hcenter hmetric
    a b ha hb hTest
  have hradial := eventually_normal_radial_endpoint g hΓ hzero hRad
  have hAt (v : E) : ∀ᶠ r : ℝ in 𝓝[>] 0, g.endpoint (0,r • v) = r • v := by
    have hc : Continuous (fun r : ℝ => r • v) := by fun_prop
    have ht : Tendsto (fun r : ℝ => r • v) (𝓝[>] 0) (𝓝 (0 : E)) := by
      simpa only [zero_smul] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    filter_upwards [ht.eventually hradial] with r hr
    simpa only [ShortExponential.endpoint,one_smul] using
      congrArg Prod.fst (hr.2 1 (by simp))
  filter_upwards [h,hAt a,hAt b] with r h ha' hb'
  have hz := g.endpoint_at_rest
  simpa only [ha',hb',hz,radialGenerators,image_insert_eq,image_singleton] using h

end ExponentialGenerators

#print axioms KKM.CubicHullTheorem.eventually_shortHull_nonclosed
#print axioms KKM.CubicHullTheorem.eventually_ambientHull_nonclosed
#print axioms KKM.CubicHullTheorem.eventually_ambient_exponential_hull_nonclosed

end
end KKM.CubicHullTheorem
