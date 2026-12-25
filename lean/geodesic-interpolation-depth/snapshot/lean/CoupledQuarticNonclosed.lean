import CoupledQuarticCurvature
import MaximizingHullContact
import CubicHullHeightLimit

/-! Exclusion of attained maximizing contacts using the curvature of the
actual coupled quartic. -/

open Set Filter ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace

namespace KKM.CoupledQuarticSpray

open KKM.ParallelJacobi KKM.ShortGeodesicChart KKM.TangentChord KKM.GaussLemma
open KKM.AffineMidpointExpansion KKM.HullInterpolation
open private curvature_continuousAt curvature_dilation from CoupledQuarticEndpoint
open private homogeneous_bounds from CoupledQuarticRegularity
open private ev horizontal_ne_zero acceleration_at_zero force_at_horizontal from CoupledQuarticCurvature

noncomputable section

/-- The polar support condition makes sense also at a singular contact. -/
def ArcSupport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Set E) (p : E) (m : E →L[ℝ] ℝ) : Prop :=
  ∀ w ∈ tangentCone Q p, m w ≤ 0

/-- Given the limiting geometry of the maximizing contacts, the actual
short-chord semigroup contradicts the nonpositive limiting height gap. -/
theorem no_quartic_maximizing_chord_limit {a x y : ℝ}
    (ha : a ≠ 0) (hu : x^2+y^2=1) (hg : KKM.CoupledQuarticDescent.gap (2*x*y) ≤ 0)
    (g : ShortExponential (acceleration a) 0)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {z P : ι → Phase} {b c : ι → ℝ} {Q : ι → Set Point} {m : ι → Point →L[ℝ] ℝ}
    (hz : Tendsto z l (𝓝 ((0 : Point),(0 : Point))))
    (hP : Tendsto P l (𝓝 ((0 : Point),horizontal x y)))
    (hm : Tendsto m l (𝓝 (ev 2)))
    (hfamily : ∀ᶠ i in l, let γ := g.path (z i)
      0 < c i ∧ γ (b i) = velocityDilation (c i) (P i) ∧ (z i).2 ≠ 0 ∧ b i ∈ Ioo 0 1 ∧
      (∀ s ∈ Icc 0 (1 : ℝ), (γ s).1 ∈ Q i) ∧
      (∀ ab ∈ g.segmentDomain, ab.1 ∈ Q i → ab.2 ∈ Q i → midpoint g ab.1 ab.2 ∈ Q i) ∧
      ArcSupport (Q i) ((γ (b i)).1) (m i))
    (hline : ∀ (M : ι → Point →L[ℝ] ℝ) (M₀ : Point →L[ℝ] ℝ),
      Tendsto M l (𝓝 M₀) →
      (∀ᶠ i in l, ArcSupport (Q i) (g.path (z i) (b i)).1 (M i)) →
      M₀ (normal 0 1) = 0) : False := by
  let F := acceleration a
  let J (i : ι) := curvature F (P i)
  let J₀ := curvature F (0,horizontal x y)
  have hs : ContDiffAt ℝ 2 F (0,horizontal x y) := acceleration_smooth_origin a (horizontal_ne_zero hu)
  have hJ : Tendsto J l (𝓝 J₀) := (curvature_continuousAt hs).tendsto.comp hP
  obtain ⟨t,ht,hmove⟩ := quartic_exponential_moves_support ha hu hg
  let E (i : ι) := NormedSpace.exp ℝ (t • J i)
  let E₀ := NormedSpace.exp ℝ (t • J₀)
  let M (i : ι) := (m i).comp (E i)
  have hE : Tendsto E l (𝓝 E₀) := ((tendsto_const_nhds (x := t)).smul hJ).exp
  have hM : Tendsto M l (𝓝 ((ev 2).comp E₀)) :=
    (compL ℝ Point Point ℝ).continuous₂.continuousAt.tendsto.comp (hm.prodMk_nhds hE)
  have hMS : ∀ᶠ i in l, ArcSupport (Q i) (g.path (z i) (b i)).1 (M i) := by
    filter_upwards [hz.eventually (actual_quartic_short_chord_support_semigroup a g),
      hP.eventually (hs.eventually (by norm_num)),hfamily] with i hi hPi hf
    obtain ⟨hci,he,hnz,hbi,hstay,hmid,hmi⟩ := hf
    have hbI := Ioo_subset_Icc_self hbi
    have hn : ∀ᶠ s in 𝓝 (b i), (g.path (z i) s).1 ∈ Q i :=
      (show ∀ᶠ s in 𝓝 (b i), s ∈ Ioo 0 1 from isOpen_Ioo.mem_nhds hbi).mono
        fun s h => hstay s (Ioo_subset_Icc_self h)
    have hsem := hi.2 (Q i) (b i) hnz hbi hn (hstay _ hbI) hmid (t/(c i)^2) (by positivity) (m i) hmi
    have hinv (w : Phase) : velocityDilation (c i)⁻¹ (velocityDilation (c i) w) = w := by
      simp [smul_smul,hci.ne']
    have hcF : ContDiffAt ℝ 2 F (velocityDilation (c i) (P i)) := by
      have hl : ContDiffAt ℝ 2 (velocityDilation (c i)⁻¹) (velocityDilation (c i) (P i)) :=
        (velocityDilation (E := Point) (c i)⁻¹).contDiff.contDiffAt
      have hd : ContDiffAt ℝ 2 F (velocityDilation (c i)⁻¹ (velocityDilation (c i) (P i))) := by
        rwa [hinv]
      have H := (hd.comp _ hl).const_smul ((c i)^2)
      have heq : (fun w : Phase => (c i)^2 • F (velocityDilation (c i)⁻¹ w)) = F := by
        funext w
        symm
        simpa [F,smul_smul,hci.ne'] using acceleration_velocity_smul a w.1 ((c i)⁻¹ • w.2) (c i)
      change ContDiffAt ℝ 2 (fun w => (c i)^2 • F (velocityDilation (c i)⁻¹ w)) _ at H
      rwa [heq] at H
    have hR := curvature_dilation (acceleration_velocity_smul a) hci.ne' hPi hcF
    rw [he,hR,KKM.SprayMidpointSemigroup.unscaled_time hci.ne'] at hsem
    unfold ArcSupport
    rw [he]
    exact hsem
  exact hmove (hline M _ hM hMS)

/-- The horizontal quadratic in the height maximization argument. -/
def horizontalQuadratic (a : ℝ) (p : Point) : ℝ :=
  a*(17/16*(p 0^2+p 1^2) - (3/2)*p 0*p 1)

/-- The manuscript objective in physical coordinates, multiplied by the
positive factor `r²` and with its constant term omitted. -/
def quarticObjective (a r ℓ₀ ℓ₁ : ℝ) (p : Point) : ℝ :=
  p 2 + horizontalQuadratic a p - r*(ℓ₀*p 0+ℓ₁*p 1) + (p 2^2+p 3^2)/r

/-- Differential of the physical objective. -/
def quarticObjectiveCovector (a r ℓ₀ ℓ₁ : ℝ) (p : Point) : Point →L[ℝ] ℝ :=
  (a*(17/8*p 0-3/2*p 1)-r*ℓ₀) • ev 0 +
  (a*(17/8*p 1-3/2*p 0)-r*ℓ₁) • ev 1 +
  (1+2*(p 2/r)) • ev 2 + (2*(p 3/r)) • ev 3

private theorem objectiveCovector_apply (a r ℓ₀ ℓ₁ : ℝ) (p w : Point) :
    quarticObjectiveCovector a r ℓ₀ ℓ₁ p w =
      (a*(17/8*p 0-3/2*p 1)-r*ℓ₀)*w 0 +
      (a*(17/8*p 1-3/2*p 0)-r*ℓ₁)*w 1 +
      (1+2*(p 2/r))*w 2 + (2*(p 3/r))*w 3 := by
  simp [quarticObjectiveCovector,ev, smul_eq_mul]

theorem quarticObjective_hasFDerivAt (a r ℓ₀ ℓ₁ : ℝ) (p : Point) :
    HasFDerivAt (quarticObjective a r ℓ₀ ℓ₁)
      (quarticObjectiveCovector a r ℓ₀ ℓ₁ p) p := by
  have h (i : Fin 4) : HasFDerivAt (fun w : Point => w i) (ev i) p := (ev i).hasFDerivAt
  have hA := (((((h 0).mul (h 0)).add ((h 1).mul (h 1))).const_mul (17/16)).sub
    ((((h 0).mul (h 1)).const_mul (3/2)))).const_mul a
  have hL := (((h 0).const_mul ℓ₀).add ((h 1).const_mul ℓ₁)).const_mul r
  have hZ := (((h 2).mul (h 2)).add ((h 3).mul (h 3))).mul_const r⁻¹
  have H := (((h 2).add hA).sub hL).add hZ
  convert H using 1
  · funext w
    simp only [quarticObjective,horizontalQuadratic,pow_two,div_eq_mul_inv]
    ring
  · apply ContinuousLinearMap.ext
    intro w
    rw [objectiveCovector_apply]
    simp only [add_apply,sub_apply,smul_apply,smul_eq_mul,ev,proj_apply,pow_one,div_eq_mul_inv]
    ring

private theorem objective_support {a r ℓ₀ ℓ₁ : ℝ} {p : Point} {Q : Set Point}
    (hmax : IsMaxOn (quarticObjective a r ℓ₀ ℓ₁) Q p) :
    ArcSupport Q p (quarticObjectiveCovector a r ℓ₀ ℓ₁ p) := by
  let m := quarticObjectiveCovector a r ℓ₀ ℓ₁ p
  apply closure_minimal (s := arcVelocities Q p) (t := {w : Point | m w ≤ 0})
    _ (isClosed_le m.continuous continuous_const)
  rintro w ⟨f,hf₀,hf,hfQ⟩
  have hd := (quarticObjective_hasFDerivAt a r ℓ₀ ℓ₁ p).comp_hasDerivAt_of_eq 0 hf hf₀.symm
  apply le_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [hfQ,self_mem_nhdsWithin] with t ht hpos
  simp only [slope_def_field,zero_add,Function.comp_apply,hf₀,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hpos.le) (sub_nonpos.mpr (hmax ht))

private theorem objective_covector_tends {ι : Type*} {l : Filter ι}
    {r : ι → ℝ} {p : ι → Point} (a ℓ₀ ℓ₁ : ℝ)
    (hr : Tendsto r l (𝓝 0)) (hp : Tendsto p l (𝓝 0))
    (hz₂ : Tendsto (fun i => p i 2 / r i) l (𝓝 0))
    (hz₃ : Tendsto (fun i => p i 3 / r i) l (𝓝 0)) :
    Tendsto (fun i => quarticObjectiveCovector a (r i) ℓ₀ ℓ₁ (p i)) l (𝓝 (ev 2)) := by
  have h₀ : Tendsto (fun i => p i 0) l (𝓝 0) := by
    simpa [ev] using ((ev 0).continuous.tendsto 0).comp hp
  have h₁ : Tendsto (fun i => p i 1) l (𝓝 0) := by
    simpa [ev] using ((ev 1).continuous.tendsto 0).comp hp
  have hA : Tendsto (fun i => a*(17/8*p i 0-3/2*p i 1)-r i*ℓ₀) l (𝓝 0) := by
    simpa using (((h₀.const_mul (17/8)).sub (h₁.const_mul (3/2))).const_mul a).sub (hr.mul_const ℓ₀)
  have hB : Tendsto (fun i => a*(17/8*p i 1-3/2*p i 0)-r i*ℓ₁) l (𝓝 0) := by
    simpa using (((h₁.const_mul (17/8)).sub (h₀.const_mul (3/2))).const_mul a).sub (hr.mul_const ℓ₁)
  have hC : Tendsto (fun i => 1+2*(p i 2/r i)) l (𝓝 1) := by
    simpa using (hz₂.const_mul 2).const_add 1
  have hD : Tendsto (fun i => 2*(p i 3/r i)) l (𝓝 0) := by
    simpa using hz₃.const_mul 2
  unfold quarticObjectiveCovector
  have ec (i : Fin 4) : Tendsto (fun _ : ι => ev i) l (𝓝 (ev i)) := tendsto_const_nhds
  simpa using (((hA.smul (ec 0)).add (hB.smul (ec 1))).add
    (hC.smul (ec 2))).add (hD.smul (ec 3))

private theorem objective_second_nonpos {a r ℓ₀ ℓ₁ : ℝ} {X V : ℝ → Point} {t : ℝ} {B : Point}
    (hX : ∀ᶠ s in 𝓝 t, HasDerivAt X (V s) s) (hV : HasDerivAt V B t)
    (hmax : IsLocalMax (fun s => quarticObjective a r ℓ₀ ℓ₁ (X s)) t) :
    quarticObjectiveCovector a r ℓ₀ ℓ₁ (X t) B + 2*horizontalQuadratic a (V t) +
      2*((V t 2)^2+(V t 3)^2)/r ≤ 0 := by
  have hfirst : ∀ᶠ s in 𝓝 t, HasDerivAt (fun s => quarticObjective a r ℓ₀ ℓ₁ (X s))
      (quarticObjectiveCovector a r ℓ₀ ℓ₁ (X s) (V s)) s :=
    hX.mono fun s hs => (quarticObjective_hasFDerivAt a r ℓ₀ ℓ₁ (X s)).comp_hasDerivAt s hs
  have hxx (i : Fin 4) : HasDerivAt (fun s => X s i) (V t i) t :=
    (ev i).hasFDerivAt.comp_hasDerivAt t hX.self_of_nhds
  have hvv (i : Fin 4) : HasDerivAt (fun s => V s i) (B i) t :=
    (ev i).hasFDerivAt.comp_hasDerivAt t hV
  have H₀ := ((((hxx 0).const_mul (17/8)).sub ((hxx 1).const_mul (3/2))).const_mul a)
    |>.sub_const (r*ℓ₀)
  have H₁ := ((((hxx 1).const_mul (17/8)).sub ((hxx 0).const_mul (3/2))).const_mul a)
    |>.sub_const (r*ℓ₁)
  have H₂ := (((hxx 2).div_const r).const_mul 2).const_add 1
  have H₃ := ((hxx 3).div_const r).const_mul 2
  have HH := (((H₀.mul (hvv 0)).add (H₁.mul (hvv 1))).add (H₂.mul (hvv 2))).add (H₃.mul (hvv 3))
  apply KKM.MaximizingHullContact.second_nonpos_of_max hfirst _ hmax
  convert HH using 1
  rw [objectiveCovector_apply]
  simp only [horizontalQuadratic,div_eq_mul_inv]
  ring

private theorem chord_second_nonpos (g : ShortExponential (acceleration a) 0)
    {r ℓ₀ ℓ₁ : ℝ} {z P : Phase} {b c : ℝ} {Q : Set Point}
    (hz : z ∈ g.source) (hb : b ∈ Ioo 0 1) (hc : 0 < c)
    (hP : g.path z b = velocityDilation c P)
    (hstay : ∀ s ∈ Icc 0 (1 : ℝ), (g.path z s).1 ∈ Q)
    (hmax : IsMaxOn (quarticObjective a r ℓ₀ ℓ₁) Q (g.path z b).1) :
    quarticObjectiveCovector a r ℓ₀ ℓ₁ P.1 (acceleration a P) +
      2*horizontalQuadratic a P.2 + 2*(P.2 2^2+P.2 3^2)/r ≤ 0 := by
  let X (s : ℝ) := (g.path z s).1
  let V (s : ℝ) := (g.path z s).2
  have hd (s : ℝ) (hs : s ∈ Ioo 0 1) :=
    (g.follows z hz s (Ioo_subset_Icc_self hs)).hasDerivAt
      (mem_of_superset (isOpen_Ioo.mem_nhds hs) Ioo_subset_Icc_self)
  have ht : ∀ᶠ s in 𝓝 b, s ∈ Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds hb
  have hX : ∀ᶠ s in 𝓝 b, HasDerivAt X (V s) s := ht.mono fun s hs => (hd s hs).fst
  have hV : HasDerivAt V (acceleration a (g.path z b)) b := (hd b hb).snd
  have hm : IsLocalMax (fun s => quarticObjective a r ℓ₀ ℓ₁ (X s)) b :=
    ht.mono fun s hs => hmax (hstay s (Ioo_subset_Icc_self hs))
  have h := objective_second_nonpos hX hV hm
  change quarticObjectiveCovector a r ℓ₀ ℓ₁ (g.path z b).1 (acceleration a (g.path z b)) +
      2*horizontalQuadratic a (g.path z b).2 +
        2*((g.path z b).2 2^2+(g.path z b).2 3^2)/r ≤ 0 at h
  rw [hP,velocityDilation_apply,acceleration_velocity_smul,map_smul,smul_eq_mul] at h
  have he : c^2 * (quarticObjectiveCovector a r ℓ₀ ℓ₁ P.1 (acceleration a P) +
      2*horizontalQuadratic a P.2 + 2*(P.2 2^2+P.2 3^2)/r) =
      c^2 * quarticObjectiveCovector a r ℓ₀ ℓ₁ P.1 (acceleration a P) +
      2*horizontalQuadratic a (c • P.2) + 2*((c • P.2) 2^2+(c • P.2) 3^2)/r := by
    simp only [horizontalQuadratic,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
    ring
  exact nonpos_of_mul_nonpos_right (he.trans_le h) (sq_pos_of_pos hc)

/-- No convergent family of attained maximizing contacts can satisfy the
normal slab and the single limiting normal direction from support descent. -/
theorem no_quartic_attained_maximizer_limit {a : ℝ} (ha : 0 < a) (ℓ₀ ℓ₁ : ℝ)
    (g : ShortExponential (acceleration a) 0)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {z P : ι → Phase} {b c r : ι → ℝ} {Q : ι → Set Point} {U : Point}
    (hunit : speedSq U = 1)
    (hr : Tendsto r l (𝓝[>] (0 : ℝ)))
    (hz : Tendsto z l (𝓝 ((0 : Point),(0 : Point))))
    (hP : Tendsto P l (𝓝 ((0 : Point),U)))
    (hz₂ : Tendsto (fun i => (P i).1 2 / r i) l (𝓝 0))
    (hz₃ : Tendsto (fun i => (P i).1 3 / r i) l (𝓝 0))
    (hfamily : ∀ᶠ i in l, let γ := g.path (z i)
      0 < c i ∧ γ (b i) = velocityDilation (c i) (P i) ∧ (z i).2 ≠ 0 ∧ b i ∈ Ioo 0 1 ∧
      (∀ s ∈ Icc 0 (1 : ℝ), (γ s).1 ∈ Q i) ∧
      (∀ ab ∈ g.segmentDomain, ab.1 ∈ Q i → ab.2 ∈ Q i → midpoint g ab.1 ab.2 ∈ Q i) ∧
      IsMaxOn (quarticObjective a (r i) ℓ₀ ℓ₁) (Q i) (γ (b i)).1)
    (hline : ∀ (M : ι → Point →L[ℝ] ℝ) (M₀ : Point →L[ℝ] ℝ),
      Tendsto M l (𝓝 M₀) →
      (∀ᶠ i in l, ArcSupport (Q i) (g.path (z i) (b i)).1 (M i)) →
      M₀ (normal 0 1) = 0) : False := by
  let m (i : ι) := quarticObjectiveCovector a (r i) ℓ₀ ℓ₁ (P i).1
  let A (i : ι) := m i (acceleration a (P i)) + 2*horizontalQuadratic a (P i).2
  let A₀ := acceleration a (0,U) 2 + 2*horizontalQuadratic a U
  have hU : U ≠ 0 := by
    rintro rfl
    norm_num [speedSq] at hunit
  have hr₀ := hr.mono_right nhdsWithin_le_nhds
  have hm := objective_covector_tends a ℓ₀ ℓ₁ hr₀ hP.fst_nhds hz₂ hz₃
  have hAcc := (acceleration_smooth_origin (n := 1) a hU).continuousAt.tendsto.comp hP
  have hAc : Tendsto A l (𝓝 A₀) := by
    have H : Continuous (horizontalQuadratic a) := by
      unfold horizontalQuadratic
      fun_prop
    exact ((isBoundedBilinearMap_apply.continuous.tendsto _).comp (hm.prodMk_nhds hAcc)).add
      ((H.tendsto _).comp hP.snd_nhds |>.const_mul 2)
  let N (i : ι) := 2*((P i).2 2^2+(P i).2 3^2)
  have hN : Tendsto N l (𝓝 (2*(U 2^2+U 3^2))) := by
    have H : Continuous (fun v : Point => 2*(v 2^2+v 3^2)) := by fun_prop
    exact (H.tendsto U).comp hP.snd_nhds
  have hSecond : ∀ᶠ i in l, A i + N i / r i ≤ 0 := by
    filter_upwards [hfamily,hz.eventually (g.source_open.mem_nhds g.rest_mem)] with i hf hsrc
    exact chord_second_nonpos g hsrc hf.2.2.2.1 hf.1 hf.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2.2
  have hpos : ∀ᶠ i in l, 0 < r i := hr.eventually self_mem_nhdsWithin
  have hmul : ∀ᶠ i in l, r i*A i + N i ≤ 0 := by
    filter_upwards [hSecond,hpos] with i h hi
    have H := mul_nonpos_of_nonneg_of_nonpos hi.le h
    rwa [mul_add, mul_div_cancel₀ _ hi.ne'] at H
  have hlimit : 2*(U 2^2+U 3^2) ≤ 0 := by
    have H := (hr₀.mul hAc).add hN
    exact le_of_tendsto (by simpa only [zero_mul,zero_add] using H) hmul
  have hu₂ : U 2 = 0 := by nlinarith [sq_nonneg (U 3)]
  have hu₃ : U 3 = 0 := by nlinarith [sq_nonneg (U 2)]
  let x := U 0
  let y := U 1
  have hu : U = horizontal x y := by
    ext i
    fin_cases i <;> simp [horizontal,x,y,hu₂,hu₃]
  have hu' : x^2+y^2=1 := by
    rw [hu] at hunit
    simpa [speedSq, horizontal, Fin.sum_univ_four] using hunit
  have hA₀ : A₀ ≤ 0 := by
    apply le_of_tendsto hAc
    filter_upwards [hSecond,hpos] with i h hi
    apply (le_add_of_nonneg_right (show 0 ≤ N i / r i from div_nonneg (by dsimp [N]; positivity) hi.le)).trans h
  have hg : KKM.CoupledQuarticDescent.gap (2*x*y) ≤ 0 := by
    dsimp [A₀] at hA₀
    rw [hu,acceleration_at_zero,force_at_horizontal] at hA₀
    have hA : horizontalQuadratic a (horizontal x y) = a*(17/16-3/2*x*y) := by
      change a*(17/16*(x^2+y^2)-3/2*x*y) = _
      rw [hu',mul_one]
    rw [hA] at hA₀
    change (-2*a)*reProfile (horizontal x y) + 2*(a*(17/16-3/2*x*y)) ≤ 0 at hA₀
    have H := quartic_height_gap a hu'
    have hmul : 0 < 2*a := by positivity
    have hh : (2*a)*KKM.CoupledQuarticDescent.gap (2*x*y) ≤ 0 := by
      nlinarith only [H,hA₀]
    exact nonpos_of_mul_nonpos_right hh hmul
  apply no_quartic_maximizing_chord_limit ha.ne' hu' hg g (c := c) hz (by simpa only [hu] using hP)
    hm _ hline
  filter_upwards [hfamily] with i hf
  have hs := objective_support hf.2.2.2.2.2.2
  have hposEq : (g.path (z i) (b i)).1 = (P i).1 := by
    simpa only [velocityDilation_apply] using congrArg Prod.fst hf.2.1
  have hS : ArcSupport (Q i) (g.path (z i) (b i)).1 (m i) := by
    simpa only [m,hposEq] using hs
  exact ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.1,hf.2.2.2.2.1,hf.2.2.2.2.2.1,hS⟩

/-- Quantitative collapse of the determinants of pairs of unit supports
forces every limiting support to have zero second normal component. -/
theorem limiting_support_of_small_normal_determinants {ι : Type*} {l : Filter ι} [l.NeBot]
    {Q : ι → Set Point} {p : ι → Point} {m : ι → Point →L[ℝ] ℝ}
    (hm : Tendsto m l (𝓝 (ev 2)))
    (hmS : ∀ᶠ i in l, ArcSupport (Q i) (p i) (m i))
    (hdet : ∀ δ > (0 : ℝ), ∀ᶠ i in l, ∀ v w : Point →L[ℝ] ℝ,
      ‖v‖ = 1 → ‖w‖ = 1 → ArcSupport (Q i) (p i) v → ArcSupport (Q i) (p i) w →
        |v (normal 1 0)*w (normal 0 1)-v (normal 0 1)*w (normal 1 0)| < δ)
    {M : ι → Point →L[ℝ] ℝ} {M₀ : Point →L[ℝ] ℝ}
    (hM : Tendsto M l (𝓝 M₀)) (hMS : ∀ᶠ i in l, ArcSupport (Q i) (p i) (M i)) :
    M₀ (normal 0 1) = 0 := by
  by_contra hM₀
  have hm₀ : ev 2 ≠ 0 := by
    intro h
    have hp := congrArg (fun L : Point →L[ℝ] ℝ => L (normal 1 0)) h
    change (1 : ℝ) = 0 at hp
    norm_num at hp
  have hM₀' : M₀ ≠ 0 := fun he => hM₀ (by rw [he,zero_apply])
  let μ (i : ι) := ‖m i‖⁻¹ • m i
  let N (i : ι) := ‖M i‖⁻¹ • M i
  let μ₀ : Point →L[ℝ] ℝ := ‖ev 2‖⁻¹ • ev 2
  let N₀ : Point →L[ℝ] ℝ := ‖M₀‖⁻¹ • M₀
  have hμ : Tendsto μ l (𝓝 μ₀) := (hm.norm.inv₀ (norm_ne_zero_iff.mpr hm₀)).smul hm
  have hN : Tendsto N l (𝓝 N₀) := (hM.norm.inv₀ (norm_ne_zero_iff.mpr hM₀')).smul hM
  let det (v w : Point →L[ℝ] ℝ) := v (normal 1 0)*w (normal 0 1)-v (normal 0 1)*w (normal 1 0)
  have hlim : Tendsto (fun i => |det (μ i) (N i)|) l (𝓝 |det μ₀ N₀|) := by
    have C (n : Point) : Continuous (fun v : Point →L[ℝ] ℝ => v n) :=
      (ContinuousLinearMap.apply ℝ ℝ n).continuous
    have hμ' (n : Point) := (C n).continuousAt.tendsto.comp hμ
    have hN' (n : Point) := (C n).continuousAt.tendsto.comp hN
    exact (((hμ' _).mul (hN' _)).sub ((hμ' _).mul (hN' _))).abs
  have hpos : 0 < |det μ₀ N₀| := by
    unfold det μ₀ N₀
    simp only [smul_apply, smul_eq_mul]
    have h₂ : ev 2 (normal 1 0) = 1 := rfl
    have h₃ : ev 2 (normal 0 1) = 0 := rfl
    rw [h₂,h₃,mul_one,mul_zero,zero_mul,sub_zero]
    exact abs_pos.mpr (mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hm₀))
      (mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hM₀')) hM₀))
  have hsmall := hdet (|det μ₀ N₀|/2) (by positivity)
  have hmne := hm.eventually (isOpen_ne.mem_nhds hm₀)
  have hMne := hM.eventually (isOpen_ne.mem_nhds hM₀')
  have hsmall' : ∀ᶠ i in l, |det (μ i) (N i)| ≤ |det μ₀ N₀|/2 := by
    filter_upwards [hmne,hMne,hmS,hMS,hsmall] with i hmi hMi hmiS hMiS hi
    have hunit {L : Point →L[ℝ] ℝ} (hL : L ≠ 0) : ‖‖L‖⁻¹ • L‖ = 1 := by
      let k := ‖L‖
      have hk : 0 < k := norm_pos_iff.mpr hL
      have h₁ := norm_smul_le k⁻¹ L
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hk.le), inv_mul_cancel₀ hk.ne'] at h₁
      have h₂ := norm_smul_le k (k⁻¹ • L)
      rw [smul_smul,mul_inv_cancel₀ hk.ne',one_smul,Real.norm_of_nonneg hk.le] at h₂
      have h₃ : k * 1 ≤ k * ‖k⁻¹ • L‖ := by simpa [k] using h₂
      exact le_antisymm h₁ (le_of_mul_le_mul_left h₃ hk)
    have hpol {L : Point →L[ℝ] ℝ} (hL : ArcSupport (Q i) (p i) L) :
        ArcSupport (Q i) (p i) (‖L‖⁻¹ • L) := by
      intro w hw
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (hL w hw)
    exact (hi (μ i) (N i) (hunit hmi) (hunit hMi) (hpol hmiS) (hpol hMiS)).le
  linarith only [le_of_tendsto hlim hsmall',hpos]


private abbrev Eucl := EuclideanSpace ℝ (Fin 4)

private def euc : Point ≃L[ℝ] Eucl := (EuclideanSpace.equiv (Fin 4) ℝ).symm

set_option maxHeartbeats 900000 in
private theorem chord_radial_barriers {F : Phase → Point} (g : ShortExponential F 0)
    (hhom : ∀ (p v : Point) (k : ℝ), F (p,k • v) = k^2 • F (p,v))
    (hsmooth : ∀ v ≠ 0, ContDiffAt ℝ 2 F (0,v)) :
    ∃ R > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ ab : Point × Point,
      ab.1 ∈ KKM.ShortHullTrapping.coordinateBall euc 0 R →
      ab.2 ∈ KKM.ShortHullTrapping.coordinateBall euc 0 R →
      ab ∈ g.segmentDomain ∧
      ConvexOn ℝ (Icc 0 1) (fun t => ‖euc (g.segment ab t)‖^2) ∧
      ∀ L : Point →L[ℝ] ℝ, ‖L‖ ≤ 1 →
        ConvexOn ℝ (Icc 0 1) (fun t => K*‖euc (g.segment ab t)‖^2 + L (g.segment ab t)) := by
  obtain ⟨ρ,hρ,C,hC,hbound⟩ := homogeneous_bounds hhom hsmooth
  let K := C*‖(euc.symm : Eucl →L[ℝ] Point)‖^2
  have hK : 0 ≤ K := mul_nonneg (by linarith) (sq_nonneg _)
  let L₀ (q : Phase) := ‖euc q.1‖ * (‖(euc : Point →L[ℝ] Eucl)‖ * K)
  have hL₀ : Continuous L₀ := (euc.continuous.comp continuous_fst).norm.mul continuous_const
  have hnear : {q : Phase | q ∈ Metric.ball (0,0) ρ ∧ L₀ q < 1/2} ∈
      𝓝 ((0 : Point),(0 : Point)) := by
    apply inter_mem (Metric.ball_mem_nhds _ hρ)
    exact hL₀.continuousAt.tendsto (Iio_mem_nhds (by simp [L₀]))
  have hinv₀ := g.endpointChart.left_inv g.endpointChart_rest_mem
  rw [g.endpointChart_apply,g.endpoint_at_rest] at hinv₀
  have hinv : Tendsto g.endpointChart.symm (𝓝 ((0 : Point),(0 : Point)))
      (𝓝 ((0 : Point),(0 : Point))) := by
    have H := (g.endpointChart.continuousOn_symm _ g.endpointChart_base_mem).continuousAt
      (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)
    have HH := H.tendsto
    rw [show g.endpointChart.symm ((0 : Point),(0 : Point)) = (0,0) from hinv₀] at HH
    exact HH
  have hd : ∀ᶠ ab in 𝓝 ((0 : Point),(0 : Point)), ab ∈ g.segmentDomain :=
    g.segmentDomain_open.mem_nhds g.segmentDomain_base
  have hlocal := hd.and
    (hinv.eventually (shortExponential_phase_stays_near g hnear))
  let f (q : Eucl × Eucl) := (euc.symm q.1,euc.symm q.2)
  have hfc : Continuous f := (euc.symm.continuous.comp continuous_fst).prodMk
    (euc.symm.continuous.comp continuous_snd)
  have hf : Tendsto f (𝓝 ((0 : Eucl),(0 : Eucl))) (𝓝 ((0 : Point),(0 : Point))) := by
    simpa only [f,Prod.fst_zero,Prod.snd_zero,map_zero] using hfc.continuousAt (x := (0,0)).tendsto
  obtain ⟨δ,hδ,hD⟩ := Metric.mem_nhds_iff.mp (hf.eventually hlocal)
  refine ⟨δ/2,half_pos hδ,K,hK,?_⟩
  intro ab h₀ h₁
  have hmem : (euc ab.1,euc ab.2) ∈ Metric.ball ((0 : Eucl),(0 : Eucl)) δ := by
    change max (dist (euc ab.1) 0) (dist (euc ab.2) 0) < δ
    have h₀' : dist (euc ab.1) (euc 0) ≤ δ/2 := h₀
    have h₁' : dist (euc ab.2) (euc 0) ≤ δ/2 := h₁
    rw [map_zero] at h₀' h₁'
    exact (max_le_iff.mpr ⟨h₀',h₁'⟩).trans_lt (half_lt_self hδ)
  have h := hD hmem
  have hfab : f (euc ab.1,euc ab.2) = ab := by simp [f,Prod.eta]
  change f (euc ab.1,euc ab.2) ∈ g.segmentDomain ∧
    (∀ t ∈ Icc 0 (1 : ℝ), g.path (g.endpointChart.symm (f (euc ab.1,euc ab.2))) t ∈
      {q : Phase | q ∈ Metric.ball (0,0) ρ ∧ L₀ q < 1/2}) at h
  rw [hfab] at h
  obtain ⟨hab,hstay⟩ := h
  let z := g.endpointChart.symm ab
  let X (t : ℝ) := (g.path z t).1
  let V (t : ℝ) := (g.path z t).2
  let B (t : ℝ) := F (g.path z t)
  have hX (t : ℝ) (ht : t ∈ Icc 0 (1 : ℝ)) : HasDerivWithinAt X (V t) (Icc 0 1) t :=
    (g.follows z hab.1.2 t ht).fst
  have hV (t : ℝ) (ht : t ∈ Icc 0 (1 : ℝ)) : HasDerivWithinAt V (B t) (Icc 0 1) t :=
    (g.follows z hab.1.2 t ht).snd
  let x := fun t => euc (X t)
  let v := fun t => euc (V t)
  let b := fun t => euc (B t)
  have hx (t : ℝ) (ht : t ∈ Icc 0 (1 : ℝ)) : HasDerivWithinAt x (v t) (Icc 0 1) t :=
    euc.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (hX t ht)
  have hv (t : ℝ) (ht : t ∈ Icc 0 (1 : ℝ)) : HasDerivWithinAt v (b t) (Icc 0 1) t :=
    euc.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (hV t ht)
  have hB (t : ℝ) (ht : t ∈ Icc 0 (1 : ℝ)) : ‖B t‖ ≤ K*‖v t‖^2 := by
    have hvel : ‖V t‖ ≤ ‖(euc.symm : Eucl →L[ℝ] Point)‖*‖v t‖ := by
      simpa only [v,ContinuousLinearEquiv.coe_coe,euc.symm_apply_apply] using
        (euc.symm : Eucl →L[ℝ] Point).le_opNorm (v t)
    calc
      ‖B t‖ ≤ C*‖V t‖^2 := (hbound _ (hstay t ht).1).1
      _ ≤ C*(‖(euc.symm : Eucl →L[ℝ] Point)‖*‖v t‖)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hvel 2) (by linarith)
      _ = _ := by dsimp [K]; ring
  have hinner (t : ℝ) (ht : t ∈ Icc 0 (1 : ℝ)) :
      -(‖v t‖^2/2) ≤ ⟪x t,b t⟫_ℝ := by
    have hbound' : ‖b t‖ ≤ ‖(euc : Point →L[ℝ] Eucl)‖*(K*‖v t‖^2) :=
      ((euc : Point →L[ℝ] Eucl).le_opNorm (B t)).trans
        (mul_le_mul_of_nonneg_left (hB t ht) (norm_nonneg _))
    have he : ‖x t‖ * ‖b t‖ ≤ L₀ (g.path z t)*‖v t‖^2 := by
      simpa only [L₀,x,X,mul_assoc] using mul_le_mul_of_nonneg_left hbound' (norm_nonneg (x t))
    have hl := mul_le_mul_of_nonneg_right (hstay t ht).2.le (sq_nonneg ‖v t‖)
    linarith only [he,hl,(abs_le.mp (abs_real_inner_le_norm (x t) (b t))).1]
  have hn₂ (t : ℝ) (ht : t ∈ Icc 0 (1 : ℝ)) :
      HasDerivWithinAt (fun s => 2*⟪x s,v s⟫_ℝ)
        (2*(‖v t‖^2+⟪x t,b t⟫_ℝ)) (Icc 0 1) t := by
    simpa only [real_inner_self_eq_norm_sq,add_comm] using (((hx t ht).inner ℝ (hv t ht)).const_mul 2)
  refine ⟨hab,?_⟩
  change ConvexOn ℝ (Icc 0 1) (fun t => ‖x t‖^2) ∧ _
  constructor
  · exact KKM.CubicHullHeightLimit.convexOn_of_two_derivatives
      (fun t ht => (hx t ht).norm_sq) hn₂ (fun t ht => by linarith [hinner t ht,sq_nonneg ‖v t‖])
  · intro L hL
    change ConvexOn ℝ (Icc 0 1) (fun t => K*‖x t‖^2 + L (X t))
    refine KKM.CubicHullHeightLimit.convexOn_of_two_derivatives
      (fun t ht => ((hx t ht).norm_sq.const_mul K).add
        (L.hasFDerivAt.comp_hasDerivWithinAt t (hX t ht)))
      (fun t ht => ((hn₂ t ht).const_mul K).add
        (L.hasFDerivAt.comp_hasDerivWithinAt t (hV t ht))) ?_
    intro t ht
    have hel : ‖L (B t)‖ ≤ K*‖v t‖^2 :=
      (L.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans (hB t ht))
    have hlo := (neg_le_abs (L (B t))).trans (by simpa only [Real.norm_eq_abs] using hel)
    have hinner' := mul_le_mul_of_nonneg_left (hinner t ht) (show 0 ≤ 2*K by positivity)
    linarith only [hlo,hinner']

set_option maxHeartbeats 900000 in
/-- Small hulls for a degree-two spray have compact chord-closed closure.
Every linear functional vanishing on the generators is quadratically small. -/
theorem spray_trap_linear_slab_and_chords {F : Phase → Point} (g : ShortExponential F 0)
    (hhom : ∀ (p v : Point) (k : ℝ), F (p,k • v) = k^2 • F (p,v))
    (hsmooth : ∀ v ≠ 0, ContDiffAt ℝ 2 F (0,v))
    {S : Set Point} (hbounded : Bornology.IsBounded S) :
    ∃ C ≥ (0 : ℝ), ∃ R ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      let Q := closure (shortHull g ((r • ·) '' S))
      IsCompact Q ∧
        (∀ ab : Phase, ab.1 ∈ Q → ab.2 ∈ Q → ab ∈ g.segmentDomain ∧
          ∀ t ∈ Icc 0 1, g.segment ab t ∈ Q) ∧
        (∀ p ∈ Q, ‖p‖ ≤ R*r) ∧
        ∀ L : Point →L[ℝ] ℝ, ‖L‖ ≤ 1 → (∀ p ∈ S, L p = 0) →
          ∀ p ∈ Q, |L p| ≤ C*r^2 := by
  classical
  obtain ⟨R,hR,K,hK,hbar⟩ := chord_radial_barriers g hhom hsmooth
  obtain ⟨B,hB⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hbounded
  let M := max 1 (‖(euc : Point →L[ℝ] Eucl)‖*B)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  let C := K*M^2
  let D := ‖(euc.symm : Eucl →L[ℝ] Point)‖*M
  refine ⟨C,by dsimp [C]; positivity,D,by dsimp [D]; positivity,?_⟩
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < R/M :=
    nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hR hM))
  filter_upwards [self_mem_nhdsWithin,hsmall] with r hr hsmall
  have hr' : 0 < r := hr
  have hRM : r*M ≤ R := ((lt_div_iff₀ hM).mp hsmall).le
  let G := (r • ·) '' S
  let Q := closure (shortHull g G)
  have hG : G ⊆ KKM.ShortHullTrapping.coordinateBall euc 0 (r*M) := by
    rintro _ ⟨p,hp,rfl⟩
    have hb : ‖p‖ ≤ B := by simpa [Metric.mem_closedBall] using hB hp
    have H : ‖euc p‖ ≤ M := ((euc : Point →L[ℝ] Eucl).le_opNorm p).trans
      ((mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans (le_max_right _ _))
    change dist (euc (r • p)) (euc 0) ≤ _
    rw [map_zero,dist_zero_right,map_smul,norm_smul,Real.norm_of_nonneg hr'.le]
    exact mul_le_mul_of_nonneg_left H hr'.le
  have hlarger (p : Point) (hp : p ∈ KKM.ShortHullTrapping.coordinateBall euc 0 (r*M)) :
      p ∈ KKM.ShortHullTrapping.coordinateBall euc 0 R := le_trans hp hRM
  have htrap (ab : Phase) (h₀ : ab.1 ∈ KKM.ShortHullTrapping.coordinateBall euc 0 (r*M))
      (h₁ : ab.2 ∈ KKM.ShortHullTrapping.coordinateBall euc 0 (r*M)) :
      ab ∈ g.segmentDomain ∧ ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈
        KKM.ShortHullTrapping.coordinateBall euc 0 (r*M) := by
    obtain ⟨hab,hconv,_⟩ := hbar ab (hlarger _ h₀) (hlarger _ h₁)
    refine ⟨hab, fun t ht => ?_⟩
    have H := hconv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    simp only [smul_eq_mul,mul_zero,mul_one,zero_add,g.segment_zero hab,g.segment_one hab] at H
    have hn₀ : ‖euc ab.1‖ ≤ r*M := by
      change dist (euc ab.1) (euc 0) ≤ _ at h₀
      rwa [map_zero,dist_zero_right] at h₀
    have hn₁ : ‖euc ab.2‖ ≤ r*M := by
      change dist (euc ab.2) (euc 0) ≤ _ at h₁
      rwa [map_zero,dist_zero_right] at h₁
    have hpos : 0 ≤ ‖euc (g.segment ab t)‖ := norm_nonneg _
    have hsq : ‖euc (g.segment ab t)‖^2 ≤ (r*M)^2 := by
      calc
        _ ≤ (1-t)*‖euc ab.1‖^2+t*‖euc ab.2‖^2 := H
        _ ≤ (1-t)*(r*M)^2+t*(r*M)^2 := add_le_add
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn₀ 2) (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn₁ 2) ht.1)
        _ = _ := by ring
    change dist (euc (g.segment ab t)) (euc 0) ≤ _
    rw [map_zero,dist_zero_right]
    exact (sq_le_sq₀ hpos (mul_nonneg hr'.le hM.le)).mp hsq
  obtain ⟨hQ,hcompact,hchord⟩ := KKM.ShortHullTrapping.compact_closed_shortHull euc g hG htrap
  have hlinear (L : Point →L[ℝ] ℝ) (hnorm : ‖L‖ ≤ 1) (hzero : ∀ p ∈ S, L p = 0) :
      ∀ p ∈ Q, L p ≤ C*r^2 := by
    let f (p : Point) := K*‖euc p‖^2+L p
    have hf : Continuous f := (continuous_const.mul (euc.continuous.norm.pow 2)).add L.continuous
    have hfg (p : Point) (hp : p ∈ G) : f p ≤ C*r^2 := by
      obtain ⟨y,hy,rfl⟩ := hp
      have hp : dist (euc (r • y)) (euc 0) ≤ r*M := hG ⟨y,hy,rfl⟩
      rw [map_zero,dist_zero_right] at hp
      change K*‖euc (r • y)‖^2+L (r • y) ≤ C*r^2
      rw [L.map_smul,hzero y hy,smul_zero,add_zero]
      calc
        _ ≤ K*(r*M)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp 2) hK
        _ = _ := by dsimp [C]; ring
    have hconv (ab : Phase) (h₀ : ab.1 ∈ Q) (h₁ : ab.2 ∈ Q) (_ : ab ∈ g.segmentDomain) :
        ConvexOn ℝ (Icc 0 1) (fun t => f (g.segment ab t)) :=
      (hbar ab (hlarger _ (hQ h₀)) (hlarger _ (hQ h₁))).2.2 L hnorm
    let E := Q ∩ {p : Point | f p ≤ C*r^2}
    have hE : IsClosed E := isClosed_closure.inter (isClosed_le hf continuous_const)
    have hsub : shortHull g G ⊆ E := by
      apply KKM.HullStageDescent.hull_minimal
      · intro p hp
        exact ⟨subset_closure (subset_shortHull g G hp),hfg p hp⟩
      · intro p hp q hq t
        obtain ⟨hab,hpath⟩ := hchord (p,q) hp.1 hq.1
        change (if (p,q) ∈ g.segmentDomain then g.segment (p,q) (t : ℝ) else p) ∈ E
        rw [if_pos hab]
        refine ⟨hpath t t.property, ?_⟩
        have H := (hconv (p,q) hp.1 hq.1 hab).2
          (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
          (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))
        simp only [smul_eq_mul,mul_zero,mul_one,zero_add,g.segment_zero hab,g.segment_one hab] at H
        apply H.trans
        calc
          _ ≤ (1-(t : ℝ))*(C*r^2)+(t : ℝ)*(C*r^2) :=
            add_le_add (mul_le_mul_of_nonneg_left hp.2 (sub_nonneg.mpr t.property.2))
              (mul_le_mul_of_nonneg_left hq.2 t.property.1)
          _ = _ := by ring
    intro p hp
    have hc : f p ≤ C*r^2 := (closure_minimal hsub hE hp).2
    exact (le_add_of_nonneg_left (show 0 ≤ K*‖euc p‖^2 by positivity)).trans hc
  refine ⟨hcompact,hchord,?_,?_⟩
  · intro p hp
    have he := hQ hp
    change dist (euc p) (euc 0) ≤ _ at he
    rw [map_zero,dist_zero_right] at he
    calc
      ‖p‖ ≤ ‖(euc.symm : Eucl →L[ℝ] Point)‖*‖euc p‖ := by
        simpa using (euc.symm : Eucl →L[ℝ] Point).le_opNorm (euc p)
      _ ≤ ‖(euc.symm : Eucl →L[ℝ] Point)‖*(r*M) :=
        mul_le_mul_of_nonneg_left he (norm_nonneg _)
      _ = D*r := by dsimp [D]; ring
  · intro L hL hzero p hp
    have hneg := hlinear (-L) (by simpa only [norm_neg] using hL)
      (fun x hx => by simp [hzero x hx]) p hp
    exact abs_le.mpr ⟨by change -(L p) ≤ _ at hneg; linarith, hlinear L hL hzero p hp⟩

set_option maxHeartbeats 900000 in
/-- Small hulls of bounded horizontal generator sets have compact closure,
are closed under the chosen chords, and lie in a quadratic normal slab. -/
theorem quartic_trap_normal_slab_and_chords (a : ℝ) (g : ShortExponential (acceleration a) 0)
    {S : Set Point} (hbounded : Bornology.IsBounded S) (hS : ∀ p ∈ S, p 2 = 0 ∧ p 3 = 0) :
    ∃ C ≥ (0 : ℝ), ∃ R ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      let Q := closure (shortHull g ((r • ·) '' S))
      IsCompact Q ∧
        (∀ ab : Phase, ab.1 ∈ Q → ab.2 ∈ Q → ab ∈ g.segmentDomain ∧
          ∀ t ∈ Icc 0 1, g.segment ab t ∈ Q) ∧
        ∀ p ∈ Q, |p 2| ≤ C*r^2 ∧ |p 3| ≤ C*r^2 ∧ ‖p‖ ≤ R*r := by
  obtain ⟨C,hC,R,hR,h⟩ := spray_trap_linear_slab_and_chords g (acceleration_velocity_smul a)
    (fun _ hv => acceleration_smooth_origin a hv) hbounded
  refine ⟨C,hC,R,hR,?_⟩
  filter_upwards [h] with r hr
  have hev (i : Fin 4) : ‖ev i‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro p
    change ‖p i‖ ≤ 1*‖p‖
    simpa only [one_mul] using norm_le_pi_norm p i
  refine ⟨hr.1,hr.2.1,fun p hp => ⟨?_,?_,hr.2.2.1 p hp⟩⟩
  · exact hr.2.2.2 (ev 2) (hev 2) (fun p hp => (hS p hp).1) p hp
  · exact hr.2.2.2 (ev 3) (hev 3) (fun p hp => (hS p hp).2) p hp

/-- A normal slab and midpoint closure for the finite-stage short hull. -/
theorem quartic_trap_normal_slab (a : ℝ) (g : ShortExponential (acceleration a) 0)
    {S : Set Point} (hbounded : Bornology.IsBounded S) (hS : ∀ p ∈ S, p 2 = 0 ∧ p 3 = 0) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      let Q := closure (shortHull g ((r • ·) '' S))
      IsCompact Q ∧
        (∀ ab ∈ g.segmentDomain, ab.1 ∈ Q → ab.2 ∈ Q → midpoint g ab.1 ab.2 ∈ Q) ∧
        ∀ p ∈ Q, |p 2| ≤ C*r^2 ∧ |p 3| ≤ C*r^2 := by
  obtain ⟨C,hC,R,hR,h⟩ := quartic_trap_normal_slab_and_chords a g hbounded hS
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with r hr
  exact ⟨hr.1, fun ab _ h₀ h₁ => (hr.2.1 ab h₀ h₁).2 _ (by norm_num),
    fun p hp => ⟨(hr.2.2 p hp).1,(hr.2.2 p hp).2.1⟩⟩

/-- Every maximizer is unattained in the finite-stage short hull of the
dilated horizontal generators. The geometric input supplies a convergent subsequence
of attained maxima and collapse of the normal support determinants. -/
theorem quartic_hulls_unattained_of_contact_limits
    {a : ℝ} (ha : 0 < a) (ℓ₀ ℓ₁ : ℝ) (g : ShortExponential (acceleration a) 0)
    (S : Set Point) (hbounded : Bornology.IsBounded S)
    (hHorizontal : ∀ p ∈ S, p 2 = 0 ∧ p 3 = 0)
    (hgeometry : ∀ (r : ℕ → ℝ) (p : ℕ → Point),
      Tendsto r atTop (𝓝[>] (0 : ℝ)) →
      (∀ᶠ i in atTop, let H := shortHull g ((r i • ·) '' S)
        p i ∈ H ∧ IsMaxOn (quarticObjective a (r i) ℓ₀ ℓ₁) (closure H) (p i)) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ (z P : ℕ → Phase) (b c : ℕ → ℝ) (U : Point), speedSq U = 1 ∧
        Tendsto z atTop (𝓝 ((0 : Point),(0 : Point))) ∧
        Tendsto P atTop (𝓝 ((0 : Point),U)) ∧
        (∀ᶠ i in atTop, let Q := closure (shortHull g ((r (σ i) • ·) '' S))
          let γ := g.path (z i)
          0 < c i ∧ γ (b i) = velocityDilation (c i) (P i) ∧ (z i).2 ≠ 0 ∧
          b i ∈ Ioo 0 1 ∧ (γ (b i)).1 = p (σ i) ∧ (∀ s ∈ Icc 0 (1 : ℝ), (γ s).1 ∈ Q)) ∧
        (∀ δ > (0 : ℝ), ∀ᶠ i in atTop,
          let Q := closure (shortHull g ((r (σ i) • ·) '' S))
          let p := (g.path (z i) (b i)).1
          ∀ v w : Point →L[ℝ] ℝ, ‖v‖ = 1 → ‖w‖ = 1 →
            ArcSupport Q p v → ArcSupport Q p w →
            |v (normal 1 0)*w (normal 0 1)-v (normal 0 1)*w (normal 1 0)| < δ)) :
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      let H := shortHull g ((r • ·) '' S)
      ¬ ∃ p ∈ H, IsMaxOn (quarticObjective a r ℓ₀ ℓ₁) (closure H) p := by
  classical
  let H (r : ℝ) := shortHull g ((r • ·) '' S)
  let Q (r : ℝ) := closure (H r)
  obtain ⟨C,hC,htrap⟩ := quartic_trap_normal_slab a g hbounded hHorizontal
  have hnc : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      ¬ ∃ p ∈ H r, IsMaxOn (quarticObjective a r ℓ₀ ℓ₁) (Q r) p := by
    by_contra hbad
    let B := {r : ℝ | ∃ p ∈ H r, IsMaxOn (quarticObjective a r ℓ₀ ℓ₁) (Q r) p}
    have hf : ∃ᶠ r in 𝓝[>] (0 : ℝ), r ∈ B := hbad
    haveI : ((𝓝[>] (0 : ℝ)) ⊓ 𝓟 B).NeBot := frequently_mem_iff_neBot.mp hf
    obtain ⟨r,hr⟩ := exists_seq_tendsto ((𝓝[>] (0 : ℝ)) ⊓ 𝓟 B)
    obtain ⟨hr₀,hrB⟩ := tendsto_inf.mp hr
    have hmax : ∀ᶠ i in atTop, ∃ p, p ∈ H (r i) ∧ IsMaxOn (quarticObjective a (r i) ℓ₀ ℓ₁)
        (Q (r i)) p := (tendsto_principal.mp hrB : ∀ᶠ i in atTop, r i ∈ B)
    classical
    let p (i : ℕ) := if hi : ∃ p, p ∈ H (r i) ∧ IsMaxOn (quarticObjective a (r i) ℓ₀ ℓ₁)
        (Q (r i)) p then Classical.choose hi else 0
    have hp : ∀ᶠ i in atTop, p i ∈ H (r i) ∧ IsMaxOn (quarticObjective a (r i) ℓ₀ ℓ₁) (Q (r i)) (p i) :=
      hmax.mono fun i hi => by simpa only [p,dif_pos hi] using Classical.choose_spec hi
    obtain ⟨σ,hσ,z,P,b,c,U,hunit,hz,hP,hfamily,hdet⟩ := hgeometry r p hr₀ hp
    have hrσ := hr₀.comp hσ.tendsto_atTop
    have hpos := hrσ.eventually self_mem_nhdsWithin
    have hslab : ∀ᶠ i in atTop, |(P i).1 2| ≤ C*(r (σ i))^2 ∧ |(P i).1 3| ≤ C*(r (σ i))^2 := by
      filter_upwards [hfamily,hσ.tendsto_atTop.eventually hp,hrσ.eventually htrap] with i hi hpi hti
      have he : (g.path (z i) (b i)).1 = (P i).1 := by
        simpa only [velocityDilation_apply] using congrArg Prod.fst hi.2.1
      rw [← he,hi.2.2.2.2.1]
      exact hti.2.2 _ (subset_closure hpi.1)
    have hbound (j : Fin 4) (hj : j = 2 ∨ j = 3) :
        Tendsto (fun i => (P i).1 j / r (σ i)) atTop (𝓝 0) := by
      have H : Tendsto (fun i => C*r (σ i)) atTop (𝓝 0) := by
        simpa only [mul_zero] using (hrσ.mono_right nhdsWithin_le_nhds).const_mul C
      apply squeeze_zero_norm' _ H
      filter_upwards [hslab,hpos] with i hi hri
      have hri' : 0 < r (σ i) := hri
      have h := if hj₂ : j = 2 then hj₂.symm ▸ hi.1 else
        (hj.resolve_left hj₂).symm ▸ hi.2
      rw [Real.norm_eq_abs,abs_div,abs_of_pos hri']
      apply (div_le_div_of_nonneg_right h hri'.le).trans_eq
      field_simp
      ring
    have hz₂ := hbound 2 (Or.inl rfl)
    have hz₃ := hbound 3 (Or.inr rfl)
    have hm := objective_covector_tends a ℓ₀ ℓ₁ (hrσ.mono_right nhdsWithin_le_nhds) hP.fst_nhds hz₂ hz₃
    have hmax' : ∀ᶠ i in atTop, IsMaxOn (quarticObjective a (r (σ i)) ℓ₀ ℓ₁) (Q (r (σ i)))
        (g.path (z i) (b i)).1 := by
      filter_upwards [hfamily, hσ.tendsto_atTop.eventually hp] with i hi hpi
      exact hi.2.2.2.2.1.symm ▸ hpi.2
    have hmS : ∀ᶠ i in atTop, ArcSupport (Q (r (σ i))) (g.path (z i) (b i)).1
        (quarticObjectiveCovector a (r (σ i)) ℓ₀ ℓ₁ (P i).1) := by
      filter_upwards [hfamily,hmax'] with i hi hmaxi
      have he : (g.path (z i) (b i)).1 = (P i).1 := by
        simpa only [velocityDilation_apply] using congrArg Prod.fst hi.2.1
      rw [← he]
      exact objective_support hmaxi
    apply no_quartic_attained_maximizer_limit ha ℓ₀ ℓ₁ g (c := c) hunit hrσ hz hP hz₂ hz₃ _
      (fun _ _ hM hMS => limiting_support_of_small_normal_determinants hm hmS hdet hM hMS)
    filter_upwards [hfamily, hmax', hrσ.eventually htrap] with i hi hmaxi hti
    exact ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2.2,hti.2.1,hmaxi⟩
  exact hnc

theorem quartic_hulls_nonclosed_of_contact_limits
    {a : ℝ} (ha : 0 < a) (ℓ₀ ℓ₁ : ℝ) (g : ShortExponential (acceleration a) 0)
    (S : Set Point) (hS : S.Nonempty) (hbounded : Bornology.IsBounded S)
    (hHorizontal : ∀ p ∈ S, p 2 = 0 ∧ p 3 = 0)
    (hgeometry : ∀ (r : ℕ → ℝ) (p : ℕ → Point),
      Tendsto r atTop (𝓝[>] (0 : ℝ)) →
      (∀ᶠ i in atTop, let H := shortHull g ((r i • ·) '' S)
        p i ∈ H ∧ IsMaxOn (quarticObjective a (r i) ℓ₀ ℓ₁) (closure H) (p i)) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ (z P : ℕ → Phase) (b c : ℕ → ℝ) (U : Point), speedSq U = 1 ∧
        Tendsto z atTop (𝓝 ((0 : Point),(0 : Point))) ∧
        Tendsto P atTop (𝓝 ((0 : Point),U)) ∧
        (∀ᶠ i in atTop, let Q := closure (shortHull g ((r (σ i) • ·) '' S))
          let γ := g.path (z i)
          0 < c i ∧ γ (b i) = velocityDilation (c i) (P i) ∧ (z i).2 ≠ 0 ∧
          b i ∈ Ioo 0 1 ∧ (γ (b i)).1 = p (σ i) ∧ (∀ s ∈ Icc 0 (1 : ℝ), (γ s).1 ∈ Q)) ∧
        (∀ δ > (0 : ℝ), ∀ᶠ i in atTop,
          let Q := closure (shortHull g ((r (σ i) • ·) '' S))
          let p := (g.path (z i) (b i)).1
          ∀ v w : Point →L[ℝ] ℝ, ‖v‖ = 1 → ‖w‖ = 1 →
            ArcSupport Q p v → ArcSupport Q p w →
            |v (normal 1 0)*w (normal 0 1)-v (normal 0 1)*w (normal 1 0)| < δ)) :
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      let H := shortHull g ((r • ·) '' S)
      IsCompact (closure H) ∧ ¬ IsClosed H := by
  classical
  obtain ⟨_,_,htrap⟩ := quartic_trap_normal_slab a g hbounded hHorizontal
  filter_upwards [htrap,quartic_hulls_unattained_of_contact_limits ha ℓ₀ ℓ₁ g
    S hbounded hHorizontal hgeometry] with r hq hn
  refine ⟨hq.1,fun hc => ?_⟩
  have hne : (closure (shortHull g ((r • ·) '' S))).Nonempty := by
    obtain ⟨s,hs⟩ := hS
    exact ⟨r • s,subset_closure (subset_shortHull g _ ⟨s,hs,rfl⟩)⟩
  have hcont : Continuous (quarticObjective a r ℓ₀ ℓ₁) := by
    unfold quarticObjective horizontalQuadratic
    simp only [div_eq_mul_inv]
    fun_prop
  obtain ⟨p,hpq,hm⟩ := hq.1.exists_isMaxOn hne hcont.continuousOn
  exact hn ⟨p,hc.closure_eq ▸ hpq,hm⟩

end
end KKM.CoupledQuarticSpray
