import CubicHullCentroid
import ShortChordCones
import AffineSignedJacobi
import ShortHullContact
import ShortRadialTriangle
import ProductHullContact
import MaximizingHullContact
import Mathlib.Analysis.Normed.Ring.Units

/-! The support limit and signed Jacobi test at the cubic maximizing contact.
All cone arguments take place in the original chart. The support is
represented by a covector, so its resolvent acts by precomposition. -/

open Filter Metric Set
open scoped Topology InnerProductSpace

namespace KKM.CubicHullChordExclusion

open ShortGeodesicChart HullInterpolation CubicHullHeightLimit CubicHullChordAsymptotic
open CubicHullCentroid CubicHullEdgeBarrier TangentChord ShortHullContact
open ShortSegmentMinimization CoordinateCurvature ParallelJacobi
open VariationalFlow ShortRadialTriangle

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem tendsto_of_error {ι F : Type*} [NormedAddCommGroup F]
    {l : Filter ι} {x y : ι → F} {b : ι → ℝ} {Y : F}
    (hy : Tendsto y l (𝓝 Y)) (hb : Tendsto b l (𝓝 0))
    (he : ∀ᶠ i in l, ‖x i - y i‖ ≤ b i) : Tendsto x l (𝓝 Y) := by
  have hz : Tendsto (fun i => x i - y i) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (.of_forall fun _ => norm_nonneg _) he
  simpa only [sub_add_cancel,zero_add] using hz.add hy

/-- The three generator rays are in the actual tangent cone. Their scaled
velocities approximate the straight displacements uniformly on the hull. -/
theorem eventually_generator_rays [ProperSpace E]
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0) (a b : E) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
      let Q := closure (shortHull g (radialGenerators r a b))
      ∀ p ∈ Q, ∀ A ∈ ({0,a,b} : Set E),
        let V := r⁻¹ • pairLog g p (r • A)
        V ∈ tangentCone Q p ∧ ‖V - (A - r⁻¹ • p)‖ ≤ C * r ^ 2 := by
  let R := ‖a‖ + ‖b‖
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have ha : ‖a‖ ≤ R := le_add_of_nonneg_right (norm_nonneg b)
  have hb : ‖b‖ ≤ R := le_add_of_nonneg_left (norm_nonneg a)
  obtain ⟨C,hC,_,_,hAffine⟩ := eventually_affine_chord_error g hΓ hzero hR
  obtain ⟨U,hU,hU₀,hDif,hRad⟩ := exists_contact_neighborhood g (christoffel_spray_contDiffAt hΓ)
    christoffel_quadratic
  obtain ⟨ρ,hρ,hρU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hU₀)
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r * R < ρ := by
    have h : ContinuousAt (fun r : ℝ => r * R) 0 := by fun_prop
    exact nhdsWithin_le_nhds (h.tendsto.eventually (Iio_mem_nhds (by simpa using hρ)))
  refine ⟨C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin,hAffine,hsmall,
    eventually_radial_hull_trap g hΓ.continuousAt hR ha hb] with r hr hAff hrs hTrap
  have hrp : 0 < r := hr
  let Q := closure (shortHull g (radialGenerators r a b))
  have inU (x : E) (hx : x ∈ Q) : x ∈ U := by
    apply hρU
    have hx' : r • (r⁻¹ • x) = x := by rw [smul_smul,mul_inv_cancel₀ hrp.ne',one_smul]
    rw [mem_ball,dist_zero_right,← hx',norm_smul,Real.norm_eq_abs,abs_of_pos hrp]
    exact (mul_le_mul_of_nonneg_left (hTrap.1 x hx) hrp.le).trans_lt hrs
  change ∀ p ∈ Q, ∀ A ∈ ({0,a,b} : Set E), _
  intro p hp A hA
  have hAq : r • A ∈ Q := by
    apply subset_closure (subset_shortHull g _ _)
    rcases hA with h | h | h
    · rw [show A = 0 from h,smul_zero]; simp [radialGenerators]
    · rw [show A = a from h]; simp [radialGenerators]
    · rw [show A = b from h]; simp [radialGenerators]
  let L := pairLog g p (r • A)
  obtain ⟨hab,herr⟩ := hAff (p,r • A) (hTrap.1 p hp) (hTrap.1 _ hAq)
  have hscale : r⁻¹ • (r • A) = A := by rw [smul_smul,inv_mul_cancel₀ hrp.ne',one_smul]
  have he := (herr 0 (by simp)).2.2.2
  rw [g.initial _ hab.1.2] at he
  refine ⟨smul_mem_tangentCone hp (inv_nonneg.mpr hrp.le) ?_,?_⟩
  · apply subset_closure
    apply log_mem_arcVelocities (ex := fun z => g.endpoint (p,z)) (log := pairLog g p)
    · have hd := hRad p (inU p hp) p (inU p hp)
      simpa only [zero_smul,g.segment_zero hd.1] using (hd.2 0 (by simp)).2
    · exact (hDif p (inU p hp)).1
    · intro t ht
      rw [((hRad p (inU p hp) _ (inU _ hAq)).2 t ht).2]
      exact (hTrap.2 (p,r • A) hp hAq).2 t ht
  · change ‖r⁻¹ • L - (A - r⁻¹ • p)‖ ≤ _
    change ‖r⁻¹ • L - (r⁻¹ • (r • A) - r⁻¹ • p)‖ ≤ _ at he
    rwa [hscale] at he

/-- At an interior limiting contact, every limit of supporting covectors
annihilates the two generator directions. Supports need not be unique. -/
theorem limiting_support [ProperSpace E]
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0) (c : Coordinates E) (a b : E)
    (hplane : ∀ X : E, X - c.normal X = c.x X • a + c.y X • b)
    {ι : Type*} {l : Filter ι} [NeBot l] {r : ι → ℝ} {p : ι → E} {q : E}
    (hr : Tendsto r l (𝓝[>] 0)) (hq : Tendsto (fun i => (r i)⁻¹ • p i) l (𝓝 q))
    (hplaneq : c.normal q = 0) (hslack : ∀ e : Edge, 0 < slack e (c.x q) (c.y q))
    {M : ι → E →L[ℝ] ℝ} {M₀ : E →L[ℝ] ℝ} (hM : Tendsto M l (𝓝 M₀))
    (hsupp : ∀ᶠ i in l, let Q := closure (shortHull g (radialGenerators (r i) a b))
      p i ∈ Q ∧ ∀ V ∈ tangentCone Q (p i), M i V ≤ 0) :
    M₀ a = 0 ∧ M₀ b = 0 := by
  obtain ⟨C,_,hRays⟩ := eventually_generator_rays g hΓ hzero a b
  have hr₀ := hr.mono_right nhdsWithin_le_nhds
  have hC : Tendsto (fun i => C * (r i)^2) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul (hr₀.pow 2)
  have htest (A : E) (hA : A ∈ ({0,a,b} : Set E)) : M₀ (A - q) ≤ 0 := by
    let V := fun i => (r i)⁻¹ • pairLog g (p i) (r i • A)
    have hlim : Tendsto V l (𝓝 (A - q)) := by
      apply tendsto_of_error (tendsto_const_nhds.sub hq) hC
      filter_upwards [hr.eventually hRays,hsupp] with i hi hs
      exact (hi _ hs.1 A hA).2
    have hc : Continuous (fun f : (E →L[ℝ] ℝ) × E => f.1 f.2) :=
      continuous_fst.clm_apply continuous_snd
    apply le_of_tendsto (hc.continuousAt.tendsto.comp (hM.prodMk_nhds hlim))
    filter_upwards [hr.eventually hRays,hsupp] with i hi hs
    exact hs.2 _ (hi _ hs.1 A hA).1
  have h₀ := htest 0 (by simp)
  have ha := htest a (by simp)
  have hb := htest b (by simp)
  let x := c.x q
  let y := c.y q
  have hx : 0 < x := hslack .x
  have hy : 0 < y := hslack .y
  have hz : 0 < 1-x-y := hslack .diagonal
  have hq' : q = x • a + y • b := by simpa only [hplaneq,sub_zero] using hplane q
  have hval : M₀ q = x * M₀ a + y * M₀ b := by
    conv_lhs => rw [hq']
    simp only [map_add,map_smul,smul_eq_mul]
  simp only [zero_sub,map_neg,map_sub] at h₀ ha hb
  have hsum : (1-x-y) * (-M₀ q) + x * (M₀ a - M₀ q) +
      y * (M₀ b - M₀ q) = 0 := by linear_combination -hval
  have hn₀ := mul_nonpos_of_nonneg_of_nonpos hz.le h₀
  have hna := mul_nonpos_of_nonneg_of_nonpos hx.le ha
  have hnb := mul_nonpos_of_nonneg_of_nonpos hy.le hb
  have hq₀ : M₀ q = 0 := by
    have h : (1-x-y) * (-M₀ q) = 0 := by linarith
    rcases mul_eq_zero.mp h with h | h
    · exact (hz.ne' h).elim
    · linarith
  constructor
  · have h : x * (M₀ a - M₀ q) = 0 := by linarith
    rcases mul_eq_zero.mp h with h | h
    · exact (hx.ne' h).elim
    · linarith
  · have h : y * (M₀ b - M₀ q) = 0 := by linarith
    rcases mul_eq_zero.mp h with h | h
    · exact (hy.ne' h).elim
    · linarith

/-- The differential of the rescaled objective, in scaled coordinates. -/
def supportCovector (c : Coordinates E) (r u v ε : ℝ) (X : E) : E →L[ℝ] ℝ :=
  c.height +
    r ^ 2 • ((2 * ε) • innerSL ℝ X -
      (v-u) • (c.y X • c.x + c.x X • c.y)) +
    (2 : ℝ) • (innerSL ℝ (c.normal X)).comp c.normal

omit [CompleteSpace E] in
private theorem support_derivative (c : Coordinates E) (r u v ε : ℝ) (X : E) :
    HasFDerivAt (fun Y => c.height Y +
      r^2 * (ε * ‖Y‖^2 - (v-u) * (c.x Y * c.y Y)) + ‖c.normal Y‖^2)
      (supportCovector c r u v ε X) X := by
  have hs := (hasFDerivAt_id X).norm_sq.const_mul ε
  have hp := ((c.x.hasFDerivAt (x := X)).mul (c.y.hasFDerivAt (x := X))).const_mul (v-u)
  have h := (c.height.hasFDerivAt.add ((hs.sub hp).const_mul (r^2))).add
    (c.normal.hasFDerivAt (x := X)).norm_sq
  convert h using 1
  ext W
  simp only [supportCovector,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    smul_eq_mul,innerSL_apply,id_eq]
  ring

omit [CompleteSpace E] in
/-- At a maximizer the rescaled differential is an outward support
on the entire closed tangent cone in the original chart. -/
theorem supportCovector_nonpos (c : Coordinates E) {r u v ε : ℝ} (hr : 0 < r)
    {Q : Set E} {p : E}
    (hmax : IsMaxOn (fun x => objective c r u v ε (r⁻¹ • x)) Q p) :
    ∀ W ∈ tangentCone Q p, supportCovector c r u v ε (r⁻¹ • p) W ≤ 0 := by
  let S : E →L[ℝ] E := r⁻¹ • ContinuousLinearMap.id ℝ E
  let f := fun Y : E => c.height Y +
      r^2 * (ε * ‖Y‖^2 - (v-u) * (c.x Y * c.y Y)) + ‖c.normal Y‖^2
  let L := supportCovector c r u v ε (S p)
  have hf (Y : E) : f Y = r^2 * objective c r u v ε Y := by
    dsimp [f,objective,Coordinates.correctedHeight]
    field_simp [hr.ne']; ring
  have hm : IsMaxOn (f ∘ S) Q p := by
    intro x hx
    change f (S x) ≤ f (S p)
    rw [hf,hf]
    exact mul_le_mul_of_nonneg_left (hmax hx) (sq_nonneg _)
  have hd := (support_derivative c r u v ε (S p)).comp p S.hasFDerivAt
  apply closure_minimal (s := arcVelocities Q p)
    (t := {W : E | L W ≤ 0}) _ (isClosed_le L.continuous continuous_const)
  rintro W ⟨γ,hγ₀,hγ,hγQ⟩
  have ht := (hd.comp_hasDerivAt_of_eq 0 hγ hγ₀.symm).tendsto_slope_zero_right
  have hle : (L.comp S) W ≤ 0 := by
    apply le_of_tendsto ht
    filter_upwards [hγQ,self_mem_nhdsWithin] with t ht hpos
    simp only [slope_def_field,zero_add,Function.comp_apply,hγ₀,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hpos.le) (sub_nonpos.mpr (hm ht))
  change L W ≤ 0
  change L (r⁻¹ • W) ≤ 0 at hle
  rw [map_smul,smul_eq_mul] at hle
  exact nonpos_of_mul_nonpos_right hle (inv_pos.mpr hr)

omit [CompleteSpace E] in
/-- The limiting covector is the prescribed normal height functional.
The normal slab supplies the vanishing last term. -/
theorem supportCovector_tendsto (c : Coordinates E) (u v ε : ℝ)
    {ι : Type*} {l : Filter ι} {r : ι → ℝ} {X : ι → E} {q : E}
    (hr : Tendsto r l (𝓝 0)) (hX : Tendsto X l (𝓝 q)) (hn : c.normal q = 0) :
    Tendsto (fun i => supportCovector c (r i) u v ε (X i)) l (𝓝 c.height) := by
  have hcont : Continuous (fun z : ℝ × E => supportCovector c z.1 u v ε z.2) := by
    unfold supportCovector
    fun_prop
  have h := hcont.continuousAt.tendsto.comp (hr.prodMk_nhds hX)
  simpa [supportCovector,hn] using h

private theorem isUnit_step (J : E →L[ℝ] E) {t : ℝ} (ht : 0 ≤ t) (h : t * ‖J‖ < 1) :
    IsUnit (1 - t • J) := by
  have h' : ‖t • J‖ < 1 := by rwa [norm_smul t J,Real.norm_eq_abs,abs_of_nonneg ht]
  exact ⟨Units.oneSub (t • J) h', Units.val_oneSub _ _⟩

/-- Use the primal inverse step and pull back the supporting covector.
The Jacobi operator need only be self-adjoint at the limiting metric,
where the covector identity is converted to a vector identity. -/
theorem fixed_resolvent_limit {ι : Type*} {l : Filter ι} {K : ι → Set E}
    {J : ι → E →L[ℝ] E} {J₀ : E →L[ℝ] E}
    {M : ι → E →L[ℝ] ℝ} {M₀ : E →L[ℝ] ℝ} (a b : E)
    (hJ : Tendsto J l (𝓝 J₀)) (hM : Tendsto M l (𝓝 M₀))
    (hcone : ∀ᶠ i in l, IsClosed (K i) ∧ Convex ℝ (K i) ∧ (0 : E) ∈ K i ∧
      (∀ w ∈ K i, ∀ s : ℝ, 0 ≤ s → s • w ∈ K i) ∧
      (∀ L : E →L[ℝ] ℝ, (∀ w ∈ K i, L w ≤ 0) →
        ∀ w ∈ K i, L w = 0 → L (J i w) ≤ 0) ∧
      ∀ w ∈ K i, M i w ≤ 0)
    (hconf : ∀ (N : ι → E →L[ℝ] ℝ) (N₀ : E →L[ℝ] ℝ),
      Tendsto N l (𝓝 N₀) → (∀ᶠ i in l, ∀ w ∈ K i, N i w ≤ 0) → N₀ a = 0 ∧ N₀ b = 0) :
    M₀ (J₀ a) = 0 ∧ M₀ (J₀ b) = 0 := by
  let B := ‖J₀‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hJB : ∀ᶠ i in l, ‖J i‖ < B := hJ.norm.eventually (Iio_mem_nhds (by dsimp [B]; linarith))
  let R := fun (t : ℝ) (A : E →L[ℝ] E) => Ring.inverse (1 - t • A)
  have hbase := hconf M M₀ hM (hcone.mono fun _ hi => hi.2.2.2.2.2)
  have hsmall (t : ℝ) (ht : t ∈ Ioo 0 B⁻¹) : t * B < 1 :=
    (lt_div_iff₀ hB).mp (by simpa [one_div] using ht.2)
  have hun (t : ℝ) (ht : t ∈ Ioo 0 B⁻¹) : IsUnit (1 - t • J₀) :=
    isUnit_step J₀ ht.1.le ((mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right zero_le_one) ht.1.le).trans_lt (hsmall t ht))
  have hnull (t : ℝ) (ht : t ∈ Ioo 0 B⁻¹) :
      M₀ (R t J₀ a) = 0 ∧ M₀ (R t J₀ b) = 0 := by
    have he : Tendsto (fun i => 1 - t • J i) l (𝓝 (1 - t • J₀)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.smul hJ)
    obtain ⟨unit,hu⟩ := hun t ht
    have hc : ContinuousAt (Ring.inverse : (E →L[ℝ] E) → _) (1 - t • J₀) := by
      rw [← hu]
      exact NormedRing.inverse_continuousAt unit
    have hR : Tendsto (fun i => R t (J i)) l (𝓝 (R t J₀)) := hc.tendsto.comp he
    have hcomp : Continuous (fun f : (E →L[ℝ] ℝ) × (E →L[ℝ] E) => f.1.comp f.2) :=
      continuous_fst.clm_comp continuous_snd
    apply hconf (fun i => (M i).comp (R t (J i))) (M₀.comp (R t J₀))
      (hcomp.continuousAt.tendsto.comp (hM.prodMk_nhds hR))
    filter_upwards [hcone,hJB] with i hi hj w hw
    obtain ⟨hcl,hcv,hz,hscale,hsigned,hMi⟩ := hi
    have hbound := (mul_le_mul_of_nonneg_left hj.le ht.1.le).trans_lt (hsmall t ht)
    have heq : R t (J i) w - t • J i (R t (J i) w) = w := by
      have hh := congrArg (fun A : E →L[ℝ] E => A w)
        (Ring.mul_inverse_cancel (1 - t • J i) (isUnit_step _ ht.1.le hbound))
      simpa only [R,ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply] using hh
    apply hMi
    refine ProductHullContact.inverse_step_mem _ hcl hcv hz hscale (J i) ?_ ht.1.le hbound ?_
    · intro n hn y hy horth
      exact hsigned (innerSL ℝ n) hn y hy horth
    · exact heq.symm ▸ hw
  have hzero (w : E) (hw : M₀ w = 0)
      (hRw : ∀ t ∈ Ioo (0 : ℝ) B⁻¹, M₀ (R t J₀ w) = 0) : M₀ (J₀ w) = 0 := by
    have htest : ∀ᶠ t in 𝓝[>] (0 : ℝ), M₀ (J₀ (R t J₀ w)) = 0 := by
      filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hB)] with t ht
      have heq := congrArg (fun A : E →L[ℝ] E => M₀ (A w))
        (Ring.mul_inverse_cancel (1 - t • J₀) (hun t ht))
      simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply, map_sub, map_smul,
        smul_eq_mul, ← show R t J₀ = Ring.inverse (1 - t • J₀) from rfl, hRw t ht, hw,
        zero_sub,neg_eq_zero] at heq
      exact (mul_eq_zero.mp heq).resolve_left (ne_of_gt ht.1)
    have hc : ContinuousAt (fun t : ℝ => R t J₀) 0 := by
      have h := NormedRing.inverse_continuousAt (1 : (E →L[ℝ] E)ˣ)
      have hstep : Continuous (fun t : ℝ => (1 : E →L[ℝ] E) - t • J₀) := by fun_prop
      exact ContinuousAt.comp_of_eq h hstep.continuousAt (by simp)
    have hd : Continuous (fun A : E →L[ℝ] E => M₀ (J₀ (A w))) :=
      M₀.continuous.comp (J₀.continuous.comp (continuous_id.clm_apply continuous_const))
    have hlim : Tendsto (fun t : ℝ => M₀ (J₀ (R t J₀ w))) (𝓝[>] 0) (𝓝 (M₀ (J₀ w))) := by
      have h := (hd.continuousAt.tendsto.comp hc.tendsto).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [R,Ring.inverse_one,ContinuousLinearMap.one_apply] using h
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (htest.mono fun _ hi => hi.symm))
  exact ⟨hzero a hbase.1 (fun t ht => (hnull t ht).1),
    hzero b hbase.2 (fun t ht => (hnull t ht).2)⟩

private def objectiveSecond (c : Coordinates E) (r u v ε : ℝ) (X V A : E) : ℝ :=
  c.heightSecond r u v X V A +
  ε * (2 * ‖V‖^2 + 2 * ⟪X,A⟫_ℝ) +
  (r^2)⁻¹ * (2 * ⟪c.normal X,c.normal A⟫_ℝ) +
  (r^2)⁻¹ * (2 * ‖c.normal V‖^2)

omit [CompleteSpace E] in
private theorem objective_second_nonpos (c : Coordinates E) (r u v ε : ℝ)
    {X V : ℝ → E} {t : ℝ} {A : E}
    (hX : ∀ᶠ s in 𝓝 t, HasDerivAt X (V s) s)
    (hV : HasDerivAt V A t)
    (hm : IsLocalMax (fun s => objective c r u v ε (X s)) t) :
    objectiveSecond c r u v ε (X t) (V t) A ≤ 0 := by
  let first := fun s => (r^2)⁻¹ * c.height (V s) -
    (v-u) * (c.x (V s) * c.y (X s) + c.x (X s) * c.y (V s)) +
    ε * (2 * ⟪X s,V s⟫_ℝ) + (r^2)⁻¹ * (2 * ⟪c.normal (X s),c.normal (V s)⟫_ℝ)
  have hfirst : ∀ᶠ s in 𝓝 t, HasDerivAt (fun w => objective c r u v ε (X w)) (first s) s := by
    filter_upwards [hX] with s h
    have h' := ((((c.height.hasFDerivAt.comp_hasDerivAt s h).const_mul ((r^2)⁻¹)).sub
      (((c.x.hasFDerivAt.comp_hasDerivAt s h).mul
        (c.y.hasFDerivAt.comp_hasDerivAt s h)).const_mul (v-u))).add
      (h.norm_sq.const_mul ε)).add
        (((c.normal.hasFDerivAt.comp_hasDerivAt s h).norm_sq).const_mul ((r^2)⁻¹))
    convert h' using 1
    · funext w
      simp only [objective,Coordinates.correctedHeight,Function.comp_apply]
      ring
  have hp := hX.self_of_nhds
  have hyx := (c.x.hasFDerivAt.comp_hasDerivAt t hp)
  have hyy := (c.y.hasFDerivAt.comp_hasDerivAt t hp)
  have hvx := (c.x.hasFDerivAt.comp_hasDerivAt t hV)
  have hvy := (c.y.hasFDerivAt.comp_hasDerivAt t hV)
  have h₂ := ((((c.height.hasFDerivAt.comp_hasDerivAt t hV).const_mul ((r^2)⁻¹)).sub
    (((hvx.mul hyy).add (hyx.mul hvy)).const_mul (v-u))).add
    ((hp.inner ℝ hV).const_mul (ε * 2))).add
      (((c.normal.hasFDerivAt.comp_hasDerivAt t hp).inner ℝ
        (c.normal.hasFDerivAt.comp_hasDerivAt t hV)).const_mul ((r^2)⁻¹ * 2))
  apply MaximizingHullContact.second_nonpos_of_max hfirst _ hm
  convert h₂ using 1
  · funext w
    simp only [first,Function.comp_apply]
    ring
  · simp only [objectiveSecond,Coordinates.heightSecond,Function.comp_apply,real_inner_self_eq_norm_sq]
    ring

omit [CompleteSpace E] in
private theorem chord_objective_second_nonpos
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (c : Coordinates E) {r : ℝ} (hr : 0 < r) (u v ε : ℝ) {z : E × E}
    (hz : z ∈ g.source) {t : ℝ} (ht : t ∈ Ioo 0 1) {Q : Set E}
    (hpath : ∀ s ∈ Icc 0 1, (g.path z s).1 ∈ Q)
    (hm : IsMaxOn (fun x => objective c r u v ε (r⁻¹ • x)) Q (g.path z t).1)
    (k : ℝ) :
    let X := r⁻¹ • (g.path z t).1
    let V := k • (r⁻¹ • (g.path z t).2)
    objectiveSecond c r u v ε X V (scaledAcceleration Γ r X V) ≤ 0 := by
  let S : E →L[ℝ] E := r⁻¹ • ContinuousLinearMap.id ℝ E
  let X := fun s => S (g.path z s).1
  let V := fun s => S (g.path z s).2
  have hder (s : ℝ) (hs : s ∈ Ioo 0 1) :=
    (g.follows z hz s (Ioo_subset_Icc_self hs)).hasDerivAt
      (mem_of_superset (isOpen_Ioo.mem_nhds hs) Ioo_subset_Icc_self)
  have htime : ∀ᶠ s in 𝓝 t, s ∈ Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds ht
  have hX : ∀ᶠ s in 𝓝 t, HasDerivAt X (V s) s := htime.mono fun s hs =>
    (S.hasFDerivAt.comp_hasDerivAt s (hder s hs).fst)
  have hV : HasDerivAt V (scaledAcceleration Γ r (X t) (V t)) t := by
    have h := S.hasFDerivAt.comp_hasDerivAt t (hder t ht).snd
    exact (scaled_chord_acceleration hr.ne' (g.path z t)) ▸ h
  have hmax : IsLocalMax (fun s => objective c r u v ε (X s)) t :=
    htime.mono fun s hs => hm (hpath s (Ioo_subset_Icc_self hs))
  have h := objective_second_nonpos c r u v ε hX hV hmax
  have hscale : scaledAcceleration Γ r (X t) (k • V t) =
      k^2 • scaledAcceleration Γ r (X t) (V t) := by
    simp only [scaledAcceleration,map_smul,ContinuousLinearMap.smul_apply,smul_smul]
    congr 1
    ring
  change objectiveSecond c r u v ε (X t) (k • V t)
    (scaledAcceleration Γ r (X t) (k • V t)) ≤ 0
  rw [hscale]
  convert mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) h using 1
  simp only [objectiveSecond,Coordinates.heightSecond,map_smul,smul_eq_mul,
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

set_option maxSynthPendingDepth 18 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3000 in
omit [CompleteSpace E] in
private theorem curvatureOperator_tendsto
    {Γ : E → E →L[ℝ] E →L[ℝ] E} (hΓ : ContDiffAt ℝ 2 Γ (0 : E))
    {ι : Type*} {l : Filter ι} {p V : ι → E} {U : E}
    (hp : Tendsto p l (𝓝 0)) (hV : Tendsto V l (𝓝 U)) :
    Tendsto (fun i => curvatureOperator Γ (p i) (V i)) l (𝓝 (curvatureOperator Γ 0 U)) := by
  let G := E →L[ℝ] (E →L[ℝ] E)
  let D := E →L[ℝ] G
  let F := fun z : E × G × D =>
    (ContinuousLinearMap.apply ℝ E z.1).comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] E) z.1).comp z.2.2) -
      (z.2.2 z.1).flip z.1 + z.2.1.flip (z.2.1 z.1 z.1) -
      (z.2.1 z.1).comp (z.2.1.flip z.1)
  have hc : Continuous F := by
    have hU : Continuous (fun z : E × G × D => z.1) := continuous_fst
    have hΓ' : Continuous (fun z : E × G × D => z.2.1) := continuous_fst.comp continuous_snd
    have hD : Continuous (fun z : E × G × D => z.2.2) := continuous_snd.comp continuous_snd
    have hflip : Continuous (fun f : E →L[ℝ] E →L[ℝ] E => f.flip) :=
      (ContinuousLinearMap.flipₗᵢ ℝ E E E).continuous
    have hc₁ := (ContinuousLinearMap.apply ℝ E).continuous.comp hU
    have hc₂ := (ContinuousLinearMap.apply ℝ (E →L[ℝ] E)).continuous.comp hU
    have hΓU := hΓ'.clm_apply hU
    exact (((hc₁.clm_comp (hc₂.clm_comp hD)).sub
      ((hflip.comp (hD.clm_apply hU)).clm_apply hU)).add
      ((hflip.comp hΓ').clm_apply (hΓU.clm_apply hU))).sub
      (hΓU.clm_comp ((hflip.comp hΓ').clm_apply hU))
  have hg : Tendsto (fun i => Γ (p i)) l (𝓝 (Γ 0)) := hΓ.continuousAt.tendsto.comp hp
  have hDer : ContDiffAt ℝ 1 (fderiv ℝ Γ) 0 := hΓ.fderiv_right (by norm_num)
  have hd : Tendsto (fun i => fderiv ℝ Γ (p i)) l (𝓝 (fderiv ℝ Γ 0)) :=
    hDer.continuousAt.tendsto.comp hp
  have hdata : Tendsto (fun i => (V i, Γ (p i), fderiv ℝ Γ (p i))) l (𝓝 (U, Γ 0, fderiv ℝ Γ 0)) :=
    hV.prodMk_nhds (hg.prodMk_nhds hd)
  change Tendsto (F ∘ fun i => (V i, Γ (p i), fderiv ℝ Γ (p i))) l
    (𝓝 (F (U, Γ 0, fderiv ℝ Γ 0)))
  exact hc.continuousAt.tendsto.comp hdata

omit [CompleteSpace E] in
private theorem limiting_polynomial_nonneg
    {Γ : E → E →L[ℝ] E →L[ℝ] E} (c : Coordinates E) (a b U q : E)
    (hU : U = c.x U • a + c.y U • b) (hU₀ : U ≠ 0)
    (ha : c.height (curvatureOperator Γ 0 U a) = 0)
    (hb : c.height (curvatureOperator Γ 0 U b) = 0) :
    let u := c.height (riemann Γ 0 a b a) / 3
    let v := c.height (riemann Γ 0 a b b) / 3
    0 ≤ (v-u)*u*v → 0 ≤ polynomial u v (c.x q) (c.y q) (c.x U) (c.y U) := by
  intro u v hsign
  let ξ := c.x U
  let η := c.y U
  have hA : c.height (riemann Γ 0 a U U) = 3 * η * (u * ξ + v * η) := by
    conv_lhs => rw [show U = ξ • a + η • b from hU]
    simp only [riemann_add_middle,riemann_add_last,riemann_smul_middle,riemann_smul_last,
      riemann_same,smul_zero,zero_add,add_zero,map_smul,map_add,smul_eq_mul,u,v]
    ring
  have hB : c.height (riemann Γ 0 b U U) = -3 * ξ * (u * ξ + v * η) := by
    conv_lhs => rw [show U = ξ • a + η • b from hU]
    simp only [riemann_add_middle,riemann_add_last,riemann_smul_middle,riemann_smul_last,
      riemann_same,smul_zero,zero_add,add_zero]
    rw [riemann_swap Γ 0 b a a,riemann_swap Γ 0 b a b]
    simp only [map_smul,map_add,map_neg,smul_eq_mul,u,v]
    ring
  rw [riemann_jacobi,ha] at hA
  rw [riemann_jacobi,hb] at hB
  have horth : u * ξ + v * η = 0 := by
    by_contra h
    have hη : η = 0 := by
      have he : (3 * η) * (u * ξ + v * η) = 0 := hA.symm
      exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right h)).resolve_left (by norm_num)
    have hξ : ξ = 0 := by
      have he : (-3 * ξ) * (u * ξ + v * η) = 0 := hB.symm
      exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right h)).resolve_left (by norm_num)
    exact hU₀ (by simpa only [← show ξ = c.x U from rfl,← show η = c.y U from rfl,
      hξ,hη,zero_smul,add_zero] using hU)
  change 0 ≤ polynomial u v (c.x q) (c.y q) ξ η
  unfold polynomial
  rw [horth,mul_zero,zero_sub]
  by_cases hv : v = 0
  · by_cases hu : u = 0
    · simp [hu,hv]
    · have he : ξ = 0 := by
        rw [hv,zero_mul,add_zero] at horth
        exact (mul_eq_zero.mp horth).resolve_left hu
      simp [he]
  · have he : η = -(u * ξ) / v := (eq_div_iff hv).2 (by linarith only [horth])
    rw [he]
    have hEq : - (2 * (v-u) * ξ * (-(u*ξ) / v)) = (2 * ξ^2 / v^2) * ((v-u)*u*v) := by
      field_simp [hv]
      ring
    rw [hEq]
    exact mul_nonneg (by positivity) hsign

private def hessianRest (c : Coordinates E) (r u v ε : ℝ) (X V B : E) : ℝ :=
  c.height B - (v-u) *
    (r^2 * (c.x B * c.y X + c.x X * c.y B) + 2 * c.x V * c.y V) +
  ε * (2 * ‖V‖^2 + r^2 * (2 * ⟪X,B⟫_ℝ)) + 2 * ⟪c.normal X,c.normal B⟫_ℝ

omit [CompleteSpace E] in
private theorem scaled_acceleration_limit
    {Γ : E → E →L[ℝ] E →L[ℝ] E} (hΓ : ContDiffAt ℝ 2 Γ (0 : E)) (hzero : Γ 0 = 0)
    {ι : Type*} {l : Filter ι} {r : ι → ℝ} {X V : ι → E} {q U : E}
    (hr : Tendsto r l (𝓝[>] 0)) (hX : Tendsto X l (𝓝 q))
    (hV : Tendsto V l (𝓝 U)) (hunit : ∀ᶠ i in l, ‖V i‖ = 1) :
    Tendsto (fun i => ((r i)^2)⁻¹ • scaledAcceleration Γ (r i) (X i) (V i)) l
      (𝓝 (-(fderiv ℝ Γ 0 q U U))) := by
  let D := fderiv ℝ Γ (0 : E)
  let R := ‖q‖ + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨C,_,hTaylor⟩ := scaled_acceleration_taylor hΓ hzero hR
  have hr₀ := hr.mono_right nhdsWithin_le_nhds
  have hbound : ∀ᶠ i in l, ‖X i‖ < R :=
    hX.norm.eventually (Iio_mem_nhds (by dsimp [R]; linarith))
  have hc : Continuous (fun x : E × E => -(D x.1 x.2 x.2)) :=
    (((D.continuous.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd).neg
  have hC : Tendsto (fun i => C * r i) l (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hr₀
  apply tendsto_of_error (hc.continuousAt.tendsto.comp (hX.prodMk_nhds hV)) hC
  filter_upwards [hr.eventually hTaylor,hr.eventually self_mem_nhdsWithin,hbound,hunit]
    with i ht hp hXi hVi
  have hri : 0 < r i := hp
  have h := (ht (X i) (V i) hXi.le).1
  rw [hVi,one_pow,mul_one] at h
  have hs : ((r i)^2)⁻¹ * (r i)^2 = 1 := inv_mul_cancel₀ (pow_ne_zero _ hri.ne')
  change ‖((r i)^2)⁻¹ • scaledAcceleration Γ (r i) (X i) (V i) -
    -(D (X i) (V i) (V i))‖ ≤ _
  rw [sub_neg_eq_add, ← one_smul ℝ (D (X i) (V i) (V i)),← hs,← smul_smul,← smul_add,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((r i)^2)⁻¹ * (C * (r i)^3) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp [hri.ne']; ring

omit [CompleteSpace E] in
private theorem hessian_eq_rest (c : Coordinates E) {r : ℝ} (hr : r ≠ 0)
    (u v ε : ℝ) (X V A : E) :
    objectiveSecond c r u v ε X V A =
    hessianRest c r u v ε X V ((r^2)⁻¹ • A) + (r^2)⁻¹ * (2 * ‖c.normal V‖^2) := by
  simp only [objectiveSecond,hessianRest,Coordinates.heightSecond,map_smul,smul_eq_mul,
    real_inner_smul_right]
  field_simp [hr]
  ring_nf
  simp

/-- The normal penalty bounds the transverse speed linearly in the
radius as soon as the remaining terms are bounded below. -/
theorem normal_velocity_bound {ι : Type*} {l : Filter ι} {r f w : ι → ℝ} {f₀ : ℝ}
    (hr : Tendsto r l (𝓝[>] 0)) (hf : Tendsto f l (𝓝 f₀))
    (hW : ∀ᶠ i in l, 0 ≤ w i ∧ f i + ((r i)^2)⁻¹ * (2 * (w i)^2) ≤ 0) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ i in l, w i ≤ C * r i := by
  let C := |f₀| + 1
  have hC : 1 ≤ C := le_add_of_nonneg_left (abs_nonneg f₀)
  have hCp : 0 ≤ C := zero_le_one.trans hC
  have hlo : -f₀ < C := by dsimp [C]; linarith [neg_le_abs f₀]
  refine ⟨C,hCp,?_⟩
  filter_upwards [hr.eventually self_mem_nhdsWithin,hf.neg.eventually (Iio_mem_nhds hlo),hW]
    with i hi hf' hw
  have hpos : 0 < r i := hi
  have h := mul_le_mul_of_nonneg_left hw.2 (sq_nonneg (r i))
  rw [mul_add,← mul_assoc (r i ^ 2),mul_inv_cancel₀ (pow_ne_zero _ hpos.ne'),
    one_mul,mul_zero] at h
  apply (sq_le_sq₀ hw.1 (mul_nonneg hCp hpos.le)).mp
  have hh := mul_le_mul_of_nonneg_right hf'.le (sq_nonneg (r i))
  have hCC := mul_le_mul_of_nonneg_left hC (mul_nonneg hCp (sq_nonneg (r i)))
  nlinarith only [h,hh,hCC,sq_nonneg (w i)]

/-- A shrinking family of actual interior chords through maximizers is
impossible. The normalized velocities and scaled positions are taken
along one common convergent subsequence. -/
theorem no_convergent_maximizing_chords [FiniteDimensional ℝ E] [ProperSpace E]
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (c : Coordinates E) (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (hSym : ∀ᶠ X in 𝓝 (0 : E), ∀ V W, Γ X V W = Γ X W V)
    (hRad : ∀ᶠ X in 𝓝 (0 : E), Γ X X X = 0)
    (a b : E) (hxa : c.x a = 1) (hya : c.y a = 0) (hxb : c.x b = 0) (hyb : c.y b = 1)
    (hna : c.normal a = 0) (hnb : c.normal b = 0) (hha : c.height a = 0) (hhb : c.height b = 0)
    (hplane : ∀ X : E, X - c.normal X = c.x X • a + c.y X • b)
    {ι : Type*} {l : Filter ι} [NeBot l] {r : ι → ℝ} {z : ι → E × E} {t : ι → ℝ}
    {q U : E} {ε : ℝ} (hε : 0 < ε) (hr : Tendsto r l (𝓝[>] 0))
    (hz : Tendsto z l (𝓝 ((0,0) : E × E))) :
    let u := c.height (riemann Γ 0 a b a) / 3
    let v := c.height (riemann Γ 0 a b b) / 3
    let p := fun i => (g.path (z i) (t i)).1
    let X := fun i => (r i)⁻¹ • p i
    let vel := fun i => (r i)⁻¹ • (g.path (z i) (t i)).2
    let V := fun i => ‖vel i‖⁻¹ • vel i
    0 ≤ (v-u)*u*v →
    ε * (‖a‖ + ‖b‖) ^ 2 < max ((v-u)/18) (max (-v/18) (u/18)) →
    Tendsto X l (𝓝 q) → Tendsto V l (𝓝 U) →
    (∀ᶠ i in l, let Q := closure (shortHull g (radialGenerators (r i) a b))
      t i ∈ Ioo 0 1 ∧ vel i ≠ 0 ∧
      (∀ s ∈ Icc 0 1, (g.path (z i) s).1 ∈ Q) ∧
      IsMaxOn (fun x => objective c (r i) u v ε ((r i)⁻¹ • x)) Q (p i)) → False := by
  intro u v p X vel V hsign hgap hX hV hfamily
  let Q := fun i => closure (shortHull g (radialGenerators (r i) a b))
  let K := fun i => tangentCone (Q i) (p i)
  let M := fun i => supportCovector c (r i) u v ε (X i)
  have hr₀ := hr.mono_right nhdsWithin_le_nhds
  have hp : Tendsto p l (𝓝 0) := by
    have h := hr₀.smul hX
    have he : (fun i => r i • X i) =ᶠ[l] p := by
      filter_upwards [hr.eventually self_mem_nhdsWithin] with i hi
      have hri : 0 < r i := hi
      simp only [X,smul_smul,mul_inv_cancel₀ hri.ne',one_smul]
    simpa only [zero_smul] using h.congr' he
  have hmax : ∀ᶠ i in l, p i ∈ Q i ∧
      IsMaxOn (fun x => objective c (r i) u v ε ((r i)⁻¹ • x)) (Q i) (p i) :=
    hfamily.mono fun i hi => ⟨hi.2.2.1 _ (Ioo_subset_Icc_self hi.1),hi.2.2.2⟩
  obtain ⟨hqn,hqslack⟩ := maximizing_contact_localized g c hΓ hzero hSym hRad a b
    hxa hya hxb hyb hna hnb hha hhb hplane hr hX hε.le hgap hmax
  have hunit : ∀ᶠ i in l, ‖V i‖ = 1 := hfamily.mono fun i hi => by
    have hpos : 0 < ‖vel i‖ := norm_pos_iff.mpr hi.2.1
    simp only [V,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),
      inv_mul_cancel₀ hpos.ne']
  have hun : ‖U‖ = 1 := tendsto_nhds_unique hV.norm
    (tendsto_const_nhds.congr' (hunit.mono fun _ hi => hi.symm))
  have hU₀ : U ≠ 0 := fun he => by simp [he] at hun
  let A := fun i => scaledAcceleration Γ (r i) (X i) (V i)
  let B := fun i => ((r i)^2)⁻¹ • A i
  let B₀ := -(fderiv ℝ Γ 0 q U U)
  have hB : Tendsto B l (𝓝 B₀) := scaled_acceleration_limit hΓ hzero hr hX hV hunit
  let F := fun i => hessianRest c (r i) u v ε (X i) (V i) (B i)
  let F₀ := hessianRest c 0 u v ε q U B₀
  have hF : Tendsto F l (𝓝 F₀) := by
    have hc : Continuous (fun s : ℝ × E × E × E =>
        hessianRest c s.1 u v ε s.2.1 s.2.2.1 s.2.2.2) := by unfold hessianRest; fun_prop
    exact hc.continuousAt.tendsto.comp (hr₀.prodMk_nhds (hX.prodMk_nhds (hV.prodMk_nhds hB)))
  have hsecond : ∀ᶠ i in l, F i + ((r i)^2)⁻¹ * (2 * ‖c.normal (V i)‖^2) ≤ 0 := by
    filter_upwards [hfamily,hz.eventually (g.source_open.mem_nhds g.rest_mem),
      hr.eventually self_mem_nhdsWithin] with i hi hzi hri
    have hpos : 0 < r i := hri
    have h := chord_objective_second_nonpos g c hpos u v ε hzi hi.1 hi.2.2.1 hi.2.2.2 ‖vel i‖⁻¹
    change objectiveSecond c (r i) u v ε (X i) (V i) (A i) ≤ 0 at h
    rwa [hessian_eq_rest c hpos.ne'] at h
  have hW : c.normal U = 0 := by
    obtain ⟨C,_,hbnd⟩ := normal_velocity_bound hr hF
      (hsecond.mono fun i hi => ⟨norm_nonneg (c.normal (V i)),hi⟩)
    have hCr : Tendsto (fun i => C * r i) l (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hr₀
    have hw := (c.normal.continuous.continuousAt.tendsto.comp hV).norm
    exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto hw hCr hbnd)
  have hF₀ : F₀ ≤ 0 := le_of_tendsto hF (hsecond.mono fun i hi => by
    exact le_trans (le_add_of_nonneg_right (by positivity)) hi)
  have hconf (N : ι → E →L[ℝ] ℝ) (N₀ : E →L[ℝ] ℝ) (hN : Tendsto N l (𝓝 N₀))
      (hNK : ∀ᶠ i in l, ∀ w ∈ K i, N i w ≤ 0) : N₀ a = 0 ∧ N₀ b = 0 :=
    limiting_support g hΓ hzero c a b hplane hr hX hqn hqslack hN
      (hmax.mp (hNK.mono fun _ hn hm => ⟨hm.1,hn⟩))
  let J := fun i => curvatureOperator Γ (p i) (V i)
  have hJ := curvatureOperator_tendsto hΓ hp hV
  have hM : Tendsto M l (𝓝 c.height) := supportCovector_tendsto c u v ε hr₀ hX hqn
  have hCone : ∀ᶠ i in l, IsClosed (K i) ∧ Convex ℝ (K i) ∧ (0 : E) ∈ K i ∧
      (∀ w ∈ K i, ∀ s : ℝ, 0 ≤ s → s • w ∈ K i) ∧
      (∀ L : E →L[ℝ] ℝ, (∀ w ∈ K i, L w ≤ 0) →
        ∀ w ∈ K i, L w = 0 → L (J i w) ≤ 0) ∧ ∀ w ∈ K i, M i w ≤ 0 := by
    let R := ‖a‖ + ‖b‖
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have ha : ‖a‖ ≤ R := le_add_of_nonneg_right (norm_nonneg b)
    have hb : ‖b‖ ≤ R := le_add_of_nonneg_left (norm_nonneg a)
    filter_upwards [hz.eventually (ShortChordCones.short_chord_convex_cone_geometry g hΓ hSym),
      hz.eventually (AffineSignedJacobi.short_chord_signed_jacobi g hΓ hSym),
      hr.eventually (eventually_radial_hull_trap g hΓ.continuousAt hR ha hb), hfamily,
      hr.eventually self_mem_nhdsWithin] with i hc hs htrap hi hri
    obtain ⟨P,_,_,_,_,_,hconv⟩ := hc.2 (Q i)
      (fun ab _ hx hy => (htrap.2 ab hx hy).2) hi.2.2.1
    have htime : ∀ᶠ s in 𝓝 (t i), s ∈ Ioo (0 : ℝ) 1 :=
      isOpen_Ioo.mem_nhds hi.1
    have hlocal : ∀ᶠ s in 𝓝 (t i), (g.path (z i) s).1 ∈ Q i :=
      htime.mono fun s ht => hi.2.2.1 s (Ioo_subset_Icc_self ht)
    have hsigned := (hs.2 (t i) hi.1 (Q i)
      (fun ab _ hx hy => (htrap.2 ab hx hy).2 _ (by norm_num)) hlocal).2
    have hpQ : p i ∈ Q i := hi.2.2.1 _ (Ioo_subset_Icc_self hi.1)
    have hrpos : 0 < r i := hri
    have hcv : Convex ℝ (K i) := by
      have he : (P.P (t i)) '' ((P.P (t i)) ⁻¹' K i) = K i := by
        ext w
        constructor
        · rintro ⟨w',hw',rfl⟩
          exact hw'
        · intro hw
          have hPQ := P.PQ (t i) (Ioo_subset_Icc_self hi.1) w
          exact ⟨P.Q (t i) w, by rwa [mem_preimage,hPQ], hPQ⟩
      rw [← he]
      exact (hconv _ hi.1).linear_image (P.P (t i)).toLinearMap
    refine ⟨tangentCone_closed _ _,hcv,zero_mem_tangentCone hpQ,
      fun _ hw _ hs => smul_mem_tangentCone hpQ hs hw,?_,
      supportCovector_nonpos c hrpos hi.2.2.2⟩
    intro L hL w hw hLw
    have hn : L (curvatureOperator Γ (p i) (g.path (z i) (t i)).2 w) ≤ 0 :=
      hsigned L hL w hw hLw
    have he : J i w =
        (‖vel i‖⁻¹ * (r i)⁻¹)^2 • curvatureOperator Γ (p i) (g.path (z i) (t i)).2 w := by
      simp only [J,V,vel,smul_smul,curvatureOperator_apply,curvature_smul]
    rw [he,map_smul,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn
  obtain ⟨haJ,hbJ⟩ := fixed_resolvent_limit a b hJ hM hCone hconf
  have hU' : U = c.x U • a + c.y U • b := by simpa only [hW,sub_zero] using hplane U
  have hP := limiting_polynomial_nonneg c a b U q hU' hU₀ haJ hbJ hsign
  have hJq := normal_plane_height_polynomial c a b
    (hΓ.differentiableAt (by norm_num)) hzero hSym
    (differentiated_radial_identity (hΓ.differentiableAt (by norm_num)) hzero hRad) hplane q U
  simp only [hqn,hW,sub_zero] at hJq
  have hEq : F₀ = polynomial u v (c.x q) (c.y q) (c.x U) (c.y U) + 2 * ε := by
    change c.height (fderiv ℝ Γ 0 q U U) =
      2 * (c.x q * c.y U - c.y q * c.x U) * (u * c.x U + v * c.y U) at hJq
    simp only [F₀,hessianRest,B₀,map_neg,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add,add_zero,
      hun,one_pow,hqn,inner_zero_left,mul_zero,polynomial]
    rw [hJq]
    ring
  linarith only [hEq,hF₀,hP,hε]

/-- At every sufficiently small radius, every maximizing contact excludes
the open part of every nonconstant chart chord in the closed hull. -/
theorem eventually_maximizers_exclude_open_chords [FiniteDimensional ℝ E] [ProperSpace E]
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (c : Coordinates E) (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (hSym : ∀ᶠ X in 𝓝 (0 : E), ∀ V W, Γ X V W = Γ X W V)
    (hRad : ∀ᶠ X in 𝓝 (0 : E), Γ X X X = 0)
    (a b : E) (hxa : c.x a = 1) (hya : c.y a = 0) (hxb : c.x b = 0) (hyb : c.y b = 1)
    (hna : c.normal a = 0) (hnb : c.normal b = 0) (hha : c.height a = 0) (hhb : c.height b = 0)
    (hplane : ∀ X : E, X - c.normal X = c.x X • a + c.y X • b)
    {ε : ℝ} (hε : 0 < ε) :
    let u := c.height (riemann Γ 0 a b a) / 3
    let v := c.height (riemann Γ 0 a b b) / 3
    0 ≤ (v-u)*u*v →
    ε * (‖a‖ + ‖b‖)^2 < max ((v-u)/18) (max (-v/18) (u/18)) →
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let Q := closure (shortHull g (radialGenerators r a b))
      ∀ ab : E × E, ab.1 ∈ Q → ab.2 ∈ Q → ab.1 ≠ ab.2 →
        ∀ t ∈ Ioo (0 : ℝ) 1,
          ¬ IsMaxOn (fun x => objective c r u v ε (r⁻¹ • x)) Q (g.segment ab t) := by
  intro u v hsign hgap
  classical
  let Q := fun r => closure (shortHull g (radialGenerators r a b))
  let R := ‖a‖ + ‖b‖
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have ha : ‖a‖ ≤ R := le_add_of_nonneg_right (norm_nonneg b)
  have hb : ‖b‖ ≤ R := le_add_of_nonneg_left (norm_nonneg a)
  have htrap := eventually_radial_hull_trap g hΓ.continuousAt hR ha hb
  let F := fun (r : ℝ) (x : E) => objective c r u v ε (r⁻¹ • x)
  let B := fun r => ∃ ab : E × E, ab.1 ∈ Q r ∧ ab.2 ∈ Q r ∧ ab.1 ≠ ab.2 ∧
      ∃ t ∈ Ioo (0 : ℝ) 1, IsMaxOn (F r) (Q r) (g.segment ab t)
  by_contra h
  have hfreq : ∃ᶠ r in 𝓝[>] 0, B r := by
    apply (not_eventually.mp h).mono
    intro r hr
    change ¬ (∀ ab : E × E, ab.1 ∈ Q r → ab.2 ∈ Q r → ab.1 ≠ ab.2 →
        ∀ t ∈ Ioo (0 : ℝ) 1, ¬ IsMaxOn (F r) (Q r) (g.segment ab t)) at hr
    push_neg at hr
    exact hr
  let d := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hex (n : ℕ) : ∃ r : ℝ, ∃ ab : E × E, ∃ t : ℝ,
      r ∈ Ioo 0 (d n) ∧ t ∈ Ioo 0 1 ∧ ab.1 ≠ ab.2 ∧ ab ∈ g.segmentDomain ∧
      ‖r⁻¹ • ab.1‖ ≤ R ∧ ‖r⁻¹ • ab.2‖ ≤ R ∧
      (∀ s ∈ Icc 0 1, g.segment ab s ∈ Q r ∧ ‖r⁻¹ • g.segment ab s‖ ≤ R) ∧
      IsMaxOn (F r) (Q r) (g.segment ab t) := by
    have hd : 0 < d n := by dsimp [d]; positivity
    have hE : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 (d n) := Ioo_mem_nhdsGT hd
    obtain ⟨r, hB, hr, ht⟩ := (hfreq.and_eventually (hE.and htrap)).exists
    obtain ⟨ab, h₀, h₁, hne, t, hti, hm⟩ := hB
    obtain ⟨hab,hstay⟩ := ht.2 ab h₀ h₁
    exact ⟨r,ab,t,hr,hti,hne,hab,ht.1 _ h₀,ht.1 _ h₁,
      fun s hs => ⟨hstay s hs, ht.1 _ (hstay s hs)⟩,hm⟩
  choose r ab t hseq using hex
  have hr0 : Tendsto r atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun i => (hseq i).1.1.le) (fun i => (hseq i).1.2.le)
  have hr : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr0,Eventually.of_forall fun i => (hseq i).1.1⟩
  let z := fun i => g.endpointChart.symm (ab i)
  have hab0 : Tendsto ab atTop (𝓝 ((0,0) : E × E)) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hmul : Tendsto (fun i => r i * R) atTop (𝓝 0) := by
      simpa using hr0.mul (tendsto_const_nhds (x := R))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ => norm_nonneg _)
    intro i
    have hpos := (hseq i).1.1
    have hs (x : E) (hx : ‖(r i)⁻¹ • x‖ ≤ R) : ‖x‖ ≤ r i * R := by
      have hrescale : r i • ((r i)⁻¹ • x) = x :=
        by rw [smul_smul,mul_inv_cancel₀ hpos.ne',one_smul]
      calc
        ‖x‖ = r i * ‖(r i)⁻¹ • x‖ := by
          rw [← hrescale, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
          rw [hrescale]
        _ ≤ _ := mul_le_mul_of_nonneg_left hx hpos.le
    exact max_le (hs _ (hseq i).2.2.2.2.1) (hs _ (hseq i).2.2.2.2.2.1)
  have hz : Tendsto z atTop (𝓝 ((0,0) : E × E)) := by
    have he := g.endpointChart.left_inv g.endpointChart_rest_mem
    rw [g.endpointChart_apply,g.endpoint_at_rest] at he
    have hc := g.endpointChart.symm.continuousAt
      (g.endpointChart.map_source g.endpointChart_rest_mem)
    rw [g.endpointChart_apply,g.endpoint_at_rest] at hc
    simpa only [he] using hc.tendsto.comp hab0
  let X := fun i => (r i)⁻¹ • g.segment (ab i) (t i)
  let vel := fun i => (r i)⁻¹ • (g.path (z i) (t i)).2
  let V := fun i => ‖vel i‖⁻¹ • vel i
  have hvnz : ∀ᶠ i in atTop, vel i ≠ 0 := by
    have hAffine := AffineSubchord.short_geodesic_affine_data g christoffel_quadratic
      ((christoffel_spray_contDiffAt hΓ).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).exists_lipschitzOnWith
    filter_upwards [hz.eventually hAffine] with i hi
    have hti := Ioo_subset_Icc_self (hseq i).2.1
    have hdi := (hseq i).2.2.2.1
    have hn := (hseq i).2.2.1
    refine smul_ne_zero (inv_ne_zero (ne_of_gt (hseq i).1.1)) ?_
    intro hv
    have he : AffineSubchord.affinePhase (g.path (z i)) (t i) 0 0 =
        AffineSubchord.affinePhase (g.path (z i)) (t i) 1 0 := by
      simp [AffineSubchord.affinePhase,hv]
    have h₀ := (hi.2 _ hti 0 (by simp)).2.2 (show (1 : ℝ) ∈ Icc 0 1 by simp)
    have h₁ := (hi.2 _ hti 1 (by simp)).2.2 (show (1 : ℝ) ∈ Icc 0 1 by simp)
    rw [he] at h₀
    have hh := congrArg Prod.fst (h₀.symm.trans h₁)
    simp only [AffineSubchord.affinePhase, mul_one] at hh
    rw [show t i + (0 - t i) = 0 by ring, show t i + (1 - t i) = 1 by ring] at hh
    change g.segment (ab i) 0 = g.segment (ab i) 1 at hh
    exact hn ((g.segment_zero hdi).symm.trans (hh.trans (g.segment_one hdi)))
  have hbounded (i : ℕ) : (X i,V i) ∈ closedBall (0 : E) R ×ˢ closedBall (0 : E) 1 := by
    simp only [mem_prod,mem_closedBall,dist_zero_right]
    refine ⟨((hseq i).2.2.2.2.2.2.1 _ (Ioo_subset_Icc_self (hseq i).2.1)).2,?_⟩
    by_cases hi : vel i = 0
    · simp [V,hi]
    · have hp := norm_pos_iff.mpr hi
      simp only [V,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne',le_refl]
  obtain ⟨x,_,φ,hφ,hlim⟩ := ((isCompact_closedBall (0 : E) R).prod
    (isCompact_closedBall (0 : E) 1)).tendsto_subseq hbounded
  have hX := continuous_fst.continuousAt.tendsto.comp hlim
  have hV := continuous_snd.continuousAt.tendsto.comp hlim
  apply no_convergent_maximizing_chords g c hΓ hzero hSym hRad a b hxa hya hxb hyb hna hnb hha hhb hplane
    (t := t ∘ φ) hε (hr.comp hφ.tendsto_atTop) (hz.comp hφ.tendsto_atTop) hsign hgap hX hV
  filter_upwards [hφ.tendsto_atTop.eventually hvnz] with i hi
  have h := hseq (φ i)
  exact ⟨h.2.1,hi,fun s hs => (h.2.2.2.2.2.2.1 s hs).1,h.2.2.2.2.2.2.2⟩

#print axioms KKM.CubicHullChordExclusion.limiting_support
#print axioms KKM.CubicHullChordExclusion.fixed_resolvent_limit
#print axioms KKM.CubicHullChordExclusion.no_convergent_maximizing_chords
#print axioms KKM.CubicHullChordExclusion.eventually_maximizers_exclude_open_chords

end
end KKM.CubicHullChordExclusion
