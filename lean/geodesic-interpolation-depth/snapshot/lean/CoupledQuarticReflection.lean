import CoupledQuarticMinimizingHull

/-! Reflection and minimizing hulls for the coupled quartic in dimension four plus any
finite number of extra coordinates. -/

open Set Filter Metric MeasureTheory Topology
open scoped Topology Interval

namespace KKM.CoupledQuarticSpray

open KKM.FinslerAction (ACCurve)
open KKM.QuarticFinslerThickness (Time time)
open private energy_cont energy_smul speedSq_smul sq_norm_le_speed from CoupledQuarticMinimization
open private minimizingStage from CoupledQuarticMinimizingHull

noncomputable section

abbrev Extra (k : ℕ) := Fin k → ℝ
abbrev Ambient (k : ℕ) := Point × Extra k

def slice (k : ℕ) : Point →L[ℝ] Ambient k := ContinuousLinearMap.inl ℝ _ _
def reflection {k : ℕ} : Ambient k →L[ℝ] Ambient k :=
  (ContinuousLinearMap.fst ℝ Point (Extra k)).prod (-ContinuousLinearMap.snd ℝ Point (Extra k))

@[simp] theorem reflection_apply {k : ℕ} (x : Ambient k) : reflection x = (x.1,-x.2) := rfl

private def extraSq {k : ℕ} (w : Extra k) : ℝ := ∑ i, w i ^ 2

private theorem extraSq_nonneg {k : ℕ} (w : Extra k) : 0 ≤ extraSq w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem extraSq_eq_zero {k : ℕ} {w : Extra k} (hw : extraSq w = 0) : w = 0 := by
  ext i
  have hi : w i ^ 2 ≤ extraSq w :=
    Finset.single_le_sum (f := fun j => w j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  change w i = 0
  nlinarith

private theorem speedSq_nonneg (v : Point) : 0 ≤ speedSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

def ambientSpeedSq {k : ℕ} (v : Ambient k) : ℝ := speedSq v.1 + extraSq v.2

/-- The same quartic numerator as in dimension four, with the full
ambient squared speed in the denominator. The fraction is zero at rest. -/
def ambientEnergy {k : ℕ} (a : ℝ) (x v : Ambient k) : ℝ :=
  ambientSpeedSq v/2 +
    speedSq v.1 / ambientSpeedSq v * (energy a x.1 v.1 - speedSq v.1/2)

theorem ambientEnergy_formula {k : ℕ} (a : ℝ) (x v : Ambient k) :
    ambientEnergy a x v = ambientSpeedSq v/2 -
      2*a*(x.1 2 * (v.1 0^4-6*v.1 0^2*v.1 1^2+v.1 1^4) +
        x.1 3 * (4*v.1 0*v.1 1*(v.1 0^2-v.1 1^2))) / ambientSpeedSq v := by
  by_cases hv : speedSq v.1 = 0
  · have hv' : v.1 = 0 := by
      apply norm_eq_zero.mp
      have h := sq_norm_le_speed v.1
      rw [hv] at h
      nlinarith
    simp [ambientEnergy,hv',speedSq]
  · unfold ambientEnergy energy reProfile imProfile
    by_cases hT : ambientSpeedSq v = 0
    · simp [hT]
    · field_simp; ring

@[simp] theorem ambientEnergy_slice {k : ℕ} (a : ℝ) (x v : Point) :
    ambientEnergy a (slice k x) (slice k v) = energy a x v := by
  change ambientEnergy a (x,(0 : Extra k)) (v,(0 : Extra k)) = _
  by_cases hv : speedSq v = 0
  · have hv' : v = 0 := by
      apply norm_eq_zero.mp
      have h := sq_norm_le_speed v
      rw [hv] at h
      nlinarith
    subst v
    simp [ambientEnergy,ambientSpeedSq,extraSq,energy,speedSq,reProfile,imProfile]
  · simp [ambientEnergy,ambientSpeedSq,extraSq,hv]

@[simp] theorem ambientEnergy_reflection {k : ℕ} (a : ℝ) (x v : Ambient k) :
    ambientEnergy a (reflection x) (reflection v) = ambientEnergy a x v := by
  simp [ambientEnergy,ambientSpeedSq,extraSq,reflection_apply]

/-- The squared speed is the sum of squares in the ordinary coordinate order. -/
theorem ambientSpeedSq_eq_sum {k : ℕ} (v : Ambient k) :
    ambientSpeedSq v = ∑ i, (Fin.append v.1 v.2 i)^2 := by
  simp [ambientSpeedSq,speedSq,extraSq,Fin.sum_univ_add]

/-- Reflection preserves the lengths of absolutely continuous paths. -/
theorem ambientLength_reflection {k : ℕ} (a : ℝ) {x y : Ambient k} (c : ACCurve x y) :
    (c.map reflection).length (ambientEnergy a) = c.length (ambientEnergy a) := by
  simp only [ACCurve.length,ACCurve.map,Function.comp_apply,ContinuousMap.coe_mk,ambientEnergy_reflection]

private theorem speedFraction_le_one {k : ℕ} (v : Ambient k) :
    speedSq v.1 / ambientSpeedSq v ≤ 1 := by
  by_cases hv : ambientSpeedSq v = 0
  · simp [hv]
  · have hp : 0 < ambientSpeedSq v := lt_of_le_of_ne
      (add_nonneg (speedSq_nonneg _) (extraSq_nonneg _)) (Ne.symm hv)
    exact (div_le_one hp).2 (le_add_of_nonneg_right (extraSq_nonneg _))

private theorem ambientEnergy_continuous {k : ℕ} (a : ℝ) :
    Continuous (fun p : Ambient k × Ambient k => ambientEnergy a p.1 p.2) := by
  have hS : Continuous (fun p : Ambient k × Ambient k => speedSq p.2.1) := by
    unfold speedSq
    fun_prop
  have hT : Continuous (fun p : Ambient k × Ambient k => ambientSpeedSq p.2) := by
    unfold ambientSpeedSq extraSq speedSq
    fun_prop
  have hD : Continuous (fun p : Ambient k × Ambient k => energy a p.1.1 p.2.1 - speedSq p.2.1/2) :=
    ((energy_cont a).comp (continuous_fst.fst.prodMk continuous_snd.fst)).sub (hS.div_const 2)
  refine continuous_iff_continuousAt.mpr fun p => (hT.continuousAt.div_const 2).add ?_
  by_cases hp : ambientSpeedSq p.2 = 0
  · have hD₀ : energy a p.1.1 p.2.1 - speedSq p.2.1/2 = 0 := by
      have hS₀ : speedSq p.2.1 ≤ 0 := by
        unfold ambientSpeedSq at hp
        linarith [extraSq_nonneg p.2.2]
      have hv : p.2.1 = 0 := by
        apply norm_eq_zero.mp
        nlinarith [sq_norm_le_speed p.2.1]
      simp [hv,energy,reProfile,imProfile,speedSq]
    change Tendsto (fun z : Ambient k × Ambient k =>
      speedSq z.2.1 / ambientSpeedSq z.2 * (energy a z.1.1 z.2.1 - speedSq z.2.1/2)) _ _
    simp only [hp,div_zero,zero_mul]
    apply squeeze_zero_norm (fun z => ?_)
      (show Tendsto (fun z : Ambient k × Ambient k =>
        ‖energy a z.1.1 z.2.1 - speedSq z.2.1/2‖) (𝓝 p) (𝓝 0) by
        have H := (hD.continuousAt (x := p)).norm.tendsto
        change Tendsto _ (𝓝 p) (𝓝 ‖energy a p.1.1 p.2.1 - speedSq p.2.1/2‖) at H
        rwa [hD₀,norm_zero] at H)
    have hr : 0 ≤ speedSq z.2.1 / ambientSpeedSq z.2 :=
      div_nonneg (speedSq_nonneg _) (add_nonneg (speedSq_nonneg _) (extraSq_nonneg _))
    rw [norm_mul,Real.norm_of_nonneg hr]
    exact mul_le_of_le_one_left (norm_nonneg _) (speedFraction_le_one _)
  · exact ((hS.continuousAt.div hT.continuousAt hp).mul hD.continuousAt)

private theorem ambientEnergy_smul {k : ℕ} (a : ℝ) (x v : Ambient k) (c : ℝ) :
    ambientEnergy a x (c • v) = c^2 * ambientEnergy a x v := by
  have hT : ambientSpeedSq (c • v) = c^2 * ambientSpeedSq v := by
    simp only [ambientSpeedSq,Prod.smul_fst,Prod.smul_snd,speedSq_smul,extraSq,Pi.smul_apply,
      smul_eq_mul,mul_pow,Finset.mul_sum,mul_add]
  by_cases hc : c = 0
  · subst c
    simp [ambientEnergy,ambientSpeedSq,extraSq,energy,reProfile,imProfile,speedSq]
  · simp only [ambientEnergy,hT,Prod.smul_fst,speedSq_smul,energy_smul,
      mul_div_mul_left _ _ (pow_ne_zero 2 hc)]
    ring

/-- Discarding normal velocity decreases the energy by at least one fourth
of its squared Euclidean norm in the comparison ball. -/
theorem ambientEnergy_projection_gap {k : ℕ} {a : ℝ} {x v : Ambient k}
    (hE : speedSq v.1/4 ≤ energy a (-x.1) v.1) :
    energy a x.1 v.1 + extraSq v.2/4 ≤ ambientEnergy a x v := by
  let S := speedSq v.1
  let T := extraSq v.2
  let e := energy a x.1 v.1
  have hS : 0 ≤ S := speedSq_nonneg _
  have hT : 0 ≤ T := extraSq_nonneg _
  have he : e ≤ 3*S/4 := by
    have H : energy a (-x.1) v.1 + e = S := by
      simp [e,S,energy,Pi.neg_apply]
      ring
    change S/4 ≤ energy a (-x.1) v.1 at hE
    linarith
  change e + T/4 ≤ (S+T)/2 + S/(S+T)*(e-S/2)
  by_cases hp : S+T = 0
  · have hv : v.1 = 0 := by
      apply norm_eq_zero.mp
      have h := sq_norm_le_speed v.1
      change ‖v.1‖^2 ≤ S at h
      nlinarith
    have he₀ : e = 0 := by simp [e,hv,energy,reProfile,imProfile,speedSq]
    rw [hp,show T = 0 by linarith,he₀]
    simp
  · have hp' : 0 < S+T := lt_of_le_of_ne (add_nonneg hS hT) (Ne.symm hp)
    have H : (S+T)/2 + S/(S+T)*(e-S/2) =
        ((S+T)^2/2+S*(e-S/2))/(S+T) := by field_simp; ring
    rw [H,le_div_iff₀ hp']
    nlinarith [mul_nonneg (show 0 ≤ 3*S/4-e by linarith) hT, sq_nonneg T]

/-- The projection of the ambient coordinate ball is the four-dimensional ball. -/
private theorem fst_mem_ball {k : ℕ} {d : ℝ} {x : Ambient k} (hx : x ∈ ball 0 d) :
    x.1 ∈ ball 0 d := by
  rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff] at hx
  exact mem_ball_zero_iff.mpr hx.1

private theorem slice_mem_ball (k : ℕ) {d : ℝ} {x : Point} (hx : x ∈ ball 0 d) :
    slice k x ∈ ball 0 d := by
  change (x,(0 : Extra k)) ∈ ball 0 d
  simpa [mem_ball_zero_iff,Prod.norm_def] using hx

private theorem lift_length {k : ℕ} {a : ℝ} {x y : Point} (c : ACCurve x y) :
    (c.map (slice k)).length (ambientEnergy a) = c.length (energy a) := by
  simp [ACCurve.length,ACCurve.map,Function.comp_apply]

/-- Projection shortens every competitor in the comparison ball. Equality
forces the normal position of a path starting in the slice to stay zero. -/
theorem project_length_and_equality {k : ℕ} {a d : ℝ}
    (hE : ∀ x ∈ ball (0 : Point) d, ∀ v, speedSq v/4 ≤ energy a x v)
    {x y : Point} (c : ACCurve (slice k x) (slice k y))
    (hc : range c.position ⊆ ball (0 : Ambient k) d) :
    let p := c.map (ContinuousLinearMap.fst ℝ Point (Extra k))
    p.length (energy a) ≤ c.length (ambientEnergy a) ∧
      (p.length (energy a) = c.length (ambientEnergy a) →
        ∀ t : Time, c.position t = slice k (c.position t).1) := by
  let p := c.map (ContinuousLinearMap.fst ℝ Point (Extra k))
  let f (t : ℝ) := Real.sqrt (2 * energy a (c.position (time t)).1 (c.velocity t).1)
  let g (t : ℝ) := Real.sqrt (2 * ambientEnergy a (c.position (time t)) (c.velocity t))
  have hf : IntervalIntegrable f volume 0 1 := p.speed_integrable (energy_cont a) (energy_smul a)
  have hg : IntervalIntegrable g volume 0 1 :=
    c.speed_integrable (ambientEnergy_continuous a) (ambientEnergy_smul a)
  have hgap (t : ℝ) : energy a (c.position (time t)).1 (c.velocity t).1 +
      extraSq (c.velocity t).2/4 ≤ ambientEnergy a (c.position (time t)) (c.velocity t) := by
    have hp := fst_mem_ball (hc (mem_range_self (time t)))
    have hn : -(c.position (time t)).1 ∈ ball (0 : Point) d := by
      simpa only [mem_ball_zero_iff,norm_neg] using hp
    exact ambientEnergy_projection_gap (hE _ hn _)
  have hle (t : ℝ) : f t ≤ g t := Real.sqrt_le_sqrt (by linarith [hgap t,extraSq_nonneg (c.velocity t).2])
  change (∫ t in (0 : ℝ)..1, f t) ≤ (∫ t in (0 : ℝ)..1, g t) ∧ _
  refine ⟨intervalIntegral.integral_mono zero_le_one hf hg hle,fun he t => ?_⟩
  change (∫ t in (0 : ℝ)..1, f t) = (∫ t in (0 : ℝ)..1, g t) at he
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one] at he
  have hfg := (integral_eq_iff_of_ae_le hf.1 hg.1 (Eventually.of_forall hle)).mp he
  have hz : (fun s => (c.velocity s).2) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 := by
    filter_upwards [hfg] with s hs
    have hp := fst_mem_ball (hc (mem_range_self (time s)))
    have h0 : 0 ≤ energy a (c.position (time s)).1 (c.velocity s).1 :=
      (div_nonneg (speedSq_nonneg _) (by norm_num)).trans (hE _ hp _)
    apply extraSq_eq_zero
    by_contra! H
    have ht : 0 < extraSq (c.velocity s).2 :=
      lt_of_le_of_ne (extraSq_nonneg _) (Ne.symm H)
    have hlt : f s < g s := Real.sqrt_lt_sqrt (by positivity) (by linarith [hgap s])
    exact hlt.ne hs
  have hz' : (fun s => (c.velocity s).2) =ᵐ[volume.restrict (Ioc (0 : ℝ) (t : ℝ))] 0 :=
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right t.2.2) hz
  have hnormal : (c.position t).2 = 0 := by
    let n := c.map (ContinuousLinearMap.snd ℝ Point (Extra k))
    have H := n.primitive t
    change (c.position t).2 = 0 + ∫ s in (0 : ℝ)..(t : ℝ), (c.velocity s).2 at H
    rw [intervalIntegral.integral_of_le t.2.1,integral_eq_zero_of_ae hz',zero_add] at H
    exact H
  exact Prod.ext rfl hnormal

/-- Minimization in the ambient ball uses all absolutely continuous competitors. -/
def AmbientMinimizingIn {k : ℕ} (a d : ℝ) {x y : Ambient k} (c : ACCurve x y) : Prop :=
  range c.position ⊆ ball 0 d ∧
    ∀ e : ACCurve x y, range e.position ⊆ ball 0 d → c.length (ambientEnergy a) ≤ e.length (ambientEnergy a)

private def ambientJoin {k : ℕ} (a d : ℝ) (x y : Ambient k) : Set (Ambient k) :=
  {z | ∃ c : ACCurve x y, AmbientMinimizingIn a d c ∧ z ∈ range c.position}

private def sliceJoin (a d : ℝ) (x y : Point) : Set Point :=
  {z | ∃ c : ACCurve x y, CoupledACMinimizingIn a (ball 0 d) c ∧ z ∈ range c.position}

/-- All minimizing images between endpoints in the slice agree with their
four-dimensional counterparts, and each ambient minimizer is fixed by reflection. -/
theorem ambientJoin_slice {k : ℕ} {a d : ℝ}
    (hE : ∀ x ∈ ball (0 : Point) d, ∀ v, speedSq v/4 ≤ energy a x v) (x y : Point) :
    ambientJoin a d (slice k x) (slice k y) = slice k '' sliceJoin a d x y := by
  have hproj (c : ACCurve (slice k x) (slice k y))
      (hc : range c.position ⊆ ball (0 : Ambient k) d) :
      range (c.map (ContinuousLinearMap.fst ℝ Point (Extra k))).position ⊆ ball 0 d := by
    rintro _ ⟨t,rfl⟩
    exact fst_mem_ball (hc (mem_range_self t))
  have hlift (c : ACCurve x y) (hc : range c.position ⊆ ball (0 : Point) d) :
      range (c.map (slice k)).position ⊆ ball 0 d := by
    rintro _ ⟨t,rfl⟩
    exact slice_mem_ball k (hc (mem_range_self t))
  ext z
  constructor
  · rintro ⟨c,hc,t,rfl⟩
    let p := c.map (ContinuousLinearMap.fst ℝ Point (Extra k))
    have h := project_length_and_equality hE c hc.1
    have he : p.length (energy a) = c.length (ambientEnergy a) := by
      refine le_antisymm h.1 ?_
      rw [← lift_length (k := k) p]
      exact hc.2 _ (hlift _ (hproj c hc.1))
    have hp : CoupledACMinimizingIn a (ball 0 d) p := by
      refine ⟨hproj c hc.1,fun e he' => ?_⟩
      rw [he,← lift_length (k := k) e]
      exact hc.2 _ (hlift _ he')
    exact ⟨p.position t,⟨p,hp,mem_range_self t⟩,(h.2 he t).symm⟩
  · rintro ⟨u,⟨c,hc,t,rfl⟩,rfl⟩
    refine ⟨c.map (slice k),⟨hlift _ hc.1,fun e he => ?_⟩,mem_range_self t⟩
    rw [lift_length]
    exact (hc.2 _ (hproj e he)).trans (project_length_and_equality hE e he).1

/-- Every ambient minimizing path between slice endpoints is fixed
pointwise by reflection, including when its parametrization stops. -/
theorem ambientMinimizer_reflection_fixed {k : ℕ} {a d : ℝ}
    (hE : ∀ x ∈ ball (0 : Point) d, ∀ v, speedSq v/4 ≤ energy a x v)
    {x y : Point} (c : ACCurve (slice k x) (slice k y)) (hc : AmbientMinimizingIn a d c)
    (t : Time) : reflection (c.position t) = c.position t := by
  have ht : c.position t ∈ ambientJoin a d (slice k x) (slice k y) := ⟨c,hc,mem_range_self t⟩
  rw [ambientJoin_slice hE] at ht
  obtain ⟨z,_,hz⟩ := ht
  rw [← hz]
  change (z,-(0 : Extra k)) = (z,0)
  rw [neg_zero]

/-- The ordinary stages in the ambient chart, using the full quartic length. -/
def ambientMinimizingStage {k : ℕ} (a d : ℝ) (S : Set (Ambient k)) : ℕ → Set (Ambient k) :=
  minimizingStage (ambientJoin a d) S

def ambientMinimizingHull {k : ℕ} (a d : ℝ) (S : Set (Ambient k)) : Set (Ambient k) :=
  ⋃ m, ambientMinimizingStage a d S m

/-- For any generator set in the slice, all finite stages of the ambient
hull equal the embedded stages in dimension four. -/
theorem ambientMinimizingStage_eq_slice (k : ℕ) {a d : ℝ}
    (hE : ∀ x ∈ ball (0 : Point) d, ∀ v, speedSq v/4 ≤ energy a x v)
    (S : Set Point) (m : ℕ) :
    ambientMinimizingStage a d (slice k '' S) m =
      slice k '' coupledACMinimizingStage a (ball 0 d) S m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change minimizingStage (ambientJoin a d) (slice k '' S) (m+1) =
      slice k '' minimizingStage (sliceJoin a d) S (m+1)
    change minimizingStage (ambientJoin a d) (slice k '' S) m =
      slice k '' minimizingStage (sliceJoin a d) S m at ih
    simp only [minimizingStage,ih,image_union]
    ext z
    simp only [mem_union,mem_setOf_eq]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,hz⟩
      rw [ambientJoin_slice hE] at hz
      obtain ⟨u,hu,rfl⟩ := hz
      exact ⟨u,⟨p,hp,q,hq,hu⟩,rfl⟩
    · rintro ⟨u,⟨p,hp,q,hq,hu⟩,rfl⟩
      refine ⟨slice k p,mem_image_of_mem _ hp,slice k q,mem_image_of_mem _ hq,?_⟩
      rw [ambientJoin_slice hE]
      exact mem_image_of_mem _ hu

theorem ambientMinimizingHull_eq_slice (k : ℕ) {a d : ℝ}
    (hE : ∀ x ∈ ball (0 : Point) d, ∀ v, speedSq v/4 ≤ energy a x v) (S : Set Point) :
    ambientMinimizingHull a d (slice k '' S) =
      slice k '' coupledACMinimizingHull a (ball 0 d) S := by
  simp only [ambientMinimizingHull,coupledACMinimizingHull,ambientMinimizingStage_eq_slice k hE,
    image_iUnion]

private theorem closedEmbedding_slice (k : ℕ) : IsClosedEmbedding (slice k) := by
  apply Isometry.isClosedEmbedding
  intro x y
  rw [edist_dist,edist_dist]
  change ENNReal.ofReal (dist (x,(0 : Extra k)) (y,0)) = ENNReal.ofReal (dist x y)
  simp [Prod.dist_eq,max_eq_left dist_nonneg]

/-- The explicit coupled quartic has a nonclosed three-point minimizing
hull in every dimension four plus k, at every sufficiently small scale. -/
theorem coupled_quartic_ambient_hull_nonclosed {a D : ℝ} (ha : 0 < a) (hD : 0 < D) :
    ∃ (B C : Point) (d : ℝ), 0 < d ∧ d ≤ D ∧ B 0*C 1-B 1*C 0 ≠ 0 ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ k : ℕ,
        let H := ambientMinimizingHull a d (slice k '' ({0,r • B,r • C} : Set Point))
        IsCompact (closure H) ∧ closure H ⊆ ball 0 d ∧ ¬ IsClosed H := by
  obtain ⟨B,C,_,_,d,hd,hdD,hE,_,hBC,h⟩ :=
    coupled_quartic_ac_minimizing_hull_nonclosed_with_coercivity ha hD
  refine ⟨B,C,d,hd,hdD,hBC,?_⟩
  filter_upwards [h] with r hr k
  dsimp only
  rw [ambientMinimizingHull_eq_slice k hE,(closedEmbedding_slice k).closure_image_eq]
  refine ⟨hr.1.image (slice k).continuous,?_,fun hh => hr.2.2.1
    ((closedEmbedding_slice k).isClosed_iff_image_isClosed.mpr hh)⟩
  rintro _ ⟨x,hx,rfl⟩
  exact slice_mem_ball k (hr.2.1 hx)

end
end KKM.CoupledQuarticSpray
