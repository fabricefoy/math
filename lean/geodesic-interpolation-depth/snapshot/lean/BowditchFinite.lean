import BowditchNormalNegative
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The finite Bowditch volume estimate from the two finite source bounds. -/

open Set Metric Filter MeasureTheory Real
open scoped Topology unitInterval ENNReal NNReal

namespace KKM.BowditchFinite

open BowditchVisual BowditchNegativeComparison BowditchLimit BowditchVolume
  BowditchPorosity InterpolationTreeClipping

noncomputable section

variable {X : Type*} [MetricSpace X] {g : Interpolation X}

open private on_line_segment line_dist from BowditchNegativeComparison
open private segment_eq_metricSegment from BowditchVisual

private theorem line_segmentClosed (hs : ConstantSpeed g) (hc : LowerSquareComparison g)
    {γ : ℝ → X} (hγ : Isometry γ) : SegmentClosed (segment g) (range γ) := by
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ _ ⟨t,rfl⟩
  suffices forward : ∀ (a b : ℝ), a ≤ b → segment g (γ a) (γ b) ⊆ range γ by
    by_cases hab : a ≤ b
    · exact forward a b hab (mem_range_self _)
    · apply forward b a (le_of_not_ge hab)
      rw [segment_symm hs hc]
      exact mem_range_self _
  intro a b hab
  rintro _ ⟨t,rfl⟩
  let u := a + (t : ℝ)*(b-a)
  have h₀ : a ≤ u := by dsimp [u]; nlinarith only [mul_nonneg t.2.1 (sub_nonneg.mpr hab)]
  have h₁ : u ≤ b := by
    have h := mul_le_mul_of_nonneg_right t.2.2 (sub_nonneg.mpr hab)
    dsimp [u]
    linarith
  refine ⟨u, (interp_eq_of_distances hc ?_ ?_).symm⟩
  · rw [line_dist hγ, line_dist hγ,abs_of_nonneg (sub_nonneg.mpr h₀),
      abs_of_nonpos (sub_nonpos.mpr hab),neg_sub]
    dsimp [u]; ring
  · rw [line_dist hγ, line_dist hγ,abs_of_nonpos (sub_nonpos.mpr h₁),
      abs_of_nonpos (sub_nonpos.mpr hab),neg_sub,neg_sub]
    dsimp [u]; ring

private theorem nearest_exists {γ : ℝ → X} (hγ : Isometry γ) (p : X) :
    ∃ t : ℝ, ∀ s : ℝ, dist (γ t) p ≤ dist (γ s) p := by
  let R := 2*dist (γ 0) p + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hc : Continuous (fun t : ℝ => dist (γ t) p) := hγ.continuous.dist continuous_const
  obtain ⟨t,ht,htmin⟩ := (isCompact_Icc (a := -R) (b := R)).exists_isMinOn
    ⟨0,⟨neg_nonpos.mpr hR,hR⟩⟩ hc.continuousOn
  refine ⟨t,fun s => ?_⟩
  by_cases hs : s ∈ Icc (-R) R
  · exact htmin hs
  have ha : R < |s| := by
    by_contra! hh
    exact hs (abs_le.mp hh)
  have htri := dist_triangle (γ s) p (γ 0)
  rw [line_dist hγ,sub_zero,dist_comm p] at htri
  have h0 : dist (γ t) p ≤ dist (γ 0) p :=
    htmin (show (0:ℝ) ∈ Icc (-R) R from ⟨neg_nonpos.mpr hR,hR⟩)
  dsimp [R] at ha
  linarith

/-- Signed coordinate of the nearest point on a complete unit speed line. -/
def projectionCoord (γ : ℝ → X) (hγ : Isometry γ) (p : X) : ℝ :=
  (nearest_exists hγ p).choose

theorem projection_min (γ : ℝ → X) (hγ : Isometry γ) (p : X) (s : ℝ) :
    dist (γ (projectionCoord γ hγ p)) p ≤ dist (γ s) p :=
  (nearest_exists hγ p).choose_spec s

@[simp] theorem projectionCoord_on_line (γ : ℝ → X) (hγ : Isometry γ) (s : ℝ) :
    projectionCoord γ hγ (γ s) = s := by
  apply hγ.injective
  exact dist_le_zero.mp ((projection_min γ hγ (γ s) s).trans_eq (dist_self _))

/-- The CAT(0) midpoint quadrilateral inequality. -/
theorem squared_quadrilateral (hc : LowerSquareComparison g) (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 ≤
      dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
  let t : I := ⟨1/2,by norm_num,by norm_num⟩
  let u := g.interp a c t
  have h₁ := hc b a c t
  have h₂ := hc d a c t
  unfold splitCost at h₁ h₂
  change (1-(1/2:ℝ))*(1/2:ℝ)*dist a c^2 ≤
    (1-(1/2:ℝ))*dist a b^2 + (1/2:ℝ)*dist c b^2 - dist u b^2 at h₁
  change (1-(1/2:ℝ))*(1/2:ℝ)*dist a c^2 ≤
    (1-(1/2:ℝ))*dist a d^2 + (1/2:ℝ)*dist c d^2 - dist u d^2 at h₂
  have h₃ := pow_le_pow_left₀ dist_nonneg (dist_triangle b u d) 2
  have h₄ := sq_nonneg (dist u b-dist u d)
  rw [dist_comm b u] at h₃
  rw [dist_comm b c, dist_comm d a]
  nlinarith only [h₁,h₂,h₃,h₄]

theorem projectionCoord_lipschitz (hs : ConstantSpeed g) (hc : LowerSquareComparison g)
    (hseg : HasSegments X) (hCN : SquaredDistanceComparison X)
    (γ : ℝ → X) (hγ : Isometry γ) : LipschitzWith 1 (projectionCoord γ hγ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let px := γ (projectionCoord γ hγ x)
  let py := γ (projectionCoord γ hγ y)
  have hconv : SegmentClosed metricSegment (range γ) := by
    intro a ha b hb
    rw [← segment_eq_metricSegment hs hc a b]
    exact line_segmentClosed hs hc hγ a ha b hb
  have h₁ := projection_pythagoras hseg hCN hconv (p := px) (x := x) (y := py)
    (show px ∈ range γ from mem_range_self _) (show py ∈ range γ from mem_range_self _)
    (fun z hz => by obtain ⟨s,hs⟩ := hz; rw [← hs]; exact projection_min γ hγ x s)
  have h₂ := projection_pythagoras hseg hCN hconv (p := py) (x := y) (y := px)
    (show py ∈ range γ from mem_range_self _) (show px ∈ range γ from mem_range_self _)
    (fun z hz => by obtain ⟨s,hs⟩ := hz; rw [← hs]; exact projection_min γ hγ y s)
  have h₃ := squared_quadrilateral hc x px py y
  rw [dist_comm py px] at h₂
  rw [dist_comm x py,dist_comm y x,dist_comm x px] at h₃
  have hsq : dist px py ^ 2 ≤ dist x y ^ 2 := by linarith only [h₁,h₂,h₃]
  have hle := (sq_le_sq₀ dist_nonneg dist_nonneg).mp hsq
  simpa only [px,py,hγ.dist_eq,NNReal.coe_one,one_mul] using hle

/-- The right-angle inequality follows by taking the positive-side derivative
of the upper cosh profile at the minimizing endpoint. -/
theorem projection_right_angle (hcmp : CoshVertexUpper g) {p q o : X}
    (hmin : ∀ t : I, dist q p ≤ dist (g.interp q o t) p) :
    cosh (dist o q) * cosh (dist q p) ≤ cosh (dist o p) := by
  by_cases h : q = o
  · subst o; simp
  let L := dist q o
  let a := dist q p
  let b := dist o p
  have hL : 0 < L := dist_pos.mpr h
  have hS : 0 < sinh L := sinh_pos_iff.mpr hL
  let f := hyperbolicProfile a b L
  let d := L/sinh L * (cosh b-cosh L*cosh a)
  have hf : HasDerivAt f d 0 := by
    have h₁ := (((hasDerivAt_id (0:ℝ)).const_sub 1).mul_const L).sinh.mul_const (cosh a)
    have h₂ := ((hasDerivAt_id (0:ℝ)).mul_const L).sinh.mul_const (cosh b)
    convert (h₁.add h₂).div_const (sinh L) using 1
    simp only [id_eq,sub_zero,one_mul,zero_mul,cosh_zero,mul_one,zero_sub,d]
    ring
  have hf₀ : f 0 = cosh a := by simp [f,hyperbolicProfile,hS.ne']
  have hlim := hf.tendsto_slope_zero_right
  apply sub_nonneg.mp
  rw [dist_comm o q]
  apply (mul_nonneg_iff_of_pos_left (div_pos hL hS)).mp
  change 0 ≤ d
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))] with t ht ht'
  have ht₀ : 0 < t := ht
  have ht₁ : t < 1 := ht'
  let u : I := ⟨t,ht₀.le,ht₁.le⟩
  have hcos : cosh (dist q p) ≤ cosh (dist (g.interp q o u) p) :=
    cosh_le_cosh.mpr (by simpa only [abs_of_nonneg dist_nonneg] using hmin u)
  have H : cosh a ≤ f t := hcos.trans (hcmp q o p u hL)
  simp only [zero_add,smul_eq_mul]
  change 0 ≤ t⁻¹ * (f t - f 0)
  rw [hf₀]
  exact mul_nonneg (inv_nonneg.mpr ht₀.le) (sub_nonneg.mpr H)

section RadialCover

variable {ι : Type*} {o : X} (γ : ι → ℝ → X)
  (hγ : ∀ i, Isometry (γ i)) (h₀ : ∀ i, γ i 0 = o)

include hγ h₀ in
private theorem radial_dist (i : ι) {r : ℝ} (hr : 0 ≤ r) : dist (γ i r) o = r := by
  rw [← h₀ i,line_dist (hγ i),sub_zero,abs_of_nonneg hr]

include hγ h₀ in
private theorem radial_mem (hc : LowerSquareComparison g) (i : ι)
    {r T : ℝ} (hr : 0 ≤ r) (hT : r ≤ T) : γ i r ∈ segment g o (γ i T) := by
  rw [← h₀ i]
  exact on_line_segment hc (hγ i) hr hT

include hγ h₀ in
private theorem radial_fraction (hc : LowerSquareComparison g) (i : ι)
    {r T : ℝ} (hr : 0 ≤ r) (hT : r ≤ T) (hpos : 0 < T) :
    g.interp o (γ i T) ⟨r/T,div_nonneg hr hpos.le,(div_le_one hpos).mpr hT⟩ = γ i r := by
  apply interp_eq_of_distances hc
  · rw [radial_dist γ hγ h₀ i hr,dist_comm o,radial_dist γ hγ h₀ i hpos.le]
    exact (div_mul_cancel₀ _ hpos.ne').symm
  · rw [line_dist (hγ i),abs_of_nonpos (sub_nonpos.mpr hT),dist_comm o,
      radial_dist γ hγ h₀ i hpos.le]
    change -(r-T) = (1-r/T)*T
    rw [sub_mul,one_mul,div_mul_cancel₀ _ hpos.ne',neg_sub]

include hγ h₀ in
theorem radial_monotone (hs : ConstantSpeed g) (hc : LowerSquareComparison g)
    (i j : ι) {r T : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T) :
    dist (γ i r) (γ j r) ≤ dist (γ i T) (γ j T) := by
  by_cases hT : T = 0
  · rw [show r = T from le_antisymm hrT (hT.symm ▸ hr)]
  have hp := lt_of_le_of_ne (hr.trans hrT) (Ne.symm hT)
  let t : I := ⟨r/T,div_nonneg hr hp.le,(div_le_one hp).mpr hrT⟩
  have hh := paired_dist_le_of_lower hc (endpointSpeed hs) o (γ i T) o (γ j T) t
  rw [radial_fraction γ hγ h₀ hc i hr hrT hp,radial_fraction γ hγ h₀ hc j hr hrT hp,
    dist_self,mul_zero,zero_add] at hh
  exact hh.trans (mul_le_of_le_one_left dist_nonneg t.2.2)

private def separated [DecidableEq ι] (k : ℕ) (S : Finset ι) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ dist (γ i k) (γ j k)

private theorem extend_representatives [Fintype ι] [DecidableEq ι] (k : ℕ) (S : Finset ι)
    (hS : separated γ k S) :
    ∃ U : Finset ι, S ⊆ U ∧ separated γ k U ∧
      ∀ i, ∃ j ∈ U, dist (γ i k) (γ j k) ≤ 1 := by
  classical
  let candidates := (Finset.univ : Finset ι).powerset.filter fun U => S ⊆ U ∧ separated γ k U
  have hmem : S ∈ candidates := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),subset_rfl,hS⟩
  obtain ⟨U,hU,hmax⟩ := Finset.exists_max_image candidates Finset.card ⟨S,hmem⟩
  have h := (Finset.mem_filter.mp hU).2
  refine ⟨U,h.1,h.2,fun i => ?_⟩
  by_cases hi : i ∈ U
  · exact ⟨i,hi,by simp⟩
  by_contra! hfar
  have hs : separated γ k (insert i U) := by
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with ha | ha <;> rcases Finset.mem_insert.mp hb with hb | hb
    · exact (hab (ha.trans hb.symm)).elim
    · rw [ha]; exact (hfar b hb).le
    · rw [hb,dist_comm]; exact (hfar a ha).le
    · exact h.2 a ha b hb hab
  have hu : insert i U ∈ candidates := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),h.1.trans (Finset.subset_insert _ _),hs⟩
  have hle := hmax _ hu
  rw [Finset.card_insert_of_not_mem hi] at hle
  omega

include hγ h₀ in
/-- Choose maximal separated sets one radius at a time, retaining all earlier representatives. -/
theorem nested_representatives [Fintype ι] [DecidableEq ι]
    (hs : ConstantSpeed g) (hc : LowerSquareComparison g) :
    ∃ active : ℕ → Finset ι, Monotone active ∧
      (∀ k, separated γ k (active k)) ∧
      ∀ k i, ∃ j ∈ active k, dist (γ i k) (γ j k) ≤ 1 := by
  classical
  let R (k : ℕ) := {S : Finset ι // separated γ k S ∧
    ∀ i, ∃ j ∈ S, dist (γ i k) (γ j k) ≤ 1}
  let base := extend_representatives γ 0 ∅ (by simp [separated])
  let step (k : ℕ) (S : R k) := extend_representatives γ (k+1) S.val (by
    intro i hi j hj hij
    exact (S.property.1 i hi j hj hij).trans
      (radial_monotone γ hγ h₀ hs hc i j (Nat.cast_nonneg k) (by push_cast; linarith)))
  let activeSeq (k : ℕ) : R k := Nat.rec
    ⟨base.choose,base.choose_spec.2⟩
    (fun k S => ⟨(step k S).choose,(step k S).choose_spec.2⟩) k
  exact ⟨fun k => (activeSeq k).val,monotone_nat_of_le_succ (fun k => (step k (activeSeq k)).choose_spec.1),
    fun k => (activeSeq k).property.1,fun k => (activeSeq k).property.2⟩

/-- Finite form of Bowditch's Lemma 2.6, with the uniform neighbourhood radius. -/
def Bowditch26 (g : Interpolation X) (sigmaR : ℝ) : Prop :=
  ∀ G : Finset X, ∀ x ∈ closedHull (segment g) (G : Set X),
    ∃ a ∈ G, ∃ b ∈ G, ∃ y ∈ segment g a b, dist x y ≤ sigmaR

include hγ h₀ in
private theorem radial_chord_cover [Fintype ι] [Nonempty ι]
    (hs : ConstantSpeed g) (hc : LowerSquareComparison g) (hthin : ThinTriangles g 2)
    {sigmaR T : ℝ} (h26 : Bowditch26 g sigmaR) (hT : 0 ≤ T)
    {x : X} (hx : x ∈ closedHull (segment g) (insert o (range (fun i => γ i T)))) :
    ∃ i r, 0 ≤ r ∧ r ≤ T ∧ dist x (γ i r) ≤ sigmaR+2 := by
  classical
  let G : Finset X := insert o (Finset.univ.image (fun i => γ i T))
  have hG : (G : Set X) = insert o (range (fun i => γ i T)) := by simp [G]
  obtain ⟨a,ha,b,hb,y,hy,hxy⟩ := h26 G x (hG.symm ▸ hx)
  have hside : ∃ i, ∃ z ∈ segment g o (γ i T), dist y z ≤ 2 := by
    rw [← Finset.mem_coe,hG,mem_insert_iff] at ha hb
    rcases ha with ha | ⟨i,ha⟩ <;> rcases hb with hb | ⟨j,hb⟩ <;> subst a <;> subst b
    · obtain ⟨t,ht⟩ := hy
      have he : y = o := ht.symm.trans (g.same _ t.2)
      rw [he]
      let i : ι := Classical.choice (inferInstance : Nonempty ι)
      exact ⟨i,o,⟨0,g.left _ _⟩,by simp⟩
    · exact ⟨j,y,hy,by simp⟩
    · exact ⟨i,y,segment_symm hs hc _ _ ▸ hy,by simp⟩
    · have hv := segment_symm hs hc (γ i T) o
      rcases hthin (γ i T) (γ j T) o y hy with ⟨z,hz,hd⟩ | ⟨z,hz,hd⟩
      · exact ⟨i,z,hv ▸ hz,hd⟩
      · exact ⟨j,z,segment_symm hs hc _ _ ▸ hz,hd⟩
  obtain ⟨i,z,⟨t,rfl⟩,hd⟩ := hside
  let r := (t:ℝ)*T
  have hr : 0 ≤ r := mul_nonneg t.2.1 hT
  have hrT : r ≤ T := mul_le_of_le_one_left hT t.2.2
  have he : g.interp o (γ i T) t = γ i r := by
    apply interp_eq_of_distances hc
    · rw [radial_dist γ hγ h₀ i hr,dist_comm o,radial_dist γ hγ h₀ i hT]
    · rw [line_dist (hγ i),abs_of_nonpos (sub_nonpos.mpr hrT),dist_comm o,
        radial_dist γ hγ h₀ i hT]
      dsimp [r]; ring
  rw [he] at hd
  exact ⟨i,r,hr,hrT,(dist_triangle x y _).trans (add_le_add hxy hd)⟩

include hγ h₀ in
private theorem radial_projection_close (hs : ConstantSpeed g) (hc : LowerSquareComparison g)
    (hcmp : CoshVertexUpper g) (i j : ι) {T s : ℝ} (hs₀ : 0 < s) (hsT : s ≤ T)
    (hfoot : s = projectionCoord (γ i) (hγ i) (γ j T)) :
    dist (γ i s) (γ j s) ≤ 2 := by
  let p := γ j T
  let q := γ i s
  let r := dist q p
  have hT := hs₀.trans_le hsT
  have hmin (t : I) : dist q p ≤ dist (g.interp q o t) p := by
    have ho : o ∈ range (γ i) := ⟨0,h₀ i⟩
    obtain ⟨u,hu⟩ := line_segmentClosed hs hc (hγ i) q (mem_range_self s) o ho (mem_range_self t)
    rw [← hu]
    change dist (γ i s) p ≤ dist (γ i u) p
    rw [hfoot]
    exact projection_min (γ i) (hγ i) p u
  have hright := projection_right_angle hcmp hmin
  rw [dist_comm o,radial_dist γ hγ h₀ i hs₀.le,dist_comm o,radial_dist γ hγ h₀ j hT.le] at hright
  have H := equal_radius_sinh_sq hs hcmp (o := o) (x := q) (y := p)
    (p := q) (q := γ j s) (r := s)
    (by rw [dist_comm,radial_dist γ hγ h₀ i hs₀.le]; exact hs₀)
    (by rw [dist_comm,radial_dist γ hγ h₀ j hT.le]; exact hT)
    ⟨1,g.right _ _⟩ (radial_mem γ hγ h₀ hc j hs₀.le hsT)
    (radial_dist γ hγ h₀ i hs₀.le) (radial_dist γ hγ h₀ j hs₀.le)
  rw [dist_comm o q,radial_dist γ hγ h₀ i hs₀.le,dist_comm o p,
    radial_dist γ hγ h₀ j hT.le] at H
  have hsa := sinh_pos_iff.mpr hs₀
  have hsb := sinh_pos_iff.mpr hT
  have htri := sinh_nonneg_iff.mpr (sub_nonneg.mpr hsT)
  rw [sinh_sub] at htri
  have hsprod : sinh s*cosh r ≤ sinh T := by
    apply (mul_le_mul_right (cosh_pos s)).mp
    change cosh s*cosh r ≤ cosh T at hright
    nlinarith only [mul_le_mul_of_nonneg_left hright hsa.le,htri]
  have hhalf := mul_le_mul_of_nonneg_left hsprod hsa.le
  have hsqs := (le_div_iff₀ (mul_pos hsa hsb)).mp H
  have hident : cosh r = 1+2*sinh (r/2)^2 := by
    rw [show r = r/2+r/2 by ring,cosh_add]
    have ht := cosh_sq_sub_sinh_sq (r/2)
    ring_nf at ht ⊢
    linarith
  rw [← mul_assoc] at hhalf
  rw [hident] at hhalf
  have hsq : sinh (dist q (γ j s)/2)^2 ≤ 1 := by
    apply (mul_le_mul_right (mul_pos hsa hsb)).mp
    change sinh (dist q (γ j s)/2)^2 * (sinh s*sinh T) ≤ _
    nlinarith only [hsqs,hhalf,mul_pos hsa hsb,sq_nonneg (sinh s)]
  have hh := self_le_sinh_iff.mpr (by positivity : 0 ≤ dist q (γ j s)/2)
  have hn := sinh_nonneg_iff.mpr (by positivity : 0 ≤ dist q (γ j s)/2)
  have hle : sinh (dist q (γ j s)/2) ≤ 1 := (sq_le_sq₀ hn zero_le_one).mp (by simpa using hsq)
  change dist q (γ j s) ≤ 2
  linarith only [hh,hle]

include hγ h₀ in
/-- An exception at level k has a distinct representative at k+m that was
within half a unit at k-m. The buffer m is L+3. -/
theorem activation_witness (hs : ConstantSpeed g) (hc : LowerSquareComparison g)
    (hcmp : CoshVertexUpper g) {i j : ι} {T : ℝ} {L k : ℕ}
    (hm : L+3 ≤ k) (hT : (k : ℝ) + (L+3 : ℕ) ≤ T)
    (hproj : projectionCoord (γ i) (hγ i) (γ j T) ∈ Icc ((k : ℝ)-L) ((k : ℝ)+L))
    {h : ι} (hrep : dist (γ j (k+(L+3 : ℕ))) (γ h (k+(L+3 : ℕ))) ≤ 1) :
    h ≠ i ∧ dist (γ i (k-(L+3 : ℕ) : ℕ)) (γ h (k-(L+3 : ℕ) : ℕ)) < 1/2 := by
  let m : ℕ := L+3
  let s := projectionCoord (γ i) (hγ i) (γ j T)
  let u : ℝ := k+m
  let v : ℝ := (k-m : ℕ)
  have hmR : (m:ℝ) = L+3 := by simp [m]
  have hkM : (m:ℝ) ≤ k := by exact_mod_cast hm
  have hkv : v = (k:ℝ)-m := Nat.cast_sub hm
  have hs₀ : 0 < s := by dsimp [s]; linarith only [hproj.1,hkM,hmR]
  have hsu : s+3 ≤ u := by dsimp [s,u]; linarith only [hproj.2,hmR]
  have huT : u ≤ T := hT
  have hT₀ : 0 ≤ T := hs₀.le.trans ((by linarith only [hsu] : s ≤ u).trans huT)
  have hsT : s ≤ T := by linarith only [hsu,huT]
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := Nat.cast_nonneg _
  have hk : 0 < (k : ℝ) := by linarith only [hkM,hmR,Nat.cast_nonneg (α := ℝ) L]
  have hclose := radial_projection_close γ hγ h₀ hs hc hcmp i j hs₀ hsT rfl
  have hmin := projection_min (γ i) (hγ i) (γ j T) u
  change dist (γ i s) (γ j T) ≤ dist (γ i u) (γ j T) at hmin
  have hlower := dist_triangle (γ j T) (γ i s) o
  rw [radial_dist γ hγ h₀ j hT₀,radial_dist γ hγ h₀ i hs₀.le,
    dist_comm (γ j T) (γ i s)] at hlower
  have htri := dist_triangle (γ i u) (γ j u) (γ j T)
  rw [line_dist (hγ j),abs_of_nonpos (sub_nonpos.mpr huT),neg_sub] at htri
  have hf : h ≠ i := by
    intro he
    subst h
    change dist (γ j u) (γ i u) ≤ 1 at hrep
    rw [dist_comm] at hrep
    linarith only [hmin,hlower,htri,hrep,hsu]
  have hrep' : dist (γ j k) (γ h k) ≤ 1 := by
    apply (radial_monotone γ hγ h₀ hs hc j h (Nat.cast_nonneg k) (T := u) ?_).trans hrep
    exact le_add_of_nonneg_right (Nat.cast_nonneg m)
  have hdiff : |(k:ℝ)-s| ≤ L := abs_le.mpr (by
    dsimp [s]; constructor <;> linarith only [hproj.1,hproj.2])
  have H₁ := dist_triangle (γ i k) (γ i s) (γ h k)
  have H₂ := dist_triangle (γ i s) (γ j s) (γ h k)
  have H₃ := dist_triangle (γ j s) (γ j k) (γ h k)
  rw [line_dist (hγ i)] at H₁
  rw [line_dist (hγ j),abs_sub_comm] at H₃
  have hD : dist (γ i k) (γ h k) ≤ 2*(L:ℝ)+3 := by
    linarith only [H₁,H₂,H₃,hclose,hrep',hdiff]
  have hvk : v ≤ k := by rw [hkv]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hA : 0 < dist o (γ i k) := by
    rw [dist_comm,radial_dist γ hγ h₀ i hk.le]; exact hk
  have hB : 0 < dist o (γ h k) := by
    rw [dist_comm,radial_dist γ hγ h₀ h hk.le]; exact hk
  have H := equal_radius_dist_le hs hcmp hA hB (radial_mem γ hγ h₀ hc i hv hvk)
    (radial_mem γ hγ h₀ hc h hv hvk) (radial_dist γ hγ h₀ i hv) (radial_dist γ hγ h₀ h hv)
    (by rw [dist_comm,radial_dist γ hγ h₀ i hk.le]; exact hvk)
    (by rw [dist_comm,radial_dist γ hγ h₀ h hk.le]; exact hvk)
  rw [dist_comm o,radial_dist γ hγ h₀ i hk.le,dist_comm o,radial_dist γ hγ h₀ h hk.le,hkv,
    show (k:ℝ)-(m:ℝ)-((k:ℝ)+k)/2 = -m by ring] at H
  have hSinh : 2*sinh (dist (γ i k) (γ h k)/2) ≤ exp (dist (γ i k) (γ h k)/2) := by
    rw [sinh_eq]
    linarith only [exp_pos (-(dist (γ i k) (γ h k)/2))]
  have hE : exp (-(3/2:ℝ)) < 1/2 := by
    rw [exp_neg, inv_eq_one_div, div_lt_iff₀ (exp_pos _)]
    linarith only [add_one_le_exp (3/2:ℝ)]
  rw [← hkv] at H
  change h ≠ i ∧ dist (γ i v) (γ h v) < 1/2
  refine ⟨hf,H.trans_lt ?_⟩
  calc
    _ ≤ exp (-(m:ℝ))*exp (dist (γ i k) (γ h k)/2) := by
      rw [mul_comm (2:ℝ),mul_assoc]
      exact mul_le_mul_of_nonneg_left hSinh (exp_pos _).le
    _ = exp (-(m:ℝ)+dist (γ i k) (γ h k)/2) := (exp_add _ _).symm
    _ ≤ exp (-(3/2:ℝ)) := exp_le_exp.mpr (by linarith only [hD,hmR])
    _ < _ := hE

end RadialCover

/-- Finite form of Bowditch's Proposition 3.5. Both the generators and the
four projection coordinates are finite. -/
def Bowditch35 [MeasurableSpace X] (g : Interpolation X) (μ : Measure X)
    (ζ : ℝ) (V : ℝ≥0∞) : Prop :=
  ∀ (γ : ℝ → X) (hγ : Isometry γ) (G : Finset X) (left a b right : ℝ),
    a < b → ζ ≤ a-left → ζ ≤ right-b →
    (∀ x ∈ G, projectionCoord γ hγ x ≤ left ∨ right ≤ projectionCoord γ hγ x) →
    μ (closedHull (segment g) (G : Set X) ∩
      (projectionCoord γ hγ ⁻¹' Icc a b)) ≤ V

/-- Apply the run count and volume estimate to the actual common-sphere hull. -/
theorem common_sphere_volume_le {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace X]
    (hs : ConstantSpeed g) (hc : LowerSquareComparison g) (hcmp : CoshVertexUpper g)
    (hseg : HasSegments X) (hCN : SquaredDistanceComparison X)
    {o : X} (γ : ι → ℝ → X) (hγ : ∀ i, Isometry (γ i)) (h₀ : ∀ i, γ i 0 = o)
    {T : ℝ} (hT : 0 ≤ T) (μ : Measure X) {sigmaR : ℝ} (hsigmaR : 0 ≤ sigmaR)
    (bowditch26 : Bowditch26 g sigmaR) (ballBound slabBound : ℝ≥0∞)
    (hball : ∀ x, μ (closedBall x (sigmaR+2+2)) ≤ ballBound)
    (bowditch35 : Bowditch35 g μ (((⌈sigmaR+2+2⌉₊ + 2 : ℕ) : ℝ) - (sigmaR+2+2)) slabBound) :
    μ (closedHull (segment g) (insert o (range (fun i => γ i T)))) ≤
      volumeConstant (⌈sigmaR+2+2⌉₊+2+3) ballBound slabBound * (Fintype.card ι : ℝ≥0∞) := by
  classical
  obtain ⟨active,hI,hsep,hrep⟩ := nested_representatives γ hγ h₀ hs hc
  let G : Finset X := insert o (Finset.univ.image (fun i => γ i T))
  have hG : (G : Set X) = insert o (range (fun i => γ i T)) := by simp [G]
  let K := ⌊T⌋₊
  let B := sigmaR+2+2
  let L := ⌈B⌉₊+2
  let m := L+3
  let P (i : ι) := projectionCoord (γ i) (hγ i)
  let a (i : ι) := if h : ∃ k, k ≤ K ∧ i ∈ active k then Nat.find h else K+1
  have hactive (i : ι) {k : ℕ} (hk : k ≤ K) : a i ≤ k ↔ i ∈ active k := by
    by_cases h : ∃ l, l ≤ K ∧ i ∈ active l
    · rw [show a i = Nat.find h from dif_pos h]
      exact ⟨fun hle => hI hle (Nat.find_spec h).2,fun hi => Nat.find_min' h ⟨hk,hi⟩⟩
    · refine iff_of_false ?_ (fun hi => h ⟨k,hk,hi⟩)
      rw [show a i = K+1 from dif_neg h]
      omega
  let E := (Finset.univ ×ˢ Finset.range (K+1)).filter fun p =>
    clipped a m K p ∧ ∃ x ∈ G, P p.1 x ∈ Icc ((p.2:ℝ)-L) ((p.2:ℝ)+L)
  let Hull (S : Set X) := closedHull (segment g) ((G : Set X) ∩ S)
  have hB : 0 < B := by dsimp [B]; linarith
  have hBL : B < (L:ℝ) := by
    have h := Nat.le_ceil B
    dsimp [L]
    push_cast
    linarith
  have hL : 1 ≤ (L:ℝ) := by dsimp [L]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈B⌉₊]
  have hHull : Hull (G : Set X) = closedHull (segment g) (G : Set X) := by simp [Hull]
  rw [← hG,← hHull]
  apply hull_volume_le a m K E (fun k i => γ i k) P (G : Set X) Hull μ B (L:ℝ)
    ballBound slabBound hB hBL hL (fun _ _ h => closedHull_mono _ (inter_subset_inter_right _ h))
  · rw [hHull,hG]
    apply discrete_ball_cover a γ T (sigmaR+2) _ (fun _ hx => radial_chord_cover γ hγ h₀ hs hc
      (two_thin hs hc hcmp) bowditch26 hT hx)
    · exact fun i t s => (line_dist (hγ i) t s).le
    · intro i k hk
      obtain ⟨j,hj,hd⟩ := hrep k i
      exact ⟨j,(hactive j hk).mpr hj,hd⟩
  · exact fun i => projectionCoord_lipschitz hs hc hseg hCN _ (hγ i)
  · exact fun i k => projectionCoord_on_line _ (hγ i) _
  · exact fun p hp => (Finset.mem_filter.mp hp).2.1
  · intro p hp j hi hj hij
    obtain ⟨_,_,hK⟩ := (Finset.mem_filter.mp hp).2.1
    have hk : p.2-m ≤ K := by omega
    exact hsep (p.2-m) p.1 ((hactive _ hk).mp hi) j ((hactive _ hk).mp hj) hij
  · intro p hp _
    obtain ⟨⟨_,hm,hK⟩,x,hx,hpx⟩ := (Finset.mem_filter.mp hp).2
    have hLo : (L:ℝ) < p.2 := by dsimp [m] at hm; exact_mod_cast (show L < p.2 by omega)
    have hk : p.2+m ≤ K := hK
    have hkT : ((p.2+m : ℕ):ℝ) ≤ T := (Nat.cast_le.mpr hk).trans (Nat.floor_le hT)
    rw [← Finset.mem_coe,hG,mem_insert_iff] at hx
    rcases hx with hx | ⟨j,hx⟩ <;> subst x
    · have hP0 : P p.1 o = 0 := (congrArg (P p.1) (h₀ p.1).symm).trans
        (projectionCoord_on_line _ (hγ p.1) 0)
      have hlo := hpx.1
      rw [hP0] at hlo
      linarith
    · obtain ⟨h,hh,hclose⟩ := hrep (p.2+m) j
      push_cast at hkT hclose
      obtain ⟨hne,hd⟩ := activation_witness γ hγ h₀ hs hc hcmp (i := p.1) (j := j)
        (L := L) (k := p.2) (h := h) hm hkT hpx hclose
      exact ⟨h,hne,(hactive h hk).mpr hh,hd⟩
  · intro i k x hclip hx hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_univ _,Finset.mem_range.mpr (by have := hclip.2.2; omega)⟩,hclip,x,hx,hp⟩
  · exact hball
  · intro i left a b right _ hab ha hb
    let G' := G.filter fun x => P i x ≤ left ∨ right ≤ P i x
    have he : (G' : Set X) = (G : Set X) ∩ ({x | P i x ≤ left} ∪ {x | right ≤ P i x}) := by
      ext x
      simp [G']
    have H := bowditch35 (γ i) (hγ i) G' left a b right hab ha hb
      (fun _ hx => (Finset.mem_filter.mp hx).2)
    simpa only [he,Hull] using H

section CompleteAtlas

open ManifoldLength CartanHadamardNormalAtlas InterpolationRauch BowditchNormalNegative
open scoped ContDiff InnerProductSpace
open private normalData from BowditchNormalAtlas

variable {E j : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace X] [SimplyConnectedSpace X]
  (A : MetricAtlas j E X) (hsm : SmoothTransitions A)
  (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
  (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
  (hsec : OriginalAtMostNegOne A) (hd : ∀ x y, dist x y = A.pathLengthDistance x y)

local notation "hn" => (original_nonpositive_of_negOne A hsec)
local notation "G₀" => (constructedExponentialChart A hsm hΓ hn hd)
local notation "B₀" => (extend hsm (fun p => ExponentialChart.chart (G₀ p)))
local notation "g₀" => (constructedInterpolation A hsm hg hΓ hn hd)

include hsm hg hΓ hsec hd in
/-- The positive and negative normal rays form a complete minimizing line.
The lower estimate across the origin is the global log Lipschitz bound. -/
theorem normal_line_through {o p : X} (hp : p ≠ o) :
    ∃ γ : ℝ → X, Isometry γ ∧ γ 0 = o ∧ γ (dist p o) = p := by
  let B := B₀
  let c := B.chart (Sum.inr o)
  let H := normalData A hsm hg hΓ hn hd o
  have hc₀ : c.symm 0 = o := (G₀ o).center
  have hl (u : E) : c (c.symm u) = u := c.right_inv (H.target.symm ▸ mem_univ _)
  have hr (x : X) : c.symm (c x) = x := c.left_inv (H.source.symm ▸ mem_univ _)
  have hR : ‖c p‖ = dist p o := by
    have h := H.radialDistance p
    change ‖c p‖ = dist (c.symm 0) p at h
    simpa only [hc₀,dist_comm o p] using h
  have hpos : 0 < ‖c p‖ := hR.symm ▸ dist_pos.mpr hp
  let v := ‖c p‖⁻¹ • c p
  have hv : ‖v‖ = 1 := by
    rw [show v = ‖c p‖⁻¹ • c p from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hpos),inv_mul_cancel₀ hpos.ne']
  let γ (s : ℝ) := c.symm (s • v)
  have hzero : γ 0 = o := by simpa [γ] using hc₀
  have hrad (s : ℝ) : dist (γ s) o = |s| := by
    rw [← hzero]
    have hh := H.radialDistance (γ s)
    change ‖c (γ s)‖ = dist (c.symm 0) (γ s) at hh
    rw [show c (γ s) = s • v from hl _,norm_smul,Real.norm_eq_abs,hv,mul_one,hc₀,dist_comm o] at hh
    simpa only [hzero] using hh.symm
  refine ⟨γ,Isometry.of_dist_eq ?_,hzero,?_⟩
  · intro s t
    have Hlo := H.log_dist_le (G₀ o).expands (γ s) (γ t)
    change dist (c (γ s)) (c (γ t)) ≤ _ at Hlo
    rw [show c (γ s) = s • v from hl _,show c (γ t) = t • v from hl _,
      dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,hv,mul_one] at Hlo
    rw [Real.dist_eq]
    apply le_antisymm _ Hlo
    by_cases hs : 0 ≤ s
    · by_cases ht : 0 ≤ t
      · have h := normal_ray_dist B H v hs ht
        change dist (γ s) (γ t) = |s-t| * ‖v‖ at h
        rw [hv,mul_one] at h
        exact h.le
      · have h := dist_triangle (γ s) o (γ t)
        rw [hrad,dist_comm o,hrad,abs_of_nonneg hs,abs_of_nonpos (le_of_not_ge ht)] at h
        rwa [abs_of_nonneg (by linarith : 0 ≤ s-t),sub_eq_add_neg]
    · by_cases ht : 0 ≤ t
      · have h := dist_triangle (γ s) o (γ t)
        rw [hrad,dist_comm o,hrad,abs_of_nonpos (le_of_not_ge hs),abs_of_nonneg ht] at h
        rw [abs_of_nonpos (by linarith : s-t ≤ 0),neg_sub]
        linarith only [h]
      · have h := normal_ray_dist B H (-v) (neg_nonneg.mpr (le_of_not_ge hs))
            (neg_nonneg.mpr (le_of_not_ge ht))
        have he (u : ℝ) : (-u) • (-v) = u • v := by simp
        rw [he s,he t,norm_neg,hv,mul_one,neg_sub_neg,abs_sub_comm] at h
        exact h.le
  · dsimp [γ,v]
    rw [← hR,smul_smul,mul_inv_cancel₀ hpos.ne',one_smul,hr]

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E]

local notation "d" => Module.finrank ℝ E
local notation "μ₀" => (BowditchNormalAtlas.volumeNormalization E • (μH[d] : Measure X))

/-- The centered estimate with the explicit ball and slab bounds. -/
theorem centered_finite_volume_le_of_bounds (hdim : 0 < d) {k sigmaR : ℝ} (hk : 0 ≤ k)
    (hpinch : OriginalSectionalBoundsOn (A := A) univ k) (hσ : 0 ≤ sigmaR)
    (bowditch26 : Bowditch26 g₀ sigmaR) {Kball Kslab : ℝ≥0∞}
    (hball : ∀ x, μ₀ (closedBall x (sigmaR+2+2)) ≤ Kball)
    (hslab : Bowditch35 g₀ μ₀ (((⌈sigmaR+2+2⌉₊+2 : ℕ) : ℝ)-(sigmaR+2+2)) Kslab) :
    ∀ (o : X) (F : Finset X), μ₀ (closedHull (segment g₀) (insert o (F : Set X))) ≤
      volumeConstant (⌈sigmaR+2+2⌉₊+2+3) Kball Kslab * (F.card : ℝ≥0∞) := by
  classical
  let C := volumeConstant (⌈sigmaR+2+2⌉₊+2+3) Kball Kslab
  have hgeo := constructed_visual_geometry A hsm hg hΓ hn hd
  have hcosh := constructed_cosh_vertex_upper A hsm hg hΓ hsec hd
  have hseg := BowditchNormalAtlas.hasSegments_of_complete_atlas A hsm hg hΓ hn hd
  have hCN := BowditchNormalAtlas.squaredDistanceComparison_of_complete_atlas A hsm hg hΓ hn hd
  intro o F
  let S := F.erase o
  by_cases hempty : S = ∅
  · have hF : insert o (F : Set X) ⊆ {o} := by
      intro x hx
      by_contra h
      have hx' : x ≠ o := h
      have hmem : x ∈ S := Finset.mem_erase.mpr ⟨hx', (mem_insert_iff.mp hx).resolve_left hx'⟩
      rw [hempty] at hmem
      exact Finset.not_mem_empty _ hmem
    have hHull : closedHull (segment g₀) (insert o (F : Set X)) ⊆ closedBall o 0 := by
      apply closedHull_minimal isClosed_closedBall
      · intro a ha b hb z hz
        rw [segment_eq_metricSegment hgeo.1 hgeo.2] at hz
        exact BowditchNormalAtlas.closedBall_segmentClosed A hsm hg hΓ hn hd o 0 a ha b hb hz
      · exact hF.trans (by simp)
    have hpoint := (BowditchNormalAtlas.normalized_volume_closedBall_bounds A hsm hg hΓ hn hd
      hk (r := 0) (R := 1) le_rfl zero_le_one hpinch o).2
    rw [ENNReal.ofReal_zero,zero_pow (Nat.ne_of_gt hdim),mul_zero,mul_zero] at hpoint
    exact (measure_mono hHull).trans (hpoint.trans bot_le)
  let ι := {p : X // p ∈ S}
  letI : Fintype ι := inferInstanceAs (Fintype (S : Set X))
  haveI : Nonempty ι := by
    obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    exact ⟨⟨x,hx⟩⟩
  have hline (i : ι) := normal_line_through A hsm hg hΓ hsec hd (Finset.mem_erase.mp i.2).1
  let γ (i : ι) := (hline i).choose
  have hγ (i : ι) : Isometry (γ i) := (hline i).choose_spec.1
  have h₀ (i : ι) : γ i 0 = o := (hline i).choose_spec.2.1
  have hp (i : ι) : γ i (dist i.val o) = i.val := (hline i).choose_spec.2.2
  let T : ℝ := (F.sup fun x => ⌈dist x o⌉₊)+1
  have hT : 0 ≤ T := by dsimp [T]; positivity
  let P := insert o (range (fun i => γ i T))
  have hsub : insert o (F : Set X) ⊆ closedHull (segment g₀) P := by
    intro x hx
    by_cases hxo : x = o
    · exact subset_closedHull _ _ (hxo.symm ▸ mem_insert o _)
    have hxF : x ∈ F := (mem_insert_iff.mp hx).resolve_left hxo
    let i : ι := ⟨x,Finset.mem_erase.mpr ⟨hxo,hxF⟩⟩
    have hrad : dist x o ≤ T := by
      have hh : ⌈dist x o⌉₊ ≤ F.sup (fun x => ⌈dist x o⌉₊) := Finset.le_sup (f := fun x => ⌈dist x o⌉₊) hxF
      have hh' : (⌈dist x o⌉₊ : ℝ) ≤ (F.sup (fun x => ⌈dist x o⌉₊) : ℕ) := by exact_mod_cast hh
      dsimp [T]
      linarith only [Nat.le_ceil (dist x o),hh']
    have hxch := radial_mem γ hγ h₀ hgeo.2 i dist_nonneg hrad
    rw [hp i] at hxch
    exact segmentClosed_closedHull _ _ _ (subset_closedHull _ _ (mem_insert o _))
      _ (subset_closedHull _ _ (Or.inr (mem_range_self i))) hxch
  have hHull := closedHull_minimal (isClosed_closedHull _ _) (segmentClosed_closedHull _ _) hsub
  have H := common_sphere_volume_le hgeo.1 hgeo.2 hcosh hseg hCN γ hγ h₀ hT μ₀ hσ
    bowditch26 Kball Kslab hball hslab
  have hcard : Fintype.card ι ≤ F.card := by
    change Fintype.card {p // p ∈ S} ≤ F.card
    rw [Fintype.card_coe]
    exact Finset.card_erase_le
  exact (measure_mono hHull).trans (H.trans (mul_le_mul_left' (by exact_mod_cast hcard) C))

/-- The centered finite estimate, with a constant uniform in the center and
the finite generator set. The two Bowditch statements are explicit inputs. -/
theorem centered_finite_volume_le (hdim : 0 < d) {k sigmaR : ℝ} (hk : 0 ≤ k)
    (hpinch : OriginalSectionalBoundsOn (A := A) univ k) (hσ : 0 ≤ sigmaR)
    (bowditch26 : Bowditch26 g₀ sigmaR)
    (bowditch35 : ∀ ζ : ℝ, 0 < ζ → ∃ V, V ≠ ⊤ ∧ Bowditch35 g₀ μ₀ ζ V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (o : X) (F : Finset X),
      μ₀ (closedHull (segment g₀) (insert o (F : Set X))) ≤ C*(F.card : ℝ≥0∞) := by
  classical
  let B := sigmaR+2+2
  let L := ⌈B⌉₊+2
  let m := L+3
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hbuffer : 0 < (L:ℝ)-B := by
    have h := Nat.le_ceil B
    dsimp [L]; push_cast; linarith
  let unitVol := volume (closedBall (0:E) 1)
  let Kball := (BowditchNormalAtlas.expFactor k B : ℝ≥0∞)^d * (unitVol * ENNReal.ofReal B ^ d)
  have hunitVol : unitVol ≠ (⊤ : ℝ≥0∞) := ((isCompact_closedBall (0:E) 1).measure_lt_top (μ := volume)).ne
  have hballFin : Kball ≠ (⊤ : ℝ≥0∞) := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
    (ENNReal.mul_ne_top hunitVol (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
  have hball (x : X) : μ₀ (closedBall x B) ≤ Kball :=
    (BowditchNormalAtlas.normalized_volume_closedBall_bounds A hsm hg hΓ hn hd hk hB le_rfl hpinch x).2
  obtain ⟨Kslab,hslabFin,hslab⟩ := bowditch35 ((L:ℝ)-B) hbuffer
  let C := volumeConstant m Kball Kslab
  exact ⟨C,volumeConstant_ne_top m hballFin hslabFin,
    centered_finite_volume_le_of_bounds A hsm hg hΓ hsec hd hdim hk hpinch hσ
      bowditch26 hball hslab⟩

/-- The same two finite source bounds give the integrated finite and ideal
hull estimate in the cone ball. -/
theorem mixed_volume_le (hdim : 0 < d) {k sigmaR : ℝ} (hk : 0 ≤ k)
    (hpinch : OriginalSectionalBoundsOn (A := A) univ k) (hσ : 0 ≤ sigmaR)
    (bowditch26 : Bowditch26 g₀ sigmaR)
    (bowditch35 : ∀ ζ : ℝ, 0 < ζ → ∃ V, V ≠ ⊤ ∧ Bowditch35 g₀ μ₀ ζ V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (o : X) {ι : Type*} (J : Finset ι) (F : ι → X ⊕ BasedRay o),
      let V := BowditchConeBall.constructedConeBoundary A hsm hg hΓ hn hd o
      μ₀ (V.incl ⁻¹' closedHull (geometricSegment V) ((Sum.elim V.incl V.ideal ∘ F) '' (J : Set ι))) ≤
        C*(J.card : ℝ≥0∞) := by
  obtain ⟨C,hC,hfinite⟩ := centered_finite_volume_le A hsm hg hΓ hsec hd hdim hk hpinch hσ
    bowditch26 bowditch35
  exact ⟨C,hC,fun o {_} J F => normalized_volume_le_of_pinched_atlas A hsm hg hΓ hsec hd hk hpinch
    o J F C (hfinite o)⟩

end CompleteAtlas

end
end KKM.BowditchFinite
