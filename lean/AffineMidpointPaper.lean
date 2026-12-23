import AffineMidpointMaximum
import CubicHullAffinePaper

/-! The midpoint maximum principle in the original affine charts. -/

open Filter Metric Set
open scoped Topology ContDiff NNReal

namespace KKM.AffineMidpointPaper

open AffineMidpointMaximum AffineHullTrapping AffineProjectiveRigidity
open CubicHullAffinePaper CovariantJacobi ShortGeodesicChart VariationalFlow
open HullInterpolation AffineCubicHull AffineCoordinateChange ShortHullTrapping CubicHullHeightLimit

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Coordinate rescaling preserves the same maximum coefficient under
a surjective affine-midpoint identification with a Lipschitz bound. -/
theorem linearMaximum_of_surjective_midpoint_map
    {A B : E × E → E} {p p' : E}
    {g : ShortExponential A p} {g' : ShortExponential B p'}
    {Q Q' S S' : Set E} {hQ : ChordClosed g Q} {hQ' : ChordClosed g' Q'}
    (F : Q' → Q) (hF : Function.Surjective F) {K : ℝ≥0} (hK : 0 < K)
    (hLip : LipschitzWith K F)
    (hgen : ∀ x : Q', (x : E) ∈ S' → (F x : E) ∈ S)
    (hmid : ∀ x y : Q', F (midpointOn g' hQ' x y) = midpointOn g hQ (F x) (F y))
    (hmax : HasLinearMaximum g' hQ' S') : HasLinearMaximum g hQ S := by
  obtain ⟨C,hC⟩ := hmax
  refine ⟨C,?_⟩
  intro ε hε f hL hfS hfmid z
  let v : Q' → ℝ := fun x => f (F x) / (K : ℝ)
  have hKr : 0 < (K : ℝ) := hK
  have hv : LipschitzWith 1 v := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [v, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hKr, NNReal.coe_one, one_mul]
    apply (div_le_iff₀ hKr).mpr
    have h1 := hL.dist_le_mul (F x) (F y)
    have h2 := hLip.dist_le_mul x y
    rw [NNReal.coe_one,one_mul,Real.dist_eq] at h1
    exact h1.trans (h2.trans_eq (mul_comm _ _))
  have hvS : ∀ x : Q', (x : E) ∈ S' → v x ≤ 0 :=
    fun x hx => div_nonpos_of_nonpos_of_nonneg (hfS _ (hgen x hx)) hKr.le
  have hvm (x y : Q') : v (midpointOn g' hQ' x y) ≤
      (v x + v y)/2 + ε/K := by
    dsimp only [v]
    rw [hmid]
    have h := div_le_div_of_nonneg_right (hfmid (F x) (F y)) hKr.le
    convert h using 1
    dsimp [v]
    ring
  obtain ⟨z',rfl⟩ := hF z
  have h := (div_le_iff₀ hKr).mp (hC (ε/K) (div_pos hε hKr) v hv hvS hvm z')
  convert h using 1
  field_simp [hKr.ne']

/-- Subtracting the attained generator maximum gives precisely the
maximum inequality used in the manuscript. -/
theorem linearMaximum_iff_extrema {A : E × E → E} {p : E}
    {g : ShortExponential A p} {Q S : Set E} {hQ : ChordClosed g Q}
    (hcompact : IsCompact Q)
    (hS : IsCompact {x : Q | (x : E) ∈ S}) (hne : {x : Q | (x : E) ∈ S}.Nonempty) :
    HasLinearMaximum g hQ S ↔
      ∃ C : ℝ, ∀ ε > 0, ∀ f : Q → ℝ, LipschitzWith 1 f →
        (∀ x y, f (midpointOn g hQ x y) ≤ (f x + f y)/2 + ε) →
        ∃ a ∈ {x : Q | (x : E) ∈ S}, ∃ b : Q,
          IsMaxOn f {x : Q | (x : E) ∈ S} a ∧ IsMaxOn f univ b ∧ f b ≤ f a+C*ε := by
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨C,fun ε hε f hf hm => ?_⟩
    obtain ⟨a,ha,ham⟩ := hS.exists_isMaxOn hne hf.continuous.continuousOn
    letI : CompactSpace Q := isCompact_iff_compactSpace.mp hcompact
    obtain ⟨b,_,hbm⟩ := isCompact_univ.exists_isMaxOn ⟨a,mem_univ _⟩ hf.continuous.continuousOn
    let F := fun x => f x - f a
    have hF : LipschitzWith 1 F := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      change dist (f x-f a) (f y-f a) ≤ _
      simpa only [Real.dist_eq,sub_sub_sub_cancel_right] using hf.dist_le_mul x y
    have hFn (x : Q) (hx : (x : E) ∈ S) : F x ≤ 0 :=
      sub_nonpos.mpr (ham hx)
    have hFm (x y : Q) : F (midpointOn g hQ x y) ≤ (F x+F y)/2+ε := by
      dsimp [F]
      linarith [hm x y]
    have h := hC ε hε F hF hFn hFm b
    exact ⟨a,ha,b,ham,hbm,by dsimp [F] at h; linarith⟩
  · rintro ⟨C,hC⟩
    refine ⟨C,fun ε hε f hf hfn hfm z => ?_⟩
    obtain ⟨a,ha,b,_,hb,h⟩ := hC ε hε f hf hfm
    have hz := isMaxOn_univ_iff.mp hb z
    linarith [hfn a ha]

variable [FiniteDimensional ℝ E] [ProperSpace E]

/-- All sufficiently small anchored triples satisfy the maximum bound
in the indicated original chart. -/
def LocalMaximum {Γ : Symbols E} {p : E}
    (g : ShortExponential (christoffelAcceleration Γ) p) : Prop :=
  ∀ᶠ ab : E × E in 𝓝 (p,p),
    let S : Set E := {p,ab.1,ab.2}
    ∃ hQ : ChordClosed g (closure (shortHull g S)), HasLinearMaximum g hQ S

/-- The maximum bound in the original coordinates forces projective Weyl
vanishing at the marked point. -/
theorem weyl_zero_of_localMaximum {Γ : Symbols E} {p : E}
    (g : ShortExponential (christoffelAcceleration Γ) p)
    (hd : 2 < Module.finrank ℝ E)
    (hΓ : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ Γ x)
    (hs : ∀ᶠ x in 𝓝 p, ∀ a b, Γ x a b = Γ x b a)
    (hm : LocalMaximum g) : weyl (curvature Γ p) = 0 := by
  obtain ⟨_,q,Λ,hq₀,hqp,_,hq,hi,hI,hconn,hΛ,hzero,hsym,hrad⟩ :=
    CurvedNormalChart.exists_normal_affine_coordinates hΓ hs
  obtain ⟨g₀⟩ := exists_christoffel_shortExponential (hΛ.of_le (by decide))
  have hΓ₁ : ContDiffAt ℝ 1 Γ p := hΓ.self_of_nhds.of_le (by simp)
  have haff : ∀ᶠ x in 𝓝 (0:E), ConnectionLaw Γ Λ q x := by
    filter_upwards [q.open_source.mem_nhds hq₀] with x hx
    exact connection_law_of_pullback q hx ((hq x hx).differentiableAt (by decide))
      ((hi _ (q.map_source hx)).differentiableAt (by decide)) (hconn x hx)
  have hnear := eventually_segment_coordinate_change g₀ g hqp
    ((hq 0 hq₀).of_le (by decide)) (hqp.symm ▸ hΓ₁) haff
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp hnear
  obtain ⟨L,V,hV,hLip⟩ :=
    ((hi p (hqp ▸ q.map_source hq₀)).of_le (show (1 : WithTop ℕ∞) ≤ 4 by decide)).exists_lipschitzOnWith
  let N := (A ∩ B) ∩ (q.source ∩ q ⁻¹' V)
  have hN : N ∈ 𝓝 (0:E) := inter_mem (inter_mem hA hB)
    (inter_mem (q.open_source.mem_nhds hq₀)
      (hI.continuousAt.tendsto (hqp.symm ▸ hV)))
  have hnormal (a b : E) : ∀ᶠ r : ℝ in 𝓝[>] 0,
      let S := radialGenerators r a b
      ∃ hQ : ChordClosed g₀ (closure (shortHull g₀ S)), HasLinearMaximum g₀ hQ S := by
    have hc (v : E) : ContinuousAt (fun r : ℝ => q (r • v)) 0 := by
      have hv : ContinuousAt (fun r : ℝ => r • v) 0 := by fun_prop
      have hqv : ContinuousAt (q : E → E) ((fun r : ℝ => r • v) 0) := by
        simpa using hI.continuousAt
      exact hqv.comp (f := fun r : ℝ => r • v) hv
    have ht : Tendsto (fun r : ℝ => (q (r • a),q (r • b))) (𝓝 0) (𝓝 (p,p)) := by
      simpa [hqp] using ((hc a).prodMk (hc b)).tendsto
    filter_upwards [(ht.eventually hm).filter_mono nhdsWithin_le_nhds,
      eventually_radial_affine_hulls g₀ g₀ (hΛ.of_le (by decide)) a b hN] with r hm' hr
    let G := radialGenerators r a b
    let G' : Set E := {p,q (r • a),q (r • b)}
    let H := shortHull g₀ G
    let H' := shortHull g G'
    let Q := closure H
    let Q' := closure H'
    obtain ⟨hDN,_,hGD,htrap,_⟩ := hr
    obtain ⟨hQ',hm'⟩ := hm'
    have hclosed := compact_closed_shortHull (ContinuousLinearEquiv.refl ℝ E) g₀ hGD
      (fun ab ha hb => ⟨(htrap ab ha hb).1,fun t ht => ((htrap ab ha hb).2.2 t ht).1⟩)
    have hQN : Q ⊆ N := hclosed.1.trans hDN
    have hQ : ChordClosed g₀ Q := by
      intro x hx y hy
      exact ⟨(hclosed.2.2 (x,y) hx hy).1, (hclosed.2.2 (x,y) hx hy).2⟩
    have hGim : q '' G = G' := by
      simp only [G,G',radialGenerators,Set.image_insert_eq,Set.image_singleton,hqp]
    have himage : q '' H = H' := by
      have he := shortHull_image_of_segment_map (q : E → E) g₀ g G (by
        intro x hx y hy
        have hx' := hQN (subset_closure hx)
        have hy' := hQN (subset_closure hy)
        have hh := hAB (show (x,y) ∈ A ×ˢ B from ⟨hx'.1.1,hy'.1.2⟩)
        exact ⟨hh.1,hh.2.1,fun t ht => (hh.2.2 ht).symm⟩)
      simpa only [hGim] using he
    have hQim : q '' Q = Q' := by
      change q '' closure H = closure H'
      rw [← himage]
      exact image_closure_of_isCompact hclosed.2.1
        (q.continuousOn.mono fun _ hx => (hQN hx).2.1)
    have hin (x : Q') : q.symm x ∈ Q := by
      have hx : (x : E) ∈ q '' Q := hQim.symm ▸ x.property
      obtain ⟨y,hy,he⟩ := hx
      rw [← he,q.left_inv (hQN hy).2.1]
      exact hy
    let F : Q' → Q := fun x => ⟨q.symm x,hin x⟩
    have hF : Function.Surjective F := by
      intro x
      refine ⟨⟨q x,hQim ▸ mem_image_of_mem q x.property⟩,Subtype.ext ?_⟩
      exact q.left_inv (hQN x.property).2.1
    have hTarget (x : Q') : (x : E) ∈ q.target := by
      have hx : (x : E) ∈ q '' Q := hQim.symm ▸ x.property
      obtain ⟨y,hy,he⟩ := hx
      exact he ▸ q.map_source (hQN hy).2.1
    have hFV (x : Q') : (x : E) ∈ V := by
      have h := (hQN (hin x)).2.2
      change q (q.symm x) ∈ V at h
      rwa [q.right_inv (hTarget x)] at h
    have hFL : LipschitzWith (max L 1) F := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      exact ((hLip.dist_le_mul _ (hFV x) _ (hFV y))).trans
        (mul_le_mul_of_nonneg_right (show (L:ℝ) ≤ ↑(max L 1 : ℝ≥0) from
          NNReal.coe_le_coe.mpr (le_max_left _ _)) dist_nonneg)
    have hgen (x : Q') (hx : (x : E) ∈ G') : (F x : E) ∈ G := by
      obtain ⟨y,hy,he⟩ := hGim.symm ▸ hx
      change q.symm x ∈ G
      rw [← he,q.left_inv (hQN (subset_closure (subset_shortHull _ _ hy))).2.1]
      exact hy
    have hmid (x y : Q') : F (midpointOn g hQ' x y) = midpointOn g₀ hQ (F x) (F y) := by
      have hh := hAB (show (q.symm x,q.symm y) ∈ A ×ˢ B from
        ⟨(hQN (hin x)).1.1,(hQN (hin y)).1.2⟩)
      apply Subtype.ext
      change q.symm (g.segment (x,y) (1/2)) = g₀.segment (q.symm x,q.symm y) (1/2)
      have he := hh.2.2 (show (1/2 : ℝ) ∈ Icc 0 1 by norm_num)
      change q (g₀.segment (q.symm x,q.symm y) (1/2)) =
        g.segment (q (q.symm x),q (q.symm y)) (1/2) at he
      rw [q.right_inv (hTarget x), q.right_inv (hTarget y)] at he
      rw [← he,q.left_inv]
      exact (hQN ((hQ _ (hin x) _ (hin y)).2 _ (by norm_num))).2.1
    exact ⟨hQ,linearMaximum_of_surjective_midpoint_map F hF
      (zero_lt_one.trans_le (le_max_right _ _)) hFL hgen hmid hm'⟩
  have hnorm := weyl_zero_of_normal_maximum g₀ hd hΛ hzero hsym hrad hnormal
  have hΓp := hΓ₁.differentiableAt (by decide)
  apply (weyl_zero_iff_preserves_planes hd hΓp hs).2
  exact preserves_planes_at_normal_center q hq₀ hqp hq hi hI hΓp
    (hΛ.differentiableAt (by decide)) hconn
    ((weyl_zero_iff_preserves_planes hd (hΛ.differentiableAt (by decide)) hsym).1 hnorm)

omit [FiniteDimensional ℝ E] [ProperSpace E] in
/-- A smooth straight-path chart gives the bound with coefficient four
in the original affine parameter, for all small anchored triples. -/
theorem eventually_maximum_four_of_straightens {Γ : Symbols E} {p : E}
    (g : ShortExponential (christoffelAcceleration Γ) p)
    (hΓ : ContDiffAt ℝ 1 Γ p) (h : StraightensShortChords g) :
    ∀ᶠ ab : E × E in 𝓝 (p,p),
      let S : Set E := {p,ab.1,ab.2}
      let Q := closure (shortHull g S)
      ∃ hQ : ChordClosed g Q, ∀ ε > 0, ∀ f : Q → ℝ,
        Continuous f → (∀ x : Q, (x : E) ∈ S → f x ≤ 0) →
        (∀ x y, f (midpointOn g hQ x y) ≤ (f x + f y) / 2 + ε) →
        ∀ z : Q, f z ≤ 4 * ε := by
  obtain ⟨q,hp,hq,_,_,htrace⟩ := h
  have hquad : ∀ x v : E, ∀ k : ℝ,
      christoffelAcceleration Γ (x,k • v) = k^2 • christoffelAcceleration Γ (x,v) := by
    intro x v k
    simp only [christoffelAcceleration,map_smul,ContinuousLinearMap.smul_apply,
      smul_smul,← smul_neg,pow_two]
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp
    (htrace.and (eventually_chord_halves g hquad (christoffel_locallyLipschitz hΓ)))
  have h0 : (0:E) ∈ q.target := hq ▸ q.map_source hp
  have hp' : q.symm 0 = p := by rw [← hq,q.left_inv hp]
  have hqinv := q.continuousOn_symm.continuousAt (q.open_target.mem_nhds h0)
  let V₀ := q.target ∩ q.symm ⁻¹' (A ∩ B)
  have hV₀ : V₀ ∈ 𝓝 (0:E) := inter_mem (q.open_target.mem_nhds h0)
    (hqinv.tendsto (show A ∩ B ∈ 𝓝 (q.symm 0) by rw [hp']; exact inter_mem hA hB))
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp hV₀
  let V := ball (0:E) δ
  have hV : V ⊆ q.target := fun x hx => (hδsub hx).1
  have hcoords : ∀ x ∈ V, q.symm x ∈ A ∩ B := fun _ hx => (hδsub hx).2
  let U := q.source ∩ q ⁻¹' V
  have hU : U ∈ 𝓝 p := inter_mem (q.open_source.mem_nhds hp)
    ((q.continuousOn.continuousAt (q.open_source.mem_nhds hp)).tendsto
      (show V ∈ 𝓝 (q p) by rw [hq]; exact ball_mem_nhds 0 hδ))
  have hline (x : E) (hx : x ∈ V) (y : E) (hy : y ∈ V) :
      (q.symm x,q.symm y) ∈ g.segmentDomain ∧
      g.segment (q.symm x,q.symm y) '' Icc (0 : ℝ) 1 = q.symm '' segment ℝ x y := by
    obtain ⟨⟨hd,ht,hl⟩,_⟩ := hAB (show (q.symm x,q.symm y) ∈ A ×ˢ B from
      ⟨(hcoords x hx).1,(hcoords y hy).2⟩)
    refine ⟨hd,?_⟩
    rw [q.right_inv (hV hx),q.right_inv (hV hy)] at hl
    rw [← hl,image_image]
    exact (image_congr (fun t ht' => q.left_inv (ht t ht'))).symm
  have hhalf (x : E) (hx : x ∈ V) (y : E) (hy : y ∈ V) :=
    (hAB (show (q.symm x,q.symm y) ∈ A ×ˢ B from ⟨(hcoords x hx).1,(hcoords y hy).2⟩)).2
  filter_upwards [prod_mem_nhds hU hU] with ab hab
  let G : Set E := {q p,q ab.1,q ab.2}
  let S : Set E := {p,ab.1,ab.2}
  let D := convexHull ℝ G
  let Q := closure (shortHull g S)
  have hpV : q p ∈ V := (mem_of_mem_nhds hU).2
  have haV : q ab.1 ∈ V := hab.1.2
  have hbV : q ab.2 ∈ V := hab.2.2
  have hG : G ⊆ V := insert_subset_iff.mpr ⟨hpV,
    insert_subset_iff.mpr ⟨haV,singleton_subset_iff.mpr hbV⟩⟩
  have hS : q.symm '' G = S := by
    simp only [G,S,Set.image_insert_eq,Set.image_singleton,q.left_inv hp,
      q.left_inv hab.1.1,q.left_inv hab.2.1]
  have hF := q.continuousOn_symm.mono hV
  have he : shortHull g S = q.symm '' D := by
    rw [← hS]
    exact shortHull_eq_image_convexHull g (convex_ball _ _) hG hline
  have hc : IsCompact (shortHull g S) := by
    rw [← hS]
    exact compact_hull_in_straight_chart g (convex_ball _ _) hG
      (((finite_singleton _).insert _).insert _) hF hline
  have hQim : Q = q.symm '' D := hc.isClosed.closure_eq.trans he
  have hQ : ChordClosed g Q := by
    rw [hQim]
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have hDV := convexHull_min hG (convex_ball _ _)
    obtain ⟨hdom,hseg⟩ := hline x (hDV hx) y (hDV hy)
    refine ⟨hdom,fun t ht => ?_⟩
    have hm := image_mono (f := (q.symm : E → E)) ((convex_convexHull ℝ G).segment_subset hx hy)
    rw [← hseg] at hm
    exact hm (mem_image_of_mem _ ht)
  refine ⟨hQ,?_⟩
  intro ε hε f hf hfS hfmid z
  classical
  let F (x : E) := if hx : x ∈ Q then f ⟨x,hx⟩ else 0
  have hcont : ContinuousOn F Q := by
    rw [continuousOn_iff_continuous_restrict]
    convert hf using 1
    ext x
    simp [F, x.property]
  have hmid (x : E) (hx : x ∈ Q) (y : E) (hy : y ∈ Q) :
      F (AffineMidpointExpansion.midpoint g x y) ≤ (F x + F y)/2 + ε := by
    have ht : AffineMidpointExpansion.midpoint g x y ∈ Q :=
      (midpointOn g hQ ⟨x,hx⟩ ⟨y,hy⟩).property
    simpa [F,hx,hy,ht,midpointOn] using hfmid ⟨x,hx⟩ ⟨y,hy⟩
  have hf0 (x : E) (hx : x ∈ S) : F x ≤ 0 := by
    have hxQ : x ∈ Q := subset_closure (subset_shortHull g S hx)
    simpa [F,hxQ] using hfS ⟨x,hxQ⟩ hx
  have hOvershoot := straight_triangle_overshoot g (convex_ball _ _) hF hline hhalf
    hpV haV hbV hε.le (f := F) (C := 0)
  dsimp only at hOvershoot
  change ContinuousOn F (closure (shortHull g (q.symm '' G))) → _ at hOvershoot
  rw [hS] at hOvershoot
  have hres := hOvershoot hcont hmid
    (hf0 _ (by simp [S,q.left_inv hp]))
    (hf0 _ (by simp [S,q.left_inv hab.1.1]))
    (hf0 _ (by simp [S,q.left_inv hab.2.1])) z z.property
  simpa [F,z.property] using hres

/-- The local property transfers between any two smooth affine charts. -/
theorem atlas_maximum_implies_weyl_zero {ι M : Type*} [TopologicalSpace M]
    (A : SmoothAffineAtlas ι E M) (hd : 2 < Module.finrank ℝ E)
    (h : ∀ p : M, ∃ i, p ∈ (A.chart i).source ∧
      ∃ g : ShortExponential (christoffelAcceleration (A.symbols i)) (A.chart i p),
        LocalMaximum g) :
    ∀ i x, x ∈ (A.chart i).target → weyl (curvature (A.symbols i) x) = 0 := by
  intro i x hx
  let p := (A.chart i).symm x
  obtain ⟨j,hj,g,hg⟩ := h p
  let q := (A.chart i).symm.trans (A.chart j)
  have hsrc : x ∈ q.source := ⟨hx,hj⟩
  have hqt : q x ∈ (A.chart j).target := (A.chart j).map_source hj
  have hqd := A.smooth i j x hx hj
  have hqinv : ContDiffAt ℝ ∞ q.symm (q x) := by
    have htarget : (A.chart j).symm (q x) ∈ (A.chart i).source := by
      rw [show q x = A.chart j p from rfl,(A.chart j).left_inv hj]
      exact (A.chart i).map_target hx
    exact A.smooth j i (q x) hqt htarget
  have hleft : q.symm ∘ q =ᶠ[𝓝 x] id :=
    eventually_of_mem (q.open_source.mem_nhds hsrc) fun y hy => q.left_inv hy
  let J := fderiv ℝ (q : E → E) x
  have hder : (fderiv ℝ (q.symm : E → E) (q x)).comp J = ContinuousLinearMap.id ℝ E :=
    (((hqinv.differentiableAt (by simp)).hasFDerivAt.comp x
      ((hqd.differentiableAt (by simp)).hasFDerivAt)).congr_of_eventuallyEq hleft.symm).unique
      (hasFDerivAt_id x)
  have hinj : Function.Injective J := by
    intro u v huv
    have he := congrArg (fderiv ℝ (q.symm : E → E) (q x)) huv
    exact (congrArg (fun L : E →L[ℝ] E => L u) hder).symm.trans
      (he.trans (congrArg (fun L : E →L[ℝ] E => L v) hder))
  have hjn := (A.chart j).open_target.mem_nhds hqt
  have hw := weyl_zero_of_localMaximum g hd
    (eventually_of_mem hjn (A.regular j)) (eventually_of_mem hjn (A.torsion_free j)) hg
  have hpj := (weyl_zero_iff_preserves_planes hd
    ((A.regular j _ hqt).differentiableAt (by simp))
    (eventually_of_mem hjn (A.torsion_free j))).1 hw
  have hin := (A.chart i).open_target.mem_nhds hx
  apply (weyl_zero_iff_preserves_planes hd ((A.regular i x hx).differentiableAt (by simp))
    (eventually_of_mem hin (A.torsion_free i))).2
  have hconn : ∀ᶠ y in 𝓝 x, ConnectionLaw (A.symbols j) (A.symbols i) q y := by
    filter_upwards [q.open_source.mem_nhds hsrc] with y hy
    exact A.overlap i j y hy.1 hy.2
  intro a b
  obtain ⟨α,β,he⟩ := Submodule.mem_span_pair.mp (hpj (J a) (J b))
  refine Submodule.mem_span_pair.mpr ⟨α,β,hinj ?_⟩
  rw [map_add,map_smul,map_smul,he]
  exact (CubicHullCurvatureOverlap.riemann_coordinate_change
    (hqd.of_le (by decide)) ((A.regular i x hx).differentiableAt (by simp))
    ((A.regular j _ hqt).differentiableAt (by simp)) hconn a b b)

/-- On a smooth torsion-free affine atlas in dimension at least three,
the local anchored maximum principle is equivalent to straight charts. -/
theorem atlas_localMaximum_iff_projectively_flat {ι M : Type*} [TopologicalSpace M]
    (A : SmoothAffineAtlas ι E M) (hd : 2 < Module.finrank ℝ E) :
    (∀ p : M, ∃ i, p ∈ (A.chart i).source ∧
      ∃ g : ShortExponential (christoffelAcceleration (A.symbols i)) (A.chart i p),
        LocalMaximum g) ↔
    (∀ p : M, ∃ i, p ∈ (A.chart i).source ∧
      ∃ g : ShortExponential (christoffelAcceleration (A.symbols i)) (A.chart i p),
        StraightensShortChords g) := by
  constructor
  · intro h p
    obtain ⟨i,hi⟩ := A.covers p
    have hx := (A.chart i).map_source hi
    obtain ⟨g⟩ := exists_christoffel_shortExponential ((A.regular i _ hx).of_le (by decide))
    exact ⟨i,hi,g,ProjectiveTractor.exists_smooth_straight_chart_of_weyl_zero g
      (A.chart i).open_target hx hd (A.regular i) (A.torsion_free i)
      (atlas_maximum_implies_weyl_zero A hd h i)⟩
  · intro h p
    obtain ⟨i,hi,g,hg⟩ := h p
    refine ⟨i,hi,g,?_⟩
    filter_upwards [eventually_maximum_four_of_straightens g
      ((A.regular i _ ((A.chart i).map_source hi)).of_le (by decide)) hg] with ab hab
    obtain ⟨hQ,h4⟩ := hab
    exact ⟨hQ,4,fun ε hε f hf => h4 ε hε f hf.continuous⟩

end

end KKM.AffineMidpointPaper

#print axioms KKM.AffineMidpointPaper.linearMaximum_of_surjective_midpoint_map
#print axioms KKM.AffineMidpointPaper.weyl_zero_of_localMaximum
#print axioms KKM.AffineMidpointPaper.eventually_maximum_four_of_straightens
#print axioms KKM.AffineMidpointPaper.atlas_localMaximum_iff_projectively_flat

#print axioms KKM.AffineMidpointPaper.linearMaximum_iff_extrema
