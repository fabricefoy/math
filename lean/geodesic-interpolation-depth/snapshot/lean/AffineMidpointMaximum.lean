import AffineCubicHull
import AffineProjectiveRigidity
import FiniteTreeMaximum
import Mathlib.Analysis.Convex.Join

/-! Apply the finite-tree principle to actual affine midpoint hulls. -/

open Filter Metric Set
open scoped Topology unitInterval NNReal

namespace KKM.AffineMidpointMaximum

open ShortGeodesicChart HullInterpolation AffineHullTrapping HullStageDescent
open CubicHullHeightLimit CubicHullTheorem CoordinateCurvature CovariantJacobi AffineSubchord
open scoped InnerProductSpace
open AffineMidpointExpansion FiniteTreeMaximum
open AffineProjectiveRigidity

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

local notation "J" => Icc (0 : ℝ) 1

/-- The selected short segments stay in this set, including at their endpoints. -/
def ChordClosed {A : E × E → E} {p : E} (g : ShortExponential A p) (Q : Set E) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, (x,y) ∈ g.segmentDomain ∧ ∀ t ∈ J, g.segment (x,y) t ∈ Q

def midpointOn {A : E × E → E} {p : E} (g : ShortExponential A p) {Q : Set E}
    (hQ : ChordClosed g Q) (x y : Q) : Q :=
  ⟨midpoint g x y, (hQ _ x.property _ y.property).2 _ (by norm_num)⟩

theorem continuous_midpointOn {A : E × E → E} {p : E} (g : ShortExponential A p)
    {Q : Set E} (hQ : ChordClosed g Q) :
    Continuous (fun z : Q × Q => midpointOn g hQ z.1 z.2) := by
  let m (z : Q × Q) : (E × E) × ℝ := ((z.1, z.2), 1 / 2)
  have hm : Continuous m :=
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).prodMk continuous_const
  apply Continuous.subtype_mk
  exact g.segment_continuous.comp_continuous hm
    (fun z => ⟨(hQ _ z.1.property _ z.2.property).1, by norm_num⟩)

/-- The geometric input only asks about open chords of the compact closure. -/
theorem trapped_midpoint_violation {A : E × E → E} {p : E} (g : ShortExponential A p)
    {Q S : Set E} (hcomp : IsCompact Q) (hQ : ChordClosed g Q)
    (hS : IsClosed S) (hne : S.Nonempty) (hSQ : S ⊆ Q) (q : Q) (hq : q.val ∉ S)
    (hext : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ∀ t ∈ Ioo (0 : ℝ) 1, g.segment (x,y) t ≠ q.val)
    (C : ℝ) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ, ∃ f : Q → ℝ,
      LipschitzWith 1 f ∧ (∀ x : Q, x.val ∈ S → f x = 0) ∧
      (∀ x y, f (midpointOn g hQ x y) ≤ (f x + f y) / 2 + ε) ∧ C * ε < f q := by
  letI : CompactSpace Q := isCompact_iff_compactSpace.mp hcomp
  let S' : Set Q := Subtype.val ⁻¹' S
  have hne' : S'.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨⟨x, hSQ hx⟩, hx⟩
  have he : MidpointExtreme (midpointOn g hQ) q := by
    intro x y h
    have hv : midpoint g x.val y.val = q.val := congrArg Subtype.val h
    have hxy : x.val = y.val := by
      by_contra hne
      exact hext _ x.property _ y.property hne _ (by norm_num) hv
    have hx : x.val = q.val := by
      change g.segment (x.val, y.val) (1 / 2) = q.val at hv
      rw [← hxy, g.segment_constant (hQ _ x.property _ x.property).1 (by norm_num)] at hv
      exact hv
    exact ⟨Subtype.ext hx, Subtype.ext (hxy.symm.trans hx)⟩
  exact exists_midpoint_violation (continuous_midpointOn g hQ)
    (hS.preimage continuous_subtype_val) hne' hq he C

variable [FiniteDimensional ℝ E] [ProperSpace E]

/-- Each sufficiently small radial triangle detected by the cubic test
violates every linear midpoint-error bound on its actual hull closure. -/
theorem eventually_cubic_midpoint_violation
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (hSym : ∀ᶠ X in 𝓝 (0 : E), ∀ V W, Γ X V W = Γ X W V)
    (hRad : ∀ᶠ X in 𝓝 (0 : E), Γ X X X = 0)
    (a b : E) (ha : a ≠ 0) (hb : ∀ k : ℝ, b ≠ k • a)
    (height : E →L[ℝ] ℝ) (hha : height a = 0) (hhb : height b = 0)
    (hcurv : height (riemann Γ 0 a b a) ≠ 0 ∨ height (riemann Γ 0 a b b) ≠ 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let S := radialGenerators r a b
      let H := shortHull g S
      let Q := closure H
      ∃ (hQ : ChordClosed g Q) (q : Q), q.val ∉ H ∧ ∀ C : ℝ,
        ∃ δ > 0, ∀ ε ∈ Ioo 0 δ, ∃ f : Q → ℝ,
          LipschitzWith 1 f ∧ (∀ x : Q, x.val ∈ S → f x = 0) ∧
          (∀ x y, f (midpointOn g hQ x y) ≤ (f x + f y) / 2 + ε) ∧ C * ε < f q := by
  have hc := AffineCubicHull.eventually_affine_hull_nonclosed g g hΓ hzero hSym hRad
    a b ha hb height hha hhb hcurv (N := univ) univ_mem
  have ht := AffineCubicHull.eventually_radial_affine_hulls g g (hΓ.of_le (by norm_num))
    a b (N := univ) univ_mem
  filter_upwards [hc, ht] with r hr ht
  let S := radialGenerators r a b
  let B := closedBall (0 : E) (r * (‖a‖ + ‖b‖ + 1))
  let H := shortHull g S
  let Q := closure H
  obtain ⟨_, _, hSB, hB, hf⟩ := ht
  obtain ⟨_, _, _, q, hq⟩ := hr
  have he : hull (neighborhoodInterp g univ) S = H := (hf univ (subset_univ B)).1
  have hcontact := hq univ univ (subset_univ B) (subset_univ B)
  dsimp only at hcontact
  rw [he] at hcontact
  obtain ⟨_, hcomp, _, hqQ, hqH, hext⟩ := hcontact
  have hclosed := compact_hulls_under_shrinking (ContinuousLinearEquiv.refl ℝ E) hB
    (subset_univ B) (subset_univ B) hSB
  dsimp only at hclosed
  rw [he] at hclosed
  have hQ : ChordClosed g Q := by
    intro x hx y hy
    obtain ⟨hdom, _, hseg⟩ := hclosed.2.2.2 (x,y) hx hy
    exact ⟨hdom, fun t ht => (hseg t ht).1⟩
  have hSH : S ⊆ H := subset_shortHull g S
  have hS : IsClosed S := by
    change IsClosed ({0, r • a, r • b} : Set E)
    exact (((finite_singleton (r • b)).insert (r • a)).insert 0).isClosed
  have hne : S.Nonempty := ⟨0, by simp [S, radialGenerators]⟩
  exact ⟨hQ, ⟨q,hqQ⟩, hqH, fun C =>
    trapped_midpoint_violation g hcomp hQ hS hne (hSH.trans subset_closure)
      ⟨q,hqQ⟩ (fun h => hqH (hSH h))
      (fun x hx y hy hn t ht => (hext (x,y) hx hy hn t ht).1) C⟩

/-- The maximum bound after subtracting the maximum at the generators. -/
def HasLinearMaximum {A : E × E → E} {p : E} (g : ShortExponential A p)
    {Q : Set E} (hQ : ChordClosed g Q) (S : Set E) : Prop :=
  ∃ C : ℝ, ∀ ε > 0, ∀ f : Q → ℝ,
    LipschitzWith 1 f → (∀ x : Q, x.val ∈ S → f x ≤ 0) →
    (∀ x y, f (midpointOn g hQ x y) ≤ (f x + f y) / 2 + ε) →
    ∀ z : Q, f z ≤ C * ε

/-- An eventually linear maximum principle on every radial triangle forces
pointwise projective Weyl vanishing in the normal chart. -/
theorem weyl_zero_of_normal_maximum {Γ : Symbols E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hd : 2 < Module.finrank ℝ E) (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (hs : ∀ᶠ x in 𝓝 (0 : E), ∀ a b, Γ x a b = Γ x b a)
    (hrad : ∀ᶠ x in 𝓝 (0 : E), Γ x x x = 0)
    (hM : ∀ a b : E, ∀ᶠ r : ℝ in 𝓝[>] 0,
      let S := radialGenerators r a b
      let Q := closure (shortHull g S)
      ∃ hQ : ChordClosed g Q, HasLinearMaximum g hQ S) :
    weyl (curvature Γ 0) = 0 := by
  classical
  apply (weyl_zero_iff_preserves_planes hd (hΓ.differentiableAt (by norm_num)) hs).2
  intro a b
  by_cases ha : a = 0
  · simp [ha, riemann]
  by_cases hb : ∃ k : ℝ, b = k • a
  · obtain ⟨k, rfl⟩ := hb
    simp [riemann_smul_middle, riemann_same]
  have hsep (k : ℝ) : b ≠ k • a := fun h => hb ⟨k,h⟩
  let c := generatorCoordinates a b (0 : E →L[ℝ] ℝ)
  obtain ⟨_,_,_,_,hna,hnb,hplane⟩ := generatorCoordinates_spec a b 0 ha hsep
  change c.normal a = 0 at hna
  change c.normal b = 0 at hnb
  change ∀ x, x - c.normal x = c.x x • a + c.y x • b at hplane
  let z := riemann Γ 0 a b b
  have hz : c.normal z = 0 := by
    by_contra hne
    let height := (innerSL ℝ (c.normal z)).comp c.normal
    have hheight : height z ≠ 0 := by
      simpa only [height, ContinuousLinearMap.comp_apply, innerSL_apply, real_inner_self_eq_norm_sq]
        using pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    have hbad := eventually_cubic_midpoint_violation g hΓ hzero hs hrad a b ha hsep
      height (by simp [height,hna]) (by simp [height,hnb]) (Or.inr hheight)
    obtain ⟨r, ⟨hQ, C, hC⟩, ⟨hQ', q, _, hq⟩⟩ := ((hM a b).and hbad).exists
    obtain ⟨δ, hδ, hf⟩ := hq C
    obtain ⟨f, hlip, hfS, hmid, hgt⟩ := hf (δ / 2) ⟨by positivity, by linarith⟩
    exact (not_lt_of_ge (hC _ (by positivity) f hlip (fun x hx => (hfS x hx).le) hmid q)) hgt
  change z ∈ Submodule.span ℝ ({a,b} : Set E)
  exact Submodule.mem_span_pair.mpr ⟨c.x z, c.y z, by simpa [hz] using (hplane z).symm⟩

omit [FiniteDimensional ℝ E] [ProperSpace E] in
/-- Points on either half of a short chord are midpoints of subchords
with one of the original endpoints. -/
theorem eventually_chord_halves {A : E × E → E} {p : E} (g : ShortExponential A p)
    (hquad : ∀ x v : E, ∀ k : ℝ, A (x, k • v) = k ^ 2 • A (x, v))
    (hL : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 (p, (0 : E)), LipschitzOnWith K (spray A) U) :
    ∀ᶠ ab in 𝓝 (p,p), ∀ t ∈ J, ∃ s ∈ J,
      g.segment ab t = midpoint g ab.1 (g.segment ab s) ∨
      g.segment ab t = midpoint g (g.segment ab s) ab.2 := by
  have hrest := g.endpointChart.left_inv g.endpointChart_rest_mem
  rw [g.endpointChart_apply, g.endpoint_at_rest] at hrest
  have hi : Tendsto g.endpointChart.symm (𝓝 (p,p)) (𝓝 (p,(0 : E))) := by
    have hc := (g.endpointChart.continuousOn_symm _ g.endpointChart_base_mem).continuousAt
      (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)
    exact hrest ▸ hc.tendsto
  filter_upwards [g.segmentDomain_open.mem_nhds g.segmentDomain_base,
    hi.eventually (short_geodesic_affine_subsegments g hquad hL)] with ab hab hsub
  have hmid : (1 / 2 : ℝ) ∈ J := by norm_num
  have hm (u v : ℝ) (hu : u ∈ J) (hv : v ∈ J) :
      midpoint g (g.segment ab u) (g.segment ab v) =
        g.segment ab (u + (v - u) * (1 / 2)) := by
    have h := congrArg (fun z : E × E => z.1) ((hsub.2 u hu v hv).2 hmid)
    exact h
  intro t ht
  by_cases ht' : t ≤ 1 / 2
  · have hs : 2*t ∈ J := ⟨by linarith [ht.1], by linarith⟩
    have he := hm 0 (2*t) (by norm_num) hs
    rw [g.segment_zero hab, show 0 + (2*t - 0) * (1/2) = t by ring] at he
    exact ⟨_, hs, Or.inl he.symm⟩
  · have hs : 2*t-1 ∈ J := ⟨by linarith, by linarith [ht.2]⟩
    have he := hm (2*t-1) 1 hs (by norm_num)
    rw [g.segment_one hab, show (2*t-1) + (1-(2*t-1)) * (1/2) = t by ring] at he
    exact ⟨_, hs, Or.inr he.symm⟩

omit [FiniteDimensional ℝ E] [ProperSpace E] in
/-- Two actual chords in a straight-path triangle give the constant four. -/
theorem straight_triangle_overshoot {A : E × E → E} {p : E}
    (g : ShortExponential A p) {F : E → E} {V : Set E}
    (hV : Convex ℝ V) (hF : ContinuousOn F V)
    (htrace : ∀ x ∈ V, ∀ y ∈ V, (F x,F y) ∈ g.segmentDomain ∧
      g.segment (F x,F y) '' J = F '' segment ℝ x y)
    (hhalf : ∀ x ∈ V, ∀ y ∈ V, ∀ t ∈ J, ∃ s ∈ J,
      g.segment (F x,F y) t = midpoint g (F x) (g.segment (F x,F y) s) ∨
      g.segment (F x,F y) t = midpoint g (g.segment (F x,F y) s) (F y))
    {a b c : E} (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    {f : E → ℝ} {C ε : ℝ} (hε : 0 ≤ ε) :
    let H := shortHull g (F '' ({a,b,c} : Set E))
    let Q := closure H
    ContinuousOn f Q →
    (∀ x ∈ Q, ∀ y ∈ Q, f (midpoint g x y) ≤ (f x + f y) / 2 + ε) →
    f (F a) ≤ C → f (F b) ≤ C → f (F c) ≤ C →
    ∀ z ∈ Q, f z ≤ C + 4 * ε := by
  dsimp only
  let G : Set E := {a,b,c}
  let D := convexHull ℝ G
  let H := shortHull g (F '' G)
  let Q := closure H
  intro hf hmid hua hub huc z hz
  change z ∈ Q at hz
  have hG : G ⊆ V := by
    intro v hv
    rcases (show v = a ∨ v = b ∨ v = c by simpa [G] using hv) with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hDV : D ⊆ V := convexHull_min hG hV
  have hfin : G.Finite := ((finite_singleton c).insert b).insert a
  have he : H = F '' D := shortHull_eq_image_convexHull g hV hG htrace
  have hcomp := compact_hull_in_straight_chart g hV hG hfin hF htrace
  have hQ : Q = F '' D := hcomp.isClosed.closure_eq.trans he
  have hmem {v : E} (hv : v ∈ D) : F v ∈ Q := by
    rw [hQ]
    exact mem_image_of_mem F hv
  have hvertex : G ⊆ D := subset_convexHull ℝ G
  have haD : a ∈ D := hvertex (by simp [G])
  have hbD : b ∈ D := hvertex (by simp [G])
  have hcD : c ∈ D := hvertex (by simp [G])
  have hchord {u v : E} (hu : u ∈ D) (hv : v ∈ D) {w : E} (hw : w ∈ segment ℝ u v)
      {B : ℝ} (huB : f (F u) ≤ B) (hvB : f (F v) ≤ B) : f (F w) ≤ B + 2*ε := by
    let L := g.segment (F u,F v) '' J
    have hL : L = F '' segment ℝ u v := (htrace u (hDV hu) v (hDV hv)).2
    have hLQ : L ⊆ Q := by
      rw [hL, hQ]
      exact image_mono ((convex_convexHull ℝ G).segment_subset hu hv)
    have hLV : IsCompact L := by
      apply isCompact_Icc.image_of_continuousOn
      exact g.segment_continuous.comp
        (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ht => ⟨(htrace u (hDV hu) v (hDV hv)).1, ht⟩)
    have hwL : F w ∈ L := hL.symm ▸ mem_image_of_mem F hw
    refine chord_overshoot (M := midpoint g) hLV (hf.mono hLQ) huB hvB hwL ?_ ?_
    · rintro _ ⟨t,ht,rfl⟩
      obtain ⟨s,hs,he⟩ := hhalf u (hDV hu) v (hDV hv) t ht
      exact ⟨_, mem_image_of_mem _ hs, he⟩
    · intro w hw
      exact ⟨hmid _ (hmem hu) w (hLQ hw), hmid w (hLQ hw) _ (hmem hv)⟩
  obtain ⟨w, hw, rfl⟩ := hQ ▸ hz
  have hfan : D = convexJoin ℝ {a} (segment ℝ b c) := by
    change convexHull ℝ (insert a {b,c}) = _
    rw [convexHull_insert (insert_nonempty _ _), convexHull_pair]
  rw [hfan] at hw
  obtain ⟨_,hu,u,hu',hwu⟩ := mem_convexJoin.mp hw
  rw [mem_singleton_iff.mp hu] at hwu
  have huD := (convex_convexHull ℝ G).segment_subset hbD hcD hu'
  have hfU : f (F u) ≤ C + 2*ε := hchord hbD hcD hu' hub huc
  have h := hchord haD huD hwu (show f (F a) ≤ C + 2*ε by linarith) hfU
  linarith

end

end KKM.AffineMidpointMaximum

#print axioms KKM.AffineMidpointMaximum.eventually_cubic_midpoint_violation
#print axioms KKM.AffineMidpointMaximum.weyl_zero_of_normal_maximum
#print axioms KKM.AffineMidpointMaximum.straight_triangle_overshoot
