import SprayContent3
import SprayProjectiveReparametrization
import ProjectiveStraightChart

open Filter Set Metric
open scoped Topology ContDiff NNReal unitInterval

namespace KKM.SprayContent3

open ShortGeodesicChart SprayProjectiveReparametrization HullInterpolation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A local segment-preserving chart transports each finite stage in a
forward-invariant comparison set. -/
theorem shortStage_image_on {A : E × E → E} {B : F × F → F} {p : E} {q : F}
    {g : ShortExponential A p} {g' : ShortExponential B q} (f : E → F) {N G : Set E}
    (hG : G ⊆ N)
    (h : ∀ x ∈ N, ∀ y ∈ N, (x,y) ∈ g.segmentDomain ∧ (f x,f y) ∈ g'.segmentDomain ∧
      ∀ t ∈ Icc (0 : ℝ) 1, g.segment (x,y) t ∈ N ∧
        f (g.segment (x,y) t) = g'.segment (f x,f y) t) :
    ∀ n, shortStage g G n ⊆ N ∧ f '' shortStage g G n = shortStage g' (f '' G) n := by
  classical
  let J (x y : E) (t : I) := if (x,y) ∈ g.segmentDomain then g.segment (x,y) t else x
  let J' (x y : F) (t : I) := if (x,y) ∈ g'.segmentDomain then g'.segment (x,y) t else x
  change ∀ n, HullStageDescent.stage J G n ⊆ N ∧
    f '' HullStageDescent.stage J G n = HullStageDescent.stage J' (f '' G) n
  intro n
  induction n with
  | zero => exact ⟨hG,rfl⟩
  | succ n ih =>
    obtain ⟨hN,he⟩ := ih
    have hJ (x y : E) (hx : x ∈ N) (hy : y ∈ N) (t : I) :
        J x y t ∈ N ∧ f (J x y t) = J' (f x) (f y) t := by
      obtain ⟨h₁,h₂,ht⟩ := h x hx y hy
      simpa only [J,J',if_pos h₁,if_pos h₂] using ht t t.2
    constructor
    · rintro _ (hw | ⟨x,hx,y,hy,t,rfl⟩)
      · exact hN hw
      · exact (hJ x y (hN hx) (hN hy) t).1
    · ext z
      constructor
      · rintro ⟨w,hw,rfl⟩
        rcases hw with hw | ⟨x,hx,y,hy,t,rfl⟩
        · exact Or.inl (he ▸ mem_image_of_mem f hw)
        · exact Or.inr ⟨f x,he ▸ mem_image_of_mem f hx,f y,he ▸ mem_image_of_mem f hy,
            t,(hJ x y (hN hx) (hN hy) t).2.symm⟩
      · rintro (hz | ⟨x,hx,y,hy,t,rfl⟩)
        · obtain ⟨w,hw,rfl⟩ := he.symm ▸ hz
          exact ⟨w,Or.inl hw,rfl⟩
        · obtain ⟨a,ha,rfl⟩ := he.symm ▸ hx
          obtain ⟨b,hb,rfl⟩ := he.symm ▸ hy
          exact ⟨J a b t,Or.inr ⟨a,ha,b,hb,t,rfl⟩,(hJ a b (hN ha) (hN hb) t).2⟩

omit [NormedSpace ℝ E] [CompleteSpace E] [NormedSpace ℝ F] [CompleteSpace F] in
/-- Zero content pulls back through an inverse which is Lipschitz on the
transported set. -/
theorem content_zero_of_image {f : E → F} {f' : F → E} {S : Set E}
    {K : ℝ≥0} (hK : 0 < K) (hinv : LeftInvOn f' f S)
    (hL : LipschitzOnWith K f' (f '' S)) (h : content (f '' S) = 0) :
    content S = 0 := by
  have hm := content_image_le hK hL
  have he : f' '' (f '' S) = S := by
    rw [Set.image_image]
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [Function.comp_apply,hinv hy] using hy
    · intro hx
      exact ⟨x,hx,hinv hx⟩
  rw [he,h,mul_zero] at hm
  exact le_antisymm hm bot_le

set_option maxHeartbeats 400000 in
/-- A straightening chart with Lipschitz inverse makes all the stages of
each triangle in the convex patch have zero content. -/
theorem shortStage_zero_on_straight_patch {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {A : E × E → E} {p : E}
    (g : ShortExponential A p) {f : H → E} {V : Set H} {K : ℝ≥0}
    (hV : Convex ℝ V) (hK : 0 < K) (hL : LipschitzOnWith K f V)
    (htrace : ∀ x ∈ V, ∀ y ∈ V, (f x,f y) ∈ g.segmentDomain ∧
      g.segment (f x,f y) '' Icc 0 (1 : ℝ) = f '' segment ℝ x y)
    {x y z : H} (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V) (n : ℕ) :
    content (shortStage g ({f x,f y,f z} : Set E) n) = 0 := by
  let G : Set H := {x,y,z}
  have hG : G ⊆ V := by
    rintro _ (rfl | rfl | h)
    · exact hx
    · exact hy
    · obtain rfl : _ = z := h
      exact hz
  have hH := AffineProjectiveRigidity.shortHull_eq_image_convexHull g hV hG htrace
  have hsub : shortStage g ({f x,f y,f z} : Set E) n ⊆
      f '' convexHull ℝ G := by
    rw [← hH, show f '' G = ({f x,f y,f z} : Set E) by
      simp only [G,Set.image_insert_eq,Set.image_singleton]]
    exact subset_iUnion _ n
  have hzero := content_image_le hK (hL.mono (convexHull_min hG hV))
  rw [convex_triangle_content_zero x y z, mul_zero] at hzero
  exact le_antisymm ((content_mono hsub).trans hzero) bot_le

/-- In any smooth straight-path chart, every sufficiently small anchored
triple has zero content at every short-segment stage. -/
theorem eventually_zero_of_straight_chart {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : E × E → E} {p : E} (g : ShortExponential A p)
    (q : PartialHomeomorph E H) (hpS : p ∈ q.source) (hqp : q p = 0)
    (hD : ContDiffAt ℝ 1 q.symm (0 : H))
    (htrace : ∀ᶠ ab : E × E in 𝓝 (p,p), ab ∈ g.segmentDomain ∧
      (∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ q.source) ∧
      (fun t => q (g.segment ab t)) '' Icc 0 (1 : ℝ) = segment ℝ (q ab.1) (q ab.2)) :
    ∀ᶠ ab : E × E in 𝓝 (p,p), ∀ n, content (shortStage g {p,ab.1,ab.2} n) = 0 := by
  have h0 : 0 ∈ q.target := hqp ▸ q.map_source hpS
  have h0p : q.symm 0 = p := hqp ▸ q.left_inv hpS
  obtain ⟨K,T,hT,hK⟩ := hD.exists_lipschitzOnWith
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp htrace
  have hqin : Tendsto q.symm (𝓝 (0 : H)) (𝓝 p) := by
    simpa only [h0p] using (q.continuousAt_symm h0).tendsto
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (q.open_target.mem_nhds h0) (inter_mem hT
      (hqin.eventually (inter_mem hU hV))))
  let D := ball (0 : H) r
  have htr (x : H) (hx : x ∈ D) (y : H) (hy : y ∈ D) :=
    hUV (show (q.symm x,q.symm y) ∈ U ×ˢ V from ⟨(hball hx).2.2.1,(hball hy).2.2.2⟩)
  have htrace' (x : H) (hx : x ∈ D) (y : H) (hy : y ∈ D) :
      (q.symm x,q.symm y) ∈ g.segmentDomain ∧
      g.segment (q.symm x,q.symm y) '' Icc 0 (1 : ℝ) = q.symm '' segment ℝ x y := by
    have h := htr x hx y hy
    refine ⟨h.1,?_⟩
    have he := congrArg (fun S : Set H => q.symm '' S) h.2.2
    simp only [Set.image_image, q.right_inv (hball hx).1, q.right_inv (hball hy).1] at he
    exact (Set.image_congr (fun t ht => q.left_inv (h.2.1 t ht))).symm.trans he
  have hqD : ∀ᶠ x in 𝓝 p, q x ∈ D :=
    (q.continuousAt hpS).tendsto.eventually (by rw [hqp]; exact ball_mem_nhds _ hr)
  filter_upwards [prod_mem_nhds (inter_mem (q.open_source.mem_nhds hpS) hqD)
      (inter_mem (q.open_source.mem_nhds hpS) hqD)] with ab hab n
  have hL : LipschitzOnWith (K+1) q.symm D := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact (hK.dist_le_mul x (hball hx).2.1 y (hball hy).2.1).trans (by push_cast; gcongr; linarith)
  have he := shortStage_zero_on_straight_patch g (convex_ball _ _) (by positivity) hL htrace'
    (mem_ball_self hr) hab.1.2 hab.2.2 n
  simpa only [h0p,q.left_inv hab.1.1,q.left_inv hab.2.1] using he

open AffineProjectiveRigidity ProjectiveTractor CovariantJacobi in
/-- An affine connection with zero projective Weyl curvature has zero-content
short stages in every sufficiently small anchored triple. -/
theorem eventually_zero_of_weyl_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [FiniteDimensional ℝ H] {Γ : Symbols H} {p : H} {W : Set H}
    (g : ShortExponential (christoffelAcceleration Γ) p)
    (hW : IsOpen W) (hp : p ∈ W) (hd : 2 < Module.finrank ℝ H)
    (hΓ : ∀ x ∈ W, ContDiffAt ℝ ∞ Γ x)
    (hs : ∀ x ∈ W, ∀ a b, Γ x a b = Γ x b a)
    (hzero : ∀ x ∈ W, weyl (curvature Γ x) = 0) :
    ∀ᶠ ab : H × H in 𝓝 (p,p), ∀ n, content (shortStage g {p,ab.1,ab.2} n) = 0 := by
  obtain ⟨q,hpS,hqp,_,hsym,htrace⟩ := exists_smooth_straight_chart_of_weyl_zero g hW hp hd hΓ hs hzero
  exact eventually_zero_of_straight_chart g q hpS hqp (hsym.self_of_nhds.of_le (by simp)) htrace

/-- A single-fan description, as supplied by local drop completeness, gives
compactness of the actual ordinary hull of the triple. -/
theorem compact_shortHull_of_single_fan {A : E × E → E} {p a b : E}
    (g : ShortExponential A p) (hab : (a,b) ∈ g.segmentDomain)
    (hdom : ∀ x ∈ g.segment (a,b) '' Icc 0 (1 : ℝ), (p,x) ∈ g.segmentDomain)
    (hfan : shortHull g ({p,a,b} : Set E) =
      (fun z : E × ℝ => g.segment (p,z.1) z.2) ''
        ((g.segment (a,b) '' Icc 0 (1 : ℝ)) ×ˢ Icc 0 (1 : ℝ))) :
    IsCompact (shortHull g ({p,a,b} : Set E)) := by
  have hbase : ContinuousOn (g.segment (a,b)) (Icc 0 (1 : ℝ)) :=
    g.segment_continuous.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ ht => ⟨hab,ht⟩)
  have htop : ContinuousOn (fun z : E × ℝ => g.segment (p,z.1) z.2)
      ((g.segment (a,b) '' Icc 0 (1 : ℝ)) ×ˢ Icc 0 (1 : ℝ)) :=
    g.segment_continuous.comp
      ((continuousOn_const.prodMk continuousOn_fst).prodMk continuousOn_snd)
      (fun x hx => ⟨hdom _ hx.1,hx.2⟩)
  rw [hfan]
  exact ((isCompact_Icc.image_of_continuousOn hbase).prod isCompact_Icc).image_of_continuousOn htop

#print axioms shortStage_image_on
#print axioms content_zero_of_image
#print axioms eventually_zero_of_weyl_zero
#print axioms compact_shortHull_of_single_fan

end KKM.SprayContent3
