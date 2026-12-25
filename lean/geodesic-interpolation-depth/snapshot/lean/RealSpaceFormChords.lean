import RealSpaceFormChart
import EinsteinRepeatedAmbientHull
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! In real projective coordinates a minimizing chord has the entire
straight segment as its trace. -/

open Filter Metric Set
open scoped Topology InnerProductSpace

namespace KKM.RealSpaceFormChart

open NormalChartLength ManifoldLength

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem derivative_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (h : ∀ t ∈ times, HasDerivWithinAt f 0 times t)
    {t : ℝ} (ht : t ∈ times) : f t = f 0 := by
  have hb := norm_image_sub_le_of_norm_deriv_le_segment' h
    (fun _ _ => (show ‖(0 : F)‖ ≤ 0 by simp)) t ht
  exact sub_eq_zero.mp (by simpa using hb)

private theorem zero_time : (0 : ℝ) ∈ times := ⟨le_rfl,zero_le_one⟩
private theorem one_time : (1 : ℝ) ∈ times := ⟨zero_le_one,le_rfl⟩

/-- The projective density divides the coordinate velocity to a constant.
The density is positive, so the affine chord traverses the whole segment. -/
theorem affine_image_eq_segment {k : ℝ} {a b : E} {U : Set E} (γ : ChartCurve U a b)
    (hpos : U ⊆ domain k) (hγ : IsAffine (model k) γ) :
    γ.pos '' times = segment ℝ a b := by
  let D (t : ℝ) := density k (γ.pos t)
  have hd (t : ℝ) (ht : t ∈ times) : 0 < D t := hpos (γ.mem ht)
  have hD (t : ℝ) (ht : t ∈ times) : HasDerivWithinAt D
      (2*k*⟪γ.pos t,γ.vel t⟫_ℝ) times t := by
    have h := (density_deriv k (γ.pos t)).comp_hasDerivWithinAt t (γ.deriv t ht)
    simpa only [ContinuousLinearMap.smul_apply,innerSL_apply,smul_eq_mul] using h
  let v := (D 0)⁻¹ • γ.vel 0
  have hv (t : ℝ) (ht : t ∈ times) : γ.vel t = D t • v := by
    have hf (s : ℝ) (hs : s ∈ times) :
        HasDerivWithinAt (fun u => (D u)⁻¹ • γ.vel u) 0 times s := by
      have hi := (hasDerivAt_inv (hd s hs).ne').comp_hasDerivWithinAt s (hD s hs)
      have hh := hi.smul (hγ s hs)
      change HasDerivWithinAt _ _ times s at hh
      have hzero :
          (-(D s ^ 2)⁻¹ * (2*k*⟪γ.pos s,γ.vel s⟫_ℝ)) • γ.vel s +
            (D s)⁻¹ • (-(model k).Γ (γ.pos s) (γ.vel s) (γ.vel s)) = 0 := by
        rw [Γ_apply]
        change _ + (D s)⁻¹ • (-((-(k * (D s)⁻¹)) • _)) = 0
        rw [← inv_pow]
        module
      rw [add_comm] at hzero
      simpa only [Function.comp_apply,hzero] using hh
    have he := congrArg (fun u : E => D t • u) (derivative_zero hf ht)
    simpa only [smul_smul,mul_inv_cancel₀ (hd t ht).ne',one_smul,v] using he
  by_cases hv0 : v = 0
  · have he (t : ℝ) (ht : t ∈ times) : γ.pos t = a := by
      have hh (s : ℝ) (hs : s ∈ times) : HasDerivWithinAt γ.pos 0 times s := by
        simpa only [hv s hs,hv0,smul_zero] using γ.deriv s hs
      exact (derivative_zero hh ht).trans γ.start
    have hab : b = a := γ.finish.symm.trans (he 1 one_time)
    subst b
    rw [segment_same]
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact mem_singleton_iff.mpr (he t ht)
    · intro hx
      exact ⟨0,zero_time,γ.start.trans (mem_singleton_iff.mp hx).symm⟩
  let L : E →L[ℝ] ℝ := (⟪v,v⟫_ℝ)⁻¹ • innerSL ℝ v
  have hL : L v = 1 := by
    simp only [L,ContinuousLinearMap.smul_apply,smul_eq_mul,innerSL_apply]
    exact inv_mul_cancel₀ (real_inner_self_pos.mpr hv0).ne'
  let f (t : ℝ) := L (γ.pos t - a)
  have hf (t : ℝ) (ht : t ∈ times) : HasDerivWithinAt f (D t) times t := by
    have h := L.hasFDerivAt.comp_hasDerivWithinAt t ((γ.deriv t ht).sub_const a)
    simpa only [hv t ht,map_smul,hL,smul_eq_mul,mul_one] using h
  have hf0 : f 0 = 0 := by simp [f,γ.start]
  have he (t : ℝ) (ht : t ∈ times) : γ.pos t = a + f t • v := by
    have hz (s : ℝ) (hs : s ∈ times) :
        HasDerivWithinAt (fun t => γ.pos t - f t • v) 0 times s := by
      simpa only [hv s hs, sub_self] using (γ.deriv s hs).sub ((hf s hs).smul_const v)
    have hh := derivative_zero hz ht
    simp only [γ.start,hf0,zero_smul,sub_zero] at hh
    exact sub_eq_iff_eq_add.mp hh
  have h_b : b = a + f 1 • v := γ.finish.symm.trans (he 1 one_time)
  have hfc : ContinuousOn f times := fun t ht => (hf t ht).continuousWithinAt
  have hmono : StrictMonoOn f times := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) hfc
    intro t ht
    have htm : times ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp ht
    have h := ((hf t (interior_subset ht)).hasDerivAt htm).deriv
    rw [h]
    exact hd t (interior_subset ht)
  have hf1 : 0 < f 1 := hf0 ▸ hmono zero_time one_time zero_lt_one
  have hline (s : ℝ) :
      AffineMap.lineMap a b s = a + (s * f 1) • v := by
    rw [h_b]
    simp only [AffineMap.lineMap_apply_module,smul_add,smul_smul]
    module
  rw [segment_eq_image_lineMap]
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    have hl := hmono.monotoneOn zero_time ht ht.1
    have hu := hmono.monotoneOn ht one_time ht.2
    refine ⟨f t / f 1, ⟨div_nonneg (hf0 ▸ hl) hf1.le,(div_le_one hf1).mpr hu⟩, ?_⟩
    rw [hline,div_mul_cancel₀ _ hf1.ne',he t ht]
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨t,ht,hte⟩ := intermediate_value_Icc zero_le_one hfc
      (show s * f 1 ∈ Icc (f 0) (f 1) from
        ⟨hf0.symm ▸ mul_nonneg hs.1 hf1.le, mul_le_of_le_one_left hf1.le hs.2⟩)
    exact ⟨t,ht,by rw [he t ht,hline,hte]⟩

end KKM.RealSpaceFormChart

namespace KKM.RealSpaceFormChart

open NormalChartLength ManifoldLength EinsteinRepeatedAmbientHull ShortGeodesicChart

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M]

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
private theorem hull_eq_image_convexHull (A : MetricAtlas ι E M) {f : E → M} {V : Set E}
    (hV : Convex ℝ V) {G : Set E} (hG : G ⊆ V)
    (htrace : ∀ x ∈ V, ∀ y ∈ V,
      (∃ D : AffineChord A (f x) (f y), D.Minimizing) ∧
      ∀ D : AffineChord A (f x) (f y), D.Minimizing →
        D.pos '' times = f '' segment ℝ x y) :
    hull A (f '' G) = f '' convexHull ℝ G := by
  have hC : convexHull ℝ G ⊆ V := convexHull_min hG hV
  have hsub (n : ℕ) : stage A (f '' G) n ⊆ f '' convexHull ℝ G := by
    induction n with
    | zero => exact image_mono (subset_convexHull ℝ G)
    | succ n ih =>
      rintro z (hz | ⟨_,hx,_,hy,D,hD,t,ht,rfl⟩)
      · exact ih hz
      · obtain ⟨x,hxC,rfl⟩ := ih hx
        obtain ⟨y,hyC,rfl⟩ := ih hy
        have hh : D.pos t ∈ f '' segment ℝ x y :=
          (htrace x (hC hxC) y (hC hyC)).2 D hD ▸ mem_image_of_mem D.pos ht
        exact image_mono ((convex_convexHull ℝ G).segment_subset hxC hyC) hh
  apply Subset.antisymm
  · exact iUnion_subset hsub
  have hm : Monotone (stage A (f '' G)) :=
    monotone_nat_of_le_succ fun _ => subset_union_left
  have hv : Convex ℝ (V ∩ f ⁻¹' hull A (f '' G)) := by
    apply convex_iff_segment_subset.mpr
    intro x hx y hy z hz
    refine ⟨hV.segment_subset hx.1 hy.1 hz,?_⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx.2
    obtain ⟨m,hm'⟩ := mem_iUnion.mp hy.2
    obtain ⟨D,hD⟩ := (htrace x hx.1 y hy.1).1
    have he : f z ∈ D.pos '' times :=
      ((htrace x hx.1 y hy.1).2 D hD).symm ▸ mem_image_of_mem f hz
    obtain ⟨t,ht,hzt⟩ := he
    apply mem_iUnion.mpr
    exact ⟨max n m + 1,Or.inr ⟨f x,hm (le_max_left _ _) hn,
      f y,hm (le_max_right _ _) hm',D,hD,t,ht,hzt⟩⟩
  have hbase : G ⊆ V ∩ f ⁻¹' hull A (f '' G) := fun x hx =>
    ⟨hG hx,mem_iUnion.mpr ⟨0,mem_image_of_mem f hx⟩⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (convexHull_min hbase hv hx).2

/-- In a real projective metric chart, one neighborhood works for all
three-point hulls. The competitors defining the hull are ambient. -/
theorem local_compact_hulls_in_projective_chart (A : MetricAtlas ι E M) (i : ι)
    (p : M) (hp : p ∈ (A.chart i).source) (hcenter : A.chart i p = 0)
    (k : ℝ) (hsub : (A.metric i).domain ⊆ domain k)
    (hΓ : (A.metric i).Γ = (model k).Γ) (hmetric : (A.metric i).g = (model k).g) :
    ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, IsCompact (hull A ({a,b,c} : Set M)) := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  have hx : 0 ∈ (A.chart i).target := hcenter ▸ (A.chart i).map_source hp
  have hreg : ContDiffAt ℝ 2 (A.metric i).Γ (0 : E) := by
    rw [hΓ]
    exact (Γ_smooth k (zero_mem k)).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨g⟩ := exists_christoffel_shortExponential (hreg.of_le (by decide))
  have hi (u : E) : (A.metric i).g 0 u u = ‖u‖^2 := by
    rw [hmetric,g_zero,real_inner_self_eq_norm_sq]
  have hpair := eventually_ambient_chords (A := A) g hreg hx hi
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hpair
  let V := ball (0 : E) r
  have hV : V ⊆ (A.chart i).target := by
    intro x hx'
    exact (hball (show (x,(0 : E)) ∈ ball _ r by
      rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_self]
      exact ⟨hx',hr⟩)).1
  let f := (A.chart i).symm
  have htrace (a : E) (ha : a ∈ V) (b : E) (hb : b ∈ V) :
      (∃ D : AffineChord A (f a) (f b), D.Minimizing) ∧
        ∀ D : AffineChord A (f a) (f b), D.Minimizing →
          D.pos '' times = f '' segment ℝ a b := by
    obtain ⟨_,_,C,hC,_,⟨J,hJ,hCJ⟩,_,hCr⟩ := hball (show (a,b) ∈ ball _ r by
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨ha,hb⟩)
    refine ⟨⟨C,hC⟩,fun D hD => ?_⟩
    have hJa : IsAffine (model k) J := by
      intro t ht
      have hh := hJ.2 t ht
      rwa [hΓ] at hh
    have hseg := affine_image_eq_segment J hsub hJa
    calc
      _ = (f ∘ J.pos) '' times := image_congr ((hCr D hD).trans hCJ)
      _ = f '' (J.pos '' times) := by rw [image_image]; rfl
      _ = _ := congrArg (fun S => f '' S) hseg
  let U := (A.chart i).source ∩ (A.chart i) ⁻¹' V
  have hU : U ∈ 𝓝 p := by
    have hs := (A.chart i).open_source.mem_nhds hp
    have ht : ∀ᶠ q in 𝓝 p, A.chart i q ∈ V :=
      (((A.chart i).continuousOn p hp).continuousAt hs).tendsto.eventually
        (hcenter.symm ▸ ball_mem_nhds _ hr)
    exact inter_mem hs ht
  refine ⟨U,hU,fun a ha b hb c hc => ?_⟩
  let G : Set E := {A.chart i a,A.chart i b,A.chart i c}
  have hG : G ⊆ V := by
    intro x hx'
    simp only [G,mem_insert_iff,mem_singleton_iff] at hx'
    rcases hx' with rfl | rfl | rfl
    all_goals first | exact ha.2 | exact hb.2 | exact hc.2
  have he : f '' G = ({a,b,c} : Set M) := by
    simp only [f,G,image_insert_eq,image_singleton,
      (A.chart i).left_inv ha.1,(A.chart i).left_inv hb.1,(A.chart i).left_inv hc.1]
  rw [← he,hull_eq_image_convexHull A (convex_ball _ _) hG htrace]
  have hGc : G.Finite := by simp [G]
  exact hGc.isCompact_convexHull.image_of_continuousOn
    ((A.chart i).continuousOn_symm.mono ((convexHull_min hG (convex_ball _ _)).trans hV))

end KKM.RealSpaceFormChart
