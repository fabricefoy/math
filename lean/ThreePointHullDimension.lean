import ComplexHyperbolicFanBoundary
import FubiniStudyFanIncidence
import ComplexHullStages
import ComplexHullCharacteristic
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Complex.FiniteDimensional

/-! The dimension obstruction uses a projection of the frontier of a
compact chart image onto a three-dimensional space. -/

open Set Complex
open scoped ComplexConjugate Topology unitInterval

namespace KKM.ComplexHullBoundary

open ENNReal

/-- A fiber through an interior point of a compact set attains its
largest first coordinate at a frontier point. -/
theorem project_interior_subset_project_frontier
    {F : Type*} [NormedAddCommGroup F] {S : Set (ℝ × F)}
    (hc : IsCompact S) :
    Prod.snd '' interior S ⊆ Prod.snd '' frontier S := by
  rintro v ⟨x,hx,rfl⟩
  let P := S ∩ Prod.snd ⁻¹' {x.2}
  have hP : IsCompact P := hc.inter_right (isClosed_singleton.preimage continuous_snd)
  obtain ⟨y,hy,hmax⟩ := hP.exists_isMaxOn ⟨x,interior_subset hx,rfl⟩ continuous_fst.continuousOn
  have hY : y.2 = x.2 := hy.2
  refine ⟨y,⟨subset_closure hy.1,?_⟩,hY⟩
  intro hyI
  obtain ⟨r,hr,hrS⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hyI)
  let z : ℝ × F := (y.1+r/2,y.2)
  have hz : z ∈ Metric.ball y r := by
    change max (dist (y.1+r/2) y.1) (dist y.2 y.2) < r
    rw [max_lt_iff,dist_self,Real.dist_eq,show y.1+r/2-y.1 = r/2 by ring,abs_of_pos (half_pos hr)]
    exact ⟨half_lt_self hr,hr⟩
  have h := hmax (show z ∈ P from ⟨hrS hz,hY⟩)
  change y.1+r/2 ≤ y.1 at h
  linarith

/-- In four real coordinates a compact set with interior has frontier
of Hausdorff dimension at least three. -/
theorem three_le_dimH_frontier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hDim : Module.finrank ℝ E = 4)
    {S : Set E} (hc : IsCompact S) (hi : (interior S).Nonempty) :
    3 ≤ dimH (frontier S) := by
  let F := Fin 3 → ℝ
  let e : E ≃L[ℝ] (ℝ × F) := ContinuousLinearEquiv.ofFinrankEq (by
    rw [hDim,Module.finrank_prod,Module.finrank_self,Module.finrank_fin_fun])
  let T := e '' S
  have hT : IsCompact T := hc.image e.continuous
  have hTi : (interior T).Nonempty := by
    change (interior (e.toHomeomorph '' S)).Nonempty
    rw [← e.toHomeomorph.image_interior]
    exact hi.image e
  have ho : IsOpen (Prod.snd '' interior T) := isOpenMap_snd _ isOpen_interior
  have hd : dimH (Prod.snd '' interior T) = 3 := by
    rw [Real.dimH_of_nonempty_interior (by rw [ho.interior_eq]; exact hTi.image Prod.snd)]
    simp [F,Module.finrank_fin_fun]
  have hL : LipschitzWith 1 (Prod.snd : ℝ × F → F) := LipschitzWith.prod_snd
  have h := (dimH_mono (project_interior_subset_project_frontier hT)).trans
    (hL.dimH_image_le (frontier T))
  change dimH (Prod.snd '' interior T) ≤ dimH (frontier (e.toHomeomorph '' S)) at h
  rw [hd,← e.toHomeomorph.image_frontier] at h
  change 3 ≤ dimH (e '' frontier S) at h
  rw [e.dimH_image] at h
  exact h

/-- A finite family of locally smooth two-parameter maps cannot
cover the frontier of a compact four-dimensional chart region
with nonempty interior. -/
theorem dimH_image_real_square {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {A : Set (ℝ × ℝ)}
    (h : ∀ u ∈ A, ContDiffAt ℝ 1 f u) :
    dimH (f '' A) ≤ 2 := by
  apply le_trans (dimH_image_le_of_locally_lipschitzOn ?_) (dimH_mono (subset_univ A) |>.trans ?_)
  · intro x hx
    obtain ⟨C,U,hU,hLip⟩ := (h x hx).contDiffWithinAt.exists_lipschitzOnWith (convex_univ (𝕜 := ℝ) (E := ℝ × ℝ))
    exact ⟨C,U,nhdsWithin_mono _ (subset_univ _) hU,hLip⟩
  · rw [Real.dimH_univ_eq_finrank,Module.finrank_prod,Module.finrank_self]
    norm_num

/-- Compactness and nonempty interior contradict a two-dimensional
bound for the attained frontier, in any open coordinate chart. -/
theorem not_isClosed_of_chart_fan_dimension
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hDim : Module.finrank ℝ E = 4)
    {U : Set X} (hU : IsOpen U) {V : Set E} (hV : IsOpen V)
    (e : U ≃ₜ V) {H D : Set X} (hHU : closure H ⊆ U)
    (hc : IsCompact (closure H)) (hi : (interior (closure H)).Nonempty)
    (hf : H ∩ frontier (closure H) ⊆ D)
    (hd : dimH ((fun x : U => (e x).1) '' (Subtype.val ⁻¹' D)) ≤ 2) :
    ¬ IsClosed H := by
  intro hclosed
  let g : U → E := fun x => (e x).1
  let S := g '' (Subtype.val ⁻¹' closure H)
  have hEmb := hV.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  have hcS : IsCompact S := by
    apply IsCompact.image _ hEmb.continuous
    apply hU.isOpenEmbedding_subtypeVal.isEmbedding.isCompact_iff.mpr
    rwa [image_preimage_eq_inter_range,Subtype.range_coe,inter_eq_left.mpr hHU]
  have hI : (interior S).Nonempty := by
    obtain ⟨p,hp⟩ := hi
    have hpU : p ∈ U := hHU (interior_subset hp)
    let T : Set U := Subtype.val ⁻¹' interior (closure H)
    have hT : IsOpen T := isOpen_interior.preimage continuous_subtype_val
    have hT' : g '' T ⊆ S := image_mono (preimage_mono interior_subset)
    exact ⟨g ⟨p,hpU⟩,interior_maximal hT' (hEmb.isOpenMap _ hT) ⟨⟨p,hpU⟩,hp,rfl⟩⟩
  have hb : frontier S ⊆ g '' (Subtype.val ⁻¹' D) := by
    intro z hz
    have hzS : z ∈ S := hcS.isClosed.closure_eq ▸ hz.1
    obtain ⟨p,hp,rfl⟩ := hzS
    have hpF : p.1 ∈ frontier (closure H) := by
      refine ⟨subset_closure hp,?_⟩
      intro h
      apply hz.2
      exact interior_maximal (image_mono (preimage_mono interior_subset))
        (hEmb.isOpenMap _ (isOpen_interior.preimage continuous_subtype_val)) ⟨p,h,rfl⟩
    exact ⟨p,hf ⟨hclosed.closure_eq ▸ hp,hpF⟩,rfl⟩
  have h := (three_le_dimH_frontier hDim hcS hI).trans ((dimH_mono hb).trans hd)
  norm_num at h

/-- The ordinary hull is a compact Euclidean triangle whenever an
injective continuous straight-segment representation contains it. -/
theorem affine_triangle_hull_with_fans {X E : Type*} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (interp : X → X → I → X) (f : E → X)
    (a b c : E) (hcont : ContinuousOn f (convexHull ℝ {a,b,c}))
    (hseg : ∀ x ∈ convexHull ℝ ({a,b,c} : Set E), ∀ y ∈ convexHull ℝ ({a,b,c} : Set E),
      Set.range (interp (f x) (f y)) = f '' segment ℝ x y) :
    HullStageDescent.hull interp {f a,f b,f c} = f '' convexHull ℝ {a,b,c} ∧
    IsCompact (HullStageDescent.hull interp {f a,f b,f c}) ∧
      HullStageDescent.hull interp {f a,f b,f c} = fans interp {f a,f b,f c} := by
  let S : Set E := convexHull ℝ {a,b,c}
  let G : Set X := {f a,f b,f c}
  have ha : a ∈ S := subset_convexHull ℝ _ (by simp)
  have hb : b ∈ S := subset_convexHull ℝ _ (by simp)
  have hc : c ∈ S := subset_convexHull ℝ _ (by simp)
  have hsub : G ⊆ f '' S := by
    intro x hx
    rcases (show x = f a ∨ x = f b ∨ x = f c from by simpa [G] using hx) with rfl | rfl | rfl
    · exact mem_image_of_mem f ha
    · exact mem_image_of_mem f hb
    · exact mem_image_of_mem f hc
  have h₁ := HullStageDescent.hull_minimal interp G hsub (by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ t
    apply image_mono ((convex_convexHull ℝ _).segment_subset hx hy)
    rw [← hseg x hx y hy]; exact mem_range_self t)
  have h₂ : f '' S ⊆ fans interp G := by
    rintro _ ⟨x,hx,rfl⟩
    have eq : S = convexJoin ℝ ({a} : Set E) (segment ℝ b c) := by
      rw [← convexHull_pair]
      exact convexHull_insert (by simp)
    rw [eq] at hx
    obtain ⟨u,hu,v,hv,hx⟩ := mem_convexJoin.mp hx
    have hu' : u = a := hu
    subst u
    have hvrep : f v ∈ range (interp (f b) (f c)) := by rw [hseg b hb c hc]; exact mem_image_of_mem f hv
    obtain ⟨s,hs⟩ := hvrep
    have hvS : v ∈ S := (convex_convexHull ℝ _).segment_subset hb hc hv
    have hxrep : f x ∈ range (interp (f a) (f v)) := by rw [hseg a ha v hvS]; exact mem_image_of_mem f hx
    obtain ⟨t,ht⟩ := hxrep
    exact ⟨f a,show f a ∈ G by simp [G],f v,
      Or.inr ⟨f b,show f b ∈ G by simp [G],f c,show f c ∈ G by simp [G],s,hs⟩,t,ht⟩
  have eq : HullStageDescent.hull interp G = f '' S :=
    Subset.antisymm h₁ (fun _ h => mem_iUnion.mpr ⟨2,fans_subset_stage_two interp G (h₂ h)⟩)
  refine ⟨eq,eq ▸ ((show ({a,b,c} : Set E).Finite by simp).isCompact_convexHull.image_of_continuousOn hcont),?_⟩
  exact Subset.antisymm (fun _ hp => h₂ (h₁ hp))
    ((fans_subset_stage_two interp G).trans (subset_iUnion _ 2))

theorem affine_triangle_hull {X E : Type*} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (interp : X → X → I → X) (f : E → X)
    (a b c : E) (hcont : ContinuousOn f (convexHull ℝ {a,b,c}))
    (hseg : ∀ x ∈ convexHull ℝ ({a,b,c} : Set E), ∀ y ∈ convexHull ℝ ({a,b,c} : Set E),
      Set.range (interp (f x) (f y)) = f '' segment ℝ x y) :
    HullStageDescent.hull interp {f a,f b,f c} = f '' convexHull ℝ {a,b,c} ∧
    IsCompact (HullStageDescent.hull interp {f a,f b,f c}) :=
  let h := affine_triangle_hull_with_fans interp f a b c hcont hseg
  ⟨h.1,h.2.1⟩

section RawFans

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A polynomial join of representatives, with the phase of the
second representative included in its coefficient. -/
noncomputable def rawJoin (h : FirstSlotForm V) (sgn : ℂ) (X Y : V) (t : ℝ) : V :=
  ((1-t : ℝ) : ℂ) • X + ((t : ℂ) * (sgn * h X Y)) • Y

/-- Reparametrize any positive aligned edge by the polynomial join.
The two input representatives may carry arbitrary nonzero phases. -/
theorem edgeLift_exists_rawJoin (h : FirstSlotForm V) {sgn : ℂ}
    {X Y X₀ Y₀ W : V} {k l : ℂ} (hk : k ≠ 0) (hl : l ≠ 0)
    (hX : X = k • X₀) (hY : Y = l • Y₀)
    {d : ℝ} (hd : 0 < d) (hXY : sgn * h X₀ Y₀ = (d : ℂ))
    (hW : EdgeLift X₀ Y₀ W) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ c : ℂ, c ≠ 0 ∧ W = c • rawJoin h sgn X Y t := by
  obtain ⟨a,b,ha,hb,hab,j,hj,hW⟩ := hW
  let m := d * normSq l
  have hm : 0 < m := mul_pos hd (normSq_pos.mpr hl)
  let r := a + b/m
  have hr : 0 < r := by
    dsimp only [r]
    rcases ha.eq_or_lt with he | he
    · simpa only [← he,zero_add] using div_pos (by linarith : 0 < b) hm
    · exact add_pos_of_pos_of_nonneg he (div_nonneg hb hm.le)
  let t := (b/m)/r
  have ht₀ : 0 ≤ t := div_nonneg (div_nonneg hb hm.le) hr.le
  have ht₁ : t ≤ 1 := (div_le_one hr).mpr (by dsimp [r]; linarith)
  have hcoef : (sgn * h X Y) • Y = (k * (m : ℂ)) • Y₀ := by
    rw [hX,hY]
    have e₀ : h (k • X₀) Y₀ = k * h X₀ Y₀ := LinearMap.congr_fun (map_smul h k X₀) Y₀
    rw [map_smulₛₗ, e₀, smul_eq_mul, smul_smul]
    congr 1
    have e : sgn * (conj l * (k * h X₀ Y₀)) * l =
        k * ((sgn * h X₀ Y₀) * (l * conj l)) := by ring
    rw [e,hXY,mul_conj,show (m : ℂ) = (d : ℂ) * (normSq l : ℂ) from Complex.ofReal_mul _ _]
  have hta : 1-t = a/r := by
    apply (eq_div_iff hr.ne').mpr
    rw [sub_mul,one_mul,show t*r = b/m from div_mul_cancel₀ _ hr.ne']
    dsimp [r]; ring
  have htb : t*m = b/r := by
    dsimp only [t]
    rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hm.ne']
  have he : rawJoin h sgn X Y t = (k * ((r⁻¹ : ℝ) : ℂ)) • ((a : ℂ) • X₀+(b : ℂ) • Y₀) := by
    rw [rawJoin,← smul_smul (t : ℂ),hcoef,hX,hta]
    simp only [smul_add,smul_smul,Complex.ofReal_div,Complex.ofReal_inv]
    have htb' : (t : ℂ)*(m : ℂ) = (b : ℂ)*(r : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul,← div_eq_mul_inv,← Complex.ofReal_div,htb]
    congr 1
    · congr 1; ring
    · congr 1; rw [show (t : ℂ)*(k*(m : ℂ)) = k*((t : ℂ)*(m : ℂ)) by ring,htb']; ring
  let q := k * ((r⁻¹ : ℝ) : ℂ)
  have hq : q ≠ 0 := mul_ne_zero hk (ofReal_ne_zero.mpr (inv_ne_zero hr.ne'))
  refine ⟨t,⟨ht₀,ht₁⟩,j/q,div_ne_zero hj hq,?_⟩
  rw [he,smul_smul,div_mul_cancel₀ _ hq]
  exact hW

/-- Use the same phase factor as the model edge-lift lemmas. -/
theorem phased_edgeLift_exists_rawJoin (h : FirstSlotForm V) {sgn : ℂ}
    {X Y W : V} {k l : ℂ} (hk : k ≠ 0) (hl : l ≠ 0)
    (hp : sgn * h X Y ≠ 0)
    (hW : EdgeLift X ((sgn * h X Y) • Y) W) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ c : ℂ, c ≠ 0 ∧ W = c • rawJoin h sgn (k • X) (l • Y) t := by
  let p := sgn * h X Y
  apply edgeLift_exists_rawJoin h hk (div_ne_zero hl hp) rfl
    (show l • Y = (l/p) • (p • Y) by rw [smul_smul,div_mul_cancel₀ _ hp])
    (normSq_pos.mpr hp) _ hW
  rw [map_smulₛₗ,smul_eq_mul,show sgn * (conj p * h X Y) = p * conj p by dsimp [p]; ring,mul_conj]

theorem contDiff_rawJoin {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (h : FirstSlotForm V) (sgn : ℂ)
    (hh : ContDiff ℝ 1 (fun z : V × V => h z.1 z.2))
    {X Y : P → V} {t : P → ℝ} (hX : ContDiff ℝ 1 X) (hY : ContDiff ℝ 1 Y)
    (ht : ContDiff ℝ 1 t) :
    ContDiff ℝ 1 (fun u => rawJoin h sgn (X u) (Y u) (t u)) := by
  have ha : ContDiff ℝ 1 (fun x => ((1-t x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.sub ht)
  have hb : ContDiff ℝ 1 (fun x => (t x : ℂ)) := Complex.ofRealCLM.contDiff.comp ht
  have hc : ContDiff ℝ 1 (fun x => h (X x) (Y x)) := hh.comp (hX.prodMk hY)
  have hs : ContDiff ℝ 1 (fun x => sgn * h (X x) (Y x)) := contDiff_const.mul hc
  have hab : ContDiff ℝ 1 (fun u => (t u : ℂ) * (sgn * h (X u) (Y u))) := hb.mul hs
  have hsmooth : ContDiff ℝ 1 (fun p : ℂ × V => p.1 • p.2) :=
    (isBoundedBilinearMap_smul : IsBoundedBilinearMap ℝ (fun p : ℂ × V => p.1 • p.2)).contDiff
  exact (hsmooth.comp (ha.prodMk hX)).add (hsmooth.comp (hab.prodMk hY))

theorem dimH_raw_fan_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (h : FirstSlotForm V) (sgn : ℂ) (hh : ContDiff ℝ 1 (fun z : V × V => h z.1 z.2))
    {d : V → ℂ} {L : V → E} (hd : ContDiff ℝ 1 d) (hL : ContDiff ℝ 1 L)
    (A B C : V) (a : E) :
    let lift := fun z : ℝ × ℝ => rawJoin h sgn A (rawJoin h sgn B C z.1) z.2
    dimH ((fun z => (d (lift z))⁻¹ • L (lift z) - a) '' {z | d (lift z) ≠ 0}) ≤ 2 := by
  intro lift
  have h : ContDiff ℝ 1 lift := contDiff_rawJoin _ _ hh contDiff_const
    (contDiff_rawJoin _ _ hh contDiff_const contDiff_const contDiff_fst) contDiff_snd
  apply dimH_image_real_square
  intro z hz
  have hn : d (lift z) ≠ 0 := hz
  have hi : ContDiffAt ℝ 1 (fun u : ℂ => u⁻¹) (d (lift z)) := contDiffAt_inv ℝ hn
  have hf : ContDiffAt ℝ 1 (d ∘ lift) z := (hd.comp h).contDiffAt
  have hi' : ContDiffAt ℝ 1 (fun x => (d (lift x))⁻¹) z := hi.comp z hf
  have hL' : ContDiffAt ℝ 1 (fun x => L (lift x)) z := (hL.comp h).contDiffAt
  have hs : ContDiff ℝ 1 (fun p : ℂ × E => p.1 • p.2) :=
    (isBoundedBilinearMap_smul : IsBoundedBilinearMap ℝ (fun p : ℂ × E => p.1 • p.2)).contDiff
  exact (hs.contDiffAt.comp z (hi'.prodMk hL')).sub contDiffAt_const

theorem dimH_finite_fans {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (interp : X → X → I → X) (hzero : ∀ a b, interp a b 0 = a)
    {G : Set X} (hG : G.Finite) (f : X → E)
    (h : ∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G,
      dimH (Set.range (fun u : I × I => f (interp a (interp b c u.1) u.2))) ≤ 2) :
    dimH (f '' fans interp G) ≤ 2 := by
  letI : Finite G := hG.to_subtype
  let D : G × G × G → Set E := fun v =>
    Set.range (fun u : I × I => f (interp v.1 (interp v.2.1 v.2.2 u.1) u.2))
  apply (dimH_mono (t := ⋃ v, D v) ?_).trans
  · rw [dimH_iUnion]
    exact iSup_le (fun v => h v.1 v.1.2 v.2.1 v.2.1.2 v.2.2 v.2.2.2)
  · rintro _ ⟨_,⟨a,ha,x,hx,t,rfl⟩,rfl⟩
    rcases hx with hx | ⟨b,hb,c,hc,s,rfl⟩
    · exact mem_iUnion.mpr ⟨⟨⟨a,ha⟩,⟨x,hx⟩,⟨x,hx⟩⟩,⟨⟨0,t⟩,by simp [hzero]⟩⟩
    · exact mem_iUnion.mpr ⟨⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩,⟨⟨s,t⟩,rfl⟩⟩

/-- A model's homogeneous chord formulas give the upper dimension
bound in every affine chart containing the fans. -/
theorem dimH_fans_of_raw_chords {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (interp : X → X → I → X) (hzero : ∀ a b, interp a b 0 = a)
    (h : FirstSlotForm V) (sgn : ℂ) (hh : ContDiff ℝ 1 (fun z : V × V => h z.1 z.2))
    (rep : X → V) (f : X → E) {d : V → ℂ} {L : V → E} (a : E)
    (hd : ContDiff ℝ 1 d) (hL : ContDiff ℝ 1 L)
    (hdsmul : ∀ (k : ℂ) v, d (k • v) = k * d v)
    (hLsmul : ∀ (k : ℂ) v, L (k • v) = k • L v)
    {G S : Set X} (hG : G.Finite) (hGS : G ⊆ S) (hS : HullStageDescent.SegmentClosed interp S)
    (hchart : ∀ x ∈ S, d (rep x) ≠ 0 ∧ f x = (d (rep x))⁻¹ • L (rep x) - a)
    (hjoin : ∀ x ∈ S, ∀ y ∈ S, ∀ t : I, ∀ k l : ℂ, k ≠ 0 → l ≠ 0 →
      ∃ r ∈ Icc (0 : ℝ) 1, ∃ j : ℂ, j ≠ 0 ∧
        rep (interp x y t) = j • rawJoin h sgn (k • rep x) (l • rep y) r) :
    dimH (f '' fans interp G) ≤ 2 := by
  apply dimH_finite_fans interp hzero hG f
  intro x hx y hy z hz
  let lift := fun u : ℝ × ℝ => rawJoin h sgn (rep x) (rawJoin h sgn (rep y) (rep z) u.1) u.2
  apply (dimH_mono (t := (fun u => (d (lift u))⁻¹ • L (lift u) - a) '' {u | d (lift u) ≠ 0}) ?_).trans
    (dimH_raw_fan_image h sgn hh hd hL (rep x) (rep y) (rep z) a)
  rintro _ ⟨⟨s,t⟩,rfl⟩
  let w := interp y z s
  have hw : w ∈ S := hS y (hGS hy) z (hGS hz) s
  obtain ⟨r,_,k,hk,he⟩ := hjoin y (hGS hy) z (hGS hz) s 1 1 one_ne_zero one_ne_zero
  simp only [one_smul] at he
  have he' : k⁻¹ • rep w = rawJoin h sgn (rep y) (rep z) r := by
    rw [show rep w = _ from he,smul_smul,inv_mul_cancel₀ hk,one_smul]
  obtain ⟨q,_,j,hj,hq⟩ := hjoin x (hGS hx) w hw t 1 k⁻¹ one_ne_zero (inv_ne_zero hk)
  rw [one_smul,he'] at hq
  have hq' : rep (interp x w t) = j • lift (r,q) := hq
  obtain ⟨hn,hs⟩ := hchart (interp x w t) (hS x (hGS hx) w hw t)
  rw [hq',hdsmul] at hn
  have hd' : d (lift (r,q)) ≠ 0 := (mul_ne_zero_iff.mp hn).2
  refine ⟨(r,q),hd',?_⟩
  change (d (lift (r,q)))⁻¹ • L (lift (r,q)) - a = f (interp x w t)
  rw [hs,hq',hdsmul,hLsmul,smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ hj,mul_one]

end RawFans

#print axioms three_le_dimH_frontier
#print axioms not_isClosed_of_chart_fan_dimension
#print axioms affine_triangle_hull

/-- Positive rays of two vectors with nonreal mutual pairing cannot meet. -/
theorem ne_of_scaled_pairing_im {V : Type*} [AddCommGroup V] [Module ℂ V]
    (h : FirstSlotForm V) (hself : ∀ w, (h w w).im = 0) {v w : V}
    (him : (h v w).im ≠ 0) {a b : ℝ} (ha : 0 < a)
    (hEq : (a : ℂ) • v = (b : ℂ) • w) : False := by
  have eq := congrArg (fun (u : V) => h u w) hEq
  change h ((a : ℂ) • v) w = h ((b : ℂ) • w) w at eq
  rw [show h ((a : ℂ) • v) w = (a : ℂ) * h v w from
      LinearMap.congr_fun (map_smul h (a : ℂ) v) w,
    show h ((b : ℂ) • w) w = (b : ℂ) * h w w from
      LinearMap.congr_fun (map_smul h (b : ℂ) w) w] at eq
  have hi := congrArg Complex.im eq
  rw [im_ofReal_mul,im_ofReal_mul,hself,mul_zero] at hi
  exact (mul_ne_zero ha.ne' him) hi

/-- An embedded straight segment is covered by every continuous path
in it joining its two endpoints. -/
theorem range_eq_image_segment {X E : Type*} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {x y : E} {f : E → X} {γ : I → X}
    (hf : ContinuousOn f (segment ℝ x y)) (hinj : Set.InjOn f (segment ℝ x y))
    (hγ : Continuous γ) (h₀ : γ 0 = f x) (h₁ : γ 1 = f y)
    (hsub : range γ ⊆ f '' segment ℝ x y) : range γ = f '' segment ℝ x y := by
  apply Subset.antisymm hsub
  by_cases e : x = y
  · subst y
    simpa only [segment_same,image_singleton,singleton_subset_iff,← h₀] using mem_range_self (f := γ) 0
  let S := segment ℝ x y
  have hS : IsCompact S := by
    change IsCompact (segment ℝ x y)
    rw [← convexHull_pair]
    exact (show ({x,y} : Set E).Finite from by simp).isCompact_convexHull
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let g : S → X := fun u => f u
  have hg : Continuous g := continuousOn_iff_continuous_restrict.mp hf
  have hgi : Function.Injective g := fun u v h => Subtype.ext (hinj u.2 v.2 h)
  have hem := (hg.isClosedEmbedding hgi).isEmbedding
  let hem' := hem.toHomeomorph
  have hx : x ∈ S := left_mem_segment ℝ x y
  have hy : y ∈ S := right_mem_segment ℝ x y
  have hr (t : I) : γ t ∈ range g := by
    obtain ⟨u,hu,he⟩ := hsub (mem_range_self t)
    exact ⟨⟨u,hu⟩,he⟩
  let k : I → S := fun t => hem'.symm ⟨γ t,hr t⟩
  have hk : Continuous k := hem'.symm.continuous.comp (hγ.subtype_mk hr)
  have hkg (t : I) : f (k t) = γ t := by
    have he := congrArg Subtype.val (hem'.apply_symm_apply ⟨γ t,hr t⟩)
    simpa only [hem',Topology.IsEmbedding.toHomeomorph_apply_coe,k,g] using he
  have hk₀ : (k 0).1 = x := hinj (k 0).2 hx ((hkg 0).trans h₀)
  have hk₁ : (k 1).1 = y := hinj (k 1).2 hy ((hkg 1).trans h₁)
  let m : I → ℝ := fun t => ‖(k t).1 - x‖ / ‖y-x‖
  have hm : Continuous m := ((continuous_subtype_val.comp hk).sub continuous_const).norm.div_const _
  have hden : 0 < ‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm e))
  have hm₀ : m 0 = 0 := by simp [m,hk₀]
  have hm₁ : m 1 = 1 := by simp [m,hk₁,hden.ne']
  intro z hz
  obtain ⟨w,hw,rfl⟩ := hz
  rw [segment_eq_image'] at hw
  obtain ⟨r,hr,rfl⟩ := hw
  have hrm : r ∈ range m := by
    have hc := isPreconnected_range hm
    have h := (isPreconnected_iff_ordConnected.mp hc).out
      (show 0 ∈ range m from hm₀ ▸ mem_range_self (f := m) 0)
      (show 1 ∈ range m from hm₁ ▸ mem_range_self (f := m) 1)
    exact h hr
  obtain ⟨t,ht⟩ := hrm
  have hw := (k t).2
  change (k t).1 ∈ segment ℝ x y at hw
  rw [segment_eq_image'] at hw
  obtain ⟨u,hu,hut⟩ := hw
  have eq : m t = u := by
    dsimp only [m]
    rw [← hut,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hu.1,
      mul_div_cancel_right₀ _ hden.ne']
  rw [ht] at eq
  exact ⟨t,by rw [eq,hut,hkg]⟩

/-- A real signed Hermitian form which is positive on every pair
of generators stays positive on their convex hull. -/
theorem signed_pairing_on_convexHull {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (h : FirstSlotForm V) (sgn : ℂ) {G : Set V}
    (hG : ∀ x ∈ G, ∀ y ∈ G, (sgn * h x y).im = 0 ∧ 0 < (sgn * h x y).re)
    {x y : V} (hx : x ∈ convexHull ℝ G) (hy : y ∈ convexHull ℝ G) :
    (sgn * h x y).im = 0 ∧ 0 < (sgn * h x y).re := by
  let P := fun x y : V => (sgn * h x y).im = 0 ∧ 0 < (sgn * h x y).re
  have step {u v : ℂ} (hu : u.im = 0 ∧ 0 < u.re) (hv : v.im = 0 ∧ 0 < v.re)
      {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
      ((a : ℂ)*u+(b : ℂ)*v).im = 0 ∧ 0 < ((a : ℂ)*u+(b : ℂ)*v).re := by
    rw [add_im,add_re,im_ofReal_mul,im_ofReal_mul,re_ofReal_mul,re_ofReal_mul,hu.1,hv.1]
    constructor
    · simp
    · rcases ha.eq_or_lt with he | he
      · rw [← he,zero_mul,zero_add]; exact mul_pos (by linarith) hv.2
      · exact add_pos_of_pos_of_nonneg (mul_pos he hu.2) (mul_nonneg hb hv.2.le)
  have left (y : V) : Convex ℝ {x | P x y} := by
    intro u hu v hv a b ha hb hab
    change P (a • u+b • v) y
    change P ((a : ℂ) • u+(b : ℂ) • v) y
    have eq (a : ℝ) (u : V) : h ((a : ℂ) • u) y = (a : ℂ)*h u y :=
      LinearMap.congr_fun (map_smul h (a : ℂ) u) y
    have e : sgn * h ((a : ℂ) • u+(b : ℂ) • v) y =
        (a : ℂ)*(sgn*h u y)+(b : ℂ)*(sgn*h v y) := by
      rw [map_add,LinearMap.add_apply,eq,eq]; ring
    unfold P
    rw [e]
    exact step hu hv ha hb hab
  have right (x : V) : Convex ℝ {y | P x y} := by
    intro u hu v hv a b ha hb hab
    change P x ((a : ℂ) • u+(b : ℂ) • v)
    have e : sgn*h x ((a : ℂ) • u+(b : ℂ) • v) =
        (a : ℂ)*(sgn*h x u)+(b : ℂ)*(sgn*h x v) := by
      rw [map_add,map_smulₛₗ,map_smulₛₗ,smul_eq_mul,smul_eq_mul]
      change sgn*(conj (a : ℂ)*h x u+conj (b : ℂ)*h x v) = _
      rw [conj_ofReal,conj_ofReal]; ring
    unfold P
    rw [e]
    exact step hu hv ha hb hab
  exact convexHull_min (fun u hu => convexHull_min (hG u hu) (right u) hy) (left y) hx

/-- Compactness of a real homogeneous triangle with a common affine
normalization, a positive signed Gram matrix, and actual chord lifts. -/
theorem real_lift_triangle_hull_with_fans {X V : Type*} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (interp : X → X → I → X) (h₀ : ∀ x y, interp x y 0 = x) (h₁ : ∀ x y, interp x y 1 = y)
    (h : FirstSlotForm V) (sgn : ℂ) (d : V →ₗ[ℂ] ℂ)
    (rep : X → V) (f : V → X) (a b c : V) :
    let G := ({a,b,c} : Set V)
    let S := convexHull ℝ G
    (∀ x ∈ G, d x = 1) →
    (∀ x ∈ G, ∀ y ∈ G, (sgn*h x y).im = 0 ∧ 0 < (sgn*h x y).re) →
    ContinuousOn f S →
    (∀ x ∈ S, ∀ p, p = f x ↔ ∃ k : ℂ, k ≠ 0 ∧ rep p = k • x) →
    (∀ x ∈ S, ∀ y ∈ S, Continuous (interp (f x) (f y))) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ t : I, ∀ k l : ℂ, k ≠ 0 → l ≠ 0 →
      ∃ r ∈ Icc (0 : ℝ) 1, ∃ j : ℂ, j ≠ 0 ∧
        rep (interp (f x) (f y) t) = j • rawJoin h sgn (k • rep (f x)) (l • rep (f y)) r) →
    HullStageDescent.hull interp {f a,f b,f c} = f '' S ∧
      IsCompact (HullStageDescent.hull interp {f a,f b,f c}) ∧
      HullStageDescent.hull interp {f a,f b,f c} = fans interp {f a,f b,f c} := by
  intro G S hd hsign hf hrep hcont hjoin
  have hdS (x) (hx : x ∈ S) : d x = 1 := by
    apply convexHull_min hd _ hx
    intro u hu v hv r s hr hs hrs
    change d ((r : ℂ) • u+(s : ℂ) • v) = 1
    rw [map_add,map_smul,map_smul,show d u = 1 from hu,show d v = 1 from hv,
      smul_eq_mul,smul_eq_mul,mul_one,mul_one,← Complex.ofReal_add,hrs,Complex.ofReal_one]
  have hinj : Set.InjOn f S := by
    intro x hx y hy he
    obtain ⟨k,hk,e⟩ := (hrep x hx (f y)).mp he.symm
    obtain ⟨l,hl,e'⟩ := (hrep y hy (f y)).mp rfl
    have eq := congrArg d (e.symm.trans e')
    rw [map_smul,map_smul,hdS x hx,hdS y hy,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at eq
    exact smul_right_injective _ hk (e.symm.trans (by simpa only [← eq] using e'))
  apply affine_triangle_hull_with_fans interp f a b c hf
  intro x hx y hy
  have hsub := (convex_convexHull ℝ G).segment_subset hx hy
  apply range_eq_image_segment (hf.mono hsub) (hinj.mono hsub) (hcont x hx y hy) (h₀ _ _) (h₁ _ _)
  rintro _ ⟨t,rfl⟩
  obtain ⟨k,hk,ex⟩ := (hrep x hx (f x)).mp rfl
  obtain ⟨l,hl,ey⟩ := (hrep y hy (f y)).mp rfl
  obtain ⟨r,hr,j,hj,he⟩ := hjoin x hx y hy t k⁻¹ l⁻¹ (inv_ne_zero hk) (inv_ne_zero hl)
  rw [ex,ey,smul_smul,smul_smul,inv_mul_cancel₀ hk,inv_mul_cancel₀ hl,one_smul,one_smul] at he
  obtain ⟨hi,hp⟩ := signed_pairing_on_convexHull h sgn hsign hx hy
  let m := (sgn*h x y).re
  have hm : sgn*h x y = (m : ℂ) := by apply Complex.ext <;> simp [m,hi]
  let u := 1-r
  let v := r*m
  have hu : 0 ≤ u := sub_nonneg.mpr hr.2
  have hv : 0 ≤ v := mul_nonneg hr.1 hp.le
  have hsum : 0 < u+v := by
    rcases hr.1.eq_or_lt with e | e
    · simp [u,v,← e]
    · exact add_pos_of_nonneg_of_pos hu (mul_pos e hp)
  let w := (u/(u+v)) • x + (v/(u+v)) • y
  have hw : w ∈ segment ℝ x y :=
    ⟨u/(u+v),v/(u+v),div_nonneg hu hsum.le,div_nonneg hv hsum.le,
      by rw [← add_div,div_self hsum.ne'],rfl⟩
  refine ⟨w,hw,((hrep w (hsub hw) _).mpr ⟨j*((u+v : ℝ) : ℂ),mul_ne_zero hj
    (ofReal_ne_zero.mpr hsum.ne'),?_⟩).symm⟩
  rw [he,rawJoin,hm,← Complex.ofReal_mul,← smul_smul]
  change j • ((u : ℂ) • x+(v : ℂ) • y) =
    j • (((u+v : ℝ) : ℂ) • (((u/(u+v) : ℝ) : ℂ) • x+((v/(u+v) : ℝ) : ℂ) • y))
  have cancel (z : ℝ) : ((u+v : ℝ) : ℂ) * ((z/(u+v) : ℝ) : ℂ) = (z : ℂ) := by
    rw [← Complex.ofReal_mul,mul_div_cancel₀ _ hsum.ne']
  rw [smul_add _ (((u / (u+v) : ℝ) : ℂ) • x),smul_smul,smul_smul,cancel,cancel]

theorem real_lift_triangle_hull {X V : Type*} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (interp : X → X → I → X) (h₀ : ∀ x y, interp x y 0 = x) (h₁ : ∀ x y, interp x y 1 = y)
    (h : FirstSlotForm V) (sgn : ℂ) (d : V →ₗ[ℂ] ℂ)
    (rep : X → V) (f : V → X) (a b c : V) :
    let G := ({a,b,c} : Set V)
    let S := convexHull ℝ G
    (∀ x ∈ G, d x = 1) →
    (∀ x ∈ G, ∀ y ∈ G, (sgn*h x y).im = 0 ∧ 0 < (sgn*h x y).re) →
    ContinuousOn f S →
    (∀ x ∈ S, ∀ p, p = f x ↔ ∃ k : ℂ, k ≠ 0 ∧ rep p = k • x) →
    (∀ x ∈ S, ∀ y ∈ S, Continuous (interp (f x) (f y))) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ t : I, ∀ k l : ℂ, k ≠ 0 → l ≠ 0 →
      ∃ r ∈ Icc (0 : ℝ) 1, ∃ j : ℂ, j ≠ 0 ∧
        rep (interp (f x) (f y) t) = j • rawJoin h sgn (k • rep (f x)) (l • rep (f y)) r) →
    HullStageDescent.hull interp {f a,f b,f c} = f '' S ∧
      IsCompact (HullStageDescent.hull interp {f a,f b,f c}) := by
  intro G S hd hsign hf hrep hcont hjoin
  have h := real_lift_triangle_hull_with_fans interp h₀ h₁ h sgn d rep f a b c hd hsign hf hrep hcont hjoin
  exact ⟨h.1,h.2.1⟩

end KKM.ComplexHullBoundary

open Set Complex
open scoped InnerProductSpace LinearAlgebra.Projectivization ComplexConjugate Topology unitInterval

namespace KKM.FubiniStudy

open ComplexHullBoundary HullStageDescent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable local instance : MetricSpace (ℙ ℂ E) := metricSpace

theorem chordInterp_rawJoin (x y : ℙ ℂ E) (hshort : fsDist x y < Real.pi/2)
    (t : I) (k l : ℂ) (hk : k ≠ 0) (hl : l ≠ 0) :
    ∃ r ∈ Icc (0 : ℝ) 1, ∃ j : ℂ, j ≠ 0 ∧
      (unitRep (chordInterp x y t) : E) =
        j • rawJoin firstSlotForm 1 (k • (unitRep x : E)) (l • (unitRep y : E)) r := by
  have hp : firstSlotForm (unitRep x : E) (unitRep y : E) ≠ 0 := by
    change ⟪(unitRep y : E),(unitRep x : E)⟫_ℂ ≠ 0
    apply (ray_mem_chartDomain_iff (unitRep y) (unitRep x)).mp
    simpa only [chartDomain,mem_setOf_eq,ray_unitRep] using (show fsDist y x < Real.pi/2 by rwa [fsDist_comm])
  apply phased_edgeLift_exists_rawJoin firstSlotForm hk hl (by simpa only [one_mul] using hp)
  simpa only [one_mul] using
    edgeLift_metric (unitRep x) (unitRep y) (unitRep (chordInterp x y t)) (t := t)
      (by simpa only [ray_unitRep] using hshort) (by simp only [ray_unitRep])

theorem continuous_chordInterp_param (x y : ℙ ℂ E) :
    Continuous (chordInterp x y) := by
  by_cases h : 0 < fsDist x y
  · obtain ⟨U,ho,_,he⟩ := chordInterp_model h
    rw [show chordInterp x y = _ from funext he]
    apply continuous_ray.comp
    apply Continuous.subtype_mk
    unfold circle
    exact ((Complex.continuous_ofReal.comp
      (Real.continuous_cos.comp (continuous_subtype_val.mul continuous_const))).smul
      continuous_const).add ((Complex.continuous_ofReal.comp
      (Real.continuous_sin.comp (continuous_subtype_val.mul continuous_const))).smul continuous_const)
  · rw [show chordInterp x y = (fun _ : I => x) from funext (fun t => by simp [chordInterp,h])]
    exact continuous_const

theorem dimH_affine_fans (A : UnitLift E) {G S : Set (ℙ ℂ E)} (hG : G.Finite)
    (hGS : G ⊆ S) (hS : SegmentClosed chordInterp S)
    (hchart : S ⊆ chartDomain A)
    (hshort : ∀ p ∈ S, ∀ q ∈ S, fsDist p q < Real.pi/2) :
    dimH (affineValue A '' fans chordInterp G) ≤ 2 := by
  apply dimH_fans_of_raw_chords chordInterp chordInterp_zero firstSlotForm 1
    (show ContDiff ℝ 1 (fun z : E × E => ⟪z.2,z.1⟫_ℂ) from
      contDiff_inner.comp (contDiff_snd.prodMk contDiff_fst))
    (fun p => (unitRep p : E)) (affineValue A) (A : E)
    (d := fun v => ⟪(A : E),v⟫_ℂ) (L := id)
    (((innerSL ℂ (A : E)).restrictScalars ℝ).contDiff) contDiff_id
    (fun k v => inner_smul_right _ _ _) (fun _ _ => rfl) hG hGS hS
  · intro x hx
    have hx' := hchart hx
    rw [← ray_unitRep x] at hx'
    exact ⟨(ray_mem_chartDomain_iff A (unitRep x)).mp hx',rfl⟩
  · intro x hx y hy t k l hk hl
    exact chordInterp_rawJoin x y (hshort x hx y hy) t k l hk hl

theorem horizontal_real_finrank [FiniteDimensional ℂ E]
    (hDim : Module.finrank ℂ E = 3) (A : UnitLift E) :
    Module.finrank ℝ (horizontal A) = 4 := by
  let D : E →ₗ[ℂ] ℂ := (innerSL ℂ (A : E)).toLinearMap
  have hsur : Function.Surjective D := by
    intro k
    refine ⟨k • (A : E),?_⟩
    change ⟪(A : E),k • (A : E)⟫_ℂ = _
    rw [inner_smul_right,unit_inner_self,mul_one]
  have h := D.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur,finrank_top,Module.finrank_self,hDim] at h
  change 1 + Module.finrank ℂ (horizontal A) = 3 at h
  rw [finrank_real_of_complex]
  omega

/-- The dimension argument for the actual Fubini–Study hull once
the ambient closure has interior and satisfies the checked fan theorem. -/
theorem chordHull_not_isClosed_of_fan_boundary [FiniteDimensional ℂ E]
    (hDim : Module.finrank ℂ E = 3) (A : UnitLift E) {G : Set (ℙ ℂ E)} (hG : G.Finite)
    (hshort : ∀ p ∈ closure (hull chordInterp G), ∀ q ∈ closure (hull chordInterp G),
      fsDist p q < Real.pi/2)
    (hchart : closure (hull chordInterp G) ⊆ chartDomain A)
    (hint : (interior (closure (hull chordInterp G))).Nonempty)
    (hfans : hull chordInterp G ∩ frontier (closure (hull chordInterp G)) ⊆ fans chordInterp G) :
    ¬ IsClosed (hull chordInterp G) := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let Q := closure (hull chordInterp G)
  have hQ : ShortConvex Q := shortConvex_closure (chordHull_shortConvex G)
  have hs : SegmentClosed chordInterp Q :=
    fun x hx y hy t => chordInterp_mem_shortConvex hQ hx hy (hshort x hx y hy) t
  have hgen : G ⊆ Q := fun _ hp => subset_closure (mem_iUnion.mpr ⟨0,hp⟩)
  let e := (affineChart A).trans (Homeomorph.Set.univ (horizontal A)).symm
  apply not_isClosed_of_chart_fan_dimension (horizontal_real_finrank hDim A)
    (chartDomain_open A) isOpen_univ e hchart
    ((projective_isCompact (E := E)).of_isClosed_subset isClosed_closure (subset_univ Q)) hint hfans
  let g : chartDomain A → horizontal A := fun x => (e x).1
  have hcast : Isometry (Subtype.val : horizontal A → E) := fun _ _ => rfl
  rw [← hcast.dimH_image (g '' (Subtype.val ⁻¹' fans chordInterp G)),image_image]
  apply (dimH_mono (t := affineValue A '' fans chordInterp G) ?_).trans
    (dimH_affine_fans A hG hgen hs hchart hshort)
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨p.1,hp,rfl⟩

private theorem affineValue_open_edge (A : UnitLift E) {b : ℙ ℂ E}
    (hne : ray A ≠ b) (hshort : fsDist (ray A) b < Real.pi/2)
    {t : I} (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) :
    ∃ a ∈ Ioo (0 : ℝ) 1, affineValue A (chordInterp (ray A) b t) = (a : ℂ) • affineValue A b := by
  obtain ⟨X,a,m,hX,ha,hm,hXm⟩ := open_edge_affine_lift A hne hshort ht₀ ht₁
  refine ⟨a,ha,?_⟩
  rw [← hX,affineValue_ray,hXm,affineRep_smul _ _ (ofReal_ne_zero.mpr hm.ne'),affineRep,
    inner_add_right,unit_inner_self,inner_smul_right,affineValue_horizontal A hshort,
    mul_zero,add_zero,inv_one,one_smul,add_sub_cancel_left]

/-- The two strict edge points yield an interior point. The attained
boundary theorem then gives nonclosedness for the nonplanar triple. -/
theorem nonclosed_three_point_hull [FiniteDimensional ℂ E]
    (hDim : Module.finrank ℂ E = 3) (x y z o : ℙ ℂ E) {r : ℝ}
    (hr : 2*r < Real.pi/2) (hball : ShortConvex {p | fsDist o p ≤ r})
    (hG : ({x,y,z} : Set (ℙ ℂ E)) ⊆ {p | fsDist o p ≤ r})
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdata : ∀ a ∈ ({x,y,z} : Set (ℙ ℂ E)), ∀ b ∈ ({x,y,z} : Set (ℙ ℂ E)),
      ∀ c ∈ ({x,y,z} : Set (ℙ ℂ E)), a ≠ b → a ≠ c → b ≠ c →
      let A := unitRep a
      (⟪affineValue A c,affineValue A b⟫_ℂ).im ≠ 0 ∧
        Submodule.span ℂ ({(A : E),affineValue A b,affineValue A c} : Set E) = ⊤) :
    ¬ IsClosed (hull chordInterp {x,y,z}) := by
  let G := ({x,y,z} : Set (ℙ ℂ E))
  let H := hull chordInterp G
  let Q := closure H
  have hc : IsClosed {p | fsDist o p ≤ r} :=
    isClosed_le (show Continuous (fun p => dist o p) from continuous_const.dist continuous_id)
      continuous_const
  have hQB : Q ⊆ {p | fsDist o p ≤ r} :=
    closure_minimal (chordHull_subset hball hr (fun _ h => h) hG) hc
  have hshort (p) (hp : p ∈ Q) (q) (hq : q ∈ Q) : fsDist p q < Real.pi/2 := by
    have h := fsDist_triangle p o q
    rw [fsDist_comm p o] at h
    have hp' : fsDist o p ≤ r := hQB hp
    have hq' : fsDist o q ≤ r := hQB hq
    linarith
  have ho : Q ⊆ chartDomain (unitRep o) := by
    intro p hp
    change fsDist (ray (unitRep o)) p < Real.pi/2
    rw [ray_unitRep]
    have hr' : fsDist o p ≤ r := hQB hp
    linarith [Real.pi_pos]
  have hQ : ShortConvex Q := shortConvex_closure (chordHull_shortConvex G)
  have hgen : G ⊆ Q := fun _ h => subset_closure (mem_iUnion.mpr ⟨0,h⟩)
  let A := unitRep x
  have hxQ : ray A ∈ Q := by rw [show ray A = x from ray_unitRep x]; exact hgen (by simp [G])
  have hyQ : y ∈ Q := hgen (by simp [G])
  have hzQ : z ∈ Q := hgen (by simp [G])
  have hAy : ray A ≠ y := by simpa only [A,ray_unitRep] using hxy
  have hAz : ray A ≠ z := by simpa only [A,ray_unitRep] using hxz
  obtain ⟨hn,hspan⟩ := hdata x (by simp) y (by simp) z (by simp) hxy hxz hyz
  let t : I := ⟨1/2, by norm_num,by norm_num⟩
  have ht₀ : 0 < (t : ℝ) := by norm_num [t]
  have ht₁ : (t : ℝ) < 1 := by norm_num [t]
  let p := chordInterp (ray A) y t
  let q := chordInterp (ray A) z t
  obtain ⟨a,ha,hap⟩ := affineValue_open_edge A hAy (hshort _ hxQ _ hyQ) ht₀ ht₁
  obtain ⟨b,hb,hbq⟩ := affineValue_open_edge A hAz (hshort _ hxQ _ hzQ) ht₀ ht₁
  have hpq : p ≠ q := by
    intro he
    apply ne_of_scaled_pairing_im firstSlotForm
      (fun w => by
        change (⟪w,w⟫_ℂ).im = 0
        exact _root_.inner_self_im (𝕜 := ℂ) w) hn ha.1
    exact hap.symm.trans ((congrArg (affineValue A) he).trans hbq)
  have hp : p ∈ Q := chordInterp_mem_shortConvex hQ hxQ hyQ (hshort _ hxQ _ hyQ) t
  have hq : q ∈ Q := chordInterp_mem_shortConvex hQ hxQ hzQ (hshort _ hxQ _ hzQ) t
  have hF := distinct_generator_edge_join_no_frontier hQ isClosed_closure hshort A hxQ hyQ hzQ
    hAy hAz hn hspan ht₀ ht₁ ht₀ ht₁ ht₀ ht₁ hpq
  have hint : (interior Q).Nonempty :=
    ⟨chordInterp p q t,Classical.byContradiction (fun hi =>
      hF ⟨subset_closure (chordInterp_mem_shortConvex hQ hp hq (hshort _ hp _ hq) t),hi⟩)⟩
  have hfans := (chordHull_attained_boundary_eq_fans x y z o hr hball hG hdata).1
  exact chordHull_not_isClosed_of_fan_boundary hDim (unitRep o) (by simp [G]) hshort ho hint
    (fun _ hx => (show _ ∈ fans chordInterp G ∩ frontier Q from hfans ▸ hx).1)

open Classical in
/-- An affine triangle with positive real Hermitian Gram entries gives
a compact Fubini–Study hull of the three represented points. -/
theorem real_lift_hull_isCompact_with_fans (A : UnitLift E) (a b c : E)
    (hd : ∀ x ∈ ({a,b,c} : Set E), ⟪(A : E),x⟫_ℂ = 1)
    (hg : ∀ x ∈ ({a,b,c} : Set E), ∀ y ∈ ({a,b,c} : Set E),
      (⟪y,x⟫_ℂ).im = 0 ∧ 0 < (⟪y,x⟫_ℂ).re) :
    let f := fun x : E => if hx : x ≠ 0 then Projectivization.mk ℂ x hx else ray A
    hull chordInterp {f a,f b,f c} = f '' convexHull ℝ {a,b,c} ∧
      IsCompact (hull chordInterp {f a,f b,f c}) ∧
      hull chordInterp {f a,f b,f c} = fans chordInterp {f a,f b,f c} := by
  intro f
  let G := ({a,b,c} : Set E)
  let S := convexHull ℝ G
  have hgS {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
      (⟪y,x⟫_ℂ).im = 0 ∧ 0 < (⟪y,x⟫_ℂ).re :=
    by
      have he : ∀ x ∈ G, ∀ y ∈ G, ((1 : ℂ)*firstSlotForm x y).im = 0 ∧
          0 < ((1 : ℂ)*firstSlotForm x y).re := by simpa only [one_mul] using hg
      simpa only [one_mul] using signed_pairing_on_convexHull firstSlotForm 1 he hx hy
  have hn (x) (hx : x ∈ S) : x ≠ 0 := by
    intro he
    have h := (hgS hx hx).2
    rw [he,inner_zero_left,zero_re] at h
    exact (lt_irrefl _ h)
  let n : S → UnitLift E := fun x => normalizeLift x.1 (hn x.1 x.2)
  have nf (x : S) : ray (n x) = f x := by simp [n,f,hn x.1 x.2,normalizeLift_ray]
  have hcont : ContinuousOn f S := by
    rw [continuousOn_iff_continuous_restrict]
    have h : Continuous n := by
      apply Continuous.subtype_mk
      exact (Complex.continuous_ofReal.comp (continuous_subtype_val.norm.inv₀
        (fun x => norm_ne_zero_iff.mpr (hn x.1 x.2)))).smul continuous_subtype_val
    simpa only [Function.comp_def,nf] using continuous_ray.comp h
  apply real_lift_triangle_hull_with_fans chordInterp chordInterp_zero chordInterp_one firstSlotForm 1
    (innerSL ℂ (A : E)).toLinearMap (fun x => (unitRep x : E)) f a b c hd
    (by simpa only [one_mul] using hg) hcont
  · intro x hx p
    have hn' := hn x hx
    have he : f x = Projectivization.mk ℂ x hn' := by simp [f,hn']
    rw [he]
    have e : (p = Projectivization.mk ℂ x hn') ↔
        ∃ k : ℂ, k • x = (unitRep p : E) := 
      ((show p = Projectivization.mk ℂ x hn' ↔ ray (unitRep p) = _ from by rw [ray_unitRep])).trans
        (Projectivization.mk_eq_mk_iff' ℂ (unitRep p : E) x (lift_ne_zero (unitRep p)) hn')
    rw [e]
    constructor
    · rintro ⟨k,hk⟩
      exact ⟨k,fun e => lift_ne_zero (unitRep p) (by rw [← hk,e,zero_smul]),hk.symm⟩
    · rintro ⟨k,_,hk⟩; exact ⟨k,hk.symm⟩
  · intro x _ y _; exact continuous_chordInterp_param (f x) (f y)
  · intro x hx y hy t k l hk hl
    have hxy : fsDist (f x) (f y) < Real.pi/2 := by
      rw [← nf ⟨x,hx⟩,← nf ⟨y,hy⟩]
      apply (ray_mem_chartDomain_iff _ _).mpr
      change ⟪((‖x‖⁻¹ : ℝ) : ℂ) • x,((‖y‖⁻¹ : ℝ) : ℂ) • y⟫_ℂ ≠ 0
      rw [inner_smul_left,inner_smul_right,conj_ofReal]
      exact mul_ne_zero (ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (hn _ hx))))
        (mul_ne_zero (ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (hn _ hy))))
          (fun e => (hgS hy hx).2.ne' (by rw [e,zero_re])))
    exact chordInterp_rawJoin (f x) (f y) hxy t k l hk hl

open Classical in
theorem real_lift_hull_isCompact (A : UnitLift E) (a b c : E)
    (hd : ∀ x ∈ ({a,b,c} : Set E), ⟪(A : E),x⟫_ℂ = 1)
    (hg : ∀ x ∈ ({a,b,c} : Set E), ∀ y ∈ ({a,b,c} : Set E),
      (⟪y,x⟫_ℂ).im = 0 ∧ 0 < (⟪y,x⟫_ℂ).re) :
    let f := fun x : E => if hx : x ≠ 0 then Projectivization.mk ℂ x hx else ray A
    hull chordInterp {f a,f b,f c} = f '' convexHull ℝ {a,b,c} ∧
      IsCompact (hull chordInterp {f a,f b,f c}) := by
  intro f
  have h := real_lift_hull_isCompact_with_fans A a b c hd hg
  exact ⟨h.1,h.2.1⟩

#print axioms real_lift_hull_isCompact

end KKM.FubiniStudy

namespace KKM.ComplexHyperbolic

open ComplexHullBoundary HullStageDescent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable local instance : MetricSpace (Point E) := metricSpace

theorem contDiff_pair_first : ContDiff ℝ 1 (fun x : Lift E × Lift E => pair x.1 x.2) := by
  exact (contDiff_inner.comp (contDiff_snd.snd.prodMk contDiff_fst.snd)).sub
    (contDiff_fst.fst.mul (Complex.conjCLE.toContinuousLinearMap.contDiff.comp contDiff_snd.fst))

set_option maxHeartbeats 1500000 in
theorem chordFraction_rawJoin (x y : Point E) (t : I) (k l : ℂ)
    (hk : k ≠ 0) (hl : l ≠ 0) :
    ∃ r ∈ Icc (0 : ℝ) 1, ∃ j : ℂ, j ≠ 0 ∧
      (unitRep (chordFraction x y t)).1 =
        j • rawJoin form (-1) (k • (unitRep x).1) (l • (unitRep y).1) r := by
  have hp : (-1 : ℂ) * form (unitRep x).1 (unitRep y).1 ≠ 0 := by
    simpa only [neg_one_mul,form_apply] using neg_ne_zero.mpr (pair_ne_zero (unitRep y) (unitRep x))
  let X := (unitRep x).1
  let Y := (unitRep y).1
  let W := (unitRep (chordFraction x y t)).1
  have hW : EdgeLift X (((-1 : ℂ) * form X Y) • Y) W := by
    simpa only [X,Y,W,neg_one_mul,form_apply] using
      fraction_edgeLift (unitRep x) (unitRep y) (unitRep (chordFraction x y t))
        (s := t) (by simp only [point_unitRep])
  exact phased_edgeLift_exists_rawJoin (V := Lift E) form
    (X := X) (Y := Y) (W := W) (sgn := -1) hk hl hp hW

theorem continuous_chordFraction_param (x y : Point E) :
    Continuous (chordFraction x y) := by
  by_cases h : x = y
  · subst y
    rw [show chordFraction x x = (fun _ : I => x) from funext (chordFraction_self x)]
    exact continuous_const
  obtain ⟨X,U,hu,ho,hX,hY⟩ := minimizing_chord_lift x y h
  let L := dist x y
  have eq (t : I) : chordFraction x y t = point (lineLift X U hu ho ((t : ℝ)*L)) := by
    rw [← hX,← (show point (lineLift X U hu ho L) = y from hY),
      chordFraction_of_line X hu ho (dist_nonneg (x := x) (y := y))]
  rw [show chordFraction x y = _ from funext eq]
  apply point_continuous.comp
  apply Continuous.subtype_mk
  unfold line
  exact ((Complex.continuous_ofReal.comp
    (Real.continuous_cosh.comp (continuous_subtype_val.mul continuous_const))).smul
    continuous_const).add ((Complex.continuous_ofReal.comp
    (Real.continuous_sinh.comp (continuous_subtype_val.mul continuous_const))).smul continuous_const)

set_option maxHeartbeats 1500000 in
theorem dimH_spatial_fans (A : NegativeUnit E) {G : Set (Point E)} (hG : G.Finite) :
    dimH (spatialCoord A '' fans chordFraction G) ≤ 2 := by
  apply dimH_fans_of_raw_chords chordFraction chordFraction_zero form (-1) contDiff_pair_first
    (fun p => (unitRep p).1) (spatialCoord A) A.1.2
    (d := fun v => -pair v A.1) (L := Prod.snd)
    ((contDiff_pair_first.comp (contDiff_id.prodMk contDiff_const)).neg) contDiff_snd
    (fun k v => by dsimp only; rw [pair_smul_left,mul_neg])
    (fun _ _ => rfl) (S := univ) hG (subset_univ _) (fun _ _ _ _ _ => mem_univ _)
  · intro x _
    refine ⟨neg_ne_zero.mpr (pair_ne_zero A (unitRep x)),?_⟩
    change ((-(pair (unitRep x).1 A.1)⁻¹) • (unitRep x).1 - A.1).2 = _
    rw [inv_neg]
    rfl
  · intro x _ y _ t k l hk hl
    exact chordFraction_rawJoin x y t k l hk hl

/-- A uniform bound on the time coordinate of unit lifts traps a
finite hyperbolic hull in a compact geodesically convex set. -/
theorem ordinaryHull_closure_isCompact [FiniteDimensional ℂ E] {G : Set (Point E)}
    (hG : G.Finite) : IsCompact (closure (ordinaryGeodesicHull G)) := by
  letI : FiniteDimensional ℝ (Lift E) := FiniteDimensional.trans ℝ ℂ (Lift E)
  letI : ProperSpace (Lift E) := FiniteDimensional.proper ℝ (Lift E)
  obtain ⟨M,hM⟩ := (hG.image (fun p => ‖(unitRep p).1.1‖)).bddAbove
  let C : Set (Lift E) := {v | pair v v = -1 ∧ ‖v.1‖ ≤ M}
  let B : Set (NegativeUnit E) := Subtype.val ⁻¹' C
  let Q : Set (Point E) := point '' B
  have hclosed : IsClosed C :=
    (isClosed_eq (continuous_pair.comp (continuous_id.prodMk continuous_id)) continuous_const).inter
      (isClosed_le continuous_fst.norm continuous_const)
  have hC : IsCompact C := (isCompact_closedBall (0 : Lift E) M).of_isClosed_subset hclosed (by
    intro v hv
    have hp := congrArg Complex.re hv.1
    rw [pair_self,ofReal_re,neg_re,one_re] at hp
    have hle : ‖v.2‖ ≤ ‖v.1‖ := by
      nlinarith [norm_nonneg v.1,norm_nonneg v.2]
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
    exact ⟨hv.2,hle.trans hv.2⟩)
  have hB : IsCompact B := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    convert hC using 1
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩; exact hx
    · intro hv; exact ⟨⟨v,hv.1⟩,hv,rfl⟩
  have hQ : IsCompact Q := hB.image point_continuous
  have memQ (X : NegativeUnit E) : point X ∈ Q ↔ ‖X.1.1‖ ≤ M := by
    constructor
    · rintro ⟨Y,hY,he⟩
      obtain ⟨k,hk⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp (congrArg Subtype.val he)
      have hn := norm_factor_of_neg_units (x := Y) (y := X) hk.symm
      have hv := congrArg Prod.fst hk
      change k * X.1.1 = Y.1.1 at hv
      have e : ‖X.1.1‖ = ‖Y.1.1‖ := by rw [← hv,norm_mul,hn,one_mul]
      exact e.trans_le hY.2
    · intro h; exact ⟨X,⟨X.2,h⟩,rfl⟩
  have hconv : ChordConvex Q := by
    intro X U hu ho L hX hY t ht
    rcases ht.1.eq_or_lt with he | ht₀
    · simpa only [← he,lineLift_zero] using hX
    have hL := ht₀.trans_le ht.2
    let Y := lineLift X U hu ho L
    let a := Real.sinh (L-t) / Real.sinh L
    let b := Real.sinh t / Real.sinh L
    have hd : 0 < Real.sinh L := Real.sinh_pos_iff.mpr hL
    have ha : 0 ≤ a := div_nonneg (Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr ht.2)) hd.le
    have hb : 0 ≤ b := div_nonneg (Real.sinh_nonneg_iff.mpr ht.1) hd.le
    have hab : a+b ≤ 1 := by
      dsimp [a,b]
      rw [← add_div,div_le_one hd,show L = (L-t)+t by ring,Real.sinh_add]
      have h₀ := mul_le_mul_of_nonneg_left (Real.one_le_cosh t)
        (Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr ht.2))
      have h₁ := mul_le_mul_of_nonneg_right (Real.one_le_cosh (L-t))
        (Real.sinh_nonneg_iff.mpr ht.1)
      rw [mul_one] at h₀
      rw [one_mul] at h₁
      -- The displayed addition formula uses the original two lengths.
      simpa only [show (L - t + t) - t = L - t by ring] using add_le_add h₀ h₁
    have hxm := (memQ X).mp hX
    have hym := (memQ Y).mp hY
    have hM₀ := (norm_nonneg _).trans hxm
    apply (memQ _).mpr
    change ‖(line X.1 U t).1‖ ≤ M
    rw [line_eq_positive_mix X.1 U hL t]
    change ‖(a : ℂ) * X.1.1 + (b : ℂ) * Y.1.1‖ ≤ _
    calc
      _ ≤ ‖(a : ℂ) * X.1.1‖ + ‖(b : ℂ) * Y.1.1‖ := norm_add_le _ _
      _ = a * ‖X.1.1‖ + b * ‖Y.1.1‖ := by rw [norm_mul,norm_mul,norm_real,norm_real,
        Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
      _ ≤ a * M + b * M := add_le_add (mul_le_mul_of_nonneg_left hxm ha)
        (mul_le_mul_of_nonneg_left hym hb)
      _ ≤ M := by rw [← add_mul]; exact mul_le_of_le_one_left hM₀ hab
  have hgen : G ⊆ Q := by
    intro p hp
    rw [← point_unitRep p]
    exact (memQ (unitRep p)).mpr (hM (mem_image_of_mem _ hp))
  exact hQ.of_isClosed_subset isClosed_closure
    (closure_minimal (fun _ hp => hp Q hgen hconv) hQ.isClosed)

theorem ordinaryHull_not_isClosed_of_fan_boundary [FiniteDimensional ℂ E]
    (hDim : Module.finrank ℂ E = 2) (A : NegativeUnit E) {G : Set (Point E)} (hG : G.Finite)
    (hcompact : IsCompact (closure (ordinaryGeodesicHull G)))
    (hint : (interior (closure (ordinaryGeodesicHull G))).Nonempty)
    (hfans : ordinaryGeodesicHull G ∩ frontier (closure (ordinaryGeodesicHull G)) ⊆
      fans chordFraction G) :
    ¬ IsClosed (ordinaryGeodesicHull G) := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hd : Module.finrank ℝ E = 4 := by
    rw [finrank_real_of_complex,hDim]
  let e := (Homeomorph.Set.univ (Point E)).trans (spatialChart A)
  apply not_isClosed_of_chart_fan_dimension hd isOpen_univ (spatialBall_open A) e
    (subset_univ _) hcompact hint hfans
  apply (dimH_mono (t := spatialCoord A '' fans chordFraction G) ?_).trans
    (dimH_spatial_fans A hG)
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨p.1,hp,rfl⟩

/-- Nonplanar triples in the global negative-line model have nonclosed hull. -/
theorem nonclosed_three_point_hull [FiniteDimensional ℂ E]
    (hDim : Module.finrank ℂ E = 2) (x y z : Point E)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdata : ∀ a ∈ ({x,y,z} : Set (Point E)), ∀ b ∈ ({x,y,z} : Set (Point E)),
      ∀ c ∈ ({x,y,z} : Set (Point E)), a ≠ b → a ≠ c → b ≠ c →
      let A := unitRep a
      (pair (chartValue A b) (chartValue A c)).im ≠ 0 ∧
        Submodule.span ℂ ({A.1, chartValue A b, chartValue A c} : Set (Lift E)) = ⊤) :
    ¬ IsClosed (ordinaryGeodesicHull {x,y,z}) := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let A := unitRep x
  let G := ({x,y,z} : Set (Point E))
  let Q := closure (ordinaryGeodesicHull G)
  have hQ : SegmentClosed chordFraction Q := by
    dsimp only [Q]
    rw [← chordFraction_hull_eq_ordinary,← chordConvex_iff_segmentClosed]
    exact chordConvex_closure (chordConvex_iff_segmentClosed.mpr (hull_segmentClosed chordFraction G))
  have hgen : G ⊆ Q := by
    dsimp only [Q]
    rw [← chordFraction_hull_eq_ordinary]
    exact fun _ h => subset_closure (mem_iUnion.mpr ⟨0,h⟩)
  have hxQ : point A ∈ Q := by rw [show point A = x from point_unitRep x]; exact hgen (by simp [G])
  have hyQ : y ∈ Q := hgen (by simp [G])
  have hzQ : z ∈ Q := hgen (by simp [G])
  have hAy : point A ≠ y := by simpa only [A,point_unitRep] using hxy
  have hAz : point A ≠ z := by simpa only [A,point_unitRep] using hxz
  obtain ⟨hn,hspan⟩ := hdata x (by simp) y (by simp) z (by simp) hxy hxz hyz
  let t : I := ⟨1/2, by norm_num,by norm_num⟩
  have ht₀ : 0 < (t : ℝ) := by norm_num [t]
  have ht₁ : (t : ℝ) < 1 := by norm_num [t]
  let p := chordFraction (point A) y t
  let q := chordFraction (point A) z t
  obtain ⟨a,ha,hap⟩ := chordFraction_affine_weight A hAy t ht₀ ht₁
  obtain ⟨b,hb,hbq⟩ := chordFraction_affine_weight A hAz t ht₀ ht₁
  have hpq : p ≠ q := by
    intro he
    apply ne_of_scaled_pairing_im form (fun w => by rw [form_apply,pair_self,ofReal_im]) hn ha.1
    exact hap.symm.trans ((congrArg (chartValue A) he).trans hbq)
  have hp : p ∈ Q := hQ _ hxQ _ hyQ t
  have hq : q ∈ Q := hQ _ hxQ _ hzQ t
  have hjoin := DistinctAffineEdgeJoin.of_open_edges A hAy hAz hpq hxQ hyQ hzQ hn hspan
    ht₀ ht₁ ht₀ ht₁ rfl rfl
  have hF := hjoin.no_frontier (chordConvex_iff_segmentClosed.mpr hQ) isClosed_closure hp hq t ht₀ ht₁
  have hint : (interior Q).Nonempty :=
    ⟨chordFraction p q t,Classical.byContradiction (fun hi =>
      hF ⟨subset_closure (hQ _ hp _ hq t),hi⟩)⟩
  have hfans := (ordinaryHull_attained_boundary_eq_fans hDim x y z hdata).1
  exact ordinaryHull_not_isClosed_of_fan_boundary hDim A (by simp [G])
    (ordinaryHull_closure_isCompact (by simp [G])) hint
    (fun _ hx => (show _ ∈ fans chordFraction G ∩ frontier Q from hfans ▸ hx).1)

open Classical in
/-- An affine triangle with negative real Lorentzian Gram entries
gives a compact hull of its three rays in the global CH model. -/
theorem real_lift_hull_isCompact_with_fans (A : NegativeUnit E) (a b c : Lift E)
    (hd : ∀ x ∈ ({a,b,c} : Set (Lift E)), -pair x A.1 = 1)
    (hg : ∀ x ∈ ({a,b,c} : Set (Lift E)), ∀ y ∈ ({a,b,c} : Set (Lift E)),
      (pair x y).im = 0 ∧ (pair x y).re < 0) :
    let f := fun x : Lift E => if hx : (pair x x).re < 0 then point (normalizeNegative x hx) else point A
    ordinaryGeodesicHull {f a,f b,f c} = f '' convexHull ℝ {a,b,c} ∧
      IsCompact (ordinaryGeodesicHull {f a,f b,f c}) ∧
      ordinaryGeodesicHull {f a,f b,f c} = fans chordFraction {f a,f b,f c} := by
  intro f
  let G := ({a,b,c} : Set (Lift E))
  let S := convexHull ℝ G
  have hg' : ∀ x ∈ G, ∀ y ∈ G, ((-1 : ℂ)*form x y).im = 0 ∧ 0 < ((-1 : ℂ)*form x y).re := by
    intro x hx y hy
    simpa only [neg_one_mul,form_apply,neg_im,neg_eq_zero,neg_re,neg_pos] using hg x hx y hy
  have hn (x) (hx : x ∈ S) : (pair x x).re < 0 := by
    have p := (signed_pairing_on_convexHull form (-1) hg' hx hx).2
    simpa only [neg_one_mul,form_apply,neg_re,neg_pos] using p
  let n : S → NegativeUnit E := fun x => normalizeNegative x.1 (hn x.1 x.2)
  have nf (x : S) : point (n x) = f x := by simp [n,f,hn x.1 x.2]
  have hcont : ContinuousOn f S := by
    rw [continuousOn_iff_continuous_restrict]
    have h : Continuous n := by
      apply Continuous.subtype_mk
      let H : S → ℝ := fun p => Real.sqrt (-(pair p.1 p.1).re)
      have hh : Continuous H := Real.continuous_sqrt.comp
        ((Complex.continuous_re.comp (continuous_pair.comp
          (continuous_subtype_val.prodMk continuous_subtype_val))).neg)
      exact ((Complex.continuous_ofReal.comp hh).inv₀ (fun p => ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (neg_pos.mpr (hn _ p.2))).ne')).smul continuous_subtype_val
    simpa only [Function.comp_def,nf] using point_continuous.comp h
  let D : Lift E →ₗ[ℂ] ℂ := -(form.flip A.1)
  have eD (x : Lift E) : D x = -pair x A.1 := rfl
  rw [← chordFraction_hull_eq_ordinary]
  apply real_lift_triangle_hull_with_fans chordFraction chordFraction_zero chordFraction_one form (-1) D
    (fun x => (unitRep x).1) f a b c (fun x hx => (eD x).trans (hd x hx)) hg' hcont
  · intro x hx p
    let u := n ⟨x,hx⟩
    let v := unitRep p
    let r : ℂ := (Real.sqrt (-(pair x x).re) : ℂ)⁻¹
    have hr : r ≠ 0 := inv_ne_zero (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (neg_pos.mpr (hn x hx))).ne')
    have ev : point v = p := point_unitRep p
    have eu : point u = f x := nf ⟨x,hx⟩
    have hu : u.1 = r • x := rfl
    have e : (p = f x) ↔ ∃ k : ℂ, k • u.1 = v.1 := by
      rw [← ev,← eu,← Subtype.val_inj]
      exact Projectivization.mk_eq_mk_iff' ℂ _ _ _ _
    rw [e]
    constructor
    · rintro ⟨k,hk⟩
      have hK := norm_factor_of_neg_units (x := v) (y := u) hk.symm
      exact ⟨k*r,mul_ne_zero (norm_ne_zero_iff.mp (hK.trans_ne one_ne_zero)) hr,
        by change v.1 = _; rw [← hk,hu,smul_smul]⟩
    · rintro ⟨k,_,hk⟩
      exact ⟨k/r,by rw [hu,smul_smul,div_mul_cancel₀ _ hr,hk]⟩
  · intro x _ y _; exact continuous_chordFraction_param (f x) (f y)
  · intro x _ y _ t k l hk hl; exact chordFraction_rawJoin (f x) (f y) t k l hk hl

open Classical in
theorem real_lift_hull_isCompact (A : NegativeUnit E) (a b c : Lift E)
    (hd : ∀ x ∈ ({a,b,c} : Set (Lift E)), -pair x A.1 = 1)
    (hg : ∀ x ∈ ({a,b,c} : Set (Lift E)), ∀ y ∈ ({a,b,c} : Set (Lift E)),
      (pair x y).im = 0 ∧ (pair x y).re < 0) :
    let f := fun x : Lift E => if hx : (pair x x).re < 0 then point (normalizeNegative x hx) else point A
    ordinaryGeodesicHull {f a,f b,f c} = f '' convexHull ℝ {a,b,c} ∧
      IsCompact (ordinaryGeodesicHull {f a,f b,f c}) := by
  intro f
  have h := real_lift_hull_isCompact_with_fans A a b c hd hg
  exact ⟨h.1,h.2.1⟩

#print axioms real_lift_hull_isCompact

#print axioms KKM.FubiniStudy.nonclosed_three_point_hull
#print axioms nonclosed_three_point_hull

end KKM.ComplexHyperbolic
