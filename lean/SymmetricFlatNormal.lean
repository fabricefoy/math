import NormalAtlasIsometry
import Mathlib.Analysis.InnerProductSpace.Calculus

open Set Filter
open scoped Topology InnerProductSpace unitInterval

namespace KKM.SymmetricFlatNormal

open ManifoldLength InterpolationRauch InterpolationTreeClipping

variable {E F X ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MetricSpace X]
  [CompleteSpace E] [FiniteDimensional ℝ E] {A : MetricAtlas ι E X}

theorem interpolation_flat (i : X → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hc : ∀ p, (A.chart (i p)).symm 0 = p) (hs : NormalAtlasNonpositive A i)
    {f : F → X} (hf : Isometry f) (u v : F) (t : I) :
    (interpolation_of_global_normal_atlas A i hi hc hs).interp (f u) (f v) t =
      f (u + (t : ℝ) • (v - u)) := by
  apply global_normal_atlas_interp_eq_of_endpoint_distances A i hi hc hs
  · simp only [hf.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg t.property.1, norm_sub_rev v u]
  · simp only [hf.dist_eq, dist_eq_norm]
    rw [show u + (t : ℝ) • (v - u) - v = (1 - (t : ℝ)) • (u - v) by module,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr t.property.2)]

/-- A metric Euclidean flat is a linear isometric subspace in the global
normal coordinates centered at its image of zero. -/
theorem flat_linear_in_normal_chart (i : X → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hc : ∀ p, (A.chart (i p)).symm 0 = p) (hs : NormalAtlasNonpositive A i)
    {f : F → X} (hf : Isometry f) :
    ∃ L : F →ₗᵢ[ℝ] E, (L : F → E) = A.chart (i (f 0)) ∘ f := by
  let g := interpolation_of_global_normal_atlas A i hi hc hs
  let logs := radialLogarithms_of_normalAtlas_of_lower A
    (global_normal_atlas_cat_zero A i hi hc hs).lowerSquareComparison
    (global_normal_atlas_endpoint_speed A i hi hc hs) i hi hc (univ : Set X)
  let T := A.chart (i (f 0)) ∘ f
  have hinner (u v : F) : ⟪T u,T v⟫_ℝ = ⟪u,v⟫_ℝ := by
    have h := logs.first (f 0) (mem_univ _) (f u) (f v)
    change HasDerivWithinAt (fun t => dist (f u) (g.point (f 0) (f v) t)^2)
      (-2*⟪T u,T v⟫_ℝ) (Ioi (0:ℝ)) 0 at h
    have hEq : EqOn (fun t => dist (f u) (g.point (f 0) (f v) t)^2)
        (fun t : ℝ => ‖u - t • v‖^2) (Icc (0:ℝ) 1) := by
      intro t ht
      change dist (f u) (g.interp (f 0) (f v) ⟨t,ht⟩)^2 = _
      rw [interpolation_flat i hi hc hs hf, hf.dist_eq,dist_eq_norm]
      simp
    have hE : (fun t => dist (f u) (g.point (f 0) (f v) t)^2) =ᶠ[𝓝[Ioi (0:ℝ)] 0]
        (fun t : ℝ => ‖u - t • v‖^2) := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0),
        nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0:ℝ) < 1))] with t ht hts
      exact hEq ⟨le_of_lt ht,hts⟩
    have hd : HasDerivAt (fun t : ℝ => u - t • v) (-v) 0 := by
      simpa using (hasDerivAt_const (0:ℝ) u).sub ((hasDerivAt_id 0).smul_const v)
    have hd' : HasDerivWithinAt (fun t : ℝ => ‖u - t • v‖ ^ 2)
        (-2*⟪u,v⟫_ℝ) (Ioi (0:ℝ)) 0 := by
      convert hd.norm_sq.hasDerivWithinAt (s := Ioi (0:ℝ)) using 1
      simp
    have h' := h.congr_of_eventuallyEq hE.symm (hEq ⟨le_rfl,zero_le_one⟩).symm
    have hu := uniqueDiffWithinAt_Ioi (0:ℝ)
    linarith only [(h'.derivWithin hu).symm.trans (hd'.derivWithin hu)]
  have hn (u : F) : ‖T u‖ = ‖u‖ := by
    have hh := hinner u u
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hh
    nlinarith only [hh, norm_nonneg u,norm_nonneg (T u)]
  have ha (u v : F) : T (u+v) = T u + T v := by
    apply sub_eq_zero.mp
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,hinner]
    ring
  have hm (c : ℝ) (u : F) : T (c • u) = c • T u := by
    apply sub_eq_zero.mp
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,hinner]
    ring
  exact ⟨{ toFun := T, map_add' := ha, map_smul' := hm, norm_map' := hn }, rfl⟩

/-- The connection of the centered chart vanishes on two directions tangent
to the flat, at every point of the flat. -/
theorem flat_symbols_zero (i : X → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hc : ∀ p, (A.chart (i p)).symm 0 = p) (hs : NormalAtlasNonpositive A i)
    {f : F → X} (hf : Isometry f) (L : F →ₗᵢ[ℝ] E)
    (hL : (L : F → E) = A.chart (i (f 0)) ∘ f) (u v w : F) :
    (A.metric (i (f 0))).Γ (L u) (L v) (L w) = 0 := by
  let j := i (f 0)
  let m := A.metric j
  have hdiag (x y : F) : m.Γ (L x) (L y) (L y) = 0 := by
    obtain ⟨C,hC⟩ := exists_minimizing_affineChord_of_global_normal_atlas A i hi hc (f x) (f (x+y))
    have ht₀ : (0:ℝ) ∈ times := ⟨le_rfl,zero_le_one⟩
    have ht₁ : (1:ℝ) ∈ times := ⟨zero_le_one,le_rfl⟩
    obtain ⟨γ,hγ,_,htrace⟩ := C.in_chart j 0 1 ht₀ ht₁ zero_lt_one
      (fun _ _ => by simp [j,(hi (f 0)).source])
    have hpos (t : ℝ) (ht : t ∈ times) : γ.pos t = L x + t • L y := by
      let s : I := ⟨t,ht⟩
      have he := (global_normal_atlas_minimizing_chord_eq A i hi hc hs C hC s).symm.trans
        (interpolation_flat i hi hc hs hf x (x+y) s)
      have hp := htrace t ht
      simp only [sub_zero,one_mul,zero_add] at hp
      change C.pos t = _ at he
      rw [hp, he]
      change (A.chart (i (f 0)) ∘ f) (x + t • (x + y - x)) = _
      rw [← hL, show x + t • (x + y - x) = x + t • y by module, map_add, map_smul]
    have hu (t : ℝ) (ht : t ∈ times) : UniqueDiffWithinAt ℝ times t :=
      uniqueDiffOn_Icc (show (0:ℝ) < 1 by norm_num) t ht
    have hvel (t : ℝ) (ht : t ∈ times) : γ.vel t = L y := by
      have hd : HasDerivAt (fun s : ℝ => L x + s • L y) (L y) t := by
        simpa using ((hasDerivAt_id t).smul_const (L y)).const_add (L x)
      have hd' := hd.hasDerivWithinAt (s := times) |>.congr (fun s hs => hpos s hs) (hpos t ht)
      exact ((γ.deriv t ht).derivWithin (hu t ht)).symm.trans (hd'.derivWithin (hu t ht))
    have hvel₀ := (hasDerivWithinAt_const (0:ℝ) times (L y)).congr
      (fun t ht => hvel t ht) (hvel 0 ht₀)
    have hz := ((hγ 0 ht₀).derivWithin (hu 0 ht₀)).symm.trans (hvel₀.derivWithin (hu 0 ht₀))
    rw [hpos 0 ht₀,zero_smul,add_zero,hvel 0 ht₀,neg_eq_zero] at hz
    exact hz
  have hdom : L u ∈ m.domain := by rw [A.domain j]; simp [j,(hi (f 0)).target]
  have h := hdiag u (v+w)
  simp only [map_add, ContinuousLinearMap.add_apply, hdiag u v, hdiag u w,
    zero_add, add_zero, m.torsion_free _ hdom (L w) (L v), ← two_smul ℝ] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

open CoordinateCurvature in
/-- The curvature of the ambient metric vanishes on three tangent slots of
a metric Euclidean flat in its centered chart. -/
theorem flat_curvature_zero (i : X → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hc : ∀ p, (A.chart (i p)).symm 0 = p) (hs : NormalAtlasNonpositive A i)
    {f : F → X} (hf : Isometry f) (L : F →ₗᵢ[ℝ] E)
    (hL : (L : F → E) = A.chart (i (f 0)) ∘ f)
    (u v w : F) :
    riemann (A.metric (i (f 0))).Γ 0 (L u) (L v) (L w) = 0 := by
  let Γ := (A.metric (i (f 0))).Γ
  have hd (u v w : F) : fderiv ℝ Γ 0 (L u) (L v) (L w) = 0 := by
    have hcΓ : ContDiff ℝ 2 Γ := (hi (f 0)).smoothSymbols
    have hΓ' := (hcΓ.differentiable (by decide) (0 : E)).hasFDerivAt
    have h := hΓ'.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_id (0:ℝ)).smul_const (L u)) (show (0:E) = (id (0:ℝ)) • L u by simp)
    have h' := (h.clm_apply (hasDerivAt_const (0:ℝ) (L v))).clm_apply
      (hasDerivAt_const (0:ℝ) (L w))
    have he : (fun t : ℝ => Γ (t • L u) (L v) (L w)) = fun _ => 0 := by
      funext t
      rw [← map_smul]
      exact flat_symbols_zero i hi hc hs hf L hL (t • u) v w
    simp only [id_eq, one_smul,Function.comp_apply, ContinuousLinearMap.zero_apply,map_zero,add_zero] at h'
    rw [he] at h'
    exact h'.unique (hasDerivAt_const _ _)
  have hzero (v w : F) : Γ 0 (L v) (L w) = 0 := by
    simpa only [map_zero] using flat_symbols_zero i hi hc hs hf L hL 0 v w
  change riemann Γ 0 (L u) (L v) (L w) = 0
  simp only [riemann, hd, hzero, map_zero, add_zero, sub_zero]

open CoordinateCurvature SymmetricHadamardHull in
/-- In a point-symmetric global normal atlas, a metric flat supplies a
curvature-zero tangent subspace at any prescribed point. -/
theorem tangent_flat_at (i : X → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hc : ∀ p, (A.chart (i p)).symm 0 = p) (hs : NormalAtlasNonpositive A i)
    (hSym : PointSymmetric X) {f : F → X} (hf : Isometry f) (p : X) :
    ∃ L : F →ₗᵢ[ℝ] E, ∀ u v w : F, riemann (A.metric (i p)).Γ 0 (L u) (L v) (L w) = 0 := by
  let g := interpolation_of_global_normal_atlas A i hi hc hs
  have hchar (x y z : X) (t : I) : g.interp x y t = z ↔
      dist z x = (t:ℝ)*dist x y ∧ dist z y = (1-(t:ℝ))*dist x y := by
    constructor
    · rintro rfl
      exact global_normal_atlas_endpoint_speed A i hi hc hs x y t
    · rintro ⟨hx,hy⟩
      exact global_normal_atlas_interp_eq_of_endpoint_distances A i hi hc hs x y z t hx hy
  obtain ⟨φ,hφ⟩ := pointSymmetric_transitive g hchar hSym (f 0) p
  let f' := φ ∘ f
  have hf' : Isometry f' := φ.isometry.comp hf
  obtain ⟨L,hL⟩ := flat_linear_in_normal_chart i hi hc hs hf'
  refine ⟨L,?_⟩
  change f' 0 = p at hφ
  rw [← hφ]
  exact flat_curvature_zero i hi hc hs hf' L hL

#print axioms flat_linear_in_normal_chart
#print axioms flat_symbols_zero
#print axioms flat_curvature_zero
#print axioms tangent_flat_at

end KKM.SymmetricFlatNormal
