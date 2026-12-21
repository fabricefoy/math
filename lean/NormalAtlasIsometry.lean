import InterpolationCurvatureDepth
import SymmetricHadamardHull

open Set Filter
open scoped Topology InnerProductSpace unitInterval

namespace KKM.NormalAtlasIsometry

open ManifoldLength InterpolationRauch InterpolationTreeClipping
open SymmetricHadamardHull (interpolation_isometry)

variable {E X ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X]

private theorem log_inner_isometry (g : Interpolation X)
    (hchar : ∀ x y z (t : I), g.interp x y t = z ↔
      dist z x = (t:ℝ)*dist x y ∧ dist z y = (1-(t:ℝ))*dist x y)
    (L : RadialLogarithms g univ E) (f : X ≃ᵢ X) (p b x : X) :
    ⟪L.log (f p) (f b), L.log (f p) (f x)⟫_ℝ = ⟪L.log p b, L.log p x⟫_ℝ := by
  have h₁ := L.first p (mem_univ _) b x
  have h₂ := L.first (f p) (mem_univ _) (f b) (f x)
  unfold FirstVariation at h₁ h₂
  have he : EqOn (fun t : ℝ => dist (f b) (g.point (f p) (f x) t)^2)
      (fun t : ℝ => dist b (g.point p x t)^2) (Icc 0 1) := by
    intro t ht
    let s : I := ⟨t,ht⟩
    change dist (f b) (g.interp (f p) (f x) s)^2 = dist b (g.interp p x s)^2
    rw [← interpolation_isometry g hchar f, f.dist_eq]
  have he' : (fun t : ℝ => dist (f b) (g.point (f p) (f x) t)^2)
      =ᶠ[𝓝[Ioi (0 : ℝ)] 0] (fun t : ℝ => dist b (g.point p x t)^2) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0),
      nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht hts
    exact he ⟨le_of_lt ht,hts⟩
  have h₂' := h₂.congr_of_eventuallyEq he'.symm (he ⟨le_rfl,zero_le_one⟩).symm
  have hU := uniqueDiffWithinAt_Ioi (0 : ℝ)
  linarith only [(h₂'.derivWithin hU).symm.trans (h₁.derivWithin hU)]

private theorem linear_isometry_of_inner {F : E → E} (hs : Function.Surjective F)
    (h : ∀ u v, ⟪F u,F v⟫_ℝ = ⟪u,v⟫_ℝ) :
    ∃ L : E ≃ₗᵢ[ℝ] E, (L : E → E) = F := by
  have hsep {u v : E} (he : ∀ w, ⟪u,F w⟫_ℝ = ⟪v,F w⟫_ℝ) : u = v := by
    obtain ⟨w,hw⟩ := hs (u-v)
    have hz := he w
    rw [hw] at hz
    have hh : ⟪u-v,u-v⟫_ℝ = 0 := by rw [inner_sub_left, hz, sub_self]
    rw [real_inner_self_eq_norm_sq] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u-v)]))
  let L : E →ₗᵢ[ℝ] E := {
    toFun := F
    map_add' := fun u v => hsep fun w => by simp only [h,inner_add_left]
    map_smul' := fun r u => hsep fun w => by
      simp only [h, RingHom.id_apply,real_inner_smul_left]
    norm_map' := fun u => by
      have hh := h u u
      rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hh
      change ‖F u‖ = ‖u‖
      nlinarith only [hh, norm_nonneg u, norm_nonneg (F u)] }
  exact ⟨LinearIsometryEquiv.ofSurjective L hs,rfl⟩

variable [CompleteSpace E] [FiniteDimensional ℝ E] {A : MetricAtlas ι E X}

/-- An ambient isometry acts by a linear isometry between the centered global
normal coordinates. The conclusion is obtained from distance first variation. -/
theorem normal_chart_isometry (i : X → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hc : ∀ p, (A.chart (i p)).symm 0 = p) (hsec : NormalAtlasNonpositive A i)
    (f : X ≃ᵢ X) (p : X) :
    ∃ L : E ≃ₗᵢ[ℝ] E, (L : E → E) =
      fun v => A.chart (i (f p)) (f ((A.chart (i p)).symm v)) := by
  let g := interpolation_of_global_normal_atlas A i hi hc hsec
  have hchar (x y z : X) (t : I) : g.interp x y t = z ↔
      dist z x = (t:ℝ)*dist x y ∧ dist z y = (1-(t:ℝ))*dist x y := by
    constructor
    · rintro rfl
      exact global_normal_atlas_endpoint_speed A i hi hc hsec x y t
    · rintro ⟨hx,hy⟩
      exact global_normal_atlas_interp_eq_of_endpoint_distances A i hi hc hsec x y z t hx hy
  let logs := radialLogarithms_of_normalAtlas_of_lower A
    (global_normal_atlas_cat_zero A i hi hc hsec).lowerSquareComparison
    (global_normal_atlas_endpoint_speed A i hi hc hsec) i hi hc (univ : Set X)
  let F (v : E) := A.chart (i (f p)) (f ((A.chart (i p)).symm v))
  have hsurj : Function.Surjective F := by
    intro v
    let q := f.symm ((A.chart (i (f p))).symm v)
    refine ⟨A.chart (i p) q,?_⟩
    dsimp only [F]
    rw [(A.chart (i p)).left_inv (by simp [(hi p).source]),f.apply_symm_apply,
      (A.chart (i (f p))).right_inv (by simp [(hi (f p)).target])]
  refine linear_isometry_of_inner hsurj ?_
  intro v w
  have h := log_inner_isometry g hchar logs f p ((A.chart (i p)).symm v) ((A.chart (i p)).symm w)
  change ⟪F v,F w⟫_ℝ = ⟪A.chart (i p) ((A.chart (i p)).symm v),
    A.chart (i p) ((A.chart (i p)).symm w)⟫_ℝ at h
  rwa [(A.chart (i p)).right_inv (by simp [(hi p).target]),
    (A.chart (i p)).right_inv (by simp [(hi p).target])] at h

/-- The linear representation of a metric isometry in centered normal
coordinates preserves the Riemannian metric at every coordinate point. -/
theorem normal_chart_metric_isometry (i : X → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hc : ∀ p, (A.chart (i p)).symm 0 = p) (hsec : NormalAtlasNonpositive A i)
    (f : X ≃ᵢ X) (p : X) :
    ∃ L : E ≃ₗᵢ[ℝ] E, (L : E → E) =
      (fun v => A.chart (i (f p)) (f ((A.chart (i p)).symm v))) ∧
      ∀ x u v, (A.metric (i (f p))).g (L x) (L u) (L v) =
        (A.metric (i p)).g x u v := by
  obtain ⟨L,hL⟩ := normal_chart_isometry i hi hc hsec f p
  refine ⟨L,hL,?_⟩
  intro x u v
  let q := (A.chart (i p)).symm x
  let F : E → E := A.chart (i q) ∘ (A.chart (i p)).symm
  let K : E → E := A.chart (i (f q)) ∘ (A.chart (i (f p))).symm
  obtain ⟨T,hT⟩ := normal_chart_isometry i hi hc hsec f q
  have hF₀ : F x = 0 := by
    change A.chart (i q) q = 0
    exact (congrArg (A.chart (i q)) (hc q).symm).trans
      ((A.chart (i q)).right_inv (by simp [(hi q).target]))
  have hK₀ : K (L x) = 0 := by
    change A.chart (i (f q)) ((A.chart (i (f p))).symm (L x)) = _
    rw [congrFun hL x,(A.chart (i (f p))).left_inv (by simp [(hi (f p)).source])]
    change A.chart (i (f q)) (f q) = 0
    exact (congrArg (A.chart (i (f q))) (hc (f q)).symm).trans
      ((A.chart (i (f q))).right_inv (by simp [(hi (f q)).target]))
  have hcomm : K ∘ L = T ∘ F := by
    funext z
    change A.chart (i (f q)) ((A.chart (i (f p))).symm (L z)) = T (F z)
    rw [congrFun hL z,congrFun hT (F z),
      (A.chart (i (f p))).left_inv (by simp [(hi (f p)).source])]
    change A.chart (i (f q)) (f ((A.chart (i p)).symm z)) =
      A.chart (i (f q)) (f ((A.chart (i q)).symm (A.chart (i q) ((A.chart (i p)).symm z))))
    rw [(A.chart (i q)).left_inv (by simp [(hi q).source])]
  have hF : DifferentiableAt ℝ F x :=
    (A.smooth (i p) (i q) x (by simp [(hi p).target]) (by simp [(hi q).source])).differentiableAt
      (by decide)
  have hK : DifferentiableAt ℝ K (L x) :=
    (A.smooth (i (f p)) (i (f q)) (L x) (by simp [(hi (f p)).target])
      (by simp [(hi (f q)).source])).differentiableAt (by decide)
  have hder (z : E) : fderiv ℝ K (L x) (L z) = T (fderiv ℝ F x z) := by
    have h₁ := (hK.hasFDerivAt.comp x L.toContinuousLinearMap.hasFDerivAt).fderiv
    have h₂ := (T.toContinuousLinearMap.hasFDerivAt.comp x hF.hasFDerivAt).fderiv
    change fderiv ℝ (K ∘ L) x = (fderiv ℝ K (L x)).comp L.toContinuousLinearMap at h₁
    change fderiv ℝ (T ∘ F) x = T.toContinuousLinearMap.comp (fderiv ℝ F x) at h₂
    rw [hcomm,h₂] at h₁
    exact congrArg (fun C : E →L[ℝ] E => C z) h₁.symm
  have hsource := A.overlap (i p) (i q) x (by simp [(hi p).target])
    (by simp [(hi q).source]) u v
  change (A.metric (i q)).g (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) = _ at hsource
  have htarget := A.overlap (i (f p)) (i (f q)) (L x) (by simp [(hi (f p)).target])
    (by simp [(hi (f q)).source]) (L u) (L v)
  change (A.metric (i (f q))).g (K (L x)) (fderiv ℝ K (L x) (L u))
    (fderiv ℝ K (L x) (L v)) = _ at htarget
  rw [hF₀,(hi q).metricZero] at hsource
  rw [hK₀,(hi (f q)).metricZero,hder,hder,T.inner_map_map] at htarget
  exact htarget.symm.trans hsource

#print axioms normal_chart_isometry
#print axioms normal_chart_metric_isometry
end KKM.NormalAtlasIsometry
