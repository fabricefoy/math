import SymmetricHadamardHull
import RealSpaceFormChords

open Filter Set Metric ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace unitInterval
namespace KKM.SymmetricHadamardHull
open GaussLemma InterpolationRauch ParallelJacobi CovariantJacobi
  RadialJacobiIsometry ManifoldLength ShortGeodesicChart CoordinateCurvature
  CartanHadamardNormalAtlas KKM.InterpolationTreeClipping KKM.EinsteinRepeatedAmbientHull

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

set_option maxHeartbeats 1200000 in
theorem flat_normal_metric (m : MetricConnection E)
    (hdom : m.domain = univ) (hΓ : ContDiff ℝ 2 m.Γ)
    (hzero : ∀ x y, m.g 0 x y = ⟪x,y⟫_ℝ)
    (hrad : ∀ (t : ℝ) (v : E), m.Γ (t • v) v v = 0)
    (hflat : ∀ x v w, curvatureOperator m.Γ x v w = 0) (v w z : E) :
    m.g v w z = ⟪w,z⟫_ℝ := by
  let J := Icc (0:ℝ) 1
  have h0 : (0:ℝ) ∈ J := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ J := ⟨zero_le_one,le_rfl⟩
  let γ := normalRay v
  have hgdiff : ContDiff ℝ 1 m.Γ := hΓ.of_le (by norm_num)
  have hγ (t : ℝ) (_ : t ∈ J) : HasDerivWithinAt γ
      (ShortGeodesicChart.spray (christoffelAcceleration m.Γ) (γ t)) J t := by
    have h := (((hasDerivAt_id t).smul_const v).prodMk
      (hasDerivAt_const t v)).hasDerivWithinAt (s := J)
    simpa only [γ,normalRay,ShortGeodesicChart.spray,christoffelAcceleration,
      hrad,neg_zero,id_eq,one_smul] using h
  have hc : ContinuousOn (fun t => m.Γ (γ t).1 (γ t).2) J := by
    change ContinuousOn (fun t => m.Γ (t • v) v) J
    exact ((hΓ.continuous.comp (continuous_id.smul continuous_const)).clm_apply continuous_const).continuousOn
  obtain ⟨P⟩ := exists_parallelFrame hc
  have hm (t : ℝ) (_ : t ∈ J) : (γ t).1 ∈ m.domain := by simp [hdom]
  have hp (t : ℝ) (ht : t ∈ J) (a b : E) :
      m.g (γ t).1 (P.P t a) (P.P t b) = ⟪a,b⟫_ℝ := by
    simpa only [γ,normalRay,zero_smul,hzero] using parallel_metric P hγ hm a b ht
  have hj (a : E) : P.P 1 a = a := by
    let Y := fun (t : ℝ) => (t • a, a + m.Γ (t • v) v (t • a))
    let j := fun t => P.Q t (Y t).1
    let dj := fun t => P.Q t (Y t).2
    have hY : IsCovariantJacobi m.Γ γ Y := normal_ray_jacobi m hdom hgdiff hrad v a
    have hd (t : ℝ) (ht : t ∈ J) :
        HasDerivWithinAt j (dj t) J t ∧ HasDerivWithinAt dj 0 J t := by
      obtain ⟨h₁,h₂⟩ := jacobi_in_parallel_frame P hY (U := fun _ => v) (l := 1)
        (fun _ _ => (one_smul ℝ v).symm) t ht
      refine ⟨h₁,?_⟩
      have hh (u : E) : curvatureOperator m.Γ (γ t).1 v u = 0 := hflat _ _ _
      simpa only [one_pow,one_smul,neg_smul,ContinuousLinearMap.neg_apply,
        ContinuousLinearMap.comp_apply,hh,map_zero,neg_zero] using h₂
    let k := fun t : ℝ => t • a
    let dk := fun _ : ℝ => a
    have hk (t : ℝ) (_ : t ∈ J) :
        HasDerivWithinAt k (dk t) J t ∧
          HasDerivWithinAt dk (-(0 : E →L[ℝ] E) (k t)) J t := by
      refine ⟨?_,?_⟩
      · simpa only [k,dk,id_eq,one_smul] using
          ((hasDerivAt_id t).smul_const a).hasDerivWithinAt (s := J)
      · simpa only [dk,zero_apply,neg_zero] using (hasDerivAt_const t a).hasDerivWithinAt
    have hd' (t : ℝ) (ht : t ∈ J) :
        HasDerivWithinAt j (dj t) J t ∧
          HasDerivWithinAt dj (-(0 : E →L[ℝ] E) (j t)) J t := by
      simpa only [zero_apply,neg_zero] using hd t ht
    have he := jacobi_ivp_compare (0 : E →L[ℝ] E) hd' hk
      (show j 0 = k 0 ∧ dj 0 = dk 0 by simp [j,dj,Y,k,dk,P.Q₀]) h1
    have he' : P.Q 1 a = a := by
      simpa only [j,Y,k,one_smul] using he
    calc
      P.P 1 a = P.P 1 (P.Q 1 a) := congrArg (P.P 1) he'.symm
      _ = a := P.PQ 1 h1 a
  simpa only [γ,normalRay,one_smul,zero_smul,hj,hzero] using hp 1 h1 w z


/-- A flat metric in global normal coordinates has zero connection. -/
theorem flat_normal_symbols (m : MetricConnection E)
    (hdom : m.domain = univ) (hΓ : ContDiff ℝ 2 m.Γ)
    (hzero : ∀ x y, m.g 0 x y = ⟪x,y⟫_ℝ)
    (hrad : ∀ (t : ℝ) (v : E), m.Γ (t • v) v v = 0)
    (hflat : ∀ x v w, curvatureOperator m.Γ x v w = 0) :
    ∀ x u v, m.Γ x u v = 0 := by
  have hg : m.g = fun _ => innerSL ℝ := by
    funext x
    ext u v
    exact flat_normal_metric m hdom hΓ hzero hrad hflat x u v
  intro x u v
  have hx : x ∈ m.domain := by simp [hdom]
  have hd : m.dg x = 0 := by
    have hd' : HasFDerivAt m.g (0 : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) x := by
      rw [hg]
      exact hasFDerivAt_const (𝕜 := ℝ) (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) x
    have h' : HasFDerivAt m.g (m.dg x) x := m.deriv x hx
    exact @HasFDerivAt.unique ℝ _ E _ _ (E →L[ℝ] E →L[ℝ] ℝ) _ _
      m.g (m.dg x) 0 x h' hd'
  have hc (a b c : E) : ⟪m.Γ x a b,c⟫_ℝ + ⟪b,m.Γ x a c⟫_ℝ = 0 := by
    simpa only [hd,hg,zero_apply,innerSL_apply] using
      (m.compatible x hx a b c).symm
  have ht := m.torsion_free x hx
  have hs (a b c : E) : ⟪m.Γ x a b,c⟫_ℝ + ⟪m.Γ x a c,b⟫_ℝ = 0 := by
    rw [real_inner_comm b (m.Γ x a c)]
    exact hc a b c
  have h₁ := hs u v (m.Γ x u v)
  have h₂ := hs v u (m.Γ x u v)
  have h₃ := hs (m.Γ x u v) u v
  rw [ht u (m.Γ x u v)] at h₁
  rw [ht v u,ht v (m.Γ x u v)] at h₂
  have h : ⟪m.Γ x u v,m.Γ x u v⟫_ℝ = 0 := by linarith only [h₁,h₂,h₃]
  exact inner_self_eq_zero.mp h


variable {M ι κ : Type*} [MetricSpace M] (A : MetricAtlas ι E M)

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- Flat curvature passes to any added compatible chart. -/
theorem curvature_zero_in_extension
    (hs : SmoothTransitions A) (Q : κ → CompatibleChart A)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → DifferentiableAt ℝ (A.metric i).Γ x)
    (hflat : ∀ i x, x ∈ (A.chart i).target → ∀ a b c, riemann (A.metric i).Γ x a b c = 0)
    (i : ι ⊕ κ) (x : E) (hx : x ∈ ((extend hs Q).chart i).target)
    (hd : DifferentiableAt ℝ ((extend hs Q).metric i).Γ x) :
    ∀ v w, curvatureOperator ((extend hs Q).metric i).Γ x v w = 0 := by
  let B := extend hs Q
  obtain ⟨j,hj⟩ := A.covers ((B.chart i).symm x)
  have hj' : (B.chart i).symm x ∈ (B.chart (Sum.inl j)).source := hj
  let q := B.chart (Sum.inl j) ∘ (B.chart i).symm
  let J := fderiv ℝ q x
  have hJ : Function.Injective J := by
    intro u v huv
    apply sub_eq_zero.mp
    by_contra hn
    have hp := B.positive i x hx (u-v) hn
    have he := B.overlap i (Sum.inl j) x hx hj' (u-v) (u-v)
    change _ = (B.metric i).g x (u-v) (u-v) at he
    change (B.metric (Sum.inl j)).g _ (J (u-v)) (J (u-v)) = _ at he
    rw [map_sub,huv,sub_self] at he
    simp only [map_zero,ContinuousLinearMap.zero_apply] at he
    linarith only [hp,he]
  intro v w
  apply hJ
  have hq : ContDiffAt ℝ 3 (B.chart (Sum.inl j) ∘ (B.chart i).symm) x := by
    cases i with
    | inl k => exact (hs k j x hx hj).of_le (WithTop.coe_le_coe.mpr le_top)
    | inr k => exact ((Q k).forward j x hx hj).of_le (WithTop.coe_le_coe.mpr le_top)
  have he := CubicHullCurvatureOverlap.riemann_overlap B hx hj' hq hd
    (hΓ j _ ((A.chart j).map_source hj)) w v v
  change riemann (A.metric j).Γ (q x) (J w) (J v) (J v) =
    J (riemann (B.metric i).Γ x w v v) at he
  have hh : riemann (A.metric j).Γ (q x) (J w) (J v) (J v) = 0 :=
    hflat j _ ((A.chart j).map_source hj) _ _ _
  rw [hh] at he
  simpa only [riemann_jacobi,map_zero] using he.symm


omit [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- In a global normal chart with zero symbols, every ambient affine
chord has the straight segment as its coordinate trace. -/
theorem trace_of_flat_normal (B : MetricAtlas ι E M) (i : ι)
    (H : NormalAtlasData B i) (hz : ∀ x u v, (B.metric i).Γ x u v = 0)
    (x y : E) (C : AffineChord B ((B.chart i).symm x) ((B.chart i).symm y)) :
    C.pos '' times = (B.chart i).symm '' segment ℝ x y := by
  let f := (B.chart i).symm
  have hsrc : MapsTo C.pos (Icc (0:ℝ) 1) (B.chart i).source := by
    intro t ht
    rw [H.source]
    exact mem_univ _
  obtain ⟨γ,hγ,_,hpos⟩ := C.in_chart i 0 1 (by simp [times]) (by simp [times])
    zero_lt_one hsrc
  have hzero (q u v : E) : (RealSpaceFormChart.model (0:ℝ)).Γ q u v = 0 := by
    rw [RealSpaceFormChart.Γ_apply]
    simp
  have hγ' : IsAffine (RealSpaceFormChart.model (0:ℝ)) γ := by
    intro t ht
    have hh := hγ t ht
    rw [hz] at hh
    simpa only [hzero] using hh
  have hseg : γ.pos '' times = segment ℝ x y := by
    have hh := RealSpaceFormChart.affine_image_eq_segment γ
      (show (B.chart i).target ⊆ RealSpaceFormChart.domain (0:ℝ) by
        intro z hz
        simp [RealSpaceFormChart.domain,RealSpaceFormChart.density]) hγ'
    have hx : (B.chart i) (f x) = x := (B.chart i).right_inv (by simp [H.target])
    have hy : (B.chart i) (f y) = y := (B.chart i).right_inv (by simp [H.target])
    calc
      _ = segment ℝ (B.chart i (C.pos 0)) (B.chart i (C.pos 1)) := hh
      _ = _ := by rw [C.start,C.finish,hx,hy]
  calc
    _ = f '' (γ.pos '' times) := by
      rw [image_image]
      apply image_congr
      intro t ht
      change C.pos t = f (γ.pos t)
      rw [hpos t ht]
      simp only [sub_zero,one_mul,zero_add]
      exact ((B.chart i).left_inv (hsrc ht)).symm
    _ = _ := by rw [hseg]


section GlobalFlat

variable [CompleteSpace M] [SimplyConnectedSpace M]

/-- The flat case of the global compact-hull converse. The centered
normal chart is derived from completeness, and its flat symbols are
derived from curvature rather than assumed. -/
theorem compact_hull_of_flat
    (hs : SmoothTransitions A)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
    (hflat : ∀ i x, x ∈ (A.chart i).target → ∀ a b c, riemann (A.metric i).Γ x a b c = 0)
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)
    (S : Set M) (hS : S.Finite) : IsCompact (hull A S) := by
  classical
  have hsec : OriginalNonpositive A := by
    intro i x hx v w
    rw [← riemann_jacobi,hflat i x hx]
    simp
  let G := constructedExponentialChart A hs hΓ hsec hdist
  let Q := fun p => (G p).chart
  let B := extend hs Q
  let i : ι ⊕ M := Sum.inr (Classical.choice (inferInstance : Nonempty M))
  have hΓ₂ (j x) (hx : x ∈ (A.chart j).target) : ContDiffAt ℝ 2 (A.metric j).Γ x :=
    (hΓ j x hx).of_le (WithTop.coe_le_coe.mpr le_top)
  have hi (p : M) : NormalAtlasData B (Sum.inr p) := normalAtlasData hs G hg hΓ₂ hdist p
  have hcenter (p : M) : (B.chart (Sum.inr p)).symm 0 = p := (G p).center
  have hi' : NormalAtlasData B i := hi _
  have hflat' : ∀ x v w, curvatureOperator (B.metric i).Γ x v w = 0 := by
    intro x
    have hx : x ∈ (B.chart i).target := by simp [hi'.target]
    exact curvature_zero_in_extension A hs Q (fun j y hy => (hΓ j y hy).differentiableAt (by simp))
      hflat i x hx ((hi'.smoothSymbols.differentiable (by norm_num)) x)
  have hz : ∀ x u v, (B.metric i).Γ x u v = 0 :=
    flat_normal_symbols (B.metric i) ((B.domain i).trans hi'.target)
      hi'.smoothSymbols hi'.metricZero hi'.radial hflat'
  have hB (x y : M) : dist x y = B.pathLengthDistance x y :=
    A.dist_eq_pathLengthDistance_of_chart_extension B Sum.inl (fun _ => rfl)
      (fun _ => rfl) hdist x y
  let g := constructedInterpolation A hs hg hΓ hsec hdist
  have hchar := constructedInterpolation_eq_iff_dist A hs hg hΓ hsec hdist
  have hexA (x y : M) : ∃ C : AffineChord A x y, C.Minimizing := by
    obtain ⟨C,hC,_⟩ := exists_original_minimizer A hs Q Sum.inr hi hcenter hdist x y
    exact ⟨C,hC⟩
  have hexB (x y : M) : ∃ C : AffineChord B x y, C.Minimizing :=
    exists_minimizing_affineChord_of_global_normal_atlas B Sum.inr hi hcenter x y
  have hAB : hull A S = hull B S := by
    rw [hull_eq_interpolation A hdist g hchar hexA S,
      hull_eq_interpolation B hB g hchar hexB S]
  let f := (B.chart i).symm
  let V := (B.chart i) '' S
  have hVS : f '' V = S := by
    ext x
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,he⟩
      have h : f (B.chart i y) = y := (B.chart i).left_inv (by simp [hi'.source])
      exact (h.symm.trans he) ▸ hy
    · intro hx
      exact ⟨B.chart i x,⟨x,hx,rfl⟩,(B.chart i).left_inv (by simp [hi'.source])⟩
  rw [hAB, ← hVS]
  apply compact_hull_of_global_projective_chart B (convex_univ) (subset_univ _) (hS.image _)
  · simpa only [hi'.target] using (B.chart i).continuousOn_symm
  · intro x _ y _
    obtain ⟨C,hC⟩ := hexB (f x) (f y)
    exact ⟨⟨C,hC⟩,fun D _ => trace_of_flat_normal B i hi' hz x y D⟩

end GlobalFlat

#print axioms KKM.SymmetricHadamardHull.flat_normal_metric
#print axioms KKM.SymmetricHadamardHull.flat_normal_symbols
#print axioms KKM.SymmetricHadamardHull.curvature_zero_in_extension
#print axioms KKM.SymmetricHadamardHull.trace_of_flat_normal
#print axioms KKM.SymmetricHadamardHull.compact_hull_of_flat

end KKM.SymmetricHadamardHull
