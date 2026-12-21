import GibbonsHawkingFrameCompatibility

open Filter Set
open scoped Topology ContDiff Matrix InnerProductSpace
open KKM KKM.GaussLemma KKM.CoordinateCurvature KKM.EinsteinCurvatureJetTransport
open KKM.EinsteinWeylFrameDerivative KKM.CovariantJacobi
open KKM.CoordinateMetricJet KKM.CoordinateRicci KKM.ShortGeodesicChart KKM.EinsteinCurvatureJetTransport

namespace KKM.GibbonsHawkingLinearJet

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

private noncomputable def pullBilinear {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (e : F →L[ℝ] E) (k : G →L[ℝ] H) :
    (E →L[ℝ] E →L[ℝ] G) →L[ℝ] F →L[ℝ] F →L[ℝ] H :=
  let pre := (ContinuousLinearMap.compL ℝ F E G).flip e
  let post := (ContinuousLinearMap.compL ℝ F G H k).comp pre
  (ContinuousLinearMap.compL ℝ F (E →L[ℝ] G) (F →L[ℝ] H) post).comp
    ((ContinuousLinearMap.compL ℝ F E (E →L[ℝ] G)).flip e)

private theorem pullBilinear_apply {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (e : F →L[ℝ] E) (k : G →L[ℝ] H) (B : E →L[ℝ] E →L[ℝ] G) (u v : F) :
    pullBilinear e k B u v = k (B (e u) (e v)) := rfl

noncomputable def affineMap (x : E) (B : F ≃L[ℝ] E) (y : F) : E := x + B y

private theorem affine_hasFDerivAt (x : E) (B : F ≃L[ℝ] E) (y : F) :
    HasFDerivAt (affineMap x B) B.toContinuousLinearMap y := by
  change HasFDerivAt (fun y => x + B y) _ y
  simpa only [zero_add] using (hasFDerivAt_const x y).add B.toContinuousLinearMap.hasFDerivAt

/-- Linear affine rechart of a compatible connection. -/
noncomputable def linearRechart (m : MetricConnection E) (x : E) (B : F ≃L[ℝ] E) :
    MetricConnection F := by
  let q := affineMap x B
  let P := pullBilinear B.toContinuousLinearMap (ContinuousLinearMap.id ℝ ℝ)
  let T := pullBilinear B.toContinuousLinearMap B.symm.toContinuousLinearMap
  refine ⟨q ⁻¹' m.domain, fun y => P (m.g (q y)), fun y => T (m.Γ (q y)),
    fun y => P.comp ((m.dg (q y)).comp B.toContinuousLinearMap), ?_, ?_, ?_, ?_⟩
  · intro y hy
    have hP : HasFDerivAt (⇑P) P (m.g (q y)) :=
      ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] ℝ)
        (F := F →L[ℝ] F →L[ℝ] ℝ) P
    have hm : HasFDerivAt (fun z : F => m.g (q z))
        ((m.dg (q y)).comp B.toContinuousLinearMap) y :=
      HasFDerivAt.comp (𝕜 := ℝ) (E := F) (F := E) (G := E →L[ℝ] E →L[ℝ] ℝ)
        y (m.deriv _ hy) (affine_hasFDerivAt x B y)
    exact HasFDerivAt.comp (𝕜 := ℝ) (E := F) (F := E →L[ℝ] E →L[ℝ] ℝ)
      (G := F →L[ℝ] F →L[ℝ] ℝ) y hP hm
  · intro y hy u v
    exact m.symmetric _ hy (B u) (B v)
  · intro y hy u v
    change B.symm (m.Γ (q y) (B u) (B v)) = B.symm (m.Γ (q y) (B v) (B u))
    rw [m.torsion_free _ hy]
  · intro y hy u v w
    change m.dg (q y) (B u) (B v) (B w) =
      m.g (q y) (B (B.symm (m.Γ (q y) (B u) (B v)))) (B w) +
        m.g (q y) (B v) (B (B.symm (m.Γ (q y) (B u) (B w))))
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using m.compatible _ hy (B u) (B v) (B w)

private theorem gamma_deriv (m : MetricConnection E) (x : E) (B : F ≃L[ℝ] E)
    (y : F) (h : DifferentiableAt ℝ m.Γ (affineMap x B y)) :
    fderiv ℝ (linearRechart m x B).Γ y =
      (pullBilinear B.toContinuousLinearMap B.symm.toContinuousLinearMap).comp
        ((fderiv ℝ m.Γ (affineMap x B y)).comp B.toContinuousLinearMap) := by
  let T := pullBilinear B.toContinuousLinearMap B.symm.toContinuousLinearMap
  have hm : HasFDerivAt m.Γ (fderiv ℝ m.Γ (affineMap x B y)) (affineMap x B y) :=
    DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (E := E) (F := E →L[ℝ] E →L[ℝ] E) h
  have hd : HasFDerivAt (fun z : F => m.Γ (affineMap x B z))
      ((fderiv ℝ m.Γ (affineMap x B y)).comp B.toContinuousLinearMap) y :=
    HasFDerivAt.comp (𝕜 := ℝ) (E := F) (F := E) (G := E →L[ℝ] E →L[ℝ] E)
      y hm (affine_hasFDerivAt x B y)
  have ht : HasFDerivAt (⇑T) T (m.Γ (affineMap x B y)) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] E)
      (F := F →L[ℝ] F →L[ℝ] F) T
  exact (HasFDerivAt.comp (𝕜 := ℝ) (E := F) (F := E →L[ℝ] E →L[ℝ] E)
    (G := F →L[ℝ] F →L[ℝ] F) y ht hd).fderiv

theorem riemann_linear (m : MetricConnection E) (x : E) (B : F ≃L[ℝ] E)
    (y : F) (h : DifferentiableAt ℝ m.Γ (affineMap x B y)) (a b c : F) :
    B (riemann (linearRechart m x B).Γ y a b c) =
      riemann m.Γ (affineMap x B y) (B a) (B b) (B c) := by
  rw [riemann, gamma_deriv m x B y h]
  change B (B.symm (fderiv ℝ m.Γ (affineMap x B y) (B a) (B b) (B c)) -
      B.symm (fderiv ℝ m.Γ (affineMap x B y) (B b) (B a) (B c)) +
      B.symm (m.Γ (affineMap x B y) (B a) (B (B.symm (m.Γ (affineMap x B y) (B b) (B c))))) -
      B.symm (m.Γ (affineMap x B y) (B b) (B (B.symm (m.Γ (affineMap x B y) (B a) (B c)))))) = _
  simp only [map_sub, map_add, ContinuousLinearEquiv.apply_symm_apply, riemann]

private theorem rechart_smooth (m : MetricConnection E) (x : E) (B : F ≃L[ℝ] E)
    (y : F) (h : ContDiffAt ℝ 2 m.Γ (affineMap x B y)) :
    ContDiffAt ℝ 2 (linearRechart m x B).Γ y := by
  let T := pullBilinear B.toContinuousLinearMap B.symm.toContinuousLinearMap
  have hT : ContDiffAt ℝ 2 (⇑T) (m.Γ (affineMap x B y)) :=
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] E)
      (F := F →L[ℝ] F →L[ℝ] F) T).contDiffAt
  have hq : ContDiffAt ℝ 2 (affineMap x B) y :=
    contDiffAt_const.add B.contDiff.contDiffAt
  change ContDiffAt ℝ 2 (fun z : F => T (m.Γ (affineMap x B z))) y
  exact hT.comp y (h.comp y hq)

private theorem line_deriv (y X : F) : HasDerivAt (fun t : ℝ => y + t • X) X 0 := by
  simpa using (hasDerivAt_const (x := (0 : ℝ)) y).add
    ((hasDerivAt_id (0 : ℝ)).smul_const X)

private theorem parallel_deriv (a v : F) :
    HasDerivAt (fun t : ℝ => a - t • v) (-v) 0 := by
  simpa using (hasDerivAt_const (x := (0 : ℝ)) a).sub
    ((hasDerivAt_id (0 : ℝ)).smul_const v)

/-- Covariant curvature differentiation commutes with an affine linear rechart. -/
theorem loweredCov_linear (m : MetricConnection E) (x : E) (B : F ≃L[ℝ] E)
    (y : F) (hy : affineMap x B y ∈ m.domain)
    (h : ContDiffAt ℝ 2 m.Γ (affineMap x B y)) (X a b c d : F) :
    loweredCov (linearRechart m x B) y X a b c d =
      loweredCov m (affineMap x B y) (B X) (B a) (B b) (B c) (B d) := by
  let n := linearRechart m x B
  have hyn : y ∈ n.domain := hy
  have hn := rechart_smooth m x B y h
  let l : ℝ → F := fun t => y + t • X
  let A : F → ℝ → F := fun v t => v - t • n.Γ y X v
  have hl : HasDerivAt l X 0 := line_deriv _ _
  have hl0 : l 0 = y := by simp [l]
  have hA (v : F) : HasDerivAt (A v) (-n.Γ y X v) 0 := parallel_deriv _ _
  have hA0 (v : F) : A v 0 = v := by simp [A]
  have hs := hasDerivAt_loweredRiemann_parallel
    (q := l) (a := A a) (b := A b) (c := A c) (d := A d) n hl hl0 hyn hn
    (by simpa only [hA0] using hA a) (by simpa only [hA0] using hA b)
    (by simpa only [hA0] using hA c) (by simpa only [hA0] using hA d)
  have hB (v : F) : HasDerivAt (fun t => B (A v t))
      (-m.Γ (affineMap x B y) (B X) (B v)) 0 := by
    have hh := B.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hA v)
    change HasDerivAt (fun t => B (A v t))
      (B (-(B.symm (m.Γ (affineMap x B y) (B X) (B v))))) 0 at hh
    simpa only [map_neg, ContinuousLinearEquiv.apply_symm_apply] using hh
  have hql : HasDerivAt (fun t => affineMap x B (l t)) (B X) 0 :=
    (affine_hasFDerivAt x B y).comp_hasDerivAt_of_eq 0 hl hl0.symm
  have ht := hasDerivAt_loweredRiemann_parallel
    (q := fun t => affineMap x B (l t)) (a := fun t => B (A a t))
    (b := fun t => B (A b t)) (c := fun t => B (A c t)) (d := fun t => B (A d t)) m hql
    (by simp only [hl0]) hy h
    (by simpa only [hA0] using hB a) (by simpa only [hA0] using hB b)
    (by simpa only [hA0] using hB c) (by simpa only [hA0] using hB d)
  have heq : (fun t => n.g (l t) (A c t) (riemann n.Γ (l t) (A a t) (A b t) (A d t))) =ᶠ[𝓝 0]
      (fun t => m.g (affineMap x B (l t)) (B (A c t))
        (riemann m.Γ (affineMap x B (l t)) (B (A a t)) (B (A b t)) (B (A d t)))) := by
    have hh : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ m.Γ (affineMap x B z) :=
      (affine_hasFDerivAt x B y).continuousAt.tendsto.eventually
        ((h.eventually (by decide)).mono fun _ hz => hz.differentiableAt (by decide))
    have ht' : Tendsto l (𝓝 0) (𝓝 y) := by simpa only [hl0] using hl.continuousAt.tendsto
    filter_upwards [ht'.eventually hh] with t ht
    change m.g (affineMap x B (l t)) (B (A c t))
      (B (riemann n.Γ (l t) (A a t) (A b t) (A d t))) = _
    rw [riemann_linear m x B (l t) ht]
  have hs' := heq.hasDerivAt_iff.mp hs
  have hu := hs'.unique ht
  simpa only [loweredCov, hl0, hA0] using hu

/-- The marked jet in the affine rechart is the original jet in the transported frame. -/
theorem frameConnectionJet_linear {I : Type} [Fintype I] [DecidableEq I]
    (m : MetricConnection E) (x : E) (B : Coords (Option I) ≃L[ℝ] E)
    (hx : x ∈ m.domain) (h : ContDiffAt ℝ 2 m.Γ x) :
    frameConnectionJet m x (fun i => B (axis i)) =
      connectionJet (linearRechart m x B) 0 := by
  have ha : affineMap x B 0 = x := by simp [affineMap]
  have hd : DifferentiableAt ℝ m.Γ (affineMap x B 0) := by
    rw [ha]
    exact h.differentiableAt (by decide)
  apply Prod.ext
  · funext a b c d
    change m.g x (B (axis c)) (riemann m.Γ x (B (axis a)) (B (axis b)) (B (axis d))) =
      m.g (affineMap x B 0) (B (axis c))
        (B (riemann (linearRechart m x B).Γ 0 (axis a) (axis b) (axis d)))
    rw [riemann_linear m x B 0 hd, ha]
  · funext j a b c d
    change loweredCov m x (B (axis j)) (B (axis a)) (B (axis b)) (B (axis c)) (B (axis d)) =
      loweredCov (linearRechart m x B) 0 (axis j) (axis a) (axis b) (axis c) (axis d)
    exact ((loweredCov_linear m x B 0 (by rw [ha]; exact hx)
      (by rw [ha]; exact h) (axis j) (axis a) (axis b) (axis c) (axis d)).trans
        (by rw [ha])).symm

/-- Coordinate entries of the original metric in a linear affine frame. -/
noncomputable def frameMetric {I : Type} [Fintype I] [DecidableEq I] (m : MetricConnection E) (x : E)
    (B : Coords I ≃L[ℝ] E) : Coords I → Mat I :=
  fun y i j => m.g (affineMap x B y) (B (axis i)) (B (axis j))

theorem frameMetric_pairing {I : Type} [Fintype I] [DecidableEq I]
    (m : MetricConnection E) (x : E) (B : Coords I ≃L[ℝ] E) (y u v : Coords I) :
    metricPairing (frameMetric m x B) y u v =
      m.g (affineMap x B y) (B u) (B v) := by
  have hs (w : Coords I) : ∑ i, w i • axis i = w := by
    ext j
    simp [axis, Pi.single_apply, mul_ite]
  rw [metricPairing_eq_dotProduct]
  conv_rhs => rw [← hs u, ← hs v]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  simp only [dotProduct, Matrix.mulVec, frameMetric, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem frameMetric_posDef {I : Type} [Fintype I] [DecidableEq I]
    (m : MetricConnection E) (x : E) (B : Coords I ≃L[ℝ] E) (y : Coords I)
    (hy : affineMap x B y ∈ m.domain)
    (hp : ∀ v : E, v ≠ 0 → 0 < m.g (affineMap x B y) v v) :
    (frameMetric m x B y).PosDef := by
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    change star (m.g (affineMap x B y) (B (axis j)) (B (axis i))) = _
    simpa only [star_trivial, frameMetric] using
      (m.symmetric _ hy (B (axis j)) (B (axis i)))
  · intro v hv
    have hv' : B v ≠ 0 := fun h => hv (B.injective (by simpa only [map_zero] using h))
    have hh := hp (B v) hv'
    rw [← frameMetric_pairing m x B y v v, metricPairing_eq_dotProduct] at hh
    simpa only [star_trivial] using hh

theorem frameMetric_smooth {I : Type} [Fintype I] [DecidableEq I]
    (m : MetricConnection E) (x : E) (B : Coords I ≃L[ℝ] E) (y : Coords I)
    (h : ContDiffAt ℝ ∞ m.g (affineMap x B y)) (i j : I) :
    ContDiffAt ℝ ∞ (fun z => frameMetric m x B z i j) y := by
  have hq : ContDiffAt ℝ ∞ (affineMap x B) y :=
    contDiffAt_const.add B.contDiff.contDiffAt
  change ContDiffAt ℝ ∞ (fun z => m.g (affineMap x B z) (B (axis i)) (B (axis j))) y
  exact (((h.comp y hq).clm_apply contDiffAt_const).clm_apply contDiffAt_const)

set_option maxHeartbeats 2000000 in
/-- The coordinate curvature jet of the affine metric representative agrees
    with the jet of the original connection in the prescribed frame. -/
theorem frameMetric_jet {I : Type} [Fintype I] [DecidableEq I]
    (m : MetricConnection E) (x : E) (B : Coords (Option I) ≃L[ℝ] E)
    (ho : IsOpen m.domain) (hx : x ∈ m.domain)
    (hp : ∀ y ∈ m.domain, ∀ v : E, v ≠ 0 → 0 < m.g y v v)
    (hg : ∀ y ∈ m.domain, ContDiffAt ℝ ∞ m.g y)
    (hΓ : ContDiffAt ℝ 2 m.Γ x) :
    let g := frameMetric m x B
    let V := (affineMap x B) ⁻¹' m.domain
    let hV : IsOpen V := ho.preimage (continuous_const.add B.continuous)
    let hP : ∀ y ∈ V, (g y).PosDef := fun y hy => frameMetric_posDef m x B y hy (hp _ hy)
    let hG : ∀ y ∈ V, ∀ i j, ContDiffAt ℝ ∞ (fun z => g z i j) y :=
      fun y hy i j => frameMetric_smooth m x B y (hg _ hy) i j
    KKM.EinsteinImageJet.jetAt g hV hP hG 0 (fun i => axis i) =
      frameConnectionJet m x (fun i => B (axis i)) := by
  dsimp only
  let g := frameMetric m x B
  let V := (affineMap x B) ⁻¹' m.domain
  have hV : IsOpen V := ho.preimage (continuous_const.add B.continuous)
  have hP : ∀ y ∈ V, (g y).PosDef := fun y hy => frameMetric_posDef m x B y hy (hp _ hy)
  have hG : ∀ y ∈ V, ∀ i j, ContDiffAt ℝ ∞ (fun z => g z i j) y :=
    fun y hy i j => frameMetric_smooth m x B y (hg _ hy) i j
  let n := linearRechart m x B
  let c := coordinateMetricConnection g V hV hP
    (fun y hy i j => (hG y hy i j).differentiableAt (by decide))
  have ha : affineMap x B 0 = x := by simp [affineMap]
  have h0 : (0 : Coords (Option I)) ∈ V := by change affineMap x B 0 ∈ m.domain; rwa [ha]
  have hd : ∀ᶠ y in 𝓝 (0 : Coords (Option I)), y ∈ n.domain ∧ id y ∈ c.domain ∧
      Function.Surjective (fderiv ℝ id y) ∧ ∀ v, v ≠ 0 → 0 < c.g (id y) v v := by
    filter_upwards [hV.mem_nhds h0] with y hy
    refine ⟨hy, hy, ?_, ?_⟩
    · simpa only [fderiv_id, ContinuousLinearMap.coe_id] using (Function.surjective_id : Function.Surjective (id : Coords (Option I) → _))
    · intro v hv
      change 0 < metricPairing g y v v
      exact KKM.CoordinateWeylJoin.metricPairing_positive (hP y hy) hv
  have hm : ContDiffAt ℝ 2 c.Γ (id 0) :=
    metricChristoffel_contDiffAt_succ (n := 2) (hP 0 h0)
      (fun i j => (hG 0 h0 i j).of_le (by decide : (3 : WithTop ℕ∞) ≤ ∞))
  have hn : ContDiffAt ℝ 2 n.Γ 0 := rechart_smooth m x B 0 (by rwa [ha])
  have he : ∀ᶠ y in 𝓝 (0 : Coords (Option I)), ∀ v w,
      n.g y v w = c.g (id y) (fderiv ℝ id y v) (fderiv ℝ id y w) := by
    filter_upwards [] with y
    intro v w
    change m.g (affineMap x B y) (B v) (B w) = _
    simp only [fderiv_id, ContinuousLinearMap.id_apply, id_eq]
    exact (frameMetric_pairing m x B y v w).symm
  have hh := frameConnectionJet_change c n contDiffAt_id hm hn hd he
  have hh' : frameConnectionJet c 0 (fun i => axis i) = connectionJet n 0 := by
    simpa only [id_eq, fderiv_id, ContinuousLinearMap.id_apply] using hh
  exact hh'.trans (frameConnectionJet_linear m x B hx hΓ).symm

open KKM.EinsteinJetIncidence (tailIndex CyclicFrame cyclicDet ResidualGood)
open KKM.EinsteinJetGeneralDimension (Axis)
open KKM.EinsteinFiveDensity (reindex)
open KKM.EinsteinPrescribedOneJet (JetOn CompatibleJetOn variationCoordinatesOn)
open KKM.ManifoldLength (SmoothRiemannianAtlas)
open KKM.GibbonsHawkingFrameJet (frameJet)
open KKM.GibbonsHawkingFrameCompatibility

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The coordinate axes, in their prescribed order, mapped to the physical frame. -/
noncomputable def frameEquiv {k : ℕ} (F : H ≃L[ℝ] H)
    (C : H ≃ₗ[ℝ] Coords (Axis k)) : Coords (Option (Fin (k+3))) ≃L[ℝ] H :=
  ((((LinearEquiv.funCongrLeft ℝ ℝ (tailIndex k).symm).trans C.symm).trans
    F.toLinearEquiv)).toContinuousLinearEquiv

theorem frameEquiv_axis {k : ℕ} (F : H ≃L[ℝ] H)
    (C : H ≃ₗ[ℝ] Coords (Axis k)) (i : Option (Fin (k+3))) :
    frameEquiv F C (axis i) = F (C.symm (axis (tailIndex k i))) := by
  change F (C.symm ((LinearEquiv.funCongrLeft ℝ ℝ (tailIndex k).symm) (axis i))) = _
  congr 2
  ext a
  simp [LinearEquiv.funCongrLeft, axis, Pi.single_apply, Equiv.symm_apply_eq]

theorem frameEquiv_pairing {k : ℕ} (m : MetricConnection H) (x : H)
    (F : H ≃L[ℝ] H) (C : H ≃ₗ[ℝ] Coords (Axis k))
    (hF : ∀ a b, m.g x (F a) (F b) = ⟪a,b⟫_ℝ)
    (hC : ∀ a b, C a ⬝ᵥ C b = ⟪a,b⟫_ℝ)
    (v w : Coords (Option (Fin (k+3)))) :
    metricPairing (frameMetric m x (frameEquiv F C)) 0 v w = v ⬝ᵥ w := by
  rw [frameMetric_pairing]
  have hx : affineMap x (frameEquiv F C) 0 = x := by simp [affineMap]
  rw [hx]
  change m.g x
    (F (C.symm ((LinearEquiv.funCongrLeft ℝ ℝ (tailIndex k).symm) v)))
    (F (C.symm ((LinearEquiv.funCongrLeft ℝ ℝ (tailIndex k).symm) w))) = _
  rw [hF, ← hC, C.apply_symm_apply, C.apply_symm_apply]
  exact (Equiv.sum_comp (tailIndex k).symm (fun i => v i * w i))

theorem frameMetric_frameJet {k : ℕ} (m : MetricConnection H) (x : H)
    (F : H ≃L[ℝ] H) (C : H ≃ₗ[ℝ] Coords (Axis k))
    (ho : IsOpen m.domain) (hx : x ∈ m.domain)
    (hp : ∀ y ∈ m.domain, ∀ v : H, v ≠ 0 → 0 < m.g y v v)
    (hg : ∀ y ∈ m.domain, ContDiffAt ℝ ∞ m.g y)
    (hΓ : ContDiffAt ℝ 2 m.Γ x) :
    let B := frameEquiv F C
    let g := frameMetric m x B
    let V := (affineMap x B) ⁻¹' m.domain
    let hV : IsOpen V := ho.preimage (continuous_const.add B.continuous)
    let hP : ∀ y ∈ V, (g y).PosDef := fun y hy => frameMetric_posDef m x B y hy (hp _ hy)
    let hG : ∀ y ∈ V, ∀ i j, ContDiffAt ℝ ∞ (fun z => g z i j) y :=
      fun y hy i j => frameMetric_smooth m x B y (hg _ hy) i j
    KKM.EinsteinImageJet.jetAt g hV hP hG 0 (fun i => axis i) =
      reindex (tailIndex k) (frameJet m x (F.symm.toLinearEquiv.trans C)) := by
  dsimp only
  rw [frameMetric_jet m x (frameEquiv F C) ho hx hp hg hΓ, frameJet_reindex]
  congr 1
  funext i
  rw [frameEquiv_axis]
  rfl

open KKM.GibbonsHawkingFrameJet (frameJetParameter frameJetParameter_reconstruct)
open KKM.NonlinearRicciPullback (einsteinDefect)

set_option maxHeartbeats 4000000 in
/-- The actual jet in a prescribed frame of a smooth Einstein metric belongs
    to the compatible affine slice. The Einstein equation is in the explicit
    affine coordinate representative `frameMetric`. -/
theorem frameJet_compatible {k : ℕ} (m : MetricConnection H) (x : H)
    (F : H ≃L[ℝ] H) (C : H ≃ₗ[ℝ] Coords (Axis k))
    (hF : ∀ a b, m.g x (F a) (F b) = ⟪a,b⟫_ℝ)
    (hC : ∀ a b, C a ⬝ᵥ C b = ⟪a,b⟫_ℝ)
    (ho : IsOpen m.domain) (hx : x ∈ m.domain)
    (hp : ∀ y ∈ m.domain, ∀ v : H, v ≠ 0 → 0 < m.g y v v)
    (hg : ∀ y ∈ m.domain, ContDiffAt ℝ ∞ m.g y)
    (hΓ : ContDiffAt ℝ 2 m.Γ x) (lam : ℝ)
    (he : ∀ᶠ y in 𝓝 (0 : Coords (Option (Fin (k+3)))),
      einsteinDefect (frameMetric m x (frameEquiv F C)) lam y = 0) :
    CompatibleJetOn lam (reindex (tailIndex k) (frameJet m x (F.symm.toLinearEquiv.trans C))) := by
  let B := frameEquiv F C
  let g := frameMetric m x B
  let V := (affineMap x B) ⁻¹' m.domain
  have hV : IsOpen V := ho.preimage (continuous_const.add B.continuous)
  have hP : ∀ y ∈ V, (g y).PosDef := fun y hy => frameMetric_posDef m x B y hy (hp _ hy)
  have hG : ∀ y ∈ V, ∀ i j, ContDiffAt ℝ ∞ (fun z => g z i j) y :=
    fun y hy i j => frameMetric_smooth m x B y (hg _ hy) i j
  have h0 : (0 : Coords (Option (Fin (k+3)))) ∈ V := by
    change affineMap x B 0 ∈ m.domain
    simpa only [affineMap, map_zero, add_zero] using hx
  have hI : ∀ v w, metricPairing g 0 (ContinuousLinearEquiv.refl ℝ _ v)
      (ContinuousLinearEquiv.refl ℝ _ w) = v ⬝ᵥ w :=
    frameEquiv_pairing m x F C hF hC
  have hc := smooth_frame_compatible g 0 lam (ContinuousLinearEquiv.refl ℝ _) hI
    V hV hP hG h0 he
  have hj : KKM.EinsteinImageJet.jetAt g hV hP hG 0 (fun i => axis i) =
      reindex (tailIndex k) (frameJet m x (F.symm.toLinearEquiv.trans C)) :=
    frameMetric_frameJet m x F C ho hx hp hg hΓ
  rw [← hj]
  exact hc

/-- Exact affine parameter of the actual marked metric jet. -/
noncomputable def atlasFrameParameter {k : ℕ} (m : MetricConnection H) (x : H)
    (F : H ≃L[ℝ] H) (C : H ≃ₗ[ℝ] Coords (Axis k)) {lam : ℝ}
    (J₀ : JetOn (Fin (k+3))) (h₀ : CompatibleJetOn lam J₀)
    (hJ : CompatibleJetOn lam
      (reindex (tailIndex k) (frameJet m x (F.symm.toLinearEquiv.trans C)))) :=
  frameJetParameter m x (F.symm.toLinearEquiv.trans C) J₀ h₀ hJ

theorem atlasFrameParameter_reconstruct {k : ℕ} (m : MetricConnection H) (x : H)
    (F : H ≃L[ℝ] H) (C : H ≃ₗ[ℝ] Coords (Axis k)) {lam : ℝ}
    (J₀ : JetOn (Fin (k+3))) (h₀ : CompatibleJetOn lam J₀)
    (hJ : CompatibleJetOn lam
      (reindex (tailIndex k) (frameJet m x (F.symm.toLinearEquiv.trans C)))) :
    J₀ + ((variationCoordinatesOn (ι := Fin (k+3))).symm
      (atlasFrameParameter m x F C J₀ h₀ hJ)).val =
        reindex (tailIndex k) (frameJet m x (F.symm.toLinearEquiv.trans C)) :=
  frameJetParameter_reconstruct m x (F.symm.toLinearEquiv.trans C) J₀ h₀ hJ

theorem reindex_roundtrip {A B : Type} (e : A ≃ B)
    (j : KKM.EinsteinJetSurjectivity.FirstJetOn B ℝ) :
    reindex e.symm (reindex e j) = j := by
  apply Prod.ext
  · funext a b c d
    simp only [reindex, e.apply_symm_apply]
  · funext a b c d f
    simp only [reindex, e.apply_symm_apply]

open KKM.MaximizingHullContact (OrthonormalPair)
open KKM.ShortGeodesicChart
open KKM.EinsteinRepeatedAmbientHull (hull)
open KKM.EinsteinRepeatedMinimizingHull
open KKM.EinsteinJetIncidence (Variation)
open KKM.EinsteinPrescribedOneJet (ParametersOn)

variable [FiniteDimensional ℝ H] [CompleteSpace H]

set_option maxHeartbeats 4000000 in
/-- The explicit affine-coordinate representative of an atlas metric reads
    exactly the original marked curvature and covariant derivative. -/
theorem atlas_frameMetric_jet {ι M : Type} [TopologicalSpace M] {k : ℕ}
    (D : SmoothRiemannianAtlas ι H M) (i : ι) (p : M)
    (hp : p ∈ (D.chart i).source) (F : H ≃L[ℝ] H)
    (C : H ≃ₗ[ℝ] Coords (Axis k)) :
    let m := D.toMetricAtlas.metric i
    let x := D.chart i p
    let B := frameEquiv F C
    let g := frameMetric m x B
    let V := (affineMap x B) ⁻¹' m.domain
    ∃ (ho : IsOpen V) (hp' : ∀ y ∈ V, (g y).PosDef)
      (hg : ∀ y ∈ V, ∀ a b, ContDiffAt ℝ ∞ (fun z => g z a b) y),
      KKM.EinsteinImageJet.jetAt g ho hp' hg 0 (fun a => axis a) =
        reindex (tailIndex k) (frameJet m x (F.symm.toLinearEquiv.trans C)) := by
  dsimp only
  let m := D.toMetricAtlas.metric i
  let x := D.chart i p
  have ho : IsOpen m.domain := D.toMetricAtlas.domain i ▸ (D.chart i).open_target
  have hx : x ∈ m.domain := (D.toMetricAtlas.domain i).symm ▸ (D.chart i).map_source hp
  have hpos : ∀ y ∈ m.domain, ∀ v : H, v ≠ 0 → 0 < m.g y v v :=
    fun y hy => D.toMetricAtlas.positive i y ((D.toMetricAtlas.domain i) ▸ hy)
  have hg : ∀ y ∈ m.domain, ContDiffAt ℝ ∞ m.g y :=
    fun y hy => D.g_smooth i y ((D.toMetricAtlas.domain i) ▸ hy)
  have hΓ : ContDiffAt ℝ 2 m.Γ x :=
    (m.christoffel_smooth ho hg hpos x hx).of_le (WithTop.coe_le_coe.mpr le_top)
  let B := frameEquiv F C
  let g := frameMetric m x B
  let V := (affineMap x B) ⁻¹' m.domain
  have hV : IsOpen V := ho.preimage (continuous_const.add B.continuous)
  have hP : ∀ y ∈ V, (g y).PosDef := fun y hy => frameMetric_posDef m x B y hy (hpos _ hy)
  have hG : ∀ y ∈ V, ∀ a b, ContDiffAt ℝ ∞ (fun z => g z a b) y :=
    fun y hy a b => frameMetric_smooth m x B y (hg _ hy) a b
  exact ⟨hV, hP, hG, frameMetric_frameJet m x F C ho hx hpos hg hΓ⟩

set_option maxHeartbeats 4000000 in
/-- The marked compatible parameter is unique. The equation is in the
    prescribed frame, with no change of the ambient manifold. -/
theorem atlas_parameter_exists_unique {ι M : Type} [TopologicalSpace M]
    {k : ℕ} (D : SmoothRiemannianAtlas ι H M) (i : ι) (p : M)
    (hp : p ∈ (D.chart i).source) (F : H ≃L[ℝ] H)
    (C : H ≃ₗ[ℝ] Coords (Axis k))
    (hF : ∀ a b, D.g i (D.chart i p) (F a) (F b) = ⟪a,b⟫_ℝ)
    (hC : ∀ a b, C a ⬝ᵥ C b = ⟪a,b⟫_ℝ) (lam : ℝ)
    (he : ∀ᶠ y in 𝓝 (0 : Coords (Option (Fin (k+3)))),
      einsteinDefect (frameMetric (D.toMetricAtlas.metric i) (D.chart i p)
        (frameEquiv F C)) lam y = 0)
    (J₀ : JetOn (Fin (k+3))) (h₀ : CompatibleJetOn lam J₀) :
    ∃! θ : KKM.EinsteinPrescribedOneJet.ParametersOn (Fin (k+3)),
      J₀ + ((variationCoordinatesOn (ι := Fin (k+3))).symm θ).val =
        reindex (tailIndex k) (frameJet (D.toMetricAtlas.metric i) (D.chart i p)
          (F.symm.toLinearEquiv.trans C)) := by
  let m := D.toMetricAtlas.metric i
  let x := D.chart i p
  have ho : IsOpen m.domain := D.toMetricAtlas.domain i ▸ (D.chart i).open_target
  have hx : x ∈ m.domain := (D.toMetricAtlas.domain i).symm ▸ (D.chart i).map_source hp
  have hpos : ∀ y ∈ m.domain, ∀ v : H, v ≠ 0 → 0 < m.g y v v :=
    fun y hy => D.toMetricAtlas.positive i y ((D.toMetricAtlas.domain i) ▸ hy)
  have hg : ∀ y ∈ m.domain, ContDiffAt ℝ ∞ m.g y :=
    fun y hy => D.g_smooth i y ((D.toMetricAtlas.domain i) ▸ hy)
  have hΓ : ContDiffAt ℝ 2 m.Γ x :=
    (m.christoffel_smooth ho hg hpos x hx).of_le (WithTop.coe_le_coe.mpr le_top)
  have hJ := frameJet_compatible m x F C hF hC ho hx hpos hg hΓ lam he
  let θ := atlasFrameParameter m x F C J₀ h₀ hJ
  have ht := atlasFrameParameter_reconstruct m x F C J₀ h₀ hJ
  refine ⟨θ, ht, ?_⟩
  intro θ' hθ'
  apply (variationCoordinatesOn (ι := Fin (k+3))).symm.injective
  apply Subtype.ext
  have hh : J₀ + ((variationCoordinatesOn (ι := Fin (k+3))).symm θ').val =
      J₀ + ((variationCoordinatesOn (ι := Fin (k+3))).symm θ).val := hθ'.trans ht.symm
  exact add_left_cancel hh

set_option maxHeartbeats 4000000 in
/-- The cyclic and residual tests on the reconstructed affine parameter give
    the ordinary ambient hull conclusion, in the original manifold. -/
theorem ambient_hulls_of_affine_parameter {ι M : Type} [TopologicalSpace M] [T2Space M]
    {k : ℕ} (D : SmoothRiemannianAtlas ι H M) (i : ι) (p : M)
    (hp : p ∈ (D.chart i).source) (F : H ≃L[ℝ] H)
    (C : H ≃ₗ[ℝ] Coords (Axis k))
    (hF : ∀ a b, D.g i (D.chart i p) (F a) (F b) = ⟪a,b⟫_ℝ)
    (hC : ∀ a b, C a ⬝ᵥ C b = ⟪a,b⟫_ℝ) (hd : 2 < Module.finrank ℝ H)
    {v w : H} (hv : OrthonormalPair v w)
    (J₀ : JetOn (Fin (k+3)))
    (θ : KKM.EinsteinPrescribedOneJet.ParametersOn (Fin (k+3)))
    (hθ : J₀ + ((variationCoordinatesOn (ι := Fin (k+3))).symm θ).val =
      reindex (tailIndex k) (frameJet (D.toMetricAtlas.metric i) (D.chart i p)
        (F.symm.toLinearEquiv.trans C)))
    {B₀ : Matrix (Axis k) (Axis k) ℝ}
    (hB : CyclicFrame B₀ (C v) (C w))
    (hdet : cyclicDet B₀ (C w) (reindex (tailIndex k).symm
      (J₀ + ((variationCoordinatesOn (ι := Fin (k+3))).symm θ).val)) ≠ 0)
    (hgood : ResidualGood (C v) (C w) (reindex (tailIndex k).symm
      (J₀ + ((variationCoordinatesOn (ι := Fin (k+3))).symm θ).val))) :
    ∃ g : ShortExponential (christoffelAcceleration (D.toMetricAtlas.metric i).Γ) (D.chart i p),
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        let exp := fun v : H => (D.chart i).symm (g.endpoint (D.chart i p,v))
        let G : Set M := {exp ((-r) • F v), exp (r • F v), exp (r • F w)}
        let H' := hull D.toMetricAtlas G
        IsCompact (closure H') ∧ (interior (closure H')).Nonempty ∧ ¬ IsClosed H' ∧
        ∃ q ∈ closure H', q ∉ H' ∧
          ∀ a ∈ closure H', ∀ b ∈ closure H', a ≠ b →
            ∀ C : KKM.ManifoldLength.AffineChord D.toMetricAtlas a b, C.Minimizing →
              ∀ t ∈ Set.Ioo (0 : ℝ) 1, C.pos t ≠ q := by
  rw [hθ, reindex_roundtrip] at hdet hgood
  exact KKM.GibbonsHawkingFrameJet.smooth_radial_hull_of_frameJet D i p hp F hF hd hv C hC _
    hB hdet hgood rfl

end KKM.GibbonsHawkingLinearJet

#print axioms KKM.GibbonsHawkingLinearJet.atlas_frameMetric_jet
#print axioms KKM.GibbonsHawkingLinearJet.frameMetric_jet
#print axioms KKM.GibbonsHawkingLinearJet.frameMetric_frameJet
#print axioms KKM.GibbonsHawkingLinearJet.frameJet_compatible
#print axioms KKM.GibbonsHawkingLinearJet.atlas_parameter_exists_unique
#print axioms KKM.GibbonsHawkingLinearJet.ambient_hulls_of_affine_parameter
