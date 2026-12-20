import WeylJacobiCompression

/-! The two compression formulas and the quadratic Weyl remainder at a join. -/

open Filter
open scoped BigOperators RealInnerProductSpace Topology

namespace KKM.CoordinateWeylJoin

open CoordinateCurvature CovariantJacobi ParallelJacobi ShortGeodesicChart WeylJacobiCompression

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev Coord (ι : Type*) := ι → ℝ

omit [DecidableEq ι] in
theorem metricPairing_symmetric {g : Coord ι → Matrix ι ι ℝ} {x : Coord ι}
    (hp : (g x).PosDef) (u v : Coord ι) : metricPairing g x u v = metricPairing g x v u := by
  have hs (i j : ι) : g x i j = g x j i := by
    simpa using congrFun (congrFun hp.isHermitian.eq j) i
  simp only [metricPairing_eq_dotProduct, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs j i]
  ring

omit [DecidableEq ι] in
theorem metricPairing_positive {g : Coord ι → Matrix ι ι ℝ} {x : Coord ι}
    (hp : (g x).PosDef) {v : Coord ι} (hv : v ≠ 0) : 0 < metricPairing g x v v := by
  rw [metricPairing_eq_dotProduct]
  simpa only [star_trivial, RCLike.re_to_real] using hp.re_dotProduct_pos hv

omit [DecidableEq ι] in
/-- A positive-definite matrix supplies a pointwise orthonormal basis for the
contraction, using the metric norm only inside this existence proof. -/
theorem exists_metricFrame {g : Coord ι → Matrix ι ι ℝ} {x : Coord ι}
    (hp : (g x).PosDef) : ∃ e : ι → Coord ι, MetricFrame (metricPairing g x) e := by
  obtain ⟨e, hu, he⟩ : ∃ e : ι → Coord ι,
      (∀ i, metricPairing g x (e i) (e i) = 1) ∧
      (∀ v, ∑ i, metricPairing g x (e i) v • e i = v) := by
    letI metricNorm : NormedAddCommGroup (ι → ℝ) := Matrix.NormedAddCommGroup.ofMatrix hp
    letI : SeminormedAddCommGroup (ι → ℝ) := metricNorm.toSeminormedAddCommGroup
    letI : InnerProductSpace ℝ (ι → ℝ) := Matrix.InnerProductSpace.ofMatrix hp
    have hc : Module.finrank ℝ (Coord ι) = Fintype.card ι := Module.finrank_fintype_fun_eq_card ℝ
    let b := (stdOrthonormalBasis ℝ (Coord ι)).reindex ((finCongr hc).trans (Fintype.equivFin ι).symm)
    have hi (v w : Coord ι) : ⟪v, w⟫ = metricPairing g x v w := by
      rw [metricPairing_eq_dotProduct]
      change dotProduct (Matrix.mulVec (g x) w) (star v) = dotProduct v (Matrix.mulVec (g x) w)
      rw [star_trivial, dotProduct_comm]
    let e : ι → Coord ι := fun i => b i
    have hu (i : ι) : metricPairing g x (e i) (e i) = 1 := by
      calc
        _ = ⟪b i, b i⟫ := (hi _ _).symm
        _ = 1 := by rw [real_inner_self_eq_norm_sq, b.norm_eq_one]; norm_num
    have he (v : Coord ι) : ∑ i, metricPairing g x (e i) v • e i = v := by
      simpa only [hi, e] using b.sum_repr' v
    exact ⟨e, hu, he⟩
  exact ⟨e, ⟨hu, he⟩⟩

/-- For the coordinate Levi-Civita connection the Ricci contraction is
self-adjoint for the metric at the point. -/
theorem metric_ricci_self_adjoint {g : Coord ι → Matrix ι ι ℝ} {x : Coord ι}
    (hpos : ∀ᶠ y in 𝓝 x, (g y).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x)
    (e : ι → Coord ι) (u v : Coord ι) :
    let B := metricPairing g x
    let A := ricci (metricChristoffel g) x e
    B (A u) v = B u (A v) := by
  simp only [ricci, ContinuousLinearMap.sum_apply, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => metric_jacobi_self_adjoint hpos hg (e i) u v)

/-- The incoming and outgoing Jacobi operators from the matrix metric,
with their respective Weyl terms. -/
theorem coordinate_join_compressions {g : Coord ι → Matrix ι ι ℝ} {x : Coord ι}
    (hp : (g x).PosDef) (e : ι → Coord ι) {U T : Coord ι}
    (hU : metricPairing g x U U = 1) (hT : metricPairing g x T T = 1) :
    let B := metricPairing g x
    let Γ := metricChristoffel g
    let A := ricci Γ x e
    let c := ((Fintype.card ι : ℝ) - 2)⁻¹
    curvatureOperator Γ x U T =
      c • project B U (A (project B U T)) + jacobiScalar B e A U • project B U T +
        weyl B Γ x e T U U ∧
    curvatureOperator Γ x T (-U) =
      c • project B T (A (project B T (-U))) + jacobiScalar B e A T • project B T (-U) +
        weyl B Γ x e (-U) T T := by
  exact ⟨jacobi_ricci_compression _ _ _ _ (metricPairing_symmetric hp) hU T,
    jacobi_ricci_compression _ _ _ _ (metricPairing_symmetric hp) hT (-U)⟩

section Transverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem riemann_neg_first (Γ : Symbols E) (x a b c : E) :
    riemann Γ x (-a) b c = -riemann Γ x a b c := by
  rw [← neg_one_smul ℝ a, riemann_smul_first, neg_one_smul]

private theorem transverse_split (Γ : Symbols E) (x U T D : E) (q : ℝ)
    (hT : T = q • U + D) :
    riemann Γ x (-U) T T = q • riemann Γ x T U U + riemann Γ x (-U) D D := by
  have hm (v : E) : riemann Γ x (-U) T v = riemann Γ x T U v := by
    rw [riemann_neg_first, ← riemann_swap]
  have hd (v : E) : riemann Γ x (-U) T v = riemann Γ x (-U) D v := by
    rw [hT, riemann_add_middle, riemann_smul_middle, riemann_neg_first,
      riemann_same, neg_zero, smul_zero, zero_add]
  conv_lhs => arg 5; rw [hT]
  rw [riemann_add_last, riemann_smul_last, hm U, hd D]

omit [DecidableEq ι] in
/-- The Weyl bound on unit vectors gives the exact transverse-square
bound by rescaling both copies of the transverse vector. -/
theorem weyl_transverse_bound (B : Pairing E) (Γ : Symbols E) (x : E) (e : ι → E)
    {M : ℝ}
    (hW : ∀ a b c d, B a a = 1 → B b b = 1 → B c c = 1 → B d d = 1 →
      |B d (weyl B Γ x e a b c)| ≤ M)
    (hpos : ∀ v ≠ 0, 0 < B v v) {U ν : E} (hU : B U U = 1) (hν : B ν ν = 1)
    (D : E) : |B ν (weyl B Γ x e (-U) D D)| ≤ M * B D D := by
  by_cases hd : D = 0
  · have hw : weyl B Γ x e (-U) 0 0 = 0 := by
      simpa only [zero_smul] using weyl_smul_last B Γ x e (-U) 0 0 0
    simp only [hd, hw, map_zero, ContinuousLinearMap.zero_apply, abs_zero, mul_zero, le_refl]
  let d := Real.sqrt (B D D)
  let v := d⁻¹ • D
  have hposD := hpos D hd
  have hdpos : 0 < d := Real.sqrt_pos.mpr hposD
  have hd₂ : d ^ 2 = B D D := Real.sq_sqrt hposD.le
  have hDv : d • v = D := by
    dsimp only [v]
    rw [smul_smul, mul_inv_cancel₀ hdpos.ne', one_smul]
  have hv : B v v = 1 := by
    dsimp only [v]
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [← hd₂]
    field_simp [hdpos.ne']
    ring
  have hnU : B (-U) (-U) = 1 := by simp only [map_neg, ContinuousLinearMap.neg_apply, neg_neg, hU]
  have h := hW (-U) v v ν hnU hv hv hν
  calc
    |B ν (weyl B Γ x e (-U) D D)|
        = B D D * |B ν (weyl B Γ x e (-U) v v)| := by
          conv_lhs => rw [← hDv, weyl_smul_middle, weyl_smul_last, smul_smul, map_smul, smul_eq_mul]
          rw [abs_mul, ← pow_two, abs_of_nonneg (sq_nonneg d), hd₂]
    _ ≤ M * B D D := by simpa only [mul_comm (B D D)] using mul_le_mul_of_nonneg_left h hposD.le

omit [DecidableEq ι] in
/-- Under vanishing incoming pairing, the signed outgoing pairing has no
term linear in the transverse vector. This uses the full curvature in
the cancellation, including Weyl curvature. -/
theorem join_pairing_eq (B : Pairing E) (Γ : Symbols E) (x : E) (e : ι → E)
    {U T ν : E}
    (hU : B U U = 1) (hνU : B ν U = 0) (hνT : B ν T = 0)
    (hzero : B ν (curvatureOperator Γ x U T) = 0) :
    let D := project B U T
    B ν (curvatureOperator Γ x T (-U)) =
      -(B ν (ricci Γ x e U) / ((Fintype.card ι : ℝ) - 2)) * B D D +
        B ν (weyl B Γ x e (-U) D D) := by
  let D := project B U T
  let q := B U T
  let A := ricci Γ x e
  let S := schouten B e A
  have hT : T = q • U + D := by dsimp only [q, D, project]; abel
  have hUD : B U D = 0 := by
    simp only [D, project, map_sub, map_smul, smul_eq_mul, hU, mul_one, sub_self]
  have hνD : B ν D = 0 := by
    simp only [D, project, map_sub, map_smul, smul_eq_mul, hνU, hνT, mul_zero, sub_zero]
  have he : B ν (curvatureOperator Γ x T (-U)) = B ν (riemann Γ x (-U) D D) := by
    rw [← riemann_jacobi, transverse_split Γ x U T D q hT, map_add, map_smul, smul_eq_mul,
      riemann_jacobi, hzero, mul_zero, zero_add]
  have hS : B ν (S U) = B ν (A U) / ((Fintype.card ι : ℝ) - 2) := by
    simp only [S, schouten_apply, map_sub, map_smul, smul_eq_mul, hνU, mul_zero, sub_zero]
    rw [div_eq_mul_inv, mul_comm]
  have hcomp : B ν (schoutenPart B S (-U) D D) = -B ν (S U) * B D D := by
    simp only [schoutenPart, map_sub, map_add, map_smul, map_neg,
      ContinuousLinearMap.neg_apply, smul_eq_mul, hνU, hνD, hUD, neg_zero, zero_mul, mul_zero,
      sub_zero, add_zero]
    ring
  rw [he]
  change B ν (riemann Γ x (-U) D D) =
    -(B ν (A U) / _) * B D D +
      B ν (riemann Γ x (-U) D D - schoutenPart B S (-U) D D)
  rw [← hS, ← hcomp, map_sub]
  ring

end Transverse

/-- The coordinate small-Weyl join criterion under the two geometric
support pairings. The Weyl bound is the multilinear bound on metric unit
vectors, so the strict margin is independent of the angle at the join. -/
theorem collinear_of_coordinate_small_weyl {g : Coord ι → Matrix ι ι ℝ} {x : Coord ι}
    (hp : (g x).PosDef) (e : ι → Coord ι)
    {U T ν : Coord ι} {M : ℝ}
    (hU : metricPairing g x U U = 1) (hT : metricPairing g x T T = 1)
    (hν : metricPairing g x ν ν = 1)
    (hνU : metricPairing g x ν U = 0) (hνT : metricPairing g x ν T = 0) :
    let B := metricPairing g x
    let Γ := metricChristoffel g
    let A := ricci Γ x e
    (∀ a b c d, B a a = 1 → B b b = 1 → B c c = 1 → B d d = 1 →
      |B d (weyl B Γ x e a b c)| ≤ M) →
    M < B ν (A U) / ((Fintype.card ι : ℝ) - 2) →
    B ν (curvatureOperator Γ x U T) = 0 →
    0 ≤ B ν (curvatureOperator Γ x T (-U)) →
    T = U ∨ T = -U := by
  intro B Γ A hW hMargin hzero hsigned
  change B U U = 1 at hU
  let D := project B U T
  let r := B ν (A U) / ((Fintype.card ι : ℝ) - 2)
  have hEq := join_pairing_eq B Γ x e hU hνU hνT hzero
  have hD : D = 0 := by
    by_contra hne
    have hposD : 0 < B D D := metricPairing_positive hp hne
    have hBd := (abs_le.mp
      (weyl_transverse_bound B Γ x e hW (fun _ hv => metricPairing_positive hp hv) hU hν D)).2
    have hEq' : B ν (curvatureOperator Γ x T (-U)) =
        -r * B D D + B ν (weyl B Γ x e (-U) D D) := hEq
    have hneg : (M - r) * B D D < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hMargin) hposD
    linarith only [hBd, hneg, hEq', hsigned]
  have he : T = B U T • U := sub_eq_zero.mp hD
  have hq : (B U T) ^ 2 = 1 := by
    calc
      _ = B (B U T • U) (B U T • U) := by
        simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, hU, mul_one, pow_two]
      _ = 1 := (congrArg (fun v => B v v) he).symm.trans hT
  rcases (sq_eq_sq_iff_eq_or_eq_neg).mp (hq.trans (one_pow 2).symm) with h | h
  · exact Or.inl (by simpa only [h, one_smul] using he)
  · exact Or.inr (by simpa only [h, neg_one_smul] using he)

end KKM.CoordinateWeylJoin

#print axioms KKM.CoordinateWeylJoin.exists_metricFrame
#print axioms KKM.CoordinateWeylJoin.coordinate_join_compressions
#print axioms KKM.CoordinateWeylJoin.weyl_transverse_bound
#print axioms KKM.CoordinateWeylJoin.join_pairing_eq
#print axioms KKM.CoordinateWeylJoin.collinear_of_coordinate_small_weyl
