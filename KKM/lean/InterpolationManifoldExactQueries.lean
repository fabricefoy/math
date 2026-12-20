import CartanHadamardGlobalEstimates
import InterpolationRauch
import InterpolationDiameterSearch

/-! Exact-query bounds for the interpolation constructed from a complete metric atlas. -/

open Set Metric
open scoped Topology ContDiff InnerProductSpace
namespace KKM.InterpolationManifoldExactQueries

open ManifoldLength CartanHadamardNormalAtlas InterpolationTreeClipping HullStageDescent
open KKM.InterpolationRauch

universe u v w

variable {X : Type u} {E : Type v} {ι : Type w} [MetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [SimplyConnectedSpace X] [CompleteSpace X]
  (A : MetricAtlas ι E X) (hs : SmoothTransitions A)
  (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
  (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
  (hn : OriginalNonpositive A) (hd : ∀ x y, dist x y = A.pathLengthDistance x y)

omit [FiniteDimensional ℝ E] [SimplyConnectedSpace X] [CompleteSpace X] in
private theorem symbols_two (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x) :
    ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).Γ x :=
  fun i x hx => (hΓ i x hx).of_le (WithTop.coe_le_coe.mpr le_top)

/-- The squared comparison and endpoint speed follow from the constructed
normal charts; the lower sectional bound is used only in the upper inequality. -/
theorem constructed_comparison {K : ℝ} (hK : 0 ≤ K)
    (hsec : OriginalSectionalBoundsOn (A := A) univ K) :
    let g := constructedInterpolation A hs hg hΓ hn hd
    SquareComparison g K ∧ EndpointSpeed g := by
  let G := constructedExponentialChart A hs hΓ hn hd
  let B := extend hs (fun b => (G b).chart)
  let hΓ₂ := symbols_two A hΓ
  let hi := normalAtlasData hs G hg hΓ₂ hd
  let hcenter := fun p => (G p).center
  let hN := normalAtlas_nonpositive hs G hg hΓ₂ hn
  have hlocal := normalAtlas_sectionalBounds hs G hg hΓ₂ hsec
  have hc := (global_normal_atlas_cat_zero B Sum.inr hi hcenter hN).lowerSquareComparison
  have h := squareComparisonOn_of_sectionalBounds B hc Sum.inr hi hcenter
    (show SegmentClosed (interpolation_of_global_normal_atlas B Sum.inr hi hcenter hN).interp
      (univ : Set X) from fun _ _ _ _ _ => mem_univ _) hK hlocal
  exact ⟨⟨h.lower, fun b x y t R hx hy => h.upper b (mem_univ _) x (mem_univ _)
    y (mem_univ _) t R hx hy⟩, global_normal_atlas_endpoint_speed B Sum.inr hi hcenter hN⟩

include hs hg hΓ hn hd in
/-- The packing budget in a ball about any chosen center. The model factor
uses the actual scale K D², not its uniform upper bound. -/
theorem constructed_packing {K D η : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D) (hη : 0 < η)
    (hsec : OriginalSectionalBoundsOn (A := A) univ K)
    (o : X) (Q : Set X) (hQ : ∀ x ∈ Q, dist o x ≤ D) :
    Oracle.PackingBound Q η
      ((⌈2 * D * (model (Real.sqrt K * D) 1 * ((Module.finrank ℝ E : ℝ) + 1)) / η⌉₊ + 1) ^
        Module.finrank ℝ E) := by
  let G := constructedExponentialChart A hs hΓ hn hd
  let B := extend hs (fun b => (G b).chart)
  let hΓ₂ := symbols_two A hΓ
  have hlocal := normalAtlas_sectionalBounds hs G hg hΓ₂ hsec
  have hrad : SectionalBounds (B.metric (Sum.inr o)) K D := by
    intro z hz v w
    exact hlocal o (mem_univ _) z (mem_univ _) v w
  have ho : (B.chart (Sum.inr o)).symm 0 = o := (G o).center
  apply normal_chart_packing (normalAtlasData hs G hg hΓ₂ hd o)
    (stdOrthonormalBasis ℝ E) hη hK hD hrad
  change ∀ x ∈ Q, dist ((B.chart (Sum.inr o)).symm 0) x ≤ D
  rw [ho]
  exact hQ

/-- The exact diameter-scale factor is the hyperbolic sine ratio, with its
continuous value at zero. -/
theorem model_at_scale (K D : ℝ) :
    model (Real.sqrt K * D) 1 =
      if Real.sqrt K * D = 0 then 1 else
        Real.sinh (Real.sqrt K * D) / (Real.sqrt K * D) := by
  simp only [model, mul_one]

/-- Transfer the exact budgets to the uniform polynomial envelopes. -/
theorem query_counts_uniform {C κ K D ε : ℝ} (hκ : 0 ≤ κ) (hK : 0 ≤ K)
    (hcurv : K * D ^ 2 ≤ κ) (hε : 0 < ε) (hεD : ε < D) (n N a b : ℕ) :
    let u := D / ε
    let B := (2 * C) ^ 2 + 2
    let m := ⌈(2 * C * D / ε) ^ 2⌉₊ + 1
    let η := ε / (4 * (m : ℝ))
    let J := ⌈D / η⌉₊
    let P := (⌈2 * D * (model (Real.sqrt K * D) 1 * ((n : ℝ) + 1)) / η⌉₊ + 1) ^ n
    let L := model (Real.sqrt κ) 1
    let P' := (8 * B * L * ((n : ℝ) + 1) + 2) ^ n * u ^ (3 * n)
    let W := B * (4 * B + 2) * ((N : ℝ) + P') ^ 2 * u ^ 5
    a ≤ m * ((N + P) ^ 2 * (J + 1)) →
    b ≤ m * ((N + P) ^ 2 * (J + 1)) * P →
      (a : ℝ) ≤ W ∧ (N : ℝ) ^ 2 + (b : ℝ) ≤ (N : ℝ) ^ 2 + W * P' := by
  dsimp only
  intro ha hb
  let m := ⌈(2 * C * D / ε) ^ 2⌉₊ + 1
  let η := ε / (4 * (m : ℝ))
  let J := ⌈D / η⌉₊
  let P := (⌈2 * D * (model (Real.sqrt K * D) 1 * ((n : ℝ) + 1)) / η⌉₊ + 1) ^ n
  let L := model (Real.sqrt κ) 1
  let P₀ := (⌈2 * D * (L * ((n : ℝ) + 1)) / η⌉₊ + 1) ^ n
  have hL : 0 < L := zero_lt_one.trans_le (model_one_ge_one _)
  have hη : 0 ≤ η := by dsimp only [η, m]; positivity
  have hD : 0 ≤ D := (hε.trans hεD).le
  have hscale : Real.sqrt K * D ≤ Real.sqrt κ := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Real.sqrt_nonneg _)
    rw [mul_pow, Real.sq_sqrt hK, Real.sq_sqrt hκ]
    exact hcurv
  have hmodel : model (Real.sqrt K * D) 1 ≤ L :=
    model_one_mono (mul_nonneg (Real.sqrt_nonneg _) hD) hscale
  have hP : P ≤ P₀ := by
    dsimp only [P, P₀]
    apply Nat.pow_le_pow_left
    apply Nat.add_le_add_right
    apply Nat.ceil_mono
    gcongr
  have ha' : a ≤ m * ((N + P₀) ^ 2 * (J + 1)) :=
    ha.trans (by gcongr)
  have hb' : b ≤ m * ((N + P₀) ^ 2 * (J + 1)) * P₀ :=
    hb.trans (by gcongr)
  obtain ⟨hq, hq'⟩ := query_counts_le_polynomial (C := C) hL hε hεD n N
  have ha'' : (a : ℝ) ≤ (m : ℝ) * (((N : ℝ) + P₀) ^ 2 * ((J : ℝ) + 1)) := by
    exact_mod_cast ha'
  have hb'' : (b : ℝ) ≤ (m : ℝ) * (((N : ℝ) + P₀) ^ 2 * ((J : ℝ) + 1)) * (P₀ : ℝ) := by
    exact_mod_cast hb'
  exact ⟨ha''.trans hq, (add_le_add_left hb'' _).trans hq'⟩

/-- A single curvature-scale constant for the depth and query bounds. -/
noncomputable def depthConstant.{z} (κ : ℝ) (hκ : 0 ≤ κ) : ℝ :=
  (hausdorff_depth_logFree_of_squareComparison.{z} κ hκ).choose

theorem depthConstant_pos.{z} (κ : ℝ) (hκ : 0 ≤ κ) : 0 < depthConstant.{z} κ hκ :=
  (hausdorff_depth_logFree_of_squareComparison.{z} κ hκ).choose_spec.1

theorem depthConstant_spec.{z} (κ : ℝ) (hκ : 0 ≤ κ) :
    ∀ {Y : Type z} [MetricSpace Y] {g : Interpolation Y} {S : Set Y} {K : ℝ},
      0 ≤ K → SquareComparison g K → EndpointSpeed g → IsCompact S →
      K * (diam S) ^ 2 ≤ κ → ∀ m : ℕ,
        hausdorffDist (stage g.interp S m) (closure (hull g.interp S)) ≤
          min (diam S) (depthConstant.{z} κ hκ * diam S / Real.sqrt ((m : ℝ) + 1)) :=
  (hausdorff_depth_logFree_of_squareComparison.{z} κ hκ).choose_spec.2

include hs hg hΓ hn hd in
/-- The logarithm-free depth bound for the same constructed interpolation. -/
theorem constructed_depth_logFree {κ K : ℝ} (hκ : 0 ≤ κ) (hK : 0 ≤ K)
    (hsec : OriginalSectionalBoundsOn (A := A) univ K) {S : Set X}
    (hS : IsCompact S) (hcurv : K * (diam S) ^ 2 ≤ κ) (m : ℕ) :
    let g := constructedInterpolation A hs hg hΓ hn hd
    hausdorffDist (stage g.interp S m) (closure (hull g.interp S)) ≤
      min (diam S) (depthConstant.{u} κ hκ * diam S / Real.sqrt ((m : ℝ) + 1)) :=
  let h := constructed_comparison A hs hg hΓ hn hd hK hsec
  depthConstant_spec.{u} κ hκ hK h.1 h.2 hS hcurv m

/-- The exact-query algorithm on the constructed minimizing interpolation.
The packing budget uses the actual diameter scale, and the center is the
first generator. The constant is uniform over all dimensions and atlases. -/
theorem manifold_oracle_at_depthConstant (κ : ℝ) (hκ : 0 ≤ κ) :
    ∀ {X : Type u} {E : Type v} {ι : Type w}
      [MetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [SimplyConnectedSpace X] [CompleteSpace X]
      (A : MetricAtlas ι E X) (hs : SmoothTransitions A)
      (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
      (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
      (hn : OriginalNonpositive A) (hd : ∀ x y, dist x y = A.pathLengthDistance x y)
      {K : ℝ}, 0 ≤ K → OriginalSectionalBoundsOn (A := A) univ K →
    ∀ (S : List X) (_hS : S ≠ []) (ε : ℝ),
      let D := diam {z | z ∈ S}
      K * D ^ 2 ≤ κ → 0 < ε → ε < D →
      let m := ⌈(2 * depthConstant.{u} κ hκ * D / ε) ^ 2⌉₊ + 1
      let η := ε / (4 * (m : ℝ))
      let J := ⌈D / η⌉₊
      let n := Module.finrank ℝ E
      let P := (⌈2 * D * (model (Real.sqrt K * D) 1 * ((n : ℝ) + 1)) / η⌉₊ + 1) ^ n
      let g := constructedInterpolation A hs hg hΓ hn hd
      ∃ hJ : 0 < J, ∀ (near : X → X → Bool),
        (∀ x y, near x y = true ↔ dist x y ≤ η) →
        let R := Oracle.approximate g near hJ S m
        hausdorffDist {z | z ∈ R.1} (closure (hull g.interp {z | z ∈ S})) ≤ ε ∧
          R.2.1 ≤ m * ((S.length + P) ^ 2 * (J + 1)) ∧
          R.2.2 ≤ m * ((S.length + P) ^ 2 * (J + 1)) * P := by
  let C := depthConstant.{u} κ hκ
  intro X E ι _ _ _ _ _ _ A hs hg hΓ hn hd K hK hsec S hS ε
  dsimp only
  intro hcurv hε hεD
  let G : Set X := {z | z ∈ S}
  let D := diam G
  let m := ⌈(2 * C * D / ε) ^ 2⌉₊ + 1
  let η := ε / (4 * (m : ℝ))
  let g := constructedInterpolation A hs hg hΓ hn hd
  have hD : 0 ≤ D := diam_nonneg
  have hη : 0 < η := by dsimp only [η, m]; positivity
  have hG : G.Finite := List.finite_toSet S
  have ho : S.head hS ∈ G := List.head_mem hS
  have hbase : S.head hS ∈ closure (hull g.interp G) :=
    subset_closure (mem_iUnion.2 ⟨0, ho⟩)
  have hQ : ∀ x ∈ closure (hull g.interp G), dist (S.head hS) x ≤ D :=
    fun x hx => closure_hull_dist_le
      (g := g) (fun _ ha _ hb => dist_le_diam_of_mem hG.isBounded ha hb)
      _ hbase x hx
  have hp := constructed_packing A hs hg hΓ hn hd hK hD hη hsec
    (S.head hS) (closure (hull g.interp G)) hQ
  let P := (⌈2 * D * (model (Real.sqrt K * D) 1 *
    ((Module.finrank ℝ E : ℝ) + 1)) / η⌉₊ + 1) ^ Module.finrank ℝ E
  have hp' : Oracle.PackingBound (hull g.interp G) η P := by
    intro T hT hsep
    exact hp T (fun x hx => subset_closure (hT x hx)) hsep
  obtain ⟨hc, hspeed⟩ := constructed_comparison A hs hg hΓ hn hd hK hsec
  obtain ⟨hJ, hrun⟩ := Oracle.logFree_oracle_approximation_of_depth
    (depthConstant_spec.{u} κ hκ) hK hc hspeed S ε hcurv hε hεD
  exact ⟨hJ, fun near hnear => hrun near hnear _ hp'⟩

/-- The exact-query algorithm and uniform polynomial bounds on its counters.
The packing budget uses the actual diameter scale, and the center is the
first generator. The constant is uniform over all dimensions and atlases. -/
theorem manifold_oracle_at_depthConstant_polynomial (κ : ℝ) (hκ : 0 ≤ κ) :
    ∀ {X : Type u} {E : Type v} {ι : Type w}
      [MetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [SimplyConnectedSpace X] [CompleteSpace X]
      (A : MetricAtlas ι E X) (hs : SmoothTransitions A)
      (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
      (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
      (hn : OriginalNonpositive A) (hd : ∀ x y, dist x y = A.pathLengthDistance x y)
      {K : ℝ}, 0 ≤ K → OriginalSectionalBoundsOn (A := A) univ K →
    ∀ (S : List X) (_hS : S ≠ []) (ε : ℝ),
      let D := diam {z | z ∈ S}
      K * D ^ 2 ≤ κ → 0 < ε → ε < D →
      let m := ⌈(2 * depthConstant.{u} κ hκ * D / ε) ^ 2⌉₊ + 1
      let η := ε / (4 * (m : ℝ))
      let J := ⌈D / η⌉₊
      let n := Module.finrank ℝ E
      let P := (⌈2 * D * (model (Real.sqrt K * D) 1 * ((n : ℝ) + 1)) / η⌉₊ + 1) ^ n
      let g := constructedInterpolation A hs hg hΓ hn hd
      ∃ hJ : 0 < J, ∀ (near : X → X → Bool),
        (∀ x y, near x y = true ↔ dist x y ≤ η) →
        let R := Oracle.approximate g near hJ S m
        hausdorffDist {z | z ∈ R.1} (closure (hull g.interp {z | z ∈ S})) ≤ ε ∧
          R.2.1 ≤ m * ((S.length + P) ^ 2 * (J + 1)) ∧
          R.2.2 ≤ m * ((S.length + P) ^ 2 * (J + 1)) * P ∧
          (let u := D / ε
           let B := (2 * depthConstant.{u} κ hκ) ^ 2 + 2
           let L := model (Real.sqrt κ) 1
           let P' := (8 * B * L * ((n : ℝ) + 1) + 2) ^ n * u ^ (3 * n)
           let W := B * (4 * B + 2) * ((S.length : ℝ) + P') ^ 2 * u ^ 5
           (R.2.1 : ℝ) ≤ W ∧ (S.length : ℝ) ^ 2 + (R.2.2 : ℝ) ≤ (S.length : ℝ) ^ 2 + W * P') := by
  intro X E ι _ _ _ _ _ _ A hs hg hΓ hn hd K hK hsec S hS ε
  dsimp only
  intro hcurv hε hεD
  obtain ⟨hJ, hrun⟩ := manifold_oracle_at_depthConstant κ hκ A hs hg hΓ hn hd
    hK hsec S hS ε hcurv hε hεD
  refine ⟨hJ, fun near hnear => ?_⟩
  obtain ⟨herr, hi, hd'⟩ := hrun near hnear
  exact ⟨herr, hi, hd', query_counts_uniform (C := depthConstant.{u} κ hκ) hκ hK hcurv hε hεD
    (Module.finrank ℝ E) S.length _ _ hi hd'⟩

/-- The same approximation when the diameter is obtained by exact
distance queries. Its distance budget includes the ordered-pair search. -/
theorem exact_queries_with_diameter_search (κ : ℝ) (hκ : 0 ≤ κ) :
    let C := depthConstant.{u} κ hκ
    ∀ {X : Type u} {E : Type v} {ι : Type w}
      [MetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [SimplyConnectedSpace X] [CompleteSpace X]
      (A : MetricAtlas ι E X) (hs : SmoothTransitions A)
      (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
      (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
      (hn : OriginalNonpositive A) (hd : ∀ x y, dist x y = A.pathLengthDistance x y)
      {K : ℝ}, 0 ≤ K → OriginalSectionalBoundsOn (A := A) univ K →
    ∀ (S : List X) (_hS : S ≠ []) (ε : ℝ) (query : X → X → ℝ),
      (∀ x y, query x y = dist x y) →
      let G : Set X := {x | x ∈ S}
      let D := diam G
      K * D ^ 2 ≤ κ → 0 < ε → ε < D →
      let g := constructedInterpolation A hs hg hΓ hn hd
      let m := ⌈(2 * C * D / ε) ^ 2⌉₊ + 1
      let η := ε / (4 * (m : ℝ))
      let J := ⌈D / η⌉₊
      let n := Module.finrank ℝ E
      let L := model (Real.sqrt K * D) 1
      let P := (⌈2 * D * (L * ((n : ℝ) + 1)) / η⌉₊ + 1) ^ n
      let u := D / ε
      let B := (2 * C) ^ 2 + 2
      let Lκ := model (Real.sqrt κ) 1
      let P' := (8 * B * Lκ * ((n : ℝ) + 1) + 2) ^ n * u ^ (3 * n)
      let bound := B * (4 * B + 2) * ((S.length : ℝ) + P') ^ 2 * u ^ 5
      ∃ hgrid : (let d := (Oracle.diameterSearch query S).1
                 let depth := ⌈(2 * C * d / ε) ^ 2⌉₊ + 1
                 let mesh := ε / (4 * (depth : ℝ))
                 0 < ⌈d / mesh⌉₊),
        let R := Oracle.approximateWithDiameterSearch g query S C ε hgrid
        hausdorffDist {x | x ∈ R.1} (closure (hull g.interp G)) ≤ ε ∧
          R.2.1 ≤ m * ((S.length + P) ^ 2 * (J + 1)) ∧
          R.2.2 ≤ S.length ^ 2 + m * ((S.length + P) ^ 2 * (J + 1)) * P ∧
          (R.2.1 : ℝ) ≤ bound ∧
          (R.2.2 : ℝ) ≤ (S.length : ℝ) ^ 2 + bound * P' := by
  dsimp only
  intro X E ι _ _ _ _ _ _ A hs hg hΓ hn hd K hK hsec S hS ε query hquery
  intro hcurv hε hεD
  let C := depthConstant.{u} κ hκ
  let D := diam {x | x ∈ S}
  let m := ⌈(2 * C * D / ε) ^ 2⌉₊ + 1
  let η := ε / (4 * (m : ℝ))
  let near := fun x y => decide (query x y ≤ η)
  have hnear : ∀ x y, near x y = true ↔ dist x y ≤ η := by
    intro x y
    simp [near, hquery]
  obtain ⟨hJ, hrun⟩ := manifold_oracle_at_depthConstant_polynomial κ hκ A hs hg hΓ hn hd
    hK hsec S hS ε hcurv hε hεD
  have hsearch := congrArg Prod.fst (Oracle.diameterSearch_spec hquery S)
  have hgrid : (let d := (Oracle.diameterSearch query S).1
                let depth := ⌈(2 * C * d / ε) ^ 2⌉₊ + 1
                let mesh := ε / (4 * (depth : ℝ))
                0 < ⌈d / mesh⌉₊) := by
    dsimp only at hsearch ⊢
    rwa [hsearch]
  refine ⟨hgrid, ?_⟩
  rw [Oracle.approximateWithDiameterSearch_eq _ _ hquery S C ε hgrid hJ]
  obtain ⟨herror, hjoins, hdistances, hpoly⟩ := hrun near hnear
  refine ⟨herror, hjoins, Nat.add_le_add_left hdistances _, hpoly.1, ?_⟩
  rw [Nat.cast_add, Nat.cast_pow]
  exact hpoly.2

end KKM.InterpolationManifoldExactQueries
