import CubicHullRigidity
import AffineProjectiveRigidity
import CubicHullCurvatureOverlap
import CubicHullNormalAtlas
import CubicHullSpaceFormConverse

open scoped InnerProductSpace Topology ContDiff

namespace KKM.CubicHullDimensionThree

open CoordinateCurvature GaussLemma
open Set
open Filter

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In dimension three, a nonscalar Ricci contraction forces a curvature
component normal to some two-plane. -/
theorem transverse_of_nonscalar_ricci [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3) (Γ : CovariantJacobi.Symbols E) (p : E)
    (hskew : ∀ a b c d, ⟪riemann Γ p a b c,d⟫_ℝ + ⟪c,riemann Γ p a b d⟫_ℝ = 0)
    (hB : ∀ a b c, riemann Γ p a b c + riemann Γ p b c a + riemann Γ p c a b = 0)
    (hnonscalar : ¬ ∃ k : ℝ, ∀ a b : E,
      AffineProjectiveRigidity.ricci (AffineProjectiveRigidity.curvature Γ p) a b =
        k * ⟪a,b⟫_ℝ) :
    ∃ a b : E, a ≠ 0 ∧ (∀ k : ℝ, b ≠ k • a) ∧
      (riemann Γ p a b a ∉ Submodule.span ℝ ({a,b} : Set E) ∨
       riemann Γ p a b b ∉ Submodule.span ℝ ({a,b} : Set E)) := by
  classical
  by_contra h
  have hplane (a b : E) (ha : a ≠ 0) (hb : ∀ k : ℝ, b ≠ k • a) :
      riemann Γ p a b a ∈ Submodule.span ℝ ({a,b} : Set E) ∧
      riemann Γ p a b b ∈ Submodule.span ℝ ({a,b} : Set E) := by
    constructor
    · by_contra hx
      apply h
      exact ⟨a,b,ha,hb,Or.inl hx⟩
    · by_contra hx
      apply h
      exact ⟨a,b,ha,hb,Or.inr hx⟩
  have hJ : ∀ a b : E, a ≠ 0 → ⟪a,b⟫_ℝ = 0 →
      ∃ k : ℝ, riemann Γ p b a a = k • b := by
    intro a b ha hab
    by_cases hb0 : b = 0
    · exact ⟨0, by simp [hb0,riemann]⟩
    have hb : ∀ k : ℝ, b ≠ k • a := by
      intro k he
      have hinner := congrArg (fun z : E => ⟪a,z⟫_ℝ) he
      simp only [hab, real_inner_smul_right, real_inner_self_eq_norm_sq] at hinner
      have ha2 : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
      have hk : k = 0 := (mul_eq_zero.mp hinner.symm).resolve_right ha2
      subst k
      simp at he
      exact hb0 he
    obtain ⟨_, hspan⟩ := hplane a b ha hb
    have hba : riemann Γ p b a a ∈ Submodule.span ℝ ({a,b} : Set E) := by
      have hs := hplane a b ha hb
      rw [riemann_swap Γ p a b a] at hs
      have hneg : -(-riemann Γ p b a a) ∈ Submodule.span ℝ ({a,b} : Set E) :=
        Submodule.neg_mem _ hs.1
      simpa only [neg_neg] using hneg
    obtain ⟨u,v, huv⟩ := Submodule.mem_span_pair.mp hba
    have horth : ⟪riemann Γ p b a a,a⟫_ℝ = 0 := by
      have hs := hskew b a a a
      change ⟪riemann Γ p b a a,a⟫_ℝ + ⟪a,riemann Γ p b a a⟫_ℝ = 0 at hs
      have heq : ⟪a,riemann Γ p b a a⟫_ℝ = ⟪riemann Γ p b a a,a⟫_ℝ :=
        real_inner_comm _ _
      rw [heq] at hs
      linarith
    have hu : u = 0 := by
      rw [← huv, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq] at horth
      have hba0 : ⟪b,a⟫_ℝ = 0 := by
        simpa only [real_inner_comm] using hab
      rw [hba0, mul_zero, add_zero] at horth
      exact (mul_eq_zero.mp horth).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))
    exact ⟨v, by simpa [hu] using huv.symm⟩
  have hdim' : 2 < Module.finrank ℝ E := by omega
  obtain ⟨k,hspace⟩ := CubicHullRigidity.pointwise_space_form hdim' Γ p hskew hB hJ
  apply hnonscalar ⟨2*k, ?_⟩
  intro a b
  have h := hspace a b b
  have hformula :
      ((AffineProjectiveRigidity.curvature Γ p).flip a).flip b =
        (k*⟪a,b⟫_ℝ) • (LinearMap.id : E →ₗ[ℝ] E) -
          k • ((innerSL ℝ b).toLinearMap.smulRight a) := by
    apply LinearMap.ext
    intro z
    change riemann Γ p z a b = _
    rw [hspace z a b]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply]
    have hinner : ((innerSL ℝ b).toLinearMap) z = ⟪z,b⟫_ℝ := by
      change (innerSL ℝ b) z = ⟪z,b⟫_ℝ
      simp [innerSL_apply, real_inner_comm]
    rw [hinner]
    module
  have htrace : AffineProjectiveRigidity.ricci
      (AffineProjectiveRigidity.curvature Γ p) a b = 2*k*⟪a,b⟫_ℝ := by
    unfold AffineProjectiveRigidity.ricci
    rw [hformula, map_sub]
    have htrId : LinearMap.trace ℝ E
        ((k*⟪a,b⟫_ℝ) • (LinearMap.id : E →ₗ[ℝ] E)) =
        (k*⟪a,b⟫_ℝ) * (Module.finrank ℝ E : ℝ) := by
      rw [map_smul, LinearMap.trace_id]
      simp [smul_eq_mul]
    have htrRank : LinearMap.trace ℝ E
        (k • ((innerSL ℝ b).toLinearMap.smulRight a)) = k * ⟪a,b⟫_ℝ := by
      have he : k • ((innerSL ℝ b).toLinearMap.smulRight a) =
          (k • (innerSL ℝ b).toLinearMap).smulRight a := by
        ext z
        simp [smul_smul, mul_comm]
      rw [he, AffineProjectiveRigidity.trace_rank_one]
      simp [innerSL_apply, real_inner_comm, mul_comm]
    rw [htrId, htrRank, hdim]
    ring
  exact htrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] {M ι : Type*} [TopologicalSpace M]
  [T2Space M] {A : ManifoldLength.MetricAtlas ι E M}

/-- A ball-constrained minimizing chord: it is affine, stays in U, and
minimizes against finite piecewise-C1 paths that stay in U. -/
def IntrinsicChord (U : Set M) {a b : M} (D : ManifoldLength.AffineChord A a b) : Prop :=
  MapsTo D.pos ManifoldLength.times U ∧
    ∀ P : ManifoldLength.PiecewisePath A a b,
      (∀ j, MapsTo (P.piece j).pos ManifoldLength.times U) → D.length ≤ P.length

private def pathOfPiece {a b : M} (P : ManifoldLength.Piece A a b) :
    ManifoldLength.PiecewisePath A a b := by
  let point (n : ℕ) := if n = 0 then a else b
  let piece (i : Fin 1) : ManifoldLength.Piece A (point i) (point (i.val + 1)) := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simpa [point] using P
  exact ⟨1,point,by simp [point],by simp [point],piece⟩

private theorem pathOfPiece_length {a b : M} (P : ManifoldLength.Piece A a b) :
    (pathOfPiece P).length = P.length := by
  simp [pathOfPiece, ManifoldLength.PiecewisePath.length, Fin.sum_univ_one]

private theorem pathOfPiece_maps {a b : M} (P : ManifoldLength.Piece A a b)
    (U : Set M) (hP : MapsTo P.pos ManifoldLength.times U) :
    ∀ j, MapsTo ((pathOfPiece P).piece j).pos ManifoldLength.times U := by
  intro j
  have hjval : j.val = 0 := by
    have hlt : j.val < 1 := by simpa [pathOfPiece] using j.isLt
    omega
  have hj : j = ⟨0, by simpa [pathOfPiece] using j.isLt⟩ := Fin.ext hjval
  subst j
  intro t ht
  simpa [pathOfPiece] using hP ht

/-- Any intrinsically minimizing chord is ambient-minimizing if every pair
of points in U already has an ambient minimizing chord contained in U. -/
theorem IntrinsicChord.ambient_minimizing [CompleteSpace E] [FiniteDimensional ℝ E]
    [T2Space M] {i : ι} {U : Set M} (hchart : U ⊆ (A.chart i).source)
    {a b : M} (D : ManifoldLength.AffineChord A a b) (hD : IntrinsicChord (A := A) U D)
    (hexists : ∃ C : ManifoldLength.AffineChord A a b,
      C.Minimizing ∧ MapsTo C.pos ManifoldLength.times U) :
    D.Minimizing := by
  rcases hD with ⟨hDinside,hDmin⟩
  obtain ⟨C,hCmin,hCinside⟩ := hexists
  have haU : a ∈ U := by rw [← C.start]; exact hCinside (by simp)
  have hbU : b ∈ U := by rw [← C.finish]; exact hCinside (by simp)
  obtain ⟨γC,hγCaff,hγClen,hγCpos⟩ := C.in_chart i 0 1 (by simp) (by simp)
    (by norm_num) (fun t ht => hchart (hCinside ht))
  let γAB : NormalChartLength.ChartCurve (A.chart i).target
      (A.chart i a) (A.chart i b) :=
    { γC with
      start := γC.start.trans (congrArg (A.chart i) C.start)
      finish := γC.finish.trans (congrArg (A.chart i) C.finish) }
  let PC : ManifoldLength.Piece A a b :=
    ⟨i,hchart haU,hchart hbU,γAB⟩
  have hPCpos (t : ℝ) (ht : t ∈ ManifoldLength.times) : PC.pos t = C.pos t := by
    have hpos : γAB.pos t = (A.chart i) (C.pos t) := by
      simpa only [γAB, zero_add, sub_zero, one_mul] using hγCpos t ht
    change (A.chart i).symm (γAB.pos t) = C.pos t
    rw [hpos]
    exact (A.chart i).left_inv (hchart (hCinside ht))
  have hPCinside : MapsTo PC.pos ManifoldLength.times U := by
    intro t ht
    rw [hPCpos t ht]
    exact hCinside ht
  have hPClen : PC.length = C.length := by
    change γAB.length (A.metric i).g = C.length
    change γC.length (A.metric i).g = C.length
    exact hγClen.trans (by simp)
  have hDlePath := hDmin (pathOfPiece PC) (pathOfPiece_maps PC U hPCinside)
  have hDleC : D.length ≤ C.length := by
    rw [pathOfPiece_length PC, hPClen] at hDlePath
    exact hDlePath
  intro Q
  exact hDleC.trans (hCmin Q)

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] {M ι : Type*} [TopologicalSpace M]
  [T2Space M] {A : ManifoldLength.MetricAtlas ι E M}

/-- Finite stages using the minimizing-chord relation constrained to U. -/
def intrinsicStage (A : ManifoldLength.MetricAtlas ι E M) (U gen : Set M) : ℕ → Set M
  | 0 => gen
  | n + 1 => intrinsicStage A U gen n ∪ {x | ∃ a ∈ intrinsicStage A U gen n,
      ∃ b ∈ intrinsicStage A U gen n, ∃ D : ManifoldLength.AffineChord A a b,
        IntrinsicChord (A := A) U D ∧ ∃ t ∈ ManifoldLength.times, D.pos t = x}

def intrinsicHull (A : ManifoldLength.MetricAtlas ι E M) (U gen : Set M) : Set M :=
  ⋃ n, intrinsicStage A U gen n

/-- The intrinsic hull with the subspace topology of its normal ball. -/
def intrinsicHullSubtype (U gen : Set M) : Set U :=
  (Subtype.val : U → M) ⁻¹' intrinsicHull A U gen

private theorem intrinsicHullSubtype_closure_eq_preimage {U gen : Set M}
    (hsub : intrinsicHull A U gen ⊆ U) :
    closure (intrinsicHullSubtype (A := A) U gen) =
      (Subtype.val : U → M) ⁻¹' closure (intrinsicHull A U gen) := by
  have himage : (Subtype.val : U → M) '' intrinsicHullSubtype (A := A) U gen =
      intrinsicHull A U gen := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x,hsub hx⟩,hx,rfl⟩
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, himage]

theorem intrinsicHull_subset {U gen : Set M} (hgen : gen ⊆ U) :
    intrinsicHull A U gen ⊆ U := by
  intro x hx
  simp only [intrinsicHull, Set.mem_iUnion] at hx
  rcases hx with ⟨n,hx⟩
  induction n with
  | zero => exact hgen hx
  | succ n ih =>
      simp only [intrinsicStage, Set.mem_union, Set.mem_setOf_eq] at hx
      rcases hx with hx | ⟨a,ha,b,hb,D,hD,t,ht,rfl⟩
      · exact ih hx
      · exact hD.1 ht

theorem IntrinsicChord.of_ambient {U : Set M} {a b : M}
    (D : ManifoldLength.AffineChord A a b) (hmin : D.Minimizing)
    (hinside : MapsTo D.pos ManifoldLength.times U) : IntrinsicChord (A := A) U D := by
  exact ⟨hinside, fun P _ => hmin P⟩

theorem intrinsicStage_subset (U V gen : Set M) (hchart : U ⊆ (A.chart i).source)
    (hgen : gen ⊆ V) (hVU : V ⊆ U)
    (hpair : ∀ a ∈ V, ∀ b ∈ V, ∃ C : ManifoldLength.AffineChord A a b,
      C.Minimizing ∧ MapsTo C.pos ManifoldLength.times U)
    (hclosed : ∀ a ∈ V, ∀ b ∈ V, ∀ D : ManifoldLength.AffineChord A a b,
      D.Minimizing → MapsTo D.pos ManifoldLength.times V) :
    ∀ n, intrinsicStage A U gen n ⊆ V := by
  intro n
  induction n with
  | zero => exact hgen
  | succ n ih =>
      intro x hx
      simp only [intrinsicStage, Set.mem_union, Set.mem_setOf_eq] at hx
      rcases hx with hx | ⟨a,ha,b,hb,D,hD,t,ht,rfl⟩
      · exact ih hx
      · have hDm := IntrinsicChord.ambient_minimizing hchart D hD (hpair a (ih ha) b (ih hb))
        exact hclosed a (ih ha) b (ih hb) D hDm ht

theorem ambientStage_subset (U gen : Set M) (hgen : gen ⊆ U)
    (hclosed : ∀ a ∈ U, ∀ b ∈ U, ∀ D : ManifoldLength.AffineChord A a b,
      D.Minimizing → MapsTo D.pos ManifoldLength.times U) :
    ∀ n, EinsteinRepeatedAmbientHull.stage A gen n ⊆ U := by
  intro n
  induction n with
  | zero => exact hgen
  | succ n ih =>
      intro x hx
      simp only [EinsteinRepeatedAmbientHull.stage, Set.mem_union, Set.mem_setOf_eq] at hx
      rcases hx with hx | ⟨a,ha,b,hb,D,hD,t,ht,rfl⟩
      · exact ih hx
      · exact hclosed a (ih ha) b (ih hb) D hD ht

/-- The intrinsic and ambient finite stages agree when all ambient chords
between points of U exist inside U. -/
theorem intrinsicStage_eq_ambientStage [CompleteSpace E] [FiniteDimensional ℝ E]
    [T2Space M] {i : ι} {U V gen : Set M} (hchart : U ⊆ (A.chart i).source)
    (hgen : gen ⊆ V) (hVU : V ⊆ U)
    (hpair : ∀ a ∈ V, ∀ b ∈ V, ∃ C : ManifoldLength.AffineChord A a b,
      C.Minimizing ∧ MapsTo C.pos ManifoldLength.times U)
    (hclosed : ∀ a ∈ V, ∀ b ∈ V, ∀ D : ManifoldLength.AffineChord A a b,
      D.Minimizing → MapsTo D.pos ManifoldLength.times V) :
    ∀ n, intrinsicStage A U gen n = EinsteinRepeatedAmbientHull.stage A gen n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      have hAball := ambientStage_subset (A := A) V gen hgen hclosed n
      ext x
      simp only [intrinsicStage, EinsteinRepeatedAmbientHull.stage, Set.mem_union,
        Set.mem_setOf_eq, ih]
      constructor
      · rintro (hx | ⟨a,ha,b,hb,D,hD,t,ht,rfl⟩)
        · exact Or.inl hx
        · apply Or.inr
          refine ⟨a,ha,b,hb,D,?_,t,ht,rfl⟩
          exact IntrinsicChord.ambient_minimizing hchart D hD (hpair a (hAball ha) b (hAball hb))
      · rintro (hx | ⟨a,ha,b,hb,D,hD,t,ht,rfl⟩)
        · exact Or.inl hx
        · apply Or.inr
          refine ⟨a,ha,b,hb,D,?_,t,ht,rfl⟩
          apply IntrinsicChord.of_ambient D hD
          intro t ht
          exact hVU (hclosed a (hAball ha) b (hAball hb) D hD ht)

theorem intrinsicHull_eq_ambientHull [CompleteSpace E] [FiniteDimensional ℝ E]
    [T2Space M] {i : ι} {U V gen : Set M} (hchart : U ⊆ (A.chart i).source)
    (hgen : gen ⊆ V) (hVU : V ⊆ U)
    (hpair : ∀ a ∈ V, ∀ b ∈ V, ∃ C : ManifoldLength.AffineChord A a b,
      C.Minimizing ∧ MapsTo C.pos ManifoldLength.times U)
    (hclosed : ∀ a ∈ V, ∀ b ∈ V, ∀ D : ManifoldLength.AffineChord A a b,
      D.Minimizing → MapsTo D.pos ManifoldLength.times V) :
    intrinsicHull A U gen = EinsteinRepeatedAmbientHull.hull A gen := by
  ext x
  simp only [intrinsicHull, EinsteinRepeatedAmbientHull.hull, Set.mem_iUnion]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n, (intrinsicStage_eq_ambientStage hchart hgen hVU hpair hclosed n) ▸ hn⟩
  · rintro ⟨n,hn⟩
    exact ⟨n, (intrinsicStage_eq_ambientStage hchart hgen hVU hpair hclosed n).symm ▸ hn⟩

set_option maxHeartbeats 800000 in
/-- A smaller closed normal-coordinate ball has unique ambient minimizing
chords, and those chords stay in a slightly larger open ball. -/
theorem exists_normal_ball_chords [CompleteSpace E] [FiniteDimensional ℝ E]
    [T2Space M] {i : ι}
    (g : ShortGeodesicChart.ShortExponential
      (ShortGeodesicChart.christoffelAcceleration (A.metric i).Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ 0)
    (hp : (0 : E) ∈ (A.chart i).target)
    (hinner : ∀ v, (A.metric i).g 0 v v = ‖v‖^2) :
    ∃ ρ > (0 : ℝ), ∀ r, 0 < r → r ≤ ρ →
      Metric.ball 0 (2*r) ⊆ (A.chart i).target ∧ ∀ ab : E × E,
      ab.1 ∈ Metric.closedBall 0 r → ab.2 ∈ Metric.closedBall 0 r →
      ∃ C : ManifoldLength.AffineChord A ((A.chart i).symm ab.1)
          ((A.chart i).symm ab.2),
        C.Minimizing ∧
        MapsTo C.pos ManifoldLength.times
          ((A.chart i).symm '' Metric.ball 0 (2*r)) ∧
        ∀ D : ManifoldLength.AffineChord A ((A.chart i).symm ab.1)
            ((A.chart i).symm ab.2),
          D.Minimizing → MapsTo D.pos ManifoldLength.times
            ((A.chart i).symm '' Metric.closedBall 0 r) := by
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.refl ℝ E
  obtain ⟨R,hR,htrap⟩ := ShortHullTrapping.exists_coordinateBalls_trapping e g hΓ.continuousAt
  have hevent := ManifoldLength.eventually_ambient_chords g hΓ hp hinner
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hevent
  refine ⟨min R (ε/4), lt_min hR (by positivity), ?_⟩
  intro r hr hrρ
  have htarget : Metric.ball 0 (2*r) ⊆ (A.chart i).target := by
    intro x hx
    have hpair : (x, (0 : E)) ∈ Metric.ball ((0 : E),(0 : E)) ε := by
      change max (dist x 0) (dist 0 0) < ε
      apply max_lt_iff.mpr
      constructor
      · calc
          dist x 0 < 2*r := hx
          _ ≤ 2*(ε/4) := by gcongr; exact hrρ.trans (min_le_right _ _)
          _ < ε := by nlinarith [hε]
      · simp [hε]
    exact (hball hpair).1
  refine ⟨htarget,?_⟩
  intro ab ha hb
  have hrε : r < ε := by
    calc
      r ≤ min R (ε/4) := hrρ
      _ ≤ ε/4 := min_le_right _ _
      _ < ε := by nlinarith [hε]
  have hrR : r ≤ R := le_trans hrρ (min_le_left _ _)
  have habnear : ab ∈ Metric.ball ((0 : E),(0 : E)) ε := by
    change max (dist ab.1 0) (dist ab.2 0) < ε
    apply max_lt_iff.mpr
    constructor
    · calc
        dist ab.1 0 ≤ r := ha
        _ ≤ min R (ε/4) := hrρ
        _ ≤ ε/4 := min_le_right _ _
        _ < ε := by nlinarith [hε]
    · calc
        dist ab.2 0 ≤ r := hb
        _ ≤ min R (ε/4) := hrρ
        _ ≤ ε/4 := min_le_right _ _
        _ < ε := by nlinarith [hε]
  obtain ⟨h₁,h₂,C,hC,hpos,_,_,huniq⟩ := hball habnear
  have htrapab := htrap r hrR ab
    (by simpa [ShortHullTrapping.coordinateBall,e] using ha)
    (by simpa [ShortHullTrapping.coordinateBall,e] using hb)
  have hstay (t : ℝ) (ht : t ∈ ManifoldLength.times) :
      g.segment ab t ∈ Metric.closedBall 0 r := by
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by simpa [ManifoldLength.times] using ht
    simpa [ShortHullTrapping.coordinateBall,e] using htrapab.2 t ht'
  refine ⟨C,hC,?_,?_⟩
  · intro t ht
    have hlt : r < 2*r := by nlinarith [hr]
    exact ⟨g.segment ab t, Metric.closedBall_subset_ball hlt (hstay t ht),
      (hpos ht).symm⟩
  · intro D hD t ht
    refine ⟨g.segment ab t, hstay t ht, ?_⟩
    exact ((huniq D hD ht).trans (hpos ht)).symm

theorem eventually_normal_ball_hull_eq [CompleteSpace E] [FiniteDimensional ℝ E]
    [T2Space M] {i : ι}
    (g : ShortGeodesicChart.ShortExponential
      (ShortGeodesicChart.christoffelAcceleration (A.metric i).Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ 0)
    (hp : (0 : E) ∈ (A.chart i).target)
    (hinner : ∀ v, (A.metric i).g 0 v v = ‖v‖^2) :
    ∃ ρ > (0 : ℝ), ∀ r, 0 < r → r ≤ ρ → ∀ gen : Set M,
      gen ⊆ (A.chart i).symm '' Metric.closedBall 0 r →
      intrinsicHull A ((A.chart i).symm '' Metric.ball 0 (2*r)) gen =
        EinsteinRepeatedAmbientHull.hull A gen := by
  obtain ⟨ρ,hρ,hchords⟩ := exists_normal_ball_chords (A := A) g hΓ hp hinner
  refine ⟨ρ,hρ,?_⟩
  intro r hr hrρ gen hgen
  let U := (A.chart i).symm '' Metric.ball 0 (2*r)
  let V := (A.chart i).symm '' Metric.closedBall 0 r
  have htarget : Metric.ball 0 (2*r) ⊆ (A.chart i).target := hchords r hr hrρ |>.1
  have hchart : U ⊆ (A.chart i).source := by
    intro x hx
    rcases hx with ⟨z,hz,rfl⟩
    exact (A.chart i).map_target (htarget hz)
  have hVU : V ⊆ U := by
    intro x hx
    rcases hx with ⟨z,hz,rfl⟩
    refine ⟨z,Metric.closedBall_subset_ball (by nlinarith [hr]) hz,rfl⟩
  have hpair : ∀ a ∈ V, ∀ b ∈ V, ∃ C : ManifoldLength.AffineChord A a b,
      C.Minimizing ∧ MapsTo C.pos ManifoldLength.times U := by
    intro a ha b hb
    rcases ha with ⟨x,hx,rfl⟩
    rcases hb with ⟨y,hy,rfl⟩
    obtain ⟨C,hC,hinside,_⟩ := (hchords r hr hrρ).2 (x,y) hx hy
    exact ⟨C,hC,hinside⟩
  have hclosed : ∀ a ∈ V, ∀ b ∈ V, ∀ D : ManifoldLength.AffineChord A a b,
      D.Minimizing → MapsTo D.pos ManifoldLength.times V := by
    intro a ha b hb D hD
    rcases ha with ⟨x,hx,rfl⟩
    rcases hb with ⟨y,hy,rfl⟩
    obtain ⟨_,_,_,hinside⟩ := (hchords r hr hrρ).2 (x,y) hx hy
    exact hinside D hD
  exact intrinsicHull_eq_ambientHull hchart hgen hVU hpair hclosed

set_option maxHeartbeats 800000 in
theorem exists_strongly_convex_normal_balls [CompleteSpace E] [FiniteDimensional ℝ E]
    [T2Space M] {i : ι}
    (g : ShortGeodesicChart.ShortExponential
      (ShortGeodesicChart.christoffelAcceleration (A.metric i).Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ 0)
    (hp : (0 : E) ∈ (A.chart i).target)
    (hinner : ∀ v, (A.metric i).g 0 v v = ‖v‖^2) :
    ∃ ρ > (0 : ℝ), ∀ R, 0 < R → R ≤ ρ →
      Metric.ball 0 R ⊆ (A.chart i).target ∧
      ∀ a ∈ (A.chart i).symm '' Metric.ball 0 R,
        ∀ b ∈ (A.chart i).symm '' Metric.ball 0 R,
          ∃ C : ManifoldLength.AffineChord A a b,
            C.Minimizing ∧ MapsTo C.pos ManifoldLength.times
              ((A.chart i).symm '' Metric.ball 0 R) ∧
            ∀ D : ManifoldLength.AffineChord A a b, D.Minimizing →
              EqOn D.pos C.pos ManifoldLength.times := by
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.refl ℝ E
  obtain ⟨Rt,hRt,htrap⟩ := ShortHullTrapping.exists_coordinateBalls_trapping e g hΓ.continuousAt
  obtain ⟨ε,hε,hpairs⟩ := Metric.mem_nhds_iff.mp
    (ManifoldLength.eventually_ambient_chords g hΓ hp hinner)
  obtain ⟨δ,hδ,htarget⟩ := Metric.mem_nhds_iff.mp
    ((A.chart i).open_target.mem_nhds hp)
  refine ⟨min Rt (min (ε/2) (δ/2)), lt_min hRt (lt_min (half_pos hε) (half_pos hδ)), ?_⟩
  intro R hR hRρ
  have hRε : R < ε := by
    calc
      R ≤ min Rt (min (ε/2) (δ/2)) := hRρ
      _ ≤ ε/2 := (min_le_right _ _).trans (min_le_left _ _)
      _ < ε := half_lt_self hε
  have hRδ : R ≤ δ := by
    calc
      R ≤ min Rt (min (ε/2) (δ/2)) := hRρ
      _ ≤ δ/2 := (min_le_right _ _).trans (min_le_right _ _)
      _ ≤ δ := by linarith
  have htargetR : Metric.ball 0 R ⊆ (A.chart i).target := by
    exact (Metric.ball_subset_ball hRδ).trans htarget
  refine ⟨htargetR,?_⟩
  intro a ha b hb
  rcases ha with ⟨x,hx,rfl⟩
  rcases hb with ⟨y,hy,rfl⟩
  have hab : (x,y) ∈ Metric.ball ((0 : E),(0 : E)) ε := by
    change max (dist x 0) (dist y 0) < ε
    apply max_lt_iff.mpr
    constructor
    · exact lt_trans hx hRε
    · exact lt_trans hy hRε
  obtain ⟨hxT,hyT,C,hC,hpos,_,_,huniq⟩ := hpairs hab
  let d := max (dist x 0) (dist y 0)
  let r := (d+R)/2
  have hdR : d < R := max_lt_iff.mpr ⟨hx,hy⟩
  have hd0 : 0 ≤ d := le_max_of_le_left (dist_nonneg)
  have hrpos : 0 < r := by dsimp [r]; linarith
  have hdr : d ≤ r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  have hrRt : r ≤ Rt := le_trans hrR.le (le_trans hRρ (min_le_left _ _))
  have haR : x ∈ ShortHullTrapping.coordinateBall e 0 r := by
    simpa [ShortHullTrapping.coordinateBall,e] using (le_max_left _ _).trans hdr
  have hbR : y ∈ ShortHullTrapping.coordinateBall e 0 r := by
    simpa [ShortHullTrapping.coordinateBall,e] using (le_max_right _ _).trans hdr
  have hseg := htrap r hrRt (x,y) haR hbR
  have hstay (t : ℝ) (ht : t ∈ ManifoldLength.times) : g.segment (x,y) t ∈ Metric.closedBall 0 r := by
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by simpa [ManifoldLength.times] using ht
    simpa [ShortHullTrapping.coordinateBall,e] using hseg.2 t ht'
  refine ⟨C,hC,?_,huniq⟩
  intro t ht
  refine ⟨g.segment (x,y) t, Metric.closedBall_subset_ball hrR (hstay t ht), ?_⟩
  exact (hpos ht).symm

theorem exists_transverse_plane_of_nonscalar_ricci
    [FiniteDimensional ℝ E] [T2Space M] {i : ι} (hdim : Module.finrank ℝ E = 3)
    (hcenter : (0 : E) ∈ (A.chart i).target)
    (hg : ContDiffAt ℝ 2 (A.metric i).g 0)
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ 0)
    (hmetric : ∀ a b : E, (A.metric i).g 0 a b = ⟪a,b⟫_ℝ)
    (hnonscalar : ¬ ∃ k : ℝ, ∀ a b : E,
      AffineProjectiveRigidity.ricci
        (AffineProjectiveRigidity.curvature (A.metric i).Γ 0) a b =
          k * ⟪a,b⟫_ℝ) :
    ∃ a b : E, a ≠ 0 ∧ (∀ k : ℝ, b ≠ k • a) ∧
      (riemann (A.metric i).Γ 0 a b a ∉ Submodule.span ℝ ({a,b} : Set E) ∨
       riemann (A.metric i).Γ 0 a b b ∉ Submodule.span ℝ ({a,b} : Set E)) := by
  let m := A.metric i
  change ∀ a b, m.g 0 a b = ⟪a,b⟫_ℝ at hmetric
  have hmOpen : IsOpen m.domain := by rw [A.domain i]; exact (A.chart i).open_target
  have hm0 : (0 : E) ∈ m.domain := A.domain i ▸ hcenter
  have hd := hΓ.differentiableAt (by norm_num)
  have hskew (a b c d : E) :
      ⟪riemann m.Γ 0 a b c,d⟫_ℝ + ⟪c,riemann m.Γ 0 a b d⟫_ℝ = 0 := by
    simpa only [hmetric] using
      CoordinateCurvature.riemann_metric_skew m (hmOpen.mem_nhds hm0) hg hd a b c d
  have hB := CoordinateCurvature.riemann_bianchi hd
    (eventually_of_mem (hmOpen.mem_nhds hm0) fun _ hx => m.torsion_free _ hx)
  exact transverse_of_nonscalar_ricci hdim m.Γ 0 hskew hB hnonscalar

theorem eventually_ambient_exponential_hull_nonclosed_of_nonscalar_ricci
    [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] {i : ι}
    (hdim : Module.finrank ℝ E = 3)
    (g : ShortGeodesicChart.ShortExponential
      (ShortGeodesicChart.christoffelAcceleration (A.metric i).Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ 0)
    (hg : ContDiffAt ℝ 2 (A.metric i).g 0)
    (hzero : (A.metric i).Γ 0 = 0)
    (hRad : ∀ᶠ X in 𝓝 (0 : E), (A.metric i).Γ X X X = 0)
    (hcenter : (0 : E) ∈ (A.chart i).target)
    (hmetric : ∀ a b : E, (A.metric i).g 0 a b = ⟪a,b⟫_ℝ)
    (hnonscalar : ¬ ∃ k : ℝ, ∀ a b : E,
      AffineProjectiveRigidity.ricci
        (AffineProjectiveRigidity.curvature (A.metric i).Γ 0) a b =
          k * ⟪a,b⟫_ℝ) :
    ∃ a b : E, a ≠ 0 ∧ (∀ k : ℝ, b ≠ k • a) ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let exp := fun v : E => (A.chart i).symm (g.endpoint (0,v))
        let H := EinsteinRepeatedAmbientHull.hull A
          ({exp 0, exp (r • a), exp (r • b)} : Set M)
        IsCompact (closure H) ∧ ¬ IsClosed H ∧
          ∃ q ∈ closure H, q ∉ H ∧
            ∀ x ∈ closure H, ∀ y ∈ closure H, x ≠ y →
              ∀ D : ManifoldLength.AffineChord A x y, D.Minimizing →
                ∀ t ∈ Ioo (0 : ℝ) 1, D.pos t ≠ q := by
  obtain ⟨a,b,ha,hb,hcurv⟩ := exists_transverse_plane_of_nonscalar_ricci
    (A := A) hdim hcenter hg hΓ hmetric hnonscalar
  refine ⟨a,b,ha,hb,?_⟩
  apply CubicHullTheorem.eventually_ambient_exponential_hull_nonclosed
    A i g hΓ hzero hRad hcenter
    (fun X => by rw [hmetric X X, real_inner_self_eq_norm_sq]) a b ha hb ?_
  exact hcurv

theorem eventually_exponential_generators_in_coordinate_ball
    [FiniteDimensional ℝ E] {i : ι}
    (g : ShortGeodesicChart.ShortExponential
      (ShortGeodesicChart.christoffelAcceleration (A.metric i).Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ 0)
    (hzero : (A.metric i).Γ 0 = 0)
    (hRad : ∀ᶠ X in 𝓝 (0 : E), (A.metric i).Γ X X X = 0)
    (a b : E) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      ({(A.chart i).symm (g.endpoint (0,0)),
        (A.chart i).symm (g.endpoint (0,r • a)),
        (A.chart i).symm (g.endpoint (0,r • b))} : Set M) ⊆
        (A.chart i).symm '' Metric.closedBall 0 (r*(‖a‖+‖b‖)) := by
  have hrad := CubicHullTheorem.eventually_normal_radial_endpoint g hΓ hzero hRad
  have hAt (v : E) : ∀ᶠ r : ℝ in 𝓝[>] 0, g.endpoint (0,r • v) = r • v := by
    have hc : Continuous (fun r : ℝ => r • v) := by fun_prop
    have ht : Tendsto (fun r : ℝ => r • v) (𝓝[>] 0) (𝓝 (0 : E)) := by
      simpa only [zero_smul] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    filter_upwards [ht.eventually hrad] with r hr
    change (g.path (0,r • v) 1).1 = r • v
    rw [hr.2 1 (by norm_num)]
    simp
  filter_upwards [hAt a, hAt b, self_mem_nhdsWithin] with r ha hb hr
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with hx | hx | hx
  · subst x
    refine ⟨0, ⟨?_, ?_⟩⟩
    · rw [Metric.mem_closedBall, dist_self]
      exact mul_nonneg hr.le (add_nonneg (norm_nonneg _) (norm_nonneg _))
    · rw [g.endpoint_at_rest]
  · subst x
    rw [ha]
    refine ⟨r • a, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg b)) hr.le
  · subst x
    rw [hb]
    refine ⟨r • b, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg a)) hr.le

set_option maxHeartbeats 1000000 in
theorem eventually_intrinsic_exponential_hull_nonclosed_of_nonscalar_ricci
    [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] {i : ι}
    (hdim : Module.finrank ℝ E = 3)
    (g : ShortGeodesicChart.ShortExponential
      (ShortGeodesicChart.christoffelAcceleration (A.metric i).Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ 0)
    (hg : ContDiffAt ℝ 2 (A.metric i).g 0)
    (hzero : (A.metric i).Γ 0 = 0)
    (hRad : ∀ᶠ X in 𝓝 (0 : E), (A.metric i).Γ X X X = 0)
    (hcenter : (0 : E) ∈ (A.chart i).target)
    (hmetric : ∀ a b : E, (A.metric i).g 0 a b = ⟪a,b⟫_ℝ)
    (hnonscalar : ¬ ∃ k : ℝ, ∀ a b : E,
      AffineProjectiveRigidity.ricci
        (AffineProjectiveRigidity.curvature (A.metric i).Γ 0) a b =
          k * ⟪a,b⟫_ℝ) :
    ∃ a b : E, a ≠ 0 ∧ (∀ k : ℝ, b ≠ k • a) ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let exp := fun v : E => (A.chart i).symm (g.endpoint (0,v))
        let gen := ({exp 0, exp (r • a), exp (r • b)} : Set M)
        let H := EinsteinRepeatedAmbientHull.hull A gen
        IsCompact (closure H) ∧ ¬ IsClosed H ∧
          IsCompact (closure (intrinsicHull A
            ((A.chart i).symm '' Metric.ball 0 (2*(r*(‖a‖+‖b‖)))) gen)) ∧
          ¬ IsClosed (intrinsicHull A
            ((A.chart i).symm '' Metric.ball 0 (2*(r*(‖a‖+‖b‖)))) gen) ∧
          IsCompact (closure (intrinsicHullSubtype (A := A)
            ((A.chart i).symm '' Metric.ball 0 (2*(r*(‖a‖+‖b‖)))) gen)) ∧
          ¬ IsClosed (intrinsicHullSubtype (A := A)
            ((A.chart i).symm '' Metric.ball 0 (2*(r*(‖a‖+‖b‖)))) gen) := by
  obtain ⟨a,b,ha,hb,hambient⟩ :=
    eventually_ambient_exponential_hull_nonclosed_of_nonscalar_ricci
      (A := A) hdim g hΓ hg hzero hRad hcenter hmetric hnonscalar
  obtain ⟨ρ,hρ,hbridge⟩ := eventually_normal_ball_hull_eq
    (A := A) g hΓ hcenter (fun v => by rw [hmetric v v, real_inner_self_eq_norm_sq])
  obtain ⟨ρc,hρc,hchords⟩ := exists_normal_ball_chords
    (A := A) g hΓ hcenter (fun v => by rw [hmetric v v, real_inner_self_eq_norm_sq])
  have hcontain := eventually_exponential_generators_in_coordinate_ball
    (A := A) g hΓ hzero hRad a b
  have hR : 0 < ‖a‖ + ‖b‖ := by
    have : 0 < ‖a‖ := norm_pos_iff.mpr ha
    linarith [norm_nonneg b]
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r*(‖a‖+‖b‖) < ρ := by
    have hc : ContinuousAt (fun r : ℝ => r*(‖a‖+‖b‖)) 0 := by fun_prop
    exact nhdsWithin_le_nhds (hc.tendsto.eventually
      (Iio_mem_nhds (by simpa using hρ)))
  have hsmallc : ∀ᶠ r : ℝ in 𝓝[>] 0, r*(‖a‖+‖b‖) < ρc := by
    have hc : ContinuousAt (fun r : ℝ => r*(‖a‖+‖b‖)) 0 := by fun_prop
    exact nhdsWithin_le_nhds (hc.tendsto.eventually
      (Iio_mem_nhds (by simpa using hρc)))
  refine ⟨a,b,ha,hb,?_⟩
  filter_upwards [hambient,hcontain,hsmall,hsmallc,self_mem_nhdsWithin]
    with r hA hG hs hsc hr
  let exp := fun v : E => (A.chart i).symm (g.endpoint (0,v))
  let gen := ({exp 0, exp (r • a), exp (r • b)} : Set M)
  let H := EinsteinRepeatedAmbientHull.hull A gen
  let s := r*(‖a‖+‖b‖)
  let U := (A.chart i).symm '' Metric.ball 0 (2*s)
  let V := (A.chart i).symm '' Metric.closedBall 0 s
  have hspos : 0 < s := mul_pos hr hR
  have hball := hchords s hspos (le_of_lt hsc)
  have hgen : gen ⊆ V := by
    simpa [exp] using hG
  have hEq := hbridge s hspos (le_of_lt hs) gen (by simpa [V,s] using hgen)
  have hEq' : intrinsicHull A U gen = H := by simpa [U,s,H] using hEq
  have htarget : Metric.ball 0 (2*s) ⊆ (A.chart i).target := hball.1
  have hVU : V ⊆ U := by
    intro x hx
    rcases hx with ⟨v,hv,rfl⟩
    exact ⟨v,Metric.closedBall_subset_ball (by nlinarith [hspos]) hv,rfl⟩
  have hgenU : gen ⊆ U := hgen.trans hVU
  have hclosed : ∀ a ∈ V, ∀ b ∈ V, ∀ D : ManifoldLength.AffineChord A a b,
      D.Minimizing → MapsTo D.pos ManifoldLength.times V := by
    intro a ha b hb D hD
    rcases ha with ⟨x,hx,rfl⟩
    rcases hb with ⟨y,hy,rfl⟩
    obtain ⟨_,_,_,hstay⟩ := hball.2 (x,y) hx hy
    exact hstay D hD
  have hHsubset : H ⊆ V := by
    intro x hx
    change x ∈ EinsteinRepeatedAmbientHull.hull A gen at hx
    change x ∈ ⋃ n, EinsteinRepeatedAmbientHull.stage A gen n at hx
    rcases Set.mem_iUnion.mp hx with ⟨n,hn⟩
    exact ambientStage_subset (A := A) V gen hgen hclosed n hn
  have hVcompact : IsCompact V := by
    apply (isCompact_closedBall (0 : E) s).image_of_continuousOn
    apply (A.chart i).continuousOn_symm.mono
    intro v hv
    exact htarget (Metric.closedBall_subset_ball (by nlinarith [hspos]) hv)
  have hVclosed : IsClosed V := hVcompact.isClosed
  have hclosureSsubU : closure (intrinsicHull A U gen) ⊆ U :=
    by rw [hEq']; exact (closure_minimal hHsubset hVclosed).trans hVU
  have himage : (Subtype.val : U → M) '' intrinsicHullSubtype (A := A) U gen =
      intrinsicHull A U gen := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x,intrinsicHull_subset hgenU hx⟩,hx,rfl⟩
  have himageClosure : (Subtype.val : U → M) ''
      closure (intrinsicHullSubtype (A := A) U gen) = closure (intrinsicHull A U gen) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [intrinsicHullSubtype_closure_eq_preimage (intrinsicHull_subset hgenU)] at hy
      exact hy
    · intro hx
      refine ⟨⟨x,hclosureSsubU hx⟩,?_,rfl⟩
      rw [intrinsicHullSubtype_closure_eq_preimage (intrinsicHull_subset hgenU)]
      exact hx
  have hclosureEq : closure H = closure (intrinsicHull A U gen) :=
    congrArg closure hEq'.symm
  have hcompactS : IsCompact (closure (intrinsicHull A U gen)) := by
    rw [← hclosureEq]
    exact hA.1
  have hcompactSubtype : IsCompact (closure (intrinsicHullSubtype (A := A) U gen)) := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [himageClosure]
    exact hcompactS
  have hnotclosedS : ¬ IsClosed (intrinsicHull A U gen) := by
    intro hclosedS
    have hclosedH : IsClosed H := by
      rw [← hEq']
      exact hclosedS
    exact hA.2.1 hclosedH
  have himageSub : (Subtype.val : U → M) '' intrinsicHullSubtype (A := A) U gen =
      intrinsicHull A U gen := himage
  have hnotclosedSubtype : ¬ IsClosed (intrinsicHullSubtype (A := A) U gen) := by
    intro hclosedSubtype
    have hclosureEq : closure (intrinsicHullSubtype (A := A) U gen) =
        intrinsicHullSubtype (A := A) U gen := closure_eq_iff_isClosed.mpr hclosedSubtype
    have hclosureEqAmbient : closure (intrinsicHull A U gen) = intrinsicHull A U gen := by
      calc
        closure (intrinsicHull A U gen) = (Subtype.val : U → M) ''
            closure (intrinsicHullSubtype (A := A) U gen) := himageClosure.symm
        _ = (Subtype.val : U → M) '' intrinsicHullSubtype (A := A) U gen := by rw [hclosureEq]
        _ = intrinsicHull A U gen := himageSub
    exact hnotclosedS (closure_eq_iff_isClosed.mp hclosureEqAmbient)
  refine ⟨hA.1,hA.2.1,?_,?_,hcompactSubtype,hnotclosedSubtype⟩
  · rw [hEq]
    exact hA.1
  · rw [hEq]
    exact hA.2.1

theorem dimension_three_classification [PreconnectedSpace M]
    [CompleteSpace E] [ProperSpace E] [FiniteDimensional ℝ E]
    (A : ManifoldLength.MetricAtlas ι E M)
    (hdim : Module.finrank ℝ E = 3)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).g x)
    (hA : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x) :
      ((∀ p : M, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U,
      IsCompact (EinsteinRepeatedAmbientHull.hull A ({a,b,c} : Set M))) ↔
    ∃ k : ℝ, ∀ i x, x ∈ (A.chart i).target → ∀ a b c : E,
      riemann (A.metric i).Γ x a b c =
          k • ((A.metric i).g x b c • a - (A.metric i).g x a c • b)) := by
  exact _root_.KKM.CubicHullSchur.locally_compact_triples_iff_constant_curvature
    A (by omega) hg hA

theorem ricci_overlap_invariant [FiniteDimensional ℝ E] {i j : ι} {x : E}
    (A : ManifoldLength.MetricAtlas ι E M)
    (hx : x ∈ (A.chart i).target)
    (hy : (A.chart i).symm x ∈ (A.chart j).source)
    (hq : ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x)
    (hn : DifferentiableAt ℝ (A.metric i).Γ x)
    (hm : DifferentiableAt ℝ (A.metric j).Γ ((A.chart j) ((A.chart i).symm x)))
    (a b : E) :
    AffineProjectiveRigidity.ricci
      (AffineProjectiveRigidity.curvature (A.metric j).Γ
        ((A.chart j) ((A.chart i).symm x)))
      (fderiv ℝ ((A.chart j) ∘ (A.chart i).symm) x a)
      (fderiv ℝ ((A.chart j) ∘ (A.chart i).symm) x b) =
    AffineProjectiveRigidity.ricci
      (AffineProjectiveRigidity.curvature (A.metric i).Γ x) a b := by
  let q := (A.chart j) ∘ (A.chart i).symm
  let J := fderiv ℝ q x
  have hinj : Function.Injective J := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    by_contra hne
    have he := A.overlap i j x hx hy w w
    change J w = 0 at hw
    rw [hw] at he
    simp only [map_zero, ContinuousLinearMap.zero_apply] at he
    exact (A.positive i x hx w hne).ne' he.symm
  have hsurj : Function.Surjective J := LinearMap.injective_iff_surjective.mp hinj
  let e : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective J ⟨hinj,hsurj⟩
  have hcurv := CubicHullCurvatureOverlap.riemann_overlap A hx hy hq hn hm
  have hconj :
      ((((AffineProjectiveRigidity.curvature (A.metric j).Γ (q x)).flip (J a)).flip (J b))) =
        e.conj ((((AffineProjectiveRigidity.curvature (A.metric i).Γ x).flip a).flip b)) := by
    ext z
    change CoordinateCurvature.riemann (A.metric j).Γ (q x) z (J a) (J b) =
      J (CoordinateCurvature.riemann (A.metric i).Γ x (e.symm z) a b)
    have hz : J (e.symm z) = z := e.apply_symm_apply z
    have h := hcurv (e.symm z) a b
    change CoordinateCurvature.riemann (A.metric j).Γ (q x) (J (e.symm z)) (J a) (J b) =
      J (CoordinateCurvature.riemann (A.metric i).Γ x (e.symm z) a b) at h
    rw [hz] at h
    exact h
  unfold AffineProjectiveRigidity.ricci
  exact (congrArg (LinearMap.trace ℝ E) hconj).trans
    (LinearMap.trace_conj' _ e)

theorem nonscalar_ricci_of_overlap [FiniteDimensional ℝ E] {i j : ι} {x : E}
    (A : ManifoldLength.MetricAtlas ι E M)
    (hx : x ∈ (A.chart i).target)
    (hy : (A.chart i).symm x ∈ (A.chart j).source)
    (hq : ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x)
    (hn : DifferentiableAt ℝ (A.metric i).Γ x)
    (hm : DifferentiableAt ℝ (A.metric j).Γ ((A.chart j) ((A.chart i).symm x)))
    (hnonscalar : ¬ ∃ k : ℝ, ∀ a b : E,
      AffineProjectiveRigidity.ricci
        (AffineProjectiveRigidity.curvature (A.metric i).Γ x) a b =
          k * (A.metric i).g x a b) :
    ¬ ∃ k : ℝ, ∀ a b : E,
      AffineProjectiveRigidity.ricci
        (AffineProjectiveRigidity.curvature (A.metric j).Γ
          ((A.chart j) ((A.chart i).symm x))) a b =
            k * (A.metric j).g ((A.chart j) ((A.chart i).symm x)) a b := by
  intro hscalar
  apply hnonscalar
  obtain ⟨k,hk⟩ := hscalar
  refine ⟨k,?_⟩
  intro a b
  let J := fderiv ℝ ((A.chart j) ∘ (A.chart i).symm) x
  have hr := ricci_overlap_invariant A hx hy hq hn hm a b
  have hmetric := A.overlap i j x hx hy a b
  calc
    AffineProjectiveRigidity.ricci
        (AffineProjectiveRigidity.curvature (A.metric i).Γ x) a b =
        AffineProjectiveRigidity.ricci
          (AffineProjectiveRigidity.curvature (A.metric j).Γ
            ((A.chart j) ((A.chart i).symm x))) (J a) (J b) := hr.symm
    _ = k * (A.metric j).g ((A.chart j) ((A.chart i).symm x)) (J a) (J b) := hk (J a) (J b)
    _ = k * (A.metric i).g x a b := by rw [hmetric]

set_option maxHeartbeats 1000000 in
theorem exists_normal_refinement_nonscalar_point
    [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M]
    (A : ManifoldLength.MetricAtlas ι E M)
    (hdim : Module.finrank ℝ E = 3)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).g x)
    (hA : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x)
    (i : ι) (p : M) (hp : p ∈ (A.chart i).source)
    (hnonscalar : ¬ ∃ k : ℝ, ∀ a b : E,
      AffineProjectiveRigidity.ricci
        (AffineProjectiveRigidity.curvature (A.metric i).Γ ((A.chart i) p)) a b =
          k * (A.metric i).g ((A.chart i) p) a b) :
    ∃ (B : ManifoldLength.MetricAtlas (ι ⊕ M) E M)
      (R : ManifoldLength.AtlasRefinement A B) (j : ι ⊕ M),
      CubicHullSchur.NormalAt B j p ∧
      ∃ g : ShortGeodesicChart.ShortExponential
          (ShortGeodesicChart.christoffelAcceleration (B.metric j).Γ) (0 : E),
      ∃ a b : E, a ≠ 0 ∧ (∀ k : ℝ, b ≠ k • a) ∧
        (∀ᶠ r : ℝ in 𝓝[>] 0,
          let exp := fun v : E => (B.chart j).symm (g.endpoint (0,v))
          let gen := ({exp 0, exp (r • a), exp (r • b)} : Set M)
          let H := EinsteinRepeatedAmbientHull.hull B gen
          IsCompact (closure H) ∧ ¬ IsClosed H ∧
            IsCompact (closure (intrinsicHull B
              ((B.chart j).symm '' Metric.ball 0 (2*(r*(‖a‖+‖b‖)))) gen)) ∧
            ¬ IsClosed (intrinsicHull B
              ((B.chart j).symm '' Metric.ball 0 (2*(r*(‖a‖+‖b‖)))) gen) ∧
            IsCompact (closure (intrinsicHullSubtype (A := B)
              ((B.chart j).symm '' Metric.ball 0 (2*(r*(‖a‖+‖b‖)))) gen)) ∧
            ¬ IsClosed (intrinsicHullSubtype (A := B)
              ((B.chart j).symm '' Metric.ball 0 (2*(r*(‖a‖+‖b‖)))) gen)) ∧
        (∀ gen : Set M, EinsteinRepeatedAmbientHull.hull A gen =
          EinsteinRepeatedAmbientHull.hull B gen) ∧
        (∀ W ∈ 𝓝 p, ∀ᶠ r : ℝ in 𝓝[>] 0,
          let exp := fun v : E => (B.chart j).symm (g.endpoint (0,v))
          let gen := ({exp 0, exp (r • a), exp (r • b)} : Set M)
          gen ⊆ W ∧ intrinsicHull B
            ((B.chart j).symm '' Metric.ball 0 (2*(r*(‖a‖+‖b‖)))) gen ⊆ W) ∧
        ∀ᶠ r : ℝ in 𝓝[>] 0,
          let U := (B.chart j).symm '' Metric.ball 0 (2*(r*(‖a‖+‖b‖)))
          (∀ a' ∈ U, ∀ b' ∈ U,
            ∃ C : ManifoldLength.AffineChord B a' b',
              C.Minimizing ∧ MapsTo C.pos ManifoldLength.times U ∧
                ∀ D : ManifoldLength.AffineChord B a' b', D.Minimizing →
                  EqOn D.pos C.pos ManifoldLength.times) ∧
            ∀ v ∈ Metric.ball 0 (2*(r*(‖a‖+‖b‖))),
              (0,v) ∈ g.source ∧ g.endpoint (0,v) = v := by
  have hΓA : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x := by
    intro i x hx
    exact (A.metric i).christoffel_smooth
      (by rw [A.domain i]; exact (A.chart i).open_target)
      (fun y hy => hg i y (A.domain i ▸ hy))
      (fun y hy => A.positive i y (A.domain i ▸ hy)) x (A.domain i ▸ hx)
  have hg2 : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x := by
    intro i x hx
    exact (hg i x hx).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨B,R,hnormal,hΓB,hgB,htransB⟩ :=
    CubicHullSchur.exists_normal_atlas A hg2 hΓA hA
  obtain ⟨j,hN⟩ := hnormal p
  let x := (A.chart i) p
  let iB := R.oldIndex i
  have hxA : x ∈ (A.chart i).target := (A.chart i).map_source hp
  have hxB : x ∈ (B.chart iB).target := by rw [R.chart_eq i]; exact hxA
  have hsymm : (B.chart iB).symm x = p := by
    rw [R.chart_eq i]
    exact (A.chart i).left_inv hp
  have hyB : (B.chart iB).symm x ∈ (B.chart j).source := hsymm ▸ hN.source
  have h0 : (0 : E) ∈ (B.chart j).target := by
    rw [← hN.center]
    exact (B.chart j).map_source hN.source
  have hqx : (B.chart j) ((B.chart iB).symm x) = 0 := by rw [hsymm,hN.center]
  have hq := htransB iB j x hxB hyB
  have hn := (hΓB iB x hxB).differentiableAt (by norm_num)
  have hm : DifferentiableAt ℝ (B.metric j).Γ
      ((B.chart j) ((B.chart iB).symm x)) := by
    rw [hqx]
    exact (hΓB j 0 h0).differentiableAt (by norm_num)
  have hnonOld : ¬ ∃ k : ℝ, ∀ a b : E,
      AffineProjectiveRigidity.ricci
        (AffineProjectiveRigidity.curvature (B.metric iB).Γ x) a b =
          k * (B.metric iB).g x a b := by
    rw [R.metric_eq i]
    simpa [x] using hnonscalar
  have hnonB := nonscalar_ricci_of_overlap B hxB hyB hq hn hm hnonOld
  have hnonB0 : ¬ ∃ k : ℝ, ∀ a b : E,
      AffineProjectiveRigidity.ricci
        (AffineProjectiveRigidity.curvature (B.metric j).Γ 0) a b =
          k * (B.metric j).g 0 a b := by
    simpa only [hqx] using hnonB
  have hnonInner : ¬ ∃ k : ℝ, ∀ a b : E,
      AffineProjectiveRigidity.ricci
        (AffineProjectiveRigidity.curvature (B.metric j).Γ 0) a b =
          k * ⟪a,b⟫_ℝ := by
    intro hscalar
    apply hnonB0
    obtain ⟨k,hk⟩ := hscalar
    refine ⟨k,?_⟩
    intro a b
    calc
      AffineProjectiveRigidity.ricci
          (AffineProjectiveRigidity.curvature (B.metric j).Γ 0) a b =
          k * ⟪a,b⟫_ℝ := hk a b
      _ = k * (B.metric j).g 0 a b := by rw [← hN.inner_at_center a b]
  let g := Classical.choice (ShortGeodesicChart.exists_christoffel_shortExponential
    ((hΓB j 0 h0).of_le (by norm_num)))
  have hmetricCenter : ∀ a b : E, (B.metric j).g 0 a b = ⟪a,b⟫_ℝ := hN.inner_at_center
  have hpoint := eventually_intrinsic_exponential_hull_nonclosed_of_nonscalar_ricci
    (A := B) hdim g (hΓB j 0 h0) (hgB j 0 h0) hN.zero_connection hN.radial h0
    hmetricCenter hnonInner
  obtain ⟨ρstrong,hρstrong,hstrong⟩ := exists_strongly_convex_normal_balls
    (A := B) g (hΓB j 0 h0) h0 (fun v => by
      rw [hmetricCenter v v, real_inner_self_eq_norm_sq])
  have hradial := CubicHullTheorem.eventually_normal_radial_endpoint g
    (hΓB j 0 h0) hN.zero_connection hN.radial
  obtain ⟨δrad,hδrad,hradialball⟩ := Metric.mem_nhds_iff.mp hradial
  obtain ⟨a,b,ha,hb,hprops⟩ := hpoint
  refine ⟨B,R,j,hN,g,a,b,ha,hb,hprops,?_,?_⟩
  · intro gen
    exact R.hull_eq gen
  · constructor
    · intro W hW
      have hsym0 : (B.chart j).symm (0 : E) = p := by
        rw [← hN.center]
        exact (B.chart j).left_inv hN.source
      have htend : Tendsto (B.chart j).symm (𝓝 (0 : E)) (𝓝 p) := by
        rw [← hsym0]
        exact (((B.chart j).continuousOn_symm 0 h0).continuousAt
          ((B.chart j).open_target.mem_nhds h0)).tendsto
      obtain ⟨δ,hδ,hcoord⟩ := Metric.mem_nhds_iff.mp
        (htend.eventually hW)
      have hcontain := eventually_exponential_generators_in_coordinate_ball
        (A := B) g (hΓB j 0 h0) hN.zero_connection hN.radial a b
      have hRpos : 0 < ‖a‖ + ‖b‖ := by
        have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
        linarith [norm_nonneg b]
      have hscale : ∀ᶠ r : ℝ in 𝓝[>] 0, 2*(r*(‖a‖+‖b‖)) < δ := by
        have hc : ContinuousAt (fun r : ℝ => 2*(r*(‖a‖+‖b‖))) 0 := by fun_prop
        exact nhdsWithin_le_nhds (hc.tendsto.eventually
          (Iio_mem_nhds (by simpa using hδ)))
      filter_upwards [hcontain,hscale,self_mem_nhdsWithin] with r hgen hrad hr
      let exp := fun v : E => (B.chart j).symm (g.endpoint (0,v))
      let gen := ({exp 0, exp (r • a), exp (r • b)} : Set M)
      let U := (B.chart j).symm '' Metric.ball 0 (2*(r*(‖a‖+‖b‖)))
      have hgenClosed : gen ⊆ (B.chart j).symm ''
          Metric.closedBall 0 (r*(‖a‖+‖b‖)) := by simpa [exp] using hgen
      have hlt : r*(‖a‖+‖b‖) < 2*(r*(‖a‖+‖b‖)) := by nlinarith [mul_pos hr hRpos]
      have hgenU : gen ⊆ U := hgenClosed.trans
        (Set.image_mono (Metric.closedBall_subset_ball hlt))
      have hU : U ⊆ W := by
        intro z hz
        rcases hz with ⟨v,hv,rfl⟩
        apply hcoord
        exact (Metric.ball_subset_ball hrad.le) hv
      exact ⟨hgenU.trans hU, (intrinsicHull_subset hgenU).trans hU⟩
    · have hsmallStrong : ∀ᶠ r : ℝ in 𝓝[>] 0,
          2*(r*(‖a‖+‖b‖)) ≤ ρstrong := by
        have hc : ContinuousAt (fun r : ℝ => 2*(r*(‖a‖+‖b‖))) 0 := by fun_prop
        filter_upwards [nhdsWithin_le_nhds (hc.tendsto.eventually
          (Iio_mem_nhds (by simpa using hρstrong)))] with r hr
        exact le_of_lt hr
      have hsmallRadial : ∀ᶠ r : ℝ in 𝓝[>] 0,
          2*(r*(‖a‖+‖b‖)) < δrad := by
        have hc : ContinuousAt (fun r : ℝ => 2*(r*(‖a‖+‖b‖))) 0 := by fun_prop
        exact nhdsWithin_le_nhds (hc.tendsto.eventually
          (Iio_mem_nhds (by simpa using hδrad)))
      filter_upwards [hsmallStrong,hsmallRadial,self_mem_nhdsWithin]
        with r hr hradialscale hpos
      let Ropen := 2*(r*(‖a‖+‖b‖))
      let U := (B.chart j).symm '' Metric.ball 0 Ropen
      have hRpos : 0 < ‖a‖ + ‖b‖ := by
        have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
        linarith [norm_nonneg b]
      have hRopen : 0 < Ropen := by
        dsimp [Ropen]
        exact mul_pos (by norm_num) (mul_pos hpos hRpos)
      obtain ⟨_,hstrongR⟩ := hstrong Ropen hRopen
        (by dsimp [Ropen]; exact hr)
      refine ⟨?_,?_⟩
      · simpa [U,Ropen] using hstrongR
      · intro v hv
        have hv' : v ∈ Metric.ball 0 δrad :=
          Metric.ball_subset_ball hradialscale.le hv
        obtain ⟨hsource,hpath⟩ := hradialball hv'
        refine ⟨hsource,?_⟩
        change (g.path (0,v) 1).1 = v
        rw [hpath 1 (by norm_num)]
        simp

theorem dimension_three_combined [PreconnectedSpace M] [CompleteSpace E]
    [ProperSpace E] [FiniteDimensional ℝ E] [T2Space M]
    (A : ManifoldLength.MetricAtlas ι E M)
    (hdim : Module.finrank ℝ E = 3)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).g x)
    (hA : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x) :
    (∀ i p (hp : p ∈ (A.chart i).source)
      (hn : ¬ ∃ k : ℝ, ∀ a b : E,
        AffineProjectiveRigidity.ricci
          (AffineProjectiveRigidity.curvature (A.metric i).Γ ((A.chart i) p)) a b =
            k * (A.metric i).g ((A.chart i) p) a b),
      (∃ (B : ManifoldLength.MetricAtlas (ι ⊕ M) E M)
        (R : ManifoldLength.AtlasRefinement A B) (j : ι ⊕ M),
        CubicHullSchur.NormalAt B j p ∧
        ∃ g : ShortGeodesicChart.ShortExponential
            (ShortGeodesicChart.christoffelAcceleration (B.metric j).Γ) (0 : E),
        ∃ a b : E, a ≠ 0 ∧ (∀ k : ℝ, b ≠ k • a) ∧
          (∀ᶠ r : ℝ in 𝓝[>] 0,
            let exp := fun v : E => (B.chart j).symm (g.endpoint (0,v))
            let gen := ({exp 0, exp (r • a), exp (r • b)} : Set M)
            let H := EinsteinRepeatedAmbientHull.hull B gen
            IsCompact (closure H) ∧ ¬ IsClosed H ∧
              IsCompact (closure (intrinsicHull B
                ((B.chart j).symm '' Metric.ball 0 (2*(r*(‖a‖+‖b‖)))) gen)) ∧
              ¬ IsClosed (intrinsicHull B
                ((B.chart j).symm '' Metric.ball 0 (2*(r*(‖a‖+‖b‖)))) gen) ∧
              IsCompact (closure (intrinsicHullSubtype (A := B)
                ((B.chart j).symm '' Metric.ball 0 (2*(r*(‖a‖+‖b‖)))) gen)) ∧
              ¬ IsClosed (intrinsicHullSubtype (A := B)
                ((B.chart j).symm '' Metric.ball 0 (2*(r*(‖a‖+‖b‖)))) gen)) ∧
          (∀ gen : Set M, EinsteinRepeatedAmbientHull.hull A gen =
            EinsteinRepeatedAmbientHull.hull B gen) ∧
          (∀ W ∈ 𝓝 p, ∀ᶠ r : ℝ in 𝓝[>] 0,
            let exp := fun v : E => (B.chart j).symm (g.endpoint (0,v))
            let gen := ({exp 0, exp (r • a), exp (r • b)} : Set M)
            gen ⊆ W ∧ intrinsicHull B
              ((B.chart j).symm '' Metric.ball 0 (2*(r*(‖a‖+‖b‖)))) gen ⊆ W) ∧
          (∀ᶠ r : ℝ in 𝓝[>] 0,
            let U := (B.chart j).symm '' Metric.ball 0 (2*(r*(‖a‖+‖b‖)))
            (∀ a' ∈ U, ∀ b' ∈ U,
              ∃ C : ManifoldLength.AffineChord B a' b',
                C.Minimizing ∧ MapsTo C.pos ManifoldLength.times U ∧
                  ∀ D : ManifoldLength.AffineChord B a' b', D.Minimizing →
                    EqOn D.pos C.pos ManifoldLength.times) ∧
            ∀ v ∈ Metric.ball 0 (2*(r*(‖a‖+‖b‖))),
              (0,v) ∈ g.source ∧ g.endpoint (0,v) = v))) ∧
      ((∀ p : M, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U,
        IsCompact (EinsteinRepeatedAmbientHull.hull A ({a,b,c} : Set M))) ↔
        ∃ k : ℝ, ∀ i x, x ∈ (A.chart i).target → ∀ a b c : E,
          riemann (A.metric i).Γ x a b c =
            k • ((A.metric i).g x b c • a - (A.metric i).g x a c • b)) := by
  constructor
  · intro i p hp hn
    exact exists_normal_refinement_nonscalar_point A hdim hg hA i p hp hn
  · exact dimension_three_classification A hdim hg hA

end KKM.CubicHullDimensionThree

#print axioms KKM.CubicHullDimensionThree.transverse_of_nonscalar_ricci
#print axioms KKM.CubicHullDimensionThree.IntrinsicChord.ambient_minimizing
#print axioms KKM.CubicHullDimensionThree.intrinsicStage_eq_ambientStage
#print axioms KKM.CubicHullDimensionThree.intrinsicHull_eq_ambientHull
#print axioms KKM.CubicHullDimensionThree.exists_normal_ball_chords
#print axioms KKM.CubicHullDimensionThree.eventually_normal_ball_hull_eq
#print axioms KKM.CubicHullDimensionThree.exists_transverse_plane_of_nonscalar_ricci
#print axioms KKM.CubicHullDimensionThree.eventually_ambient_exponential_hull_nonclosed_of_nonscalar_ricci
#print axioms KKM.CubicHullDimensionThree.dimension_three_classification
#print axioms KKM.CubicHullDimensionThree.exists_strongly_convex_normal_balls
#print axioms KKM.CubicHullDimensionThree.ricci_overlap_invariant
#print axioms KKM.CubicHullDimensionThree.nonscalar_ricci_of_overlap
#print axioms KKM.CubicHullDimensionThree.exists_normal_refinement_nonscalar_point
#print axioms KKM.CubicHullDimensionThree.dimension_three_combined
