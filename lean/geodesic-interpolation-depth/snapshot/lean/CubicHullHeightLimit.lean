import CubicHullEdgeBarrier
import ShortSegmentMinimization
import CoordinateCurvature
import VariationalFlow

/-! Propagation of the two cubic barriers and the edge-height limit on the
closed hull of the chart's actual short geodesic segments. -/

open Filter Set Metric
open scoped Topology InnerProductSpace unitInterval

namespace KKM.CubicHullHeightLimit

noncomputable section

open ShortGeodesicChart HullInterpolation CubicHullEdgeBarrier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A continuous function convex along the chords of the closed finite-stage
hull is bounded above there by any common bound at the generators. -/
theorem le_on_closed_shortHull {A : E × E → E} (g : ShortExponential A (0 : E))
    {G : Set E} {f : E → ℝ} {b : ℝ} (hf : Continuous f)
    (hG : ∀ x ∈ G, f x ≤ b)
    (hQ : ∀ ab : E × E, ab.1 ∈ closure (shortHull g G) →
      ab.2 ∈ closure (shortHull g G) → ab ∈ g.segmentDomain ∧
      ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ closure (shortHull g G))
    (hconv : ∀ ab : E × E, ab.1 ∈ closure (shortHull g G) →
      ab.2 ∈ closure (shortHull g G) → ab ∈ g.segmentDomain →
      ConvexOn ℝ (Icc 0 1) (fun t => f (g.segment ab t))) :
    ∀ x ∈ closure (shortHull g G), f x ≤ b := by
  classical
  let S := closure (shortHull g G) ∩ {x | f x ≤ b}
  have hS : IsClosed S := isClosed_closure.inter (isClosed_le hf continuous_const)
  have hsub : shortHull g G ⊆ S := by
    apply HullStageDescent.hull_minimal
    · exact fun x hx => ⟨subset_closure (subset_shortHull g G hx), hG x hx⟩
    · intro x hx y hy t
      obtain ⟨hab,hstay⟩ := hQ (x,y) hx.1 hy.1
      change (if (x,y) ∈ g.segmentDomain then g.segment (x,y) (t : ℝ) else x) ∈ S
      rw [if_pos hab]
      refine ⟨hstay t t.property, ?_⟩
      have ht := t.property
      have hc := (hconv (x,y) hx.1 hy.1 hab).2
        (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
        (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 (t : ℝ))
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add,
        g.segment_zero hab, g.segment_one hab] at hc
      exact hc.trans (by
        have h := add_le_add (mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left hy.2 ht.1)
        linarith only [h])
  exact fun x hx => (closure_minimal hsub hS hx).2

/-- Convexity from first and second derivatives certified on the parameter interval. -/
theorem convexOn_of_two_derivatives {f f₁ f₂ : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f₁ t) (Icc 0 1) t)
    (hf₁ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f₁ (f₂ t) (Icc 0 1) t)
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f₂ t) :
    ConvexOn ℝ (Icc 0 1) f := by
  have hinter t (ht : t ∈ interior (Icc (0 : ℝ) 1)) : Icc (0 : ℝ) 1 ∈ 𝓝 t :=
    mem_interior_iff_mem_nhds.mp ht
  have h₁ t (ht : t ∈ interior (Icc (0 : ℝ) 1)) : deriv f t = f₁ t :=
    ((hf t (interior_subset ht)).hasDerivAt (hinter t ht)).deriv
  have h₂ t (ht : t ∈ interior (Icc (0 : ℝ) 1)) : HasDerivAt (deriv f) (f₂ t) t :=
    ((hf₁ t (interior_subset ht)).hasDerivAt (hinter t ht)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_interior.mem_nhds ht) fun u hu => h₁ u hu)
  apply convexOn_of_deriv2_nonneg (convex_Icc (𝕜 := ℝ) 0 1)
    (fun t ht => (hf t ht).continuousWithinAt)
    (fun t ht => (hf t (interior_subset ht)).differentiableWithinAt.mono interior_subset)
    (fun t ht => (h₂ t ht).differentiableAt.differentiableWithinAt)
  intro t ht
  change 0 ≤ deriv (deriv f) t
  rw [(h₂ t ht).deriv]
  exact hpos t (interior_subset ht)

omit [CompleteSpace E] in
theorem height_abs_le {f s n z δ K M D : ℝ}
    (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hn : 0 ≤ n) (hD : n ≤ D)
    (hp : f + (δ + K * s) * (n - D) + M * (s * (s - 1) + z ^ 2) ≤ 0)
    (hm : -f + (δ + K * s) * (n - D) + M * (s * (s - 1) + z ^ 2) ≤ 0) :
    |f| ≤ δ * D + (K * D + M) * |s| := by
  have h₁ : (δ + K * s) * (D - n) ≤ δ * D + K * |s| * D := calc
    _ = δ * (D - n) + K * (s * (D - n)) := by ring
    _ ≤ δ * D + K * (|s| * D) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (by linarith only [hn]) hδ)
        (mul_le_mul_of_nonneg_left
          (mul_le_mul (le_abs_self s) (by linarith only [hn])
            (sub_nonneg.mpr hD) (abs_nonneg s)) hK)
    _ = _ := by ring
  have h₂ : M * (s * (1 - s) - z ^ 2) ≤ M * |s| := by
    apply mul_le_mul_of_nonneg_left _ hM
    nlinarith only [le_abs_self s, sq_nonneg s, sq_nonneg z]
  have h₃ : (δ + K * s) * (D - n) + M * (s * (1 - s) - z ^ 2) ≤
      δ * D + (K * D + M) * |s| := by
    nlinarith only [h₁,h₂]
  exact abs_le.mpr ⟨by nlinarith only [hm,h₃], by nlinarith only [hp,h₃]⟩

/-- Fix the barrier tolerance before taking the geometric limit. The
vanishing slack can be any one of the three, including at a corner. -/
theorem tendsto_zero_of_edge_bounds {ι : Type*} {F : Filter ι} {f s : ι → ℝ}
    {D : ℝ} (hD : 0 ≤ D) (hs : Tendsto s F (𝓝 0))
    (hb : ∀ δ > 0, ∃ B ≥ (0 : ℝ), ∀ᶠ i in F, |f i| ≤ δ * D + B * |s i|) :
    Tendsto f F (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (2 * (D + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨B,hB,hbounds⟩ := hb δ hδ
  have hδD : δ * D ≤ ε / 2 := by
    dsimp [δ]
    have hne : D + 1 ≠ 0 := by linarith
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [hε]
  have hlim : Tendsto (fun i => B * |s i|) F (𝓝 0) := by
    simpa only [abs_zero, mul_zero] using tendsto_const_nhds.mul hs.abs
  have hev := (Metric.tendsto_nhds.mp hlim) (ε / 2) (half_pos hε)
  filter_upwards [hbounds,hev] with i hi hv
  rw [Real.dist_eq, sub_zero] at hv ⊢
  rw [abs_of_nonneg (mul_nonneg hB (abs_nonneg _))] at hv
  linarith only [hi,hv,hδD]

private structure CurveJet (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  pos : ℝ → V
  vel : ℝ → V
  acc : ℝ → V
  pos_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt pos (vel t) (Icc 0 1) t
  vel_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt vel (acc t) (Icc 0 1) t

namespace CurveJet

private def map {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W) (c : CurveJet V) :
    CurveJet W where
  pos t := L (c.pos t)
  vel t := L (c.vel t)
  acc t := L (c.acc t)
  pos_deriv t ht := L.hasFDerivAt.comp_hasDerivWithinAt t (c.pos_deriv t ht)
  vel_deriv t ht := L.hasFDerivAt.comp_hasDerivWithinAt t (c.vel_deriv t ht)

private noncomputable def const (a : ℝ) : CurveJet ℝ where
  pos := fun _ => a
  vel := fun _ => 0
  acc := fun _ => 0
  pos_deriv t _ := hasDerivWithinAt_const t _ a
  vel_deriv t _ := hasDerivWithinAt_const t _ 0

private noncomputable def add (f g : CurveJet ℝ) : CurveJet ℝ where
  pos t := f.pos t + g.pos t
  vel t := f.vel t + g.vel t
  acc t := f.acc t + g.acc t
  pos_deriv t ht := (f.pos_deriv t ht).add (g.pos_deriv t ht)
  vel_deriv t ht := (f.vel_deriv t ht).add (g.vel_deriv t ht)

private noncomputable def scale (a : ℝ) (f : CurveJet ℝ) : CurveJet ℝ where
  pos t := a * f.pos t
  vel t := a * f.vel t
  acc t := a * f.acc t
  pos_deriv t ht := (f.pos_deriv t ht).const_mul a
  vel_deriv t ht := (f.vel_deriv t ht).const_mul a

private noncomputable def mul (f g : CurveJet ℝ) : CurveJet ℝ where
  pos t := f.pos t * g.pos t
  vel t := f.vel t * g.pos t + f.pos t * g.vel t
  acc t := f.acc t * g.pos t + 2 * f.vel t * g.vel t + f.pos t * g.acc t
  pos_deriv t ht := (f.pos_deriv t ht).mul (g.pos_deriv t ht)
  vel_deriv t ht := by
    convert (((f.vel_deriv t ht).mul (g.pos_deriv t ht)).add
      ((f.pos_deriv t ht).mul (g.vel_deriv t ht))) using 1
    ring

private noncomputable def normSq (f : CurveJet E) : CurveJet ℝ where
  pos t := ‖f.pos t‖ ^ 2
  vel t := 2 * ⟪f.pos t, f.vel t⟫_ℝ
  acc t := 2 * ‖f.vel t‖ ^ 2 + 2 * ⟪f.pos t, f.acc t⟫_ℝ
  pos_deriv t ht := (f.pos_deriv t ht).norm_sq
  vel_deriv t ht := by
    simpa only [real_inner_self_eq_norm_sq, mul_add, add_comm] using
      (((f.pos_deriv t ht).inner ℝ (f.vel_deriv t ht)).const_mul 2)

end CurveJet

/-- Linear coordinates of the generator plane, a normal projection, and
the linear functional measuring the physical height in that projection. -/
structure Coordinates (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  x : E →L[ℝ] ℝ
  y : E →L[ℝ] ℝ
  normal : E →L[ℝ] E
  height : E →L[ℝ] ℝ

variable (c : Coordinates E)

noncomputable def Coordinates.correctedHeight (r u v : ℝ) (X : E) : ℝ :=
  (r ^ 2)⁻¹ * c.height X - (v - u) * c.x X * c.y X

noncomputable def Coordinates.barrier (edge : Edge) (r u v sign δ K M D : ℝ) (X : E) : ℝ :=
  let s := slack edge (c.x X) (c.y X)
  sign * c.correctedHeight r u v X + (δ + K * s) * (‖X‖ ^ 2 - D) +
    M * (s * (s - 1) + ‖c.normal X‖ ^ 2)

private noncomputable def chordJet {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (r : ℝ) (ab : E × E) (hab : ab ∈ g.segmentDomain) : CurveJet E :=
  let start := g.endpointChart.symm ab
  CurveJet.map (r⁻¹ • ContinuousLinearMap.id ℝ E)
    { pos := fun t => (g.path start t).1
      vel := fun t => (g.path start t).2
      acc := fun t => christoffelAcceleration Γ (g.path start t)
      pos_deriv := fun t ht => (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt
        t (g.follows start hab.1.2 t ht)
      vel_deriv := fun t ht => (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt
        t (g.follows start hab.1.2 t ht) }

private noncomputable def slackJet (edge : Edge) (path : CurveJet E) : CurveJet ℝ :=
  let x := path.map c.x
  let y := path.map c.y
  match edge with
  | .x => x
  | .y => y
  | .diagonal => ((CurveJet.const 1).add (x.scale (-1))).add (y.scale (-1))

private noncomputable def heightJet (r u v : ℝ) (path : CurveJet E) : CurveJet ℝ :=
  ((path.map c.height).scale (r ^ 2)⁻¹).add
    (((path.map c.x).mul (path.map c.y)).scale (-(v - u)))

private noncomputable def barrierJet (edge : Edge) (r u v sign δ K M D : ℝ)
    (path : CurveJet E) : CurveJet ℝ :=
  let s := slackJet c edge path
  let a := path.normSq.add (CurveJet.const (-D))
  let z := (path.map c.normal).normSq
  (((heightJet c r u v path).scale sign).add
    (((CurveJet.const δ).add (s.scale K)).mul a)).add
    (((s.mul (s.add (CurveJet.const (-1)))).add z).scale M)

omit [CompleteSpace E] in
private theorem barrierJet_pos (edge : Edge) (r u v sign δ K M D : ℝ)
    (path : CurveJet E) (t : ℝ) :
    (barrierJet c edge r u v sign δ K M D path).pos t =
      c.barrier edge r u v sign δ K M D (path.pos t) := by
  cases edge <;>
    simp only [barrierJet, heightJet, slackJet, CurveJet.mul, CurveJet.add, CurveJet.scale,
      CurveJet.normSq, CurveJet.const, CurveJet.map, Coordinates.barrier, slack, Coordinates.correctedHeight] <;> ring

omit [CompleteSpace E] in
/-- The scalar second-derivative formula used by the first Lean batch is
the actual derivative of the barrier composed with a scaled short chord. -/
private theorem barrierJet_acc (edge : Edge) (r u v sign δ K M D : ℝ)
    (path : CurveJet E) (t : ℝ) :
    let X := path.pos t
    let V := path.vel t
    let A := path.acc t
    let s := slack edge (c.x X) (c.y X)
    let d := slackRate edge (c.x V) (c.y V)
    let s₂ := slackRate edge (c.x A) (c.y A)
    let f₂ := (heightJet c r u v path).acc t
    (barrierJet c edge r u v sign δ K M D path).acc t =
      barrierSecond sign f₂ δ K M s d ‖V‖ ‖c.normal V‖ (‖X‖ ^ 2 - D)
        (2 * ⟪X,V⟫_ℝ) (2 * ⟪X,A⟫_ℝ) s₂ (2 * ⟪c.normal X,c.normal A⟫_ℝ) := by
  cases edge <;>
    simp only [barrierJet, slackJet, CurveJet.mul, CurveJet.add, CurveJet.scale,
      CurveJet.normSq, CurveJet.const, CurveJet.map, slack, slackRate, barrierSecond] <;> ring

/-- Chords here are the endpoint-selected Christoffel geodesics in the
short chart. The input is just a lower bound on their scalar barrier Hessian. -/
theorem convex_barrier_on_chord {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E)) (edge : Edge)
    {ab : E × E} (hab : ab ∈ g.segmentDomain) (r u v sign δ K M D : ℝ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1,
      let X := r⁻¹ • g.segment ab t
      let V := r⁻¹ • (g.path (g.endpointChart.symm ab) t).2
      let A := r⁻¹ • christoffelAcceleration Γ (g.path (g.endpointChart.symm ab) t)
      let f₂ := (r ^ 2)⁻¹ * c.height A - (v - u) *
        (c.x A * c.y X + 2 * c.x V * c.y V + c.x X * c.y A)
      0 ≤ barrierSecond sign f₂ δ K M (slack edge (c.x X) (c.y X))
        (slackRate edge (c.x V) (c.y V)) ‖V‖ ‖c.normal V‖ (‖X‖ ^ 2 - D)
        (2 * ⟪X,V⟫_ℝ) (2 * ⟪X,A⟫_ℝ) (slackRate edge (c.x A) (c.y A))
        (2 * ⟪c.normal X,c.normal A⟫_ℝ)) :
    ConvexOn ℝ (Icc 0 1) (fun t => c.barrier edge r u v sign δ K M D (r⁻¹ • g.segment ab t)) := by
  let path := chordJet g r ab hab
  let B := barrierJet c edge r u v sign δ K M D path
  have hpos : B.pos = fun t => c.barrier edge r u v sign δ K M D (r⁻¹ • g.segment ab t) := by
    funext t
    exact barrierJet_pos c edge r u v sign δ K M D path t
  rw [← hpos]
  apply convexOn_of_two_derivatives B.pos_deriv B.vel_deriv
  intro t ht
  rw [show B.acc t = _ from barrierJet_acc c edge r u v sign δ K M D path t]
  simpa only [path, heightJet, CurveJet.add, CurveJet.scale, CurveJet.mul, CurveJet.map,
    chordJet, ShortExponential.segment, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, neg_mul, ← sub_eq_add_neg] using h t ht

noncomputable def Coordinates.heightSecond (c : Coordinates E) (r u v : ℝ) (X V A : E) : ℝ :=
  (r ^ 2)⁻¹ * c.height A - (v - u) *
    (c.x A * c.y X + 2 * c.x V * c.y V + c.x X * c.y A)

/-- The uniform estimates on the phase of one scaled chord that enter the
barrier. The constants B, C, C₀ precede the choice of radius and chord. -/
structure Coordinates.ChartBounds (edge : Edge) (r u v D B C C₀ : ℝ) (X V A : E) : Prop where
  slack_lower : -(C₀ * r ^ 2) ≤ slack edge (c.x X) (c.y X)
  x_pos : |c.x X| ≤ B
  y_pos : |c.y X| ≤ B
  x_vel : |c.x V| ≤ B * ‖V‖
  y_vel : |c.y V| ≤ B * ‖V‖
  height_error : |c.heightSecond r u v X V A - polynomial u v (c.x X) (c.y X) (c.x V) (c.y V)| ≤
    C * (r * ‖V‖ ^ 2 + ‖c.normal V‖ * ‖V‖)
  slack_bound : |slack edge (c.x X) (c.y X)| ≤ B
  slack_factor : |2 * slack edge (c.x X) (c.y X) - 1| ≤ B
  position_bound : |‖X‖ ^ 2 - D| ≤ B
  position_rate : |2 * ⟪X,V⟫_ℝ| ≤ B * ‖V‖
  position_error : |2 * ⟪X,A⟫_ℝ| ≤ C * r ^ 2 * ‖V‖ ^ 2
  slack_error : |slackRate edge (c.x A) (c.y A)| ≤ C * r ^ 2 * ‖V‖ ^ 2
  normal_error : |2 * ⟪c.normal X,c.normal A⟫_ℝ| ≤ C * r ^ 2 * ‖V‖ ^ 2

/-- The edge and corner limit, conditional only on explicit uniform
estimates on the slopes and accelerations of the scaled short geodesics.
G r contains the actual unscaled radial generators. -/
theorem edge_height_tendsto {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E)) (G : ℝ → Set E)
    {ι : Type*} {F : Filter ι} (r : ι → ℝ) (p : ι → E)
    {u v D B C C₀ : ℝ} (edge : Edge)
    (hD : 0 ≤ D) (hB : 1 ≤ B) (hC : 12 * B ^ 3 ≤ C) (hC₀ : 0 ≤ C₀)
    (hu : |u| ≤ B) (hv : |v| ≤ B) (hγ : |v - u| ≤ B)
    (hr : Tendsto r F (𝓝[>] 0))
    (hp : ∀ᶠ i in F, p i ∈ closure (shortHull g (G (r i))))
    (hslack : Tendsto (fun i => slack edge (c.x ((r i)⁻¹ • p i)) (c.y ((r i)⁻¹ • p i))) F (𝓝 0))
    (htrap : ∀ᶠ i in F,
      let Q := closure (shortHull g (G (r i)))
      (∀ x ∈ Q, ‖(r i)⁻¹ • x‖ ^ 2 ≤ D) ∧
      ∀ ab : E × E, ab.1 ∈ Q → ab.2 ∈ Q →
        ab ∈ g.segmentDomain ∧ ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Q)
    (hG : ∀ᶠ i in F, ∀ y ∈ G (r i),
      let X := (r i)⁻¹ • y
      c.correctedHeight (r i) u v X = 0 ∧ c.normal X = 0 ∧
        (slack edge (c.x X) (c.y X) = 0 ∨ slack edge (c.x X) (c.y X) = 1))
    (hchart : ∀ᶠ i in F, ∀ ab : E × E,
      ab.1 ∈ closure (shortHull g (G (r i))) → ab.2 ∈ closure (shortHull g (G (r i))) →
      ∀ t ∈ Icc 0 (1 : ℝ),
        c.ChartBounds edge (r i) u v D B C C₀ ((r i)⁻¹ • g.segment ab t)
          ((r i)⁻¹ • (g.path (g.endpointChart.symm ab) t).2)
          ((r i)⁻¹ • christoffelAcceleration Γ (g.path (g.endpointChart.symm ab) t))) :
    Tendsto (fun i => c.correctedHeight (r i) u v ((r i)⁻¹ • p i)) F (𝓝 0) := by
  apply tendsto_zero_of_edge_bounds hD hslack
  intro δ hδ
  obtain ⟨K,hK,M,hM,r₀,hr₀,hbar⟩ := uniform_edge_barrier hB hC hC₀ hδ
  refine ⟨K * D + M, by positivity, ?_⟩
  have hr' : ∀ᶠ i in F, 0 < r i ∧ r i < r₀ := by
    simpa only [mem_Ioo] using hr.eventually (Ioo_mem_nhdsGT hr₀)
  filter_upwards [hr',hp,htrap,hG,hchart] with i hri hpi hti hgi hci
  let radius := r i
  let Q := closure (shortHull g (G radius))
  have barrier_le (sign : ℝ) (hsign : |sign| ≤ 1) :
      c.barrier edge radius u v sign δ K M D (radius⁻¹ • p i) ≤ 0 := by
    apply le_on_closed_shortHull g (G := G radius) (f :=
      fun x => c.barrier edge radius u v sign δ K M D (radius⁻¹ • x)) _ _ hti.2 _ (p i) hpi
    · unfold Coordinates.barrier Coordinates.correctedHeight
      cases edge <;> simp only [slack] <;> fun_prop
    · intro y hy
      obtain ⟨hfy,hny,hsy⟩ := hgi y hy
      have hdy := hti.1 y (subset_closure (subset_shortHull g _ hy))
      change ‖radius⁻¹ • y‖ ^ 2 ≤ D at hdy
      unfold Coordinates.barrier
      dsimp only
      rw [hfy,hny]
      rcases hsy with hh | hh <;>
        rw [hh] <;>
        simp only [mul_zero, zero_mul, mul_one, add_zero, zero_add, sub_self, norm_zero,
          zero_pow (by decide : 2 ≠ 0)]
      · exact mul_nonpos_of_nonneg_of_nonpos hδ.le (sub_nonpos.mpr hdy)
      · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hdy)
    · intro ab h₁ h₂ hab
      apply convex_barrier_on_chord c g edge hab radius u v sign δ K M D
      intro t ht
      let X := radius⁻¹ • g.segment ab t
      let V := radius⁻¹ • (g.path (g.endpointChart.symm ab) t).2
      let A := radius⁻¹ • christoffelAcceleration Γ (g.path (g.endpointChart.symm ab) t)
      have hq : c.ChartBounds edge radius u v D B C C₀ X V A := hci ab h₁ h₂ t ht
      have hheight : |c.heightSecond radius u v X V A - polynomial u v (c.x X) (c.y X) (c.x V) (c.y V)| ≤
          C * (radius * ‖V‖ ^ 2 + |‖c.normal V‖| * ‖V‖) := by
        simpa only [abs_of_nonneg (norm_nonneg (c.normal V))] using hq.height_error
      exact (show 0 ≤ δ * ‖V‖ ^ 2 by positivity).trans
        (hbar edge hri.1.le hri.2 hq.slack_lower (norm_nonneg V) hsign hq.x_pos hq.y_pos
          hu hv hγ hq.x_vel hq.y_vel hheight hq.slack_bound hq.slack_factor
          hq.position_bound hq.position_rate hq.position_error hq.slack_error hq.normal_error)
  have hpos := barrier_le 1 (by norm_num)
  have hneg := barrier_le (-1) (by norm_num)
  simp only [Coordinates.barrier, one_mul, neg_one_mul] at hpos hneg
  exact height_abs_le hδ.le hK.le hM.le (sq_nonneg _) (hti.1 _ hpi) hpos hneg

/-- Acceleration in the coordinates obtained by dividing position and
velocity by r, with the same affine chord parameter. -/
noncomputable def scaledAcceleration (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (r : ℝ) (X V : E) : E := (-r) • Γ (r • X) V V

omit [CompleteSpace E] in
theorem scaled_chord_acceleration {Γ : E → E →L[ℝ] E →L[ℝ] E}
    {r : ℝ} (hr : r ≠ 0) (z : E × E) :
    r⁻¹ • christoffelAcceleration Γ z = scaledAcceleration Γ r (r⁻¹ • z.1) (r⁻¹ • z.2) := by
  simp only [scaledAcceleration, christoffelAcceleration, smul_smul, mul_inv_cancel₀ hr,
    one_smul, map_smul, ContinuousLinearMap.smul_apply, smul_neg]
  rw [← neg_smul]
  congr 1
  field_simp [hr]

set_option maxSynthPendingDepth 18 in
set_option synthInstance.maxSize 512 in
omit [CompleteSpace E] in
private theorem christoffel_taylor {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (hΓ : ContDiffAt ℝ 2 Γ (0 : E)) (hzero : Γ 0 = 0) :
    ∃ C ≥ (0 : ℝ), ∃ d > (0 : ℝ), ∀ X, ‖X‖ < d →
      ‖Γ X - fderiv ℝ Γ 0 X‖ ≤ C * ‖X‖ ^ 2 := by
  let J := fderiv ℝ Γ
  have hJ : ContDiffAt ℝ 1 J 0 := hΓ.fderiv_right (by norm_num)
  obtain ⟨L,U,hU,hL⟩ := hJ.exists_lipschitzOnWith
  have hdif : ∀ᶠ X in 𝓝 (0 : E), ContDiffAt ℝ 1 Γ X :=
    (hΓ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp)
  obtain ⟨d,hd,hBall⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hdif)
  refine ⟨L,L.coe_nonneg,d,hd,?_⟩
  intro X hX
  have h₀ : (0 : E) ∈ ball (0 : E) d := mem_ball_self hd
  have h₁ : X ∈ ball (0 : E) d := by simpa using hX
  have hsub := (convex_ball (0 : E) d).segment_subset h₀ h₁
  let f := fun Y => Γ Y - J 0 Y
  have hf (Y : E) (hY : Y ∈ segment ℝ 0 X) :
      HasFDerivWithinAt f (J Y - J 0) (segment ℝ 0 X) Y := by
    have hh : ContDiffAt ℝ 1 Γ Y := (hBall (hsub hY)).2
    exact (((hh.differentiableAt (by norm_num)).hasFDerivAt).sub
      (J 0).hasFDerivAt).hasFDerivWithinAt
  have hJnorm (Y : E) (hY : Y ∈ segment ℝ 0 X) : ‖J Y - J 0‖ ≤ (L : ℝ) * ‖X‖ := by
    have hL' := hL.dist_le_mul Y (hBall (hsub hY)).1 0 (hBall h₀).1
    rw [dist_eq_norm,dist_zero_right] at hL'
    exact hL'.trans (mul_le_mul_of_nonneg_left (by
      simpa only [sub_zero] using norm_sub_le_of_mem_segment hY) L.coe_nonneg)
  have h := (convex_segment (0 : E) X).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hf hJnorm (left_mem_segment ℝ 0 X) (right_mem_segment ℝ 0 X)
  simpa only [f, J, hzero, map_zero, sub_zero, pow_two, mul_assoc] using h

set_option maxSynthPendingDepth 18 in
set_option synthInstance.maxSize 512 in
omit [CompleteSpace E] in
/-- Uniform operator-norm Taylor bound evaluated on both velocity slots.
No lower bound on speed or length is used. -/
theorem scaled_acceleration_taylor {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (hΓ : ContDiffAt ℝ 2 Γ (0 : E)) (hzero : Γ 0 = 0) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ X V : E, ‖X‖ ≤ R →
      ‖scaledAcceleration Γ r X V + r ^ 2 • fderiv ℝ Γ 0 X V V‖ ≤
        C * r ^ 3 * ‖V‖ ^ 2 ∧
      ‖scaledAcceleration Γ r X V‖ ≤ C * r ^ 2 * ‖V‖ ^ 2 := by
  obtain ⟨L,hL,d,hd,ht⟩ := christoffel_taylor hΓ hzero
  let B := L * R ^ 2
  let N := ‖fderiv ℝ Γ (0 : E)‖ * R
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  refine ⟨B + N,add_nonneg hB hN,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show 0 < min 1 (d / (R + 1)) by
    exact lt_min (by norm_num) (by positivity))] with r hr X V hX
  have hrp : 0 < r := hr.1
  have hr₁ : r ≤ 1 := hr.2.le.trans (min_le_left _ _)
  have hrd : r * R < d := by
    have hlt := (lt_div_iff₀ (by positivity : 0 < R + 1)).mp (hr.2.trans_le (min_le_right _ _))
    nlinarith only [hlt,hrp]
  have hsmall : ‖r • X‖ < d := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hrp]
    exact (mul_le_mul_of_nonneg_left hX hrp.le).trans_lt hrd
  have heq :
      scaledAcceleration Γ r X V + r ^ 2 • fderiv ℝ Γ 0 X V V =
        (-r) • ((Γ (r • X) - fderiv ℝ Γ 0 (r • X)) V V) := by
    simp only [scaledAcceleration,map_smul,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply,smul_sub,smul_smul,pow_two]
    rw [sub_eq_add_neg, ← neg_smul]
    congr 2
    ring
  have hErr : ‖scaledAcceleration Γ r X V + r ^ 2 • fderiv ℝ Γ 0 X V V‖ ≤
      B * r ^ 3 * ‖V‖ ^ 2 := calc
    _ = r * ‖(Γ (r • X) - fderiv ℝ Γ 0 (r • X)) V V‖ := by
      rw [heq,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hrp]
    _ ≤ r * (‖Γ (r • X) - fderiv ℝ Γ 0 (r • X)‖ * ‖V‖ ^ 2) := by
      gcongr
      simpa only [pow_two,mul_assoc] using
        (Γ (r • X) - fderiv ℝ Γ 0 (r • X)).le_opNorm₂ V V
    _ ≤ r * (L * (r * R) ^ 2 * ‖V‖ ^ 2) := by
      have hh := ht (r • X) hsmall
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hrp] at hh
      gcongr
      exact hh.trans (by gcongr)
    _ = _ := by dsimp only [B]; ring
  refine ⟨hErr.trans (by gcongr; linarith only [hN]),?_⟩
  have hMain : ‖fderiv ℝ Γ 0 X V V‖ ≤ N * ‖V‖ ^ 2 := by
    calc
      _ ≤ ‖fderiv ℝ Γ 0 X‖ * ‖V‖ ^ 2 := by
        simpa only [pow_two,mul_assoc] using (fderiv ℝ Γ 0 X).le_opNorm₂ V V
      _ ≤ _ := by
        dsimp only [N]
        gcongr
        exact ((fderiv ℝ Γ 0).le_opNorm X).trans (by gcongr)
  calc
    _ ≤ ‖scaledAcceleration Γ r X V + r ^ 2 • fderiv ℝ Γ 0 X V V‖ +
        ‖r ^ 2 • fderiv ℝ Γ 0 X V V‖ := by
      have h := norm_sub_le (scaledAcceleration Γ r X V + r ^ 2 • fderiv ℝ Γ 0 X V V)
        (r ^ 2 • fderiv ℝ Γ 0 X V V)
      rw [add_sub_cancel_right] at h
      exact h
    _ ≤ B * r ^ 3 * ‖V‖ ^ 2 + r ^ 2 * (N * ‖V‖ ^ 2) := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r)]
      gcongr
    _ ≤ (B + N) * r ^ 2 * ‖V‖ ^ 2 := by
      nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hB (sq_nonneg r))
        (sq_nonneg ‖V‖)) (sub_nonneg.mpr hr₁)]

private theorem abs_slack_le (edge : Edge) (x y : ℝ) :
    |slack edge x y| ≤ 1 + |x| + |y| := by
  cases edge with
  | x => simp only [slack]; linarith [abs_nonneg y]
  | y => simp only [slack]; linarith [abs_nonneg x]
  | diagonal =>
    simpa only [slack, sub_eq_add_neg, abs_neg, abs_one] using
      (abs_add_le (1 + -x) (-y)).trans
        (add_le_add_right (abs_add_le 1 (-x)) |(-y)|)

private theorem abs_slackRate_le (edge : Edge) (ξ η : ℝ) :
    |slackRate edge ξ η| ≤ |ξ| + |η| := by
  cases edge with
  | x => simp only [slackRate]; linarith [abs_nonneg η]
  | y => simp only [slackRate]; linarith [abs_nonneg ξ]
  | diagonal => simpa only [slackRate, abs_neg] using abs_add_le ξ η

set_option maxHeartbeats 800000 in
omit [CompleteSpace E] in
/-- Derive all scalar chart estimates from the trap, the lower slack
bound, and two estimates for the scaled acceleration. The second
acceleration hypothesis is the normal curvature polynomial before
differentiating the height correction. -/
theorem chart_bounds_of_acceleration {u v D Cₐ Cₕ C₀ : ℝ}
    (hD : 0 ≤ D) (hCa : 0 ≤ Cₐ) (hCh : 0 ≤ Cₕ) :
    ∃ B C : ℝ, 1 ≤ B ∧ 12 * B ^ 3 ≤ C ∧ |u| ≤ B ∧ |v| ≤ B ∧ |v - u| ≤ B ∧
      ∀ (edge : Edge) {r : ℝ} {X V A : E}, 0 ≤ r → r ≤ 1 →
        ‖X‖ ^ 2 ≤ D → -(C₀ * r ^ 2) ≤ slack edge (c.x X) (c.y X) →
        ‖A‖ ≤ Cₐ * r ^ 2 * ‖V‖ ^ 2 →
        |(r ^ 2)⁻¹ * c.height A +
            2 * (c.x X * c.y V - c.y X * c.x V) * (u * c.x V + v * c.y V)| ≤
          Cₕ * (r * ‖V‖ ^ 2 + ‖c.normal V‖ * ‖V‖) →
        c.ChartBounds edge r u v D B C C₀ X V A := by
  let L := 1 + D + ‖c.x‖ + ‖c.y‖ + ‖c.normal‖ + |u| + |v| + |v - u|
  have hL : 1 ≤ L := by
    dsimp [L]
    linarith [norm_nonneg c.x,norm_nonneg c.y,norm_nonneg c.normal,
      abs_nonneg u,abs_nonneg v,abs_nonneg (v-u)]
  have hL0 : 0 ≤ L := by linarith
  have hL2 : L ≤ L ^ 2 := by nlinarith only [mul_nonneg hL0 (sub_nonneg.mpr hL)]
  have hL4 : L ≤ L ^ 4 := by
    have h := mul_le_mul_of_nonneg_right hL2 (sq_nonneg L)
    nlinarith only [hL2,h,mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hL)]
  have hR : D + 1 ≤ L := by
    dsimp [L]
    linarith [norm_nonneg c.x,norm_nonneg c.y,norm_nonneg c.normal,abs_nonneg u,abs_nonneg v,abs_nonneg (v-u)]
  have hx : ‖c.x‖ ≤ L := by
    dsimp [L]
    linarith [norm_nonneg c.y,norm_nonneg c.normal,abs_nonneg u,abs_nonneg v,abs_nonneg (v-u)]
  have hy : ‖c.y‖ ≤ L := by
    dsimp [L]
    linarith [norm_nonneg c.x,norm_nonneg c.normal,abs_nonneg u,abs_nonneg v,abs_nonneg (v-u)]
  have hz : ‖c.normal‖ ≤ L := by
    dsimp [L]
    linarith [norm_nonneg c.x,norm_nonneg c.y,abs_nonneg u,abs_nonneg v,abs_nonneg (v-u)]
  have hγ : |v - u| ≤ L := by
    dsimp [L]
    linarith [norm_nonneg c.x,norm_nonneg c.y,norm_nonneg c.normal,abs_nonneg u,abs_nonneg v]
  have huL : |u| ≤ L := by
    dsimp [L]
    linarith [norm_nonneg c.x,norm_nonneg c.y,norm_nonneg c.normal,abs_nonneg v,abs_nonneg (v-u)]
  have hvL : |v| ≤ L := by
    dsimp [L]
    linarith [norm_nonneg c.x,norm_nonneg c.y,norm_nonneg c.normal,abs_nonneg u,abs_nonneg (v-u)]
  clear_value L
  let B := 8 * L ^ 2 + D
  have hLB : L ≤ B := by dsimp [B]; nlinarith only [hL2,hD,hL0]
  have hB : 1 ≤ B := hL.trans hLB
  have hB0 : 0 ≤ B := by linarith
  let T := 2 * L ^ 4 * Cₐ
  have hT : 0 ≤ T := by dsimp [T]; positivity
  let C := 12 * B ^ 3 + Cₕ + T
  have hC : 12 * B ^ 3 ≤ C := by dsimp [C]; linarith
  have hTC : T ≤ C := by dsimp [C]; linarith [show 0 ≤ 12 * B ^ 3 by positivity]
  refine ⟨B,C,hB,hC,huL.trans hLB,hvL.trans hLB,hγ.trans hLB,?_⟩
  intro edge r X V A hr hr₁ htrap hslack hacc hheight
  have hX : ‖X‖ ≤ L := by
    have h : ‖X‖ ≤ D + 1 := by nlinarith only [htrap, sq_nonneg (‖X‖ - 1)]
    exact h.trans hR
  have hxL (w : E) : |c.x w| ≤ L * ‖w‖ := by
    rw [← Real.norm_eq_abs]
    exact (c.x.le_opNorm w).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg w))
  have hyL (w : E) : |c.y w| ≤ L * ‖w‖ := by
    rw [← Real.norm_eq_abs]
    exact (c.y.le_opNorm w).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg w))
  have hzL (w : E) : ‖c.normal w‖ ≤ L * ‖w‖ :=
    (c.normal.le_opNorm w).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg w))
  have hxX : |c.x X| ≤ L ^ 2 := (hxL X).trans (by rw [pow_two]; gcongr)
  have hyX : |c.y X| ≤ L ^ 2 := (hyL X).trans (by rw [pow_two]; gcongr)
  have hsl : |slack edge (c.x X) (c.y X)| ≤ 1 + 2 * L ^ 2 :=
    (abs_slack_le edge _ _).trans (by linarith only [hxX,hyX])
  have hsl₂ : |2 * slack edge (c.x X) (c.y X) - 1| ≤ 3 + 4 * L ^ 2 := calc
    _ ≤ |2 * slack edge (c.x X) (c.y X)| + 1 := by
      simpa only [sub_eq_add_neg,abs_neg,abs_one] using
        abs_add_le (2 * slack edge (c.x X) (c.y X)) (-1)
    _ ≤ _ := by rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hsl]
  have he (W : E) (hW : ‖W‖ ≤ L) :
      |2 * ⟪W,A⟫_ℝ| ≤ T * r ^ 2 * ‖V‖ ^ 2 := calc
    _ ≤ 2 * (‖W‖ * ‖A‖) := by
      rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      gcongr
      exact abs_real_inner_le_norm W A
    _ ≤ 2 * (L ^ 4 * (Cₐ * r ^ 2 * ‖V‖ ^ 2)) := by gcongr; exact hW.trans hL4
    _ = _ := by dsimp only [T]; ring
  have hL24 : L ^ 2 ≤ L ^ 4 := by
    have h1 : 1 ≤ L ^ 2 := hL.trans hL2
    nlinarith only [mul_nonneg (sq_nonneg L) (sub_nonneg.mpr h1)]
  have hza : |2 * ⟪c.normal X,c.normal A⟫_ℝ| ≤ T * r ^ 2 * ‖V‖ ^ 2 := calc
    _ ≤ 2 * (‖c.normal X‖ * ‖c.normal A‖) := by
      rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      gcongr
      exact abs_real_inner_le_norm _ _
    _ ≤ 2 * ((L * L) * (L * (Cₐ * r ^ 2 * ‖V‖ ^ 2))) := by
      gcongr
      · exact (hzL X).trans (by gcongr)
      · exact (hzL A).trans (by gcongr)
    _ = 2 * L ^ 3 * Cₐ * r ^ 2 * ‖V‖ ^ 2 := by ring
    _ ≤ _ := by
      dsimp only [T]
      nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hCa (sq_nonneg r)) (sq_nonneg ‖V‖))
        (mul_nonneg (by positivity : 0 ≤ L ^ 3) (sub_nonneg.mpr hL))]
  have herr :
      |(v - u) * (c.x A * c.y X + c.x X * c.y A)| ≤ T * r ^ 2 * ‖V‖ ^ 2 := calc
    _ ≤ |v-u| * (|c.x A| * |c.y X| + |c.x X| * |c.y A|) := by
      rw [abs_mul]
      gcongr
      simpa only [abs_mul] using abs_add_le (c.x A * c.y X) (c.x X * c.y A)
    _ ≤ L * ((L * ‖A‖) * L ^ 2 + L ^ 2 * (L * ‖A‖)) := by gcongr; exact hxL A; exact hyL A
    _ ≤ L * ((L * (Cₐ * r ^ 2 * ‖V‖ ^ 2)) * L ^ 2 + L ^ 2 * (L * (Cₐ * r ^ 2 * ‖V‖ ^ 2))) := by
      gcongr
    _ = _ := by dsimp only [T]; ring
  have hcr : T * r ^ 2 * ‖V‖ ^ 2 ≤ T * (r * ‖V‖ ^ 2 + ‖c.normal V‖ * ‖V‖) := by
    have hs : r ^ 2 ≤ r := by nlinarith only [mul_nonneg hr (sub_nonneg.mpr hr₁)]
    nlinarith only [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hs (sq_nonneg ‖V‖)) hT,
      mul_nonneg hT (mul_nonneg (norm_nonneg (c.normal V)) (norm_nonneg V))]
  have hf₂ :
      c.heightSecond r u v X V A - polynomial u v (c.x X) (c.y X) (c.x V) (c.y V) =
        ((r ^ 2)⁻¹ * c.height A +
          2 * (c.x X * c.y V - c.y X * c.x V) * (u * c.x V + v * c.y V)) -
          (v - u) * (c.x A * c.y X + c.x X * c.y A) := by
    unfold Coordinates.heightSecond polynomial
    ring
  have hCsum : Cₕ + T ≤ C := by dsimp only [C]; linarith [show 0 ≤ 12 * B ^ 3 by positivity]
  have hsize : L ^ 2 ≤ B := by dsimp only [B]; nlinarith only [hD,sq_nonneg L]
  refine ⟨hslack,hxX.trans hsize,hyX.trans hsize,
    (hxL _).trans (by gcongr), (hyL _).trans (by gcongr), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf₂]
    have hh := abs_sub_le
      ((r ^ 2)⁻¹ * c.height A + 2 * (c.x X * c.y V - c.y X * c.x V) * (u * c.x V + v * c.y V))
      0 ((v-u) * (c.x A * c.y X + c.x X * c.y A))
    simp only [sub_zero,zero_sub,abs_neg] at hh
    exact (hh.trans (add_le_add hheight (herr.trans hcr))).trans (by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hCsum (by positivity))
  · exact hsl.trans (by dsimp only [B]; nlinarith only [hL,hL2,hD])
  · exact hsl₂.trans (by dsimp only [B]; nlinarith only [hL,hL2,hD])
  · rw [abs_of_nonpos (sub_nonpos.mpr htrap)]
    dsimp only [B]
    nlinarith only [sq_nonneg L,sq_nonneg ‖X‖]
  · calc
      _ ≤ 2 * (‖X‖ * ‖V‖) := by
        rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        gcongr
        exact abs_real_inner_le_norm _ _
      _ ≤ 2 * (L * ‖V‖) := by gcongr
      _ ≤ _ := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        dsimp only [B]
        nlinarith only [hL2,hD,hL0]
  · exact (he X hX).trans (by gcongr)
  · calc
      _ ≤ |c.x A| + |c.y A| := abs_slackRate_le _ _ _
      _ ≤ L * ‖A‖ + L * ‖A‖ := add_le_add (hxL _) (hyL _)
      _ = 2 * L * ‖A‖ := by ring
      _ ≤ 2 * L ^ 4 * (Cₐ * r ^ 2 * ‖V‖ ^ 2) := by gcongr
      _ ≤ _ := by
        have hh : 2 * L ^ 4 * (Cₐ * r ^ 2 * ‖V‖ ^ 2) = T * r ^ 2 * ‖V‖ ^ 2 := by
          dsimp only [T]
          ring
        rw [hh]
        gcongr
  · exact hza.trans (by gcongr)

/-- A uniform acceleration bound yields affine support estimates on every
stage and its closure. The test functional may be chosen after the hull point. -/
theorem scaled_support_upper {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (G : Set E) {r R C : ℝ}
    (hC : 0 ≤ C) (hsmall : R * C * r ^ 2 ≤ 1 / 2)
    (hball : ∀ x ∈ closure (shortHull g G), ‖r⁻¹ • x‖ ≤ R)
    (hQ : ∀ ab : E × E, ab.1 ∈ closure (shortHull g G) →
      ab.2 ∈ closure (shortHull g G) → ab ∈ g.segmentDomain ∧
      ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ closure (shortHull g G))
    (hacc : ∀ ab : E × E, ab.1 ∈ closure (shortHull g G) →
      ab.2 ∈ closure (shortHull g G) → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖r⁻¹ • christoffelAcceleration Γ (g.path (g.endpointChart.symm ab) t)‖ ≤
        C * r ^ 2 * ‖r⁻¹ • (g.path (g.endpointChart.symm ab) t).2‖ ^ 2)
    (l : E →L[ℝ] ℝ) {b : ℝ} (hl : ∀ x ∈ G, l (r⁻¹ • x) ≤ b) :
    ∀ x ∈ closure (shortHull g G), l (r⁻¹ • x) ≤ b + C * ‖l‖ * r ^ 2 * R ^ 2 := by
  let k := C * ‖l‖ * r ^ 2
  have hk : 0 ≤ k := by dsimp [k]; positivity
  let f := fun x : E => l (r⁻¹ • x) + k * ‖r⁻¹ • x‖ ^ 2
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hmax : ∀ x ∈ closure (shortHull g G), f x ≤ b + k * R ^ 2 := by
    refine le_on_closed_shortHull g hf ?_ hQ ?_
    · intro x hx
      have h := hball x (subset_closure (subset_shortHull g G hx))
      exact add_le_add (hl x hx) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) h 2) hk)
    · intro ab h₁ h₂ hab
      let path := chordJet g r ab hab
      let φ := (path.map l).add (path.normSq.scale k)
      change ConvexOn ℝ (Icc 0 1) φ.pos
      apply convexOn_of_two_derivatives φ.pos_deriv φ.vel_deriv
      intro t ht
      let X := path.pos t
      let V := path.vel t
      let A := path.acc t
      have hX : ‖X‖ ≤ R := hball _ ((hQ ab h₁ h₂).2 t ht)
      have hA : ‖A‖ ≤ C * r ^ 2 * ‖V‖ ^ 2 := hacc ab h₁ h₂ t ht
      have hprod : ‖X‖ * ‖A‖ ≤ ‖V‖ ^ 2 / 2 := calc
        _ ≤ R * (C * r ^ 2 * ‖V‖ ^ 2) :=
          mul_le_mul hX hA (norm_nonneg _) ((norm_nonneg _).trans hX)
        _ = (R * C * r ^ 2) * ‖V‖ ^ 2 := by ring
        _ ≤ (1/2) * ‖V‖ ^ 2 := mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)
        _ = _ := by ring
      have hinner : -(‖V‖ ^ 2 / 2) ≤ ⟪X,A⟫_ℝ := by
        linarith only [hprod,(abs_le.mp (abs_real_inner_le_norm X A)).1]
      have hlin : -(k * ‖V‖ ^ 2) ≤ l A := by
        have h := (l.le_opNorm A).trans (mul_le_mul_of_nonneg_left hA (norm_nonneg l))
        rw [Real.norm_eq_abs] at h
        have h' := (le_abs_self (-(l A))).trans (by simpa only [abs_neg] using h)
        dsimp only [k]
        nlinarith only [h']
      change 0 ≤ l A + k * (2 * ‖V‖ ^ 2 + 2 * ⟪X,A⟫_ℝ)
      nlinarith only [hlin,mul_le_mul_of_nonneg_left hinner hk]
  intro x hx
  have hh := hmax x hx
  change l (r⁻¹ • x) + k * ‖r⁻¹ • x‖ ^ 2 ≤ _ at hh
  change l (r⁻¹ • x) ≤ b + k * R ^ 2
  linarith only [hh,mul_nonneg hk (sq_nonneg ‖r⁻¹ • x‖)]

omit [CompleteSpace E] in
/-- Apply affine support to the three inward slacks and to the projected
normal direction. The normal bound uses the tested hull point's own normal. -/
theorem slack_and_normal_of_support
    {Q G : Set E} {C R r : ℝ} (hC : 0 ≤ C)
    (hG : ∀ X ∈ G, c.normal X = 0 ∧
      ∀ e : Edge, 0 ≤ slack e (c.x X) (c.y X))
    (hsupport : ∀ (l : E →L[ℝ] ℝ) (b : ℝ), (∀ X ∈ G, l X ≤ b) →
      ∀ X ∈ Q, l X ≤ b + C * ‖l‖ * r ^ 2 * R ^ 2) :
    ∀ X ∈ Q, ‖c.normal X‖ ≤ C * ‖c.normal‖ * r ^ 2 * R ^ 2 ∧
      ∀ e : Edge, -(C * (‖c.x‖ + ‖c.y‖) * r ^ 2 * R ^ 2) ≤ slack e (c.x X) (c.y X) := by
  intro X hX
  constructor
  · let l := (innerSL ℝ (c.normal X)).comp c.normal
    have h := hsupport l 0 (fun Y hY => by
      change ⟪c.normal X,c.normal Y⟫_ℝ ≤ 0
      rw [(hG _ hY).1,inner_zero_right]) X hX
    change ⟪c.normal X,c.normal X⟫_ℝ ≤ 0 + C * ‖l‖ * r ^ 2 * R ^ 2 at h
    rw [real_inner_self_eq_norm_sq,zero_add] at h
    have hl : ‖l‖ ≤ ‖c.normal X‖ * ‖c.normal‖ := by
      simpa only [innerSL_apply_norm] using
        (innerSL ℝ (c.normal X)).opNorm_comp_le c.normal
    have hh : ‖c.normal X‖ * ‖c.normal X‖ ≤
        (C * ‖c.normal‖ * r ^ 2 * R ^ 2) * ‖c.normal X‖ := calc
      _ = ‖c.normal X‖ ^ 2 := by ring
      _ ≤ C * ‖l‖ * r ^ 2 * R ^ 2 := h
      _ ≤ C * (‖c.normal X‖ * ‖c.normal‖) * r ^ 2 * R ^ 2 := by gcongr
      _ = _ := by ring
    rcases eq_or_lt_of_le (norm_nonneg (c.normal X)) with hzero | hp
    · rw [← hzero]; positivity
    · exact le_of_mul_le_mul_right hh hp
  · intro e
    let C' := C * (‖c.x‖ + ‖c.y‖) * r ^ 2 * R ^ 2
    have htest (l : E →L[ℝ] ℝ) (b : ℝ) (hl : ‖l‖ ≤ ‖c.x‖ + ‖c.y‖)
        (hg : ∀ Y ∈ G, l Y ≤ b) : l X ≤ b + C' :=
      (hsupport l b hg X hX).trans (by dsimp only [C']; gcongr)
    cases e with
    | x =>
      have h := htest (-c.x) 0 (by rw [norm_neg]; exact le_add_of_nonneg_right (norm_nonneg _)) (fun Y hY =>
        neg_nonpos.mpr ((hG Y hY).2 .x))
      simpa only [ContinuousLinearMap.neg_apply,zero_add,neg_le] using h
    | y =>
      have h := htest (-c.y) 0 (by rw [norm_neg]; exact le_add_of_nonneg_left (norm_nonneg _)) (fun Y hY =>
        neg_nonpos.mpr ((hG Y hY).2 .y))
      simpa only [ContinuousLinearMap.neg_apply,zero_add,neg_le] using h
    | diagonal =>
      have h := htest (c.x+c.y) 1 (norm_add_le _ _) (fun Y hY => by
        have hh := (hG Y hY).2 .diagonal
        change 0 ≤ 1 - c.x Y - c.y Y at hh
        change c.x Y + c.y Y ≤ 1
        linarith only [hh])
      change c.x X + c.y X ≤ 1 + C' at h
      change -C' ≤ 1 - c.x X - c.y X
      linarith only [h]

set_option maxSynthPendingDepth 18 in
set_option synthInstance.maxSize 512 in
omit [CompleteSpace E] in
/-- Normalize the height acceleration using the signed tangential
curvature polynomial. The only inverse power of r is cancelled before
the terms involving the normal part of the velocity are estimated. -/
theorem projected_acceleration_remainder
    (J : E →L[ℝ] E →L[ℝ] E →L[ℝ] E) {u v R Cₐ Cₙ : ℝ}
    (hR : 0 ≤ R) (hCa : 0 ≤ Cₐ) (hCn : 0 ≤ Cₙ)
    (hplane : ∀ X V : E,
      c.height (J (X - c.normal X) (V - c.normal V) (V - c.normal V)) =
        2 * (c.x X * c.y V - c.y X * c.x V) * (u * c.x V + v * c.y V)) :
    ∃ Cₕ ≥ (0 : ℝ), ∀ {r : ℝ} {X V A : E},
      0 < r → r ≤ 1 → ‖X‖ ≤ R → ‖c.normal X‖ ≤ Cₙ * r ^ 2 →
      ‖A + r ^ 2 • J X V V‖ ≤ Cₐ * r ^ 3 * ‖V‖ ^ 2 →
      |(r ^ 2)⁻¹ * c.height A +
          2 * (c.x X * c.y V - c.y X * c.x V) * (u * c.x V + v * c.y V)| ≤
        Cₕ * (r * ‖V‖ ^ 2 + ‖c.normal V‖ * ‖V‖) := by
  let L := 1 + ‖c.normal‖
  let B := ‖J‖ * (L * R) * (1 + L)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let C := ‖c.height‖ * (Cₐ + ‖J‖ * Cₙ + B)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro r X V A hr hr₁ hX hZ hA
  let Y := X - c.normal X
  let U := V - c.normal V
  let Z := c.normal X
  let W := c.normal V
  have hY : ‖Y‖ ≤ L * R := calc
    _ ≤ ‖X‖ + ‖c.normal X‖ := norm_sub_le _ _
    _ ≤ R + ‖c.normal‖ * R := add_le_add hX
      ((c.normal.le_opNorm X).trans (by gcongr))
    _ = _ := by dsimp only [L]; ring
  have hU : ‖U‖ ≤ L * ‖V‖ := calc
    _ ≤ ‖V‖ + ‖c.normal V‖ := norm_sub_le _ _
    _ ≤ ‖V‖ + ‖c.normal‖ * ‖V‖ := add_le_add le_rfl (c.normal.le_opNorm V)
    _ = _ := by dsimp only [L]; ring
  have hJ (a b d : E) : ‖J a b d‖ ≤ ‖J‖ * ‖a‖ * ‖b‖ * ‖d‖ := by
    exact ((J a).le_opNorm₂ b d).trans (by gcongr; exact J.le_opNorm a)
  have hsplit : J X V V - J Y U U = J Z V V + J Y W V + J Y U W := by
    simp only [Y,U,Z,W,map_sub,ContinuousLinearMap.sub_apply]
    abel
  have hVZ : ‖J Z V V‖ ≤ ‖J‖ * Cₙ * r ^ 2 * ‖V‖ ^ 2 := calc
    _ ≤ ‖J‖ * ‖Z‖ * ‖V‖ * ‖V‖ := hJ _ _ _
    _ ≤ ‖J‖ * (Cₙ * r ^ 2) * ‖V‖ * ‖V‖ := by gcongr
    _ = _ := by ring
  have hVW : ‖J Y W V‖ + ‖J Y U W‖ ≤ B * ‖W‖ * ‖V‖ := calc
    _ ≤ (‖J‖ * ‖Y‖ * ‖W‖ * ‖V‖) + (‖J‖ * ‖Y‖ * ‖U‖ * ‖W‖) :=
      add_le_add (hJ _ _ _) (hJ _ _ _)
    _ ≤ (‖J‖ * (L * R) * ‖W‖ * ‖V‖) + (‖J‖ * (L * R) * (L * ‖V‖) * ‖W‖) := by gcongr
    _ = _ := by dsimp only [B]; ring
  have hdiff : ‖J X V V - J Y U U‖ ≤ ‖J‖ * Cₙ * r ^ 2 * ‖V‖ ^ 2 + B * ‖W‖ * ‖V‖ := by
    rw [hsplit]
    exact ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)).trans
      (by simpa only [add_assoc] using add_le_add hVZ hVW)
  have hA' : ‖(r ^ 2)⁻¹ • (A + r ^ 2 • J X V V)‖ ≤ Cₐ * r * ‖V‖ ^ 2 := calc
    _ ≤ (r ^ 2)⁻¹ * (Cₐ * r ^ 3 * ‖V‖ ^ 2) := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (r ^ 2)⁻¹)]
      gcongr
    _ = _ := by field_simp [ne_of_gt hr]; ring
  have hcalc : (r ^ 2)⁻¹ • A + J Y U U =
      (r ^ 2)⁻¹ • (A + r ^ 2 • J X V V) - (J X V V - J Y U U) := by
    rw [smul_add,smul_smul,inv_mul_cancel₀ (pow_ne_zero _ (ne_of_gt hr)),one_smul]
    abel
  have hh : ‖(r ^ 2)⁻¹ • A + J Y U U‖ ≤
      (Cₐ + ‖J‖ * Cₙ) * (r * ‖V‖ ^ 2) + B * (‖W‖ * ‖V‖) := by
    rw [hcalc]
    apply (norm_sub_le _ _).trans
    have h := add_le_add hA' hdiff
    have hsmall := mul_le_mul_of_nonneg_left
      (show r ^ 2 ≤ r by nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr hr₁)])
      (show 0 ≤ ‖J‖ * Cₙ * ‖V‖ ^ 2 by positivity)
    nlinarith only [h,hsmall]
  rw [← hplane X V]
  change |(r ^ 2)⁻¹ * c.height A + c.height (J Y U U)| ≤ _
  rw [← smul_eq_mul,← c.height.map_smul,← c.height.map_add,← Real.norm_eq_abs]
  apply (c.height.le_opNorm _).trans
  apply (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans
  have H : 0 ≤ r * ‖V‖ ^ 2 := by positivity
  have W' : 0 ≤ ‖W‖ * ‖V‖ := by positivity
  dsimp only [C]
  nlinarith only [mul_nonneg (norm_nonneg c.height) (mul_nonneg hB H),
    mul_nonneg (norm_nonneg c.height) (mul_nonneg (show 0 ≤ Cₐ + ‖J‖ * Cₙ by positivity) W')]

set_option maxHeartbeats 800000 in
set_option maxSynthPendingDepth 18 in
set_option synthInstance.maxSize 512 in
/-- Edge-height convergence on actual short geodesic hulls. Besides the
chosen trapping chart and its radial generator data, the curvature input
is just the signed identity at the center for the tangential part of J. -/
theorem edge_height_of_normal_chart {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E)) (G : ℝ → Set E)
    (hΓ : ContDiffAt ℝ 2 Γ (0 : E)) (hzero : Γ 0 = 0)
    {ι : Type*} {F : Filter ι} (r : ι → ℝ) (p : ι → E)
    {u v R : ℝ} (hR : 0 ≤ R) (edge : Edge)
    (hr : Tendsto r F (𝓝[>] 0))
    (hp : ∀ᶠ i in F, p i ∈ closure (shortHull g (G (r i))))
    (hslack : Tendsto (fun i => slack edge (c.x ((r i)⁻¹ • p i)) (c.y ((r i)⁻¹ • p i))) F (𝓝 0))
    (htrap : ∀ᶠ i in F,
      let Q := closure (shortHull g (G (r i)))
      (∀ x ∈ Q, ‖(r i)⁻¹ • x‖ ≤ R) ∧
      ∀ ab : E × E, ab.1 ∈ Q → ab.2 ∈ Q →
        ab ∈ g.segmentDomain ∧ ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Q)
    (hG : ∀ᶠ i in F, ∀ y ∈ G (r i),
      let X := (r i)⁻¹ • y
      c.correctedHeight (r i) u v X = 0 ∧ c.normal X = 0 ∧
        ∀ e : Edge, slack e (c.x X) (c.y X) = 0 ∨ slack e (c.x X) (c.y X) = 1)
    (hplane : ∀ X V : E,
      c.height (fderiv ℝ Γ 0 (X - c.normal X) (V - c.normal V) (V - c.normal V)) =
        2 * (c.x X * c.y V - c.y X * c.x V) * (u * c.x V + v * c.y V)) :
    Tendsto (fun i => c.correctedHeight (r i) u v ((r i)⁻¹ • p i)) F (𝓝 0) := by
  let J := fderiv ℝ Γ (0 : E)
  obtain ⟨Cₐ,hCa,htaylor⟩ := scaled_acceleration_taylor hΓ hzero hR
  let Cₙ := Cₐ * ‖c.normal‖ * R ^ 2
  let C₀ := Cₐ * (‖c.x‖ + ‖c.y‖) * R ^ 2
  have hCn : 0 ≤ Cₙ := by dsimp [Cₙ]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  obtain ⟨Cₕ,hCh,hheight⟩ := projected_acceleration_remainder c J hR hCa hCn hplane
  obtain ⟨B,C,hB,hC,hu,hv,hγ,hbounds⟩ :=
    chart_bounds_of_acceleration c (D := R ^ 2) (C₀ := C₀) (sq_nonneg R) hCa hCh
  have hrpos : ∀ᶠ i in F, 0 < r i := hr.eventually self_mem_nhdsWithin
  have hr₁ : ∀ᶠ i in F, r i ≤ 1 :=
    hr.eventually (nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  have hsmall : ∀ᶠ i in F, R * Cₐ * (r i) ^ 2 ≤ 1 / 2 := by
    have hh : ContinuousAt (fun s : ℝ => R * Cₐ * s ^ 2) 0 := by fun_prop
    have he : ∀ᶠ s : ℝ in 𝓝 0, R * Cₐ * s ^ 2 ≤ 1 / 2 :=
      hh.tendsto.eventually (Iic_mem_nhds (by norm_num : R * Cₐ * (0 : ℝ) ^ 2 < 1 / 2))
    exact hr.eventually (nhdsWithin_le_nhds he)
  apply edge_height_tendsto c g G r p edge (sq_nonneg R) hB hC hC₀ hu hv hγ hr hp hslack
  · filter_upwards [htrap] with i hi
    exact ⟨fun x hx => pow_le_pow_left₀ (norm_nonneg _) (hi.1 x hx) 2,hi.2⟩
  · filter_upwards [hG] with i hi y hy
    exact ⟨(hi y hy).1,(hi y hy).2.1,(hi y hy).2.2 edge⟩
  · filter_upwards [htrap,hG,hrpos,hr₁,hsmall,hr.eventually htaylor] with i hi hgi hrp hri hsi hti
    let Q := closure (shortHull g (G (r i)))
    let scale := fun x : E => (r i)⁻¹ • x
    have hsq (ab : E × E) (h₁ : ab.1 ∈ Q) (h₂ : ab.2 ∈ Q) (t : ℝ) (ht : t ∈ Icc 0 1) :
        let phase := g.path (g.endpointChart.symm ab) t
        let X := scale phase.1
        let V := scale phase.2
        let A := scale (christoffelAcceleration Γ phase)
        ‖A + (r i) ^ 2 • J X V V‖ ≤ Cₐ * (r i) ^ 3 * ‖V‖ ^ 2 ∧
        ‖A‖ ≤ Cₐ * (r i) ^ 2 * ‖V‖ ^ 2 := by
      dsimp only [scale]
      rw [scaled_chord_acceleration (ne_of_gt hrp)]
      exact hti _ _ (hi.1 _ ((hi.2 ab h₁ h₂).2 t ht))
    have hsup := scaled_support_upper g (G (r i)) hCa hsi hi.1 hi.2
      (fun ab h₁ h₂ t ht => (hsq ab h₁ h₂ t ht).2)
    have hslabs := slack_and_normal_of_support c (Q := scale '' Q) (G := scale '' G (r i))
      hCa (r := r i) (R := R)
      (fun Y hY => by
        obtain ⟨y,hy,rfl⟩ := hY
        refine ⟨(hgi y hy).2.1,?_⟩
        intro e
        rcases (hgi y hy).2.2 e with hs | hs
        · exact hs.symm ▸ (le_refl (0 : ℝ))
        · exact hs.symm ▸ (zero_le_one : (0 : ℝ) ≤ 1))
      (fun l b hg Y hY => by
        obtain ⟨x,hx,rfl⟩ := hY
        exact hsup l (fun y hy => hg _ ⟨y,hy,rfl⟩) x hx)
    intro ab h₁ h₂ t ht
    let phase := g.path (g.endpointChart.symm ab) t
    let X := scale phase.1
    let V := scale phase.2
    let A := scale (christoffelAcceleration Γ phase)
    have hXQ : g.segment ab t ∈ Q := (hi.2 ab h₁ h₂).2 t ht
    have hX : ‖X‖ ≤ R := hi.1 _ hXQ
    obtain ⟨hN,hS⟩ := hslabs X ⟨g.segment ab t,hXQ,rfl⟩
    have hN' : ‖c.normal X‖ ≤ Cₙ * (r i) ^ 2 := by
      dsimp only [Cₙ]
      nlinarith only [hN]
    have hS' : -(C₀ * (r i) ^ 2) ≤ slack edge (c.x X) (c.y X) := by
      dsimp only [C₀]
      nlinarith only [hS edge]
    exact hbounds edge hrp.le hri (pow_le_pow_left₀ (norm_nonneg _) hX 2) hS'
      (hsq ab h₁ h₂ t ht).2 (hheight hrp hri hX hN' (hsq ab h₁ h₂ t ht).1)

open CoordinateCurvature in
omit [CompleteSpace E] in
theorem normal_christoffel_curvature
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (hΓ : DifferentiableAt ℝ Γ (0 : E)) (h₀ : Γ 0 = 0)
    (hSym : ∀ᶠ X in 𝓝 (0 : E), ∀ V W, Γ X V W = Γ X W V)
    (hRad : ∀ X, fderiv ℝ Γ 0 X X X = 0) (X V : E) :
    fderiv ℝ Γ 0 X V V = (2 / 3 : ℝ) • riemann Γ 0 X V V := by
  let J := fderiv ℝ Γ (0 : E)
  have hP : J X V V + J V X V + J V V X = 0 := by
    have hp : (2 : ℝ) • (J X V V + J V X V + J V V X) =
        J (X + V) (X + V) (X + V) + J (X - V) (X - V) (X - V) - (2 : ℝ) • J X X X := by
      simp only [map_add,map_sub,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,two_smul]
      abel
    rw [hRad (X+V),hRad (X-V),hRad X,add_zero,smul_zero,sub_zero] at hp
    exact (smul_eq_zero.mp hp).resolve_left (by norm_num)
  have hs : J V V X = J V X V := CovariantJacobi.symbols_derivative_symmetric hΓ hSym V V X
  have hsum : J X V V + (2 : ℝ) • J V X V = 0 := by
    rw [hs] at hP
    simpa only [two_smul,← add_assoc] using hP
  have hadd : (3 : ℝ) • J X V V = (2 : ℝ) • (J X V V - J V X V) := by
    calc
      _ = (2 : ℝ) • (J X V V - J V X V) + (J X V V + (2 : ℝ) • J V X V) := by
        simp only [show (3 : ℝ) = 2 + 1 by norm_num, add_smul, one_smul, two_smul]
        abel
      _ = _ := by rw [hsum,add_zero]
  have hR : riemann Γ 0 X V V = J X V V - J V X V := by
    simp [riemann,J,h₀]
  rw [hR,div_eq_mul_inv,mul_comm,← smul_smul,← hadd,smul_smul]
  norm_num [J]

open CoordinateCurvature in
omit [CompleteSpace E] in
theorem normal_plane_height_polynomial
    {Γ : E → E →L[ℝ] E →L[ℝ] E} (a b : E)
    (hΓ : DifferentiableAt ℝ Γ (0 : E)) (h₀ : Γ 0 = 0)
    (hSym : ∀ᶠ X in 𝓝 (0 : E), ∀ V W, Γ X V W = Γ X W V)
    (hRad : ∀ X, fderiv ℝ Γ 0 X X X = 0)
    (hplane : ∀ X : E, X - c.normal X = c.x X • a + c.y X • b)
    (X V : E) :
    let u := c.height (riemann Γ 0 a b a) / 3
    let v := c.height (riemann Γ 0 a b b) / 3
    c.height (fderiv ℝ Γ 0 (X - c.normal X) (V - c.normal V) (V - c.normal V)) =
      2 * (c.x X * c.y V - c.y X * c.x V) * (u * c.x V + v * c.y V) := by
  intro u v
  have hadd (x x' y z : E) : riemann Γ 0 (x+x') y z =
      riemann Γ 0 x y z + riemann Γ 0 x' y z := by
    rw [riemann_swap Γ 0 (x+x') y z,riemann_add_middle,neg_add,
      riemann_swap Γ 0 y x z,riemann_swap Γ 0 y x' z,neg_neg,neg_neg]
  rw [normal_christoffel_curvature hΓ h₀ hSym hRad, hplane X,hplane V]
  simp only [hadd,riemann_add_middle,riemann_add_last,riemann_smul_first,
    riemann_smul_middle,riemann_smul_last,riemann_same,smul_zero,zero_add,add_zero]
  rw [riemann_swap Γ 0 b a a,riemann_swap Γ 0 b a b]
  simp only [map_add,map_neg,map_smul,smul_eq_mul]
  dsimp only [u,v]
  ring

omit [CompleteSpace E] in
/-- Straight radial geodesics give the cubic identity for the first
Christoffel derivative. The zero Christoffel symbol at the origin is
included among the normal-coordinate hypotheses. -/
theorem differentiated_radial_identity {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (hΓ : DifferentiableAt ℝ Γ (0 : E)) (h₀ : Γ 0 = 0)
    (hRad : ∀ᶠ X in 𝓝 (0 : E), Γ X X X = 0) (X : E) :
    fderiv ℝ Γ 0 X X X = 0 := by
  let ev := (ContinuousLinearMap.apply ℝ E X).comp
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) X)
  let ray : ℝ → E := fun t => t • X
  have hray : HasDerivAt ray X 0 := by
    simpa only [ray,id_eq,one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const X
  have hg : HasDerivAt (fun t => Γ (ray t) X X) (fderiv ℝ Γ 0 X X X) 0 := by
    have hΓ' : HasFDerivAt Γ (fderiv ℝ Γ (0 : E)) 0 :=
      DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (E := E) (F := E →L[ℝ] E →L[ℝ] E) hΓ
    have hev : HasFDerivAt (fun Y => Γ Y X X) (ev.comp (fderiv ℝ Γ 0)) (ray 0) := by
      have hcomp := HasFDerivAt.comp (𝕜 := ℝ) (F := E →L[ℝ] E →L[ℝ] E) (G := E)
        (0 : E) ev.hasFDerivAt hΓ'
      simpa only [ray,zero_smul] using hcomp
    exact hev.comp_hasDerivAt 0 hray
  have he : (fun t => Γ (ray t) X X) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
    have hcont : Tendsto ray (𝓝 0) (𝓝 (0 : E)) := by
      simpa only [ray,zero_smul] using hray.continuousAt.tendsto
    filter_upwards [hcont.eventually hRad] with t ht
    by_cases hn : t = 0
    · simp only [hn,ray,zero_smul,h₀,ContinuousLinearMap.zero_apply]
    · have hh : (t * t) • Γ (ray t) X X = 0 := by
        simpa only [ray,map_smul,ContinuousLinearMap.smul_apply,smul_smul] using ht
      exact (smul_eq_zero.mp hh).resolve_left (mul_ne_zero hn hn)
  exact hg.unique ((hasDerivAt_const (0 : ℝ) (0 : E)).congr_of_eventuallyEq he)

def radialGenerators (r : ℝ) (a b : E) : Set E := {0, r • a, r • b}

theorem eventually_radial_hull_trap [ProperSpace E]
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContinuousAt Γ 0) {R : ℝ} (hR : 0 ≤ R)
    {a b : E} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let Q := closure (shortHull g (radialGenerators r a b))
      (∀ x ∈ Q, ‖r⁻¹ • x‖ ≤ R) ∧
      ∀ ab : E × E, ab.1 ∈ Q → ab.2 ∈ Q →
        ab ∈ g.segmentDomain ∧ ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Q := by
  let e := ContinuousLinearEquiv.refl ℝ E
  obtain ⟨ρ,hρ,htrap⟩ := ShortHullTrapping.exists_coordinateBalls_trapping e g hΓ
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r * R ≤ ρ := by
    have h : ContinuousAt (fun r : ℝ => r * R) 0 := by fun_prop
    exact nhdsWithin_le_nhds (h.tendsto.eventually (Iic_mem_nhds (by simpa using hρ)))
  filter_upwards [self_mem_nhdsWithin,hsmall] with r hr hrt
  have hrp : 0 < r := hr
  let G := radialGenerators r a b
  have hG : G ⊆ ShortHullTrapping.coordinateBall e 0 (r * R) := by
    intro x hx
    have hx' : ‖x‖ ≤ r * R := by
      rcases (show x = 0 ∨ x = r • a ∨ x = r • b by simpa [G,radialGenerators] using hx)
        with rfl | rfl | rfl
      · rw [norm_zero]; positivity
      · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hrp]; gcongr
      · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hrp]; gcongr
    simpa [ShortHullTrapping.coordinateBall,e,mem_closedBall,dist_zero_right] using hx'
  obtain ⟨hball,_,hseg⟩ := ShortHullTrapping.compact_closed_shortHull e g hG (htrap _ hrt)
  refine ⟨fun x hx => ?_,hseg⟩
  have h := hball hx
  have h' : ‖x‖ ≤ r * R := by
    simpa [ShortHullTrapping.coordinateBall,e,mem_closedBall,dist_zero_right] using h
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hrp.le)]
  calc
    _ ≤ r⁻¹ * (r * R) := mul_le_mul_of_nonneg_left h' (inv_nonneg.mpr hrp.le)
    _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ (ne_of_gt hrp),one_mul]

/-- Short chords whose endpoints stay in a shrinking coordinate ball
realize the piecewise-C¹ length distance on the ambient metric domain. -/
theorem eventually_scaled_chords_minimize {m : GaussLemma.MetricConnection E}
    (g : ShortExponential (christoffelAcceleration m.Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 m.Γ 0) (hdom : IsOpen m.domain) (h₀ : 0 ∈ m.domain)
    (hpos : ∀ x ∈ m.domain, ∀ v, 0 ≤ m.g x v v)
    (hmetric : ∀ v : E, m.g 0 v v = ‖v‖ ^ 2) (R : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ ab : E × E, ‖r⁻¹ • ab.1‖ ≤ R → ‖r⁻¹ • ab.2‖ ≤ R →
      ∃ γ : NormalChartLength.ChartCurve m.domain ab.1 ab.2,
        ab ∈ g.segmentDomain ∧ γ.pos = g.segment ab ∧
          γ.length m.g = AmbientChartDistance.piecewiseLengthDistance m.g m.domain ab.1 ab.2 := by
  obtain ⟨ρ,hρ,hnear⟩ := Metric.mem_nhds_iff.mp
    (ShortSegmentMinimization.eventually_segment_minimizes g hΓ hdom h₀ hpos hmetric)
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r * R < ρ := by
    have h : ContinuousAt (fun r : ℝ => r * R) 0 := by fun_prop
    exact nhdsWithin_le_nhds (h.tendsto.eventually (Iio_mem_nhds (by simpa using hρ)))
  filter_upwards [self_mem_nhdsWithin,hsmall] with r hr hrt ab h₁ h₂
  have hrp : 0 < r := hr
  have hdist (x : E) (hx : ‖r⁻¹ • x‖ ≤ R) : ‖x‖ < ρ := by
    have h : r • (r⁻¹ • x) = x := by rw [smul_smul,mul_inv_cancel₀ (ne_of_gt hrp),one_smul]
    rw [← h,norm_smul,Real.norm_eq_abs,abs_of_pos hrp]
    exact (mul_le_mul_of_nonneg_left hx hrp.le).trans_lt hrt
  have hab : ab ∈ ball (0 : E × E) ρ := by
    simpa only [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] using
      And.intro (hdist _ h₁) (hdist _ h₂)
  obtain ⟨γ,ha,hp,hl,_,_⟩ := hnear hab
  exact ⟨γ,ha,hp,hl⟩

open CoordinateCurvature in
/-- In a smooth normal-coordinate short chart the corrected height
vanishes in the limit on any of the three edges, including their corners.
The limit point is tested by the corresponding vanishing affine slack. -/
theorem radial_triangle_edge_height [ProperSpace E]
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (h₀ : Γ 0 = 0)
    (hSym : ∀ᶠ X in 𝓝 (0 : E), ∀ V W, Γ X V W = Γ X W V)
    (hRad : ∀ᶠ X in 𝓝 (0 : E), Γ X X X = 0)
    (a b : E) (hxa : c.x a = 1) (hya : c.y a = 0) (hxb : c.x b = 0) (hyb : c.y b = 1)
    (hna : c.normal a = 0) (hnb : c.normal b = 0)
    (hha : c.height a = 0) (hhb : c.height b = 0)
    (hplane : ∀ X : E, X - c.normal X = c.x X • a + c.y X • b)
    {ι : Type*} {F : Filter ι} (r : ι → ℝ) (p : ι → E)
    (hr : Tendsto r F (𝓝[>] 0))
    (hp : ∀ᶠ i in F, p i ∈ closure (shortHull g (radialGenerators (r i) a b)))
    {q : E} (hq : Tendsto (fun i => (r i)⁻¹ • p i) F (𝓝 q))
    (edge : Edge) (he : slack edge (c.x q) (c.y q) = 0) :
    let u := c.height (riemann Γ 0 a b a) / 3
    let v := c.height (riemann Γ 0 a b b) / 3
    Tendsto (fun i => c.correctedHeight (r i) u v ((r i)⁻¹ • p i)) F (𝓝 0) := by
  intro u v
  let R := ‖a‖ + ‖b‖
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have ha : ‖a‖ ≤ R := le_add_of_nonneg_right (norm_nonneg _)
  have hb : ‖b‖ ≤ R := le_add_of_nonneg_left (norm_nonneg _)
  have hsl : Tendsto (fun i => slack edge (c.x ((r i)⁻¹ • p i)) (c.y ((r i)⁻¹ • p i))) F (𝓝 0) := by
    have hc : Continuous (fun X => slack edge (c.x X) (c.y X)) := by
      cases edge <;> simp only [slack] <;> fun_prop
    rw [← he]
    exact hc.continuousAt.tendsto.comp hq
  have htr := hr.eventually (eventually_radial_hull_trap g hΓ.continuousAt hR ha hb)
  apply edge_height_of_normal_chart c g (fun r => radialGenerators r a b)
    hΓ h₀ r p hR edge hr hp hsl htr
  · filter_upwards [hr.eventually self_mem_nhdsWithin] with i hi y hy
    have hrp : 0 < r i := hi
    have ha' : (r i)⁻¹ • (r i • a) = a := by
      rw [smul_smul,inv_mul_cancel₀ (ne_of_gt hrp),one_smul]
    have hb' : (r i)⁻¹ • (r i • b) = b := by
      rw [smul_smul,inv_mul_cancel₀ (ne_of_gt hrp),one_smul]
    rcases (show y = 0 ∨ y = r i • a ∨ y = r i • b by simpa [radialGenerators] using hy)
      with rfl | rfl | rfl
    · refine ⟨by simp [Coordinates.correctedHeight],by simp,?_⟩
      intro e; cases e <;> simp [slack]
    · rw [ha']
      refine ⟨by simp [Coordinates.correctedHeight,hha,hya],hna,?_⟩
      intro e; cases e <;> simp [slack,hxa,hya]
    · rw [hb']
      refine ⟨by simp [Coordinates.correctedHeight,hhb,hxb],hnb,?_⟩
      intro e; cases e <;> simp [slack,hxb,hyb]
  · exact normal_plane_height_polynomial c a b (hΓ.differentiableAt (by norm_num)) h₀ hSym
      (differentiated_radial_identity (hΓ.differentiableAt (by norm_num)) h₀ hRad) hplane

#print axioms KKM.CubicHullHeightLimit.edge_height_tendsto
#print axioms KKM.CubicHullHeightLimit.edge_height_of_normal_chart
#print axioms KKM.CubicHullHeightLimit.radial_triangle_edge_height
#print axioms KKM.CubicHullHeightLimit.eventually_scaled_chords_minimize

end
end KKM.CubicHullHeightLimit

