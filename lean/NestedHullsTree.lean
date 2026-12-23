import NestedHullsEndpoint
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Local neighborhoods of values of finite interpolation trees. -/

open Set Metric Filter
open scoped unitInterval Topology ContDiff InnerProductSpace

namespace KKM.NestedHullsEndpoint

noncomputable section

open InterpolationTreeClipping HullStageDescent

variable {X : Type*} [MetricSpace X]

/-- Lower bound for the motion from one endpoint to the root of a split. -/
def endpointFactor (K L p : ℝ) : ℝ :=
  p * Real.exp (-K*L^2*(1-p^2)/6)

private theorem endpointFactor_pos (K L : ℝ) {p : ℝ} (hp : 0 < p) :
    0 < endpointFactor K L p := mul_pos hp (Real.exp_pos _)

private def rev (p : I) : I :=
  ⟨1-(p:ℝ), sub_nonneg.mpr p.2.2, by linarith [p.2.1]⟩

private theorem reverse_interp {g : Interpolation X} (hc : LowerSquareComparison g)
    (hs : EndpointSpeed g) (a b : X) (p : I) :
    g.interp a b p = g.interp b a (rev p) := by
  let z := g.interp b a (rev p)
  have hz := hs b a (rev p)
  have h := hc z a b p
  rw [dist_comm a z,dist_comm b z,hz.1,hz.2,dist_comm b a] at h
  dsimp only [rev] at h
  unfold splitCost at h
  have hsq : dist (g.interp a b p) z ^ 2 ≤ 0 := by linear_combination h
  exact dist_le_zero.mp (by nlinarith [dist_nonneg (x := g.interp a b p) (y := z)])

/-- A lift that stays in a prescribed ball about the old endpoint. The
length cap applies to the radial chords over the entire target segment. -/
def RadialLifts (g : Interpolation X) (U : Set X) (K : ℝ) : Prop :=
  ∀ (b a z : X) (p : I) (L η : ℝ), 0 < (p:ℝ) → b ∈ U →
    closedBall a η ⊆ U →
    dist b a + dist z (g.interp b a p)/(p:ℝ) ≤ L →
    dist z (g.interp b a p) < endpointFactor K L p * η →
    ∃ a', g.interp b a' p = z ∧
      dist a' a ≤ dist z (g.interp b a p) / endpointFactor K L p

/-- Uniformity is in the displacement direction. The scale can depend on
the starting tuple and the desired coefficient. -/
def CoversSmallBalls (S : ℝ → Set X) (x : X) (c : ℝ) : Prop :=
  ∃ δ > 0, ∀ r ∈ Ioo 0 δ, ball x (c*r) ⊆ S r

theorem imageBall_split {g : Interpolation X} {U : Set X} {K : ℝ}
    (hc : LowerSquareComparison g) (hs : EndpointSpeed g) (hlift : RadialLifts g U K)
    {a b : X} {η : ℝ} (hη : 0 < η)
    (hUa : closedBall a (2*η) ⊆ U) (hUb : closedBall b (2*η) ⊆ U)
    {p : I} (hp₀ : 0 < (p:ℝ)) (hp₁ : (p:ℝ) < 1)
    {P Q : ℝ → Set X} {u v c : ℝ} (hu : 0 < u) (hv : 0 < v) (hc₀ : 0 < c)
    (hP : CoversSmallBalls P a u) (hQ : CoversSmallBalls Q b v)
    (hcap : c < endpointFactor K (dist a b) (1-(p:ℝ))*u +
      endpointFactor K (dist a b) p*v) :
    CoversSmallBalls (fun r => {z | ∃ a' ∈ P r, ∃ b' ∈ Q r, g.interp a' b' p = z})
      (g.interp a b p) c := by
  let q := rev p
  have hq₀ : 0 < (q:ℝ) := sub_pos.mpr hp₁
  have hcont : Continuous (fun L : ℝ => endpointFactor K L q * u + endpointFactor K L p * v) := by
    unfold endpointFactor
    fun_prop
  obtain ⟨L, hL, hcL⟩ : ∃ L > dist a b, c < endpointFactor K L q*u + endpointFactor K L p*v := by
    have he : ∀ᶠ L in nhdsWithin (dist a b) (Ioi (dist a b)),
        c < endpointFactor K L q*u + endpointFactor K L p*v :=
      nhdsWithin_le_nhds (hcont.continuousAt.eventually (lt_mem_nhds hcap))
    exact Filter.Eventually.exists (he.and self_mem_nhdsWithin) |>.imp (fun _ h => h.symm)
  let A := endpointFactor K L q
  let B := endpointFactor K L p
  have hA : 0 < A := endpointFactor_pos K L hq₀
  have hB : 0 < B := endpointFactor_pos K L hp₀
  let C := A*u+B*v
  have hC : 0 < C := hc₀.trans hcL
  let q₀ : I := ⟨A*u/C, (div_pos (mul_pos hA hu) hC).le,
    (div_le_iff₀ hC).2 (by dsimp [C]; linarith [mul_pos hB hv])⟩
  have hfraction : 1-(q₀:ℝ) = B*v/C := by
    change 1-A*u/C = B*v/C
    rw [sub_div' (ne_of_gt hC)]
    simp [C]
  obtain ⟨δ₁,hδ₁,hP⟩ := hP
  obtain ⟨δ₂,hδ₂,hQ⟩ := hQ
  let M := u + c/(q:ℝ) + c/(p:ℝ)
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨min δ₁ (min δ₂ (min (η / (u+v)) ((L-dist a b)/M))),
    lt_min hδ₁ (lt_min hδ₂ (lt_min (by positivity) (div_pos (sub_pos.mpr hL) hM))), ?_⟩
  intro r hr z hz
  have hr₁ := hr.2.trans_le (min_le_left _ _)
  have hr' := hr.2.trans_le (min_le_right _ _)
  have hr₂ := hr'.trans_le (min_le_left _ _)
  have hr'' := hr'.trans_le (min_le_right _ _)
  have hrη := (lt_div_iff₀ (add_pos hu hv)).mp (hr''.trans_le (min_le_left _ _))
  have hrM := (lt_div_iff₀ hM).mp (hr''.trans_le (min_le_right _ _))
  have hur : u*r < η := by nlinarith [mul_pos hv hr.1]
  have hvr : v*r < η := by nlinarith [mul_pos hu hr.1]
  let z₀ := g.interp a b p
  let m := g.interp z₀ z q₀
  change dist z z₀ < c*r at hz
  have hdist : dist z z₀ < C*r := hz.trans (mul_lt_mul_of_pos_right hcL hr.1)
  have hm₁ : dist m z₀ < A*(u*r) := by
    rw [(hs z₀ z q₀).1, dist_comm z₀ z]
    change (A*u/C)*dist z z₀ < A*(u*r)
    rw [div_mul_eq_mul_div, div_lt_iff₀ hC]
    nlinarith [mul_lt_mul_of_pos_left hdist (mul_pos hA hu)]
  have hm₂ : dist z m < B*(v*r) := by
    rw [dist_comm z m,(hs z₀ z q₀).2,hfraction,dist_comm z₀ z]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hC]
    nlinarith [mul_lt_mul_of_pos_left hdist (mul_pos hB hv)]
  have hsum : dist m z₀ + dist z m = dist z z₀ := by
    rw [(hs z₀ z q₀).1,dist_comm z m,(hs z₀ z q₀).2,dist_comm z₀ z]
    ring
  have hd₁ : dist m z₀ < c*r := by linarith [dist_nonneg (x := z) (y := m)]
  have hd₂ : dist z m < c*r := by linarith [dist_nonneg (x := m) (y := z₀)]
  have hsmall₁ : dist b a + dist m z₀/(q:ℝ) ≤ L := by
    have hh := div_lt_div_of_pos_right hd₁ hq₀
    rw [mul_div_right_comm] at hh
    dsimp [M] at hrM
    have := mul_pos hu hr.1
    have := mul_pos (div_pos hc₀ hp₀) hr.1
    rw [dist_comm b a]
    linarith only [hh,hrM,‹0 < u*r›,‹0 < c/(p:ℝ)*r›]
  have hrev : g.interp b a q = z₀ := (reverse_interp hc hs a b p).symm
  obtain ⟨a', ha', hda'⟩ := hlift b a m q L η hq₀ (hUb (mem_closedBall_self (by positivity)))
    (fun x hx => hUa (closedBall_subset_closedBall (by linarith) hx))
    (by rw [hrev]; exact hsmall₁)
    (by rw [hrev]; exact hm₁.trans (mul_lt_mul_of_pos_left hur hA))
  rw [hrev] at hda'
  have ha'' : dist a' a < u*r := hda'.trans_lt ((div_lt_iff₀ hA).2 (by simpa only [mul_comm] using hm₁))
  have hmb : g.interp a' b p = m := (reverse_interp hc hs a' b p).trans ha'
  have hsmall₂ : dist a' b + dist z m/(p:ℝ) ≤ L := by
    have hh := div_lt_div_of_pos_right hd₂ hp₀
    rw [mul_div_right_comm] at hh
    dsimp [M] at hrM
    have htri := dist_triangle a' a b
    have hpos := mul_pos (div_pos hc₀ hq₀) hr.1
    linarith only [hh,hrM,htri,ha'',hpos]
  obtain ⟨b', hb', hdb'⟩ := hlift a' b z p L η hp₀ (hUa (mem_closedBall.mpr (by linarith)))
    (fun x hx => hUb (closedBall_subset_closedBall (by linarith) hx))
    (by rw [hmb]; exact hsmall₂)
    (by rw [hmb]; exact hm₂.trans (mul_lt_mul_of_pos_left hvr hB))
  rw [hmb] at hdb'
  have hb'' : dist b' b < v*r := hdb'.trans_lt ((div_lt_iff₀ hB).2 (by simpa only [mul_comm] using hm₂))
  exact ⟨a',hP r ⟨hr.1,hr₁⟩ ha'', b',hQ r ⟨hr.1,hr₂⟩ hb'',hb'⟩

namespace Tree

local notation "InterpTree" => InterpolationTreeClipping.Tree

/-- Evaluating the same tree with one variable for each leaf occurrence. -/
def eval (g : Interpolation X) (T : InterpTree X) : (T.LeafIndex → X) → X :=
  match T with
  | .leaf _ => fun f => f ()
  | .join p l r => fun f => g.interp (eval g l (f ∘ Sum.inl)) (eval g r (f ∘ Sum.inr)) p

/-- Roots obtained by moving each leaf by less than the same radius. -/
def outputs (g : Interpolation X) (T : InterpTree X) (r : ℝ) : Set X :=
  {z | ∃ f : T.LeafIndex → X, (∀ i, dist (f i) (T.leafLabel i) < r) ∧ eval g T f = z}

private theorem outputs_join (g : Interpolation X) (p : I) (l r : InterpTree X) (ρ : ℝ) :
    outputs g (.join p l r) ρ =
      {z | ∃ a ∈ outputs g l ρ, ∃ b ∈ outputs g r ρ, g.interp a b p = z} := by
  ext z
  constructor
  · rintro ⟨f,hf,hz⟩
    exact ⟨_,⟨f ∘ Sum.inl,fun i => hf (.inl i),rfl⟩,_,⟨f ∘ Sum.inr,fun i => hf (.inr i),rfl⟩,hz⟩
  · rintro ⟨a,⟨f,hf,rfl⟩,b,⟨h,hh,rfl⟩,hz⟩
    refine ⟨Sum.elim f h,?_,hz⟩
    intro i
    cases i with
    | inl i => exact hf i
    | inr i => exact hh i

theorem value_mem_outputs (g : Interpolation X) (T : InterpTree X) {r : ℝ} (hr : 0 < r) :
    T.value g ∈ outputs g T r := by
  refine ⟨T.leafLabel,fun i => by simpa using hr,?_⟩
  induction T with
  | leaf => rfl
  | join p l r il ir =>
    change g.interp (eval g l l.leafLabel) (eval g r r.leafLabel) p = _
    rw [il,ir]
    rfl

end Tree

private theorem factor_sum_ge (K l u v : ℝ) (p : I) :
    Real.exp (-K*((1-(p:ℝ))*(p:ℝ)*l^2+(1-(p:ℝ))*u+(p:ℝ)*v)/2) ≤
      endpointFactor K l (1-(p:ℝ)) * Real.exp (-K*u/2) +
        endpointFactor K l p * Real.exp (-K*v/2) := by
  let q := 1-(p:ℝ)
  let A := -K*l^2*(1-q^2)/6+(-K*u/2)
  let B := -K*l^2*(1-(p:ℝ)^2)/6+(-K*v/2)
  have h := convexOn_exp.2 (mem_univ A) (mem_univ B)
    (sub_nonneg.mpr p.2.2) p.2.1 (show q+(p:ℝ)=1 by dsimp [q]; ring)
  simp only [smul_eq_mul] at h
  change Real.exp (q*A+(p:ℝ)*B) ≤ q*Real.exp A+(p:ℝ)*Real.exp B at h
  have he : q*A+(p:ℝ)*B = -K*(q*(p:ℝ)*l^2+q*u+(p:ℝ)*v)/2 := by
    dsimp [q,A,B]
    ring
  rw [he] at h
  simpa only [q,A,B,Real.exp_add,endpointFactor,mul_assoc] using h

open Tree

local notation "InterpTree" => InterpolationTreeClipping.Tree

/-- Induction over independent leaf occurrences, with the weighted total
split cost determining the coefficient. -/
theorem tree_imageBall_cost {g : Interpolation X} {U V : Set X} {K : ℝ}
    (hc : LowerSquareComparison g) (hs : EndpointSpeed g) (hlift : RadialLifts g U K)
    (hV : IsOpen V) (hVU : V ⊆ U) (T : InterpTree X) (hT : T.NodesIn g V)
    (c : ℝ) (hc₀ : 0 < c) (hcc : c < Real.exp (-K*T.cost g/2)) :
    CoversSmallBalls (Tree.outputs g T) (T.value g) c := by
  induction T generalizing c with
  | leaf a =>
    have hc₁ : c ≤ 1 := le_of_lt (by simpa [InterpolationTreeClipping.Tree.cost] using hcc)
    refine ⟨1,zero_lt_one,?_⟩
    intro r hr z hz
    change dist z a < c*r at hz
    exact ⟨fun _ => z, fun i => hz.trans_le (by simpa using mul_le_mul_of_nonneg_right hc₁ hr.1.le),rfl⟩
  | join p l r il ir =>
    let a := l.value g
    let b := r.value g
    have ha : a ∈ V := InterpolationTreeClipping.Tree.value_mem_of_nodesIn hT.2.1
    have hb : b ∈ V := InterpolationTreeClipping.Tree.value_mem_of_nodesIn hT.2.2
    have hcl (x) (hx : x ∈ V) : ∃ δ > 0, ball x δ ⊆ V :=
      Metric.isOpen_iff.mp hV x hx
    obtain ⟨δ₁,hδ₁,hsub₁⟩ := hcl a ha
    obtain ⟨δ₂,hδ₂,hsub₂⟩ := hcl b hb
    let η := min δ₁ δ₂ / 4
    have hη : 0 < η := by dsimp [η]; positivity
    have hδ (d : ℝ) (hd₀ : 0 < d) (hd : min δ₁ δ₂ ≤ d) : 2*η < d := by
      dsimp [η]
      linarith
    have hUa : closedBall a (2*η) ⊆ U :=
      (closedBall_subset_ball (hδ δ₁ hδ₁ (min_le_left _ _))).trans (hsub₁.trans hVU)
    have hUb : closedBall b (2*η) ⊆ U :=
      (closedBall_subset_ball (hδ δ₂ hδ₂ (min_le_right _ _))).trans (hsub₂.trans hVU)
    change CoversSmallBalls (outputs g (.join p l r)) (g.interp a b p) c
    rw [show outputs g (.join p l r) = _ from funext (outputs_join g p l r)]
    rcases eq_or_lt_of_le p.2.1 with hp₀ | hp₀
    · have hp : p = ⟨0,le_rfl,zero_le_one⟩ := Subtype.ext hp₀.symm
      subst p
      rw [show g.interp a b ⟨0,le_rfl,zero_le_one⟩ = a from g.left _ _]
      have hcc' : c < Real.exp (-K*l.cost g/2) := by
        simpa [InterpolationTreeClipping.Tree.cost,splitCost] using hcc
      obtain ⟨δ,hδ,h⟩ := il hT.2.1 c hc₀ hcc'
      exact ⟨δ,hδ,fun ρ hρ z hz => ⟨z,h ρ hρ hz,b,value_mem_outputs g r hρ.1,g.left _ _⟩⟩
    rcases eq_or_lt_of_le p.2.2 with hp₁ | hp₁
    · have hp : p = ⟨1,zero_le_one,le_rfl⟩ := Subtype.ext hp₁
      subst p
      rw [show g.interp a b ⟨1,zero_le_one,le_rfl⟩ = b from g.right _ _]
      have hcc' : c < Real.exp (-K*r.cost g/2) := by
        simpa [InterpolationTreeClipping.Tree.cost,splitCost] using hcc
      obtain ⟨δ,hδ,h⟩ := ir hT.2.2 c hc₀ hcc'
      exact ⟨δ,hδ,fun ρ hρ z hz => ⟨a,value_mem_outputs g l hρ.1,z,h ρ hρ hz,g.right _ _⟩⟩
    let A := endpointFactor K (dist a b) (1-(p:ℝ))
    let B := endpointFactor K (dist a b) p
    let L := Real.exp (-K*l.cost g/2)
    let R := Real.exp (-K*r.cost g/2)
    let S := A*L+B*R
    have hS : c < S := hcc.trans_le (factor_sum_ge K (dist a b) (l.cost g) (r.cost g) p)
    have hS₀ : 0 < S := hc₀.trans hS
    have hratio : c/S < 1 := (div_lt_iff₀ hS₀).2 (by simpa using hS)
    obtain ⟨k,hk,hk₁⟩ := exists_between hratio
    have hk₀ : 0 < k := (div_pos hc₀ hS₀).trans hk
    have hL : 0 < L := Real.exp_pos _
    have hR : 0 < R := Real.exp_pos _
    have hu : 0 < k*L := mul_pos hk₀ hL
    have hv : 0 < k*R := mul_pos hk₀ hR
    have hcap : c < A*(k*L)+B*(k*R) := by
      have h := (div_lt_iff₀ hS₀).mp hk
      convert h using 1
      dsimp [S]
      ring
    exact imageBall_split hc hs hlift hη hUa hUb hp₀ hp₁ hu hv hc₀
      (il hT.2.1 _ hu (by simpa only [one_mul] using mul_lt_mul_of_pos_right hk₁ hL))
      (ir hT.2.2 _ hv (by simpa only [one_mul] using mul_lt_mul_of_pos_right hk₁ hR)) hcap

private theorem nodesIn_ball_of_leaves {g : Interpolation X} {o : X} {R : ℝ}
    (T : InterpTree X) (h : T.LeavesIn (ball o R)) : T.NodesIn g (ball o R) := by
  induction T with
  | leaf => exact h
  | join p l r il ir =>
    have hl := il h.1
    have hr := ir h.2
    have ha := InterpolationTreeClipping.Tree.value_mem_of_nodesIn hl
    have hb := InterpolationTreeClipping.Tree.value_mem_of_nodesIn hr
    refine ⟨?_,hl,hr⟩
    have hh := g.dist_le (l.value g) (r.value g) o p.property
    exact hh.trans_lt (by
      have h₁ := mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr p.2.2)
      have h₂ := mul_le_mul_of_nonneg_left hb.le p.2.1
      by_cases hp : 0 < (p:ℝ)
      · nlinarith only [h₁,mul_lt_mul_of_pos_left hb hp]
      · have hz : (p:ℝ) = 0 := le_antisymm (le_of_not_gt hp) p.2.1
        change (1-(p:ℝ))*dist (l.value g) o+(p:ℝ)*dist (r.value g) o < R
        simpa [hz] using ha)

private theorem average_sq_le {o : X} {R : ℝ}
    (T : InterpTree X) (hT : T.LeavesIn (ball o R)) :
    T.average (fun x => dist x o ^ 2) ≤ R^2 := by
  induction T with
  | leaf x =>
    exact pow_le_pow_left₀ dist_nonneg (show dist x o ≤ R from le_of_lt hT) 2
  | join p l r il ir =>
    have hl := mul_le_mul_of_nonneg_left (il hT.1) (sub_nonneg.mpr p.2.2)
    have hr := mul_le_mul_of_nonneg_left (ir hT.2) p.2.1
    change (1-(p:ℝ))*l.average (fun x => dist x o ^ 2) +
      (p:ℝ)*r.average (fun x => dist x o ^ 2) ≤ R^2
    linarith only [hl,hr]

/-- The CAT(0) variance budget gives a coefficient bounded below
independently of the depth of the tree. -/
theorem tree_imageBall_variance {g : Interpolation X} {K R : ℝ} {o : X}
    (hc : LowerSquareComparison g) (hs : EndpointSpeed g) (hK : 0 ≤ K)
    (hlift : RadialLifts g (closedBall o R) K)
    (T : InterpTree X) (hT : T.LeavesIn (ball o R))
    (c : ℝ) (hc₀ : 0 < c) (hcc : c < Real.exp (-K*(R^2-dist (T.value g) o^2)/2)) :
    CoversSmallBalls (outputs g T) (T.value g) c := by
  have hb := (InterpolationTreeClipping.Tree.average_dist_sq_of_lower hc T o)
  have hav := average_sq_le T hT
  have hh : T.cost g ≤ R^2-dist (T.value g) o^2 := by linarith
  have hex : Real.exp (-K*(R^2-dist (T.value g) o^2)/2) ≤ Real.exp (-K*T.cost g/2) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg hK (sub_nonneg.mpr hh)]
  exact tree_imageBall_cost hc hs hlift isOpen_ball ball_subset_closedBall T
    (nodesIn_ball_of_leaves T hT) c hc₀ (hcc.trans_le hex)


open CartanHadamardNormalAtlas GaussLemma ManifoldLength
  NormalChartLength InterpolationRauch

section ConstructedLifts

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [CompleteSpace X] [SimplyConnectedSpace X]
    (A : MetricAtlas ι E X) (hs : SmoothTransitions A)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
    (hnonpos : OriginalNonpositive A)
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)

local notation "G₀" => (constructedExponentialChart A hs hΓ hnonpos hdist)
local notation "B₀" => (extend hs (fun b => ExponentialChart.chart (G₀ b)))
local notation "g₀" => (constructedInterpolation A hs hg hΓ hnonpos hdist)

private theorem endpointFactor_inv (K L p : ℝ) :
    (endpointFactor K L p)⁻¹ = p⁻¹ * Real.exp (K*L^2*(1-p^2)/6) := by
  unfold endpointFactor
  rw [mul_inv, ← Real.exp_neg]
  congr 2
  ring

/-- Integrate the endpoint inverse bound along the actual minimizing
target chord. The first-exit argument keeps the lifted path in the
curvature region without requiring the normal charts to vary jointly. -/
theorem constructed_radial_lifts {U : Set X} {K : ℝ}
    (hK : 0 ≤ K) (hsec : OriginalSectionalBoundsOn (A := A) U K)
    (hU : SegmentClosed (g₀).interp U) :
    RadialLifts g₀ U K := by
  classical
  intro b a z p L η hp hb ha hcap hz
  let c := (B₀).chart (Sum.inr b)
  let m := (B₀).metric (Sum.inr b)
  let z₀ := (g₀).interp b a p
  let F := endpointFactor K L p
  have hF : 0 < F := endpointFactor_pos K L hp
  have hη : 0 < η := by
    by_contra! h
    exact (not_lt_of_ge ((mul_nonpos_of_nonneg_of_nonpos hF.le h).trans dist_nonneg)) hz
  let xinv (y : X) := c.symm ((p:ℝ)⁻¹ • c y)
  obtain ⟨hright,hleft⟩ := constructed_radial_inverse_coordinate A hs hg hΓ hnonpos hdist b p hp
  have hi (y : X) : (g₀).interp b (xinv y) p = y := hright y
  have ha₀ : xinv z₀ = a := hleft a
  have hΓ₂ (i y) (hy : y ∈ (A.chart i).target) : ContDiffAt ℝ 2 (A.metric i).Γ y :=
    (hΓ i y hy).of_le (WithTop.coe_le_coe.mpr le_top)
  let N := normalAtlasData hs G₀ hg hΓ₂ hdist
  have hsource : c.source = univ := (N b).source
  have htarget : c.target = univ := (N b).target
  let hcenter := fun x => (G₀ x).center
  let hN := normalAtlas_nonpositive hs G₀ hg hΓ₂ hnonpos
  have hspeed : EndpointSpeed g₀ :=
    global_normal_atlas_endpoint_speed B₀ Sum.inr N hcenter hN
  obtain ⟨C,hC⟩ := exists_minimizing_affineChord_of_global_normal_atlas B₀ Sum.inr N hcenter z₀ z
  have hlen : C.length ≤ dist z₀ z := by
    rw [(N b).pathDistance]
    apply le_csInf
    · obtain ⟨γ,_,_,_⟩ := C.in_chart (Sum.inr b) 0 1 ⟨le_rfl,zero_le_one⟩
        ⟨zero_le_one,le_rfl⟩ zero_lt_one (fun _ _ => by simp [(N b).source])
      let P : Piece B₀ (C.pos 0) (C.pos 1) :=
        ⟨Sum.inr b, by simp [(N b).source], by simp [(N b).source], γ⟩
      obtain ⟨Q,_⟩ := P.exists_path
      rw [C.start,C.finish] at Q
      exact ⟨Q.length,Q,rfl⟩
    · rintro l ⟨P,rfl⟩
      exact hC P
  have hpos (t : ℝ) (ht : t ∈ ManifoldLength.times) :
      (g₀).interp z₀ z ⟨t,ht⟩ = C.pos t :=
    global_normal_atlas_minimizing_chord_eq B₀ Sum.inr N hcenter hN C hC ⟨t,ht⟩
  let f := xinv ∘ C.pos
  have hf₀ : f 0 = a := by simp only [f,Function.comp_apply,C.start,ha₀]
  have hf : ContinuousOn f ManifoldLength.times := by
    have hc : Continuous c := continuous_iff_continuousOn_univ.mpr (hsource ▸ c.continuousOn)
    have hcs : Continuous c.symm := continuous_iff_continuousOn_univ.mpr (htarget ▸ c.continuousOn_symm)
    exact (hcs.comp (continuous_const.smul hc)).comp_continuousOn C.continuous
  have hlcap (t : ℝ) (ht : t ∈ ManifoldLength.times) : dist b (f t) ≤ L := by
    have he := (hspeed b (f t) p).1
    change dist ((g₀).interp b (xinv (C.pos t)) p) b = _ at he
    rw [hi] at he
    have ht' : dist (C.pos t) z₀ ≤ dist z z₀ := by
      rw [← hpos t ht,(hspeed z₀ z ⟨t,ht⟩).1,dist_comm z z₀]
      exact (mul_le_mul_of_nonneg_right ht.2 dist_nonneg).trans_eq (one_mul _)
    have h₁ := (hspeed b a p).1
    change dist z₀ b = _ at h₁
    have htri := dist_triangle (C.pos t) z₀ b
    rw [he,h₁] at htri
    have hcap' := (div_le_iff₀ hp).mp (show dist z z₀/(p:ℝ) ≤ L-dist b a by
      change dist b a + dist z z₀/(p:ℝ) ≤ L at hcap
      linarith)
    apply le_of_mul_le_mul_left _ hp
    linarith only [htri,ht',hcap']
  have hprefix (s : ℝ) (hs₀ : 0 < s) (hs₁ : s ≤ 1)
      (hstay : MapsTo f (Icc 0 s) U) : dist (f s) a ≤ dist z z₀ / F := by
    obtain ⟨γ,_,hγ,hcoord⟩ := C.in_chart (Sum.inr b) 0 s
      ⟨le_rfl,zero_le_one⟩ ⟨hs₀.le,hs₁⟩ hs₀ (fun _ _ => by simp [(N b).source])
    have hcoord' (t : ℝ) (ht : t ∈ ManifoldLength.times) : γ.pos t = c (C.pos (s*t)) := by
      simpa only [sub_zero,zero_add] using hcoord t ht
    let P : Piece B₀ a (f s) :=
      { index := Sum.inr b
        start_mem := by change a ∈ c.source; simp [hsource]
        finish_mem := by change f s ∈ c.source; simp [hsource]
        curve :=
          { pos := fun t => (p:ℝ)⁻¹ • γ.pos t
            vel := fun t => (p:ℝ)⁻¹ • γ.vel t
            start := by
              change (p:ℝ)⁻¹ • γ.pos 0 = c a
              rw [γ.start]
              have h := c.right_inv (show (p:ℝ)⁻¹ • c (C.pos 0) ∈ c.target by simp [htarget])
              change c (f 0) = _ at h
              rw [hf₀] at h
              exact h.symm
            finish := by
              change (p:ℝ)⁻¹ • γ.pos 1 = c (f s)
              rw [γ.finish]
              exact (c.right_inv (show (p:ℝ)⁻¹ • c (C.pos s) ∈ c.target by simp [htarget])).symm
            mem := fun t _ => by
              change (p:ℝ)⁻¹ • γ.pos t ∈ c.target
              simp [htarget]
            deriv := fun t ht => (γ.deriv t ht).const_smul ((p:ℝ)⁻¹)
            vel_cont := continuousOn_const.smul γ.vel_cont } }
    have hbound (t : ℝ) (ht : t ∈ ManifoldLength.times) :
        Real.sqrt (m.g (P.curve.pos t) (P.curve.vel t) (P.curve.vel t)) ≤
          F⁻¹ * Real.sqrt (m.g (γ.pos t) (γ.vel t) (γ.vel t)) := by
      have ht' : s*t ∈ Icc 0 s :=
        ⟨mul_nonneg hs₀.le ht.1, (mul_le_mul_of_nonneg_left ht.2 hs₀.le).trans_eq (mul_one _)⟩
      have ht'' : s*t ∈ ManifoldLength.times := ⟨ht'.1,ht'.2.trans hs₁⟩
      have hchord (q : I) : (g₀).interp b (f (s*t)) q ∈ U := hU b hb _ (hstay ht') q
      have hl := hlcap _ ht''
      have hgeom := (constructed_radial_estimates A hs hg hΓ hnonpos hdist hK hsec b
        (f (s*t)) hb hchord p (γ.vel t)).2 hp
      change Real.sqrt (m.g (c (f (s*t))) _ _) ≤
        _ * Real.sqrt (m.g (c ((g₀).interp b (xinv (C.pos (s*t))) p)) _ _) at hgeom
      rw [hi, ← hcoord' t ht] at hgeom
      have hcf : c (f (s*t)) = P.curve.pos t := by
        change c (c.symm ((p:ℝ)⁻¹ • c (C.pos (s*t)))) = (p:ℝ)⁻¹ • γ.pos t
        rw [hcoord' t ht,c.right_inv (by simp [htarget])]
      rw [hcf] at hgeom
      have hs₀' : 0 ≤ 1-(p:ℝ)^2 := by nlinarith only [p.2.1,p.2.2,mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2)]
      have hpow := pow_le_pow_left₀ dist_nonneg hl 2
      have he := mul_le_mul_of_nonneg_right hpow (mul_nonneg hK hs₀')
      have hexp := Real.exp_le_exp.mpr (show K*dist b (f (s*t))^2*(1-(p:ℝ)^2)/6 ≤
        K*L^2*(1-(p:ℝ)^2)/6 by linarith only [he])
      rw [show F⁻¹ = _ from endpointFactor_inv K L p]
      exact hgeom.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hp.le)) (Real.sqrt_nonneg _))
    have hcont {x y : E} (Q : ChartCurve c.target x y) :
        ContinuousOn (fun t => Real.sqrt (m.g (Q.pos t) (Q.vel t) (Q.vel t))) ManifoldLength.times := by
      have hc := (metric_continuousOn B₀ (Sum.inr b)).comp
        (fun t ht => (Q.deriv t ht).continuousWithinAt) Q.mem
      exact Real.continuous_sqrt.comp_continuousOn ((hc.clm_apply Q.vel_cont).clm_apply Q.vel_cont)
    have hlenP : P.length ≤ F⁻¹ * (s*C.length) := by
      have hc : ContinuousOn (fun t => F⁻¹ * Real.sqrt (m.g (γ.pos t) (γ.vel t) (γ.vel t)))
          ManifoldLength.times := continuousOn_const.mul (hcont γ)
      have hh := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
        ((hcont P.curve).intervalIntegrable_of_Icc zero_le_one)
        (hc.intervalIntegrable_of_Icc zero_le_one) hbound
      rw [intervalIntegral.integral_const_mul] at hh
      change P.length ≤ F⁻¹ * γ.length m.g at hh
      exact hh.trans_eq (by rw [hγ,sub_zero])
    rw [dist_comm]
    refine ((N b).dist_le_length P).trans (hlenP.trans ?_)
    rw [div_eq_inv_mul,dist_comm z z₀]
    exact mul_le_mul_of_nonneg_left
      (((mul_le_mul_of_nonneg_right hs₁ C.nonnegative).trans_eq (one_mul _)).trans hlen)
      (inv_nonneg.mpr hF.le)
  have hfball : MapsTo f ManifoldLength.times (ball a η) := by
    apply Classical.byContradiction
    intro hno
    obtain ⟨s,hs,hout,hinside⟩ := first_exit hf isOpen_ball isClosed_closedBall
      ball_subset_closedBall (by rw [hf₀]; exact mem_ball_self hη) hno
    have hd := hprefix s hs.1 hs.2 (hinside.mono_right ha)
    exact hout (hd.trans_lt ((div_lt_iff₀ hF).2 (by simpa only [mul_comm] using hz)))
  refine ⟨f 1, ?_, hprefix 1 zero_lt_one le_rfl ((hfball.mono_right ball_subset_closedBall).mono_right ha)⟩
  change (g₀).interp b (xinv (C.pos 1)) p = z
  rw [C.finish,hi]

/-- The local image-ball theorem for the minimizing interpolation
constructed from the complete simply connected Riemannian atlas. -/
theorem constructed_tree_imageBall {K R : ℝ} {o : X}
    (hK : 0 ≤ K) (hsec : OriginalSectionalBoundsOn (A := A) (closedBall o R) K)
    (T : InterpTree X) (hT : T.LeavesIn (ball o R))
    (c : ℝ) (hc₀ : 0 < c) (hcc : c < Real.exp (-K*(R^2-dist (T.value g₀) o^2)/2)) :
    CoversSmallBalls (outputs g₀ T) (T.value g₀) c := by
  have hΓ₂ (i y) (hy : y ∈ (A.chart i).target) : ContDiffAt ℝ 2 (A.metric i).Γ y :=
    (hΓ i y hy).of_le (WithTop.coe_le_coe.mpr le_top)
  let N := normalAtlasData hs G₀ hg hΓ₂ hdist
  let hcenter := fun x => (G₀ x).center
  let hN := normalAtlas_nonpositive hs G₀ hg hΓ₂ hnonpos
  have hcat : CatZeroVertexComparison g₀ := global_normal_atlas_cat_zero B₀ Sum.inr N hcenter hN
  have hc : LowerSquareComparison g₀ := by
    intro b x y p
    have hh := hcat b x y p
    unfold euclideanModelSq at hh
    unfold splitCost
    linarith only [hh]
  have hspeed : EndpointSpeed g₀ := global_normal_atlas_endpoint_speed B₀ Sum.inr N hcenter hN
  have hlifts := constructed_radial_lifts A hs hg hΓ hnonpos hdist hK hsec
    (fun x hx y hy p => (g₀).mem_closedBall hx hy p)
  exact tree_imageBall_variance hc hspeed hK hlifts T hT c hc₀ hcc

/-- A common coefficient for all trees, with a local radius threshold that
can depend on the tree and its starting leaves. -/
theorem constructed_tree_imageBall_uniform {K R : ℝ} {o : X}
    (hK : 0 ≤ K) (hsec : OriginalSectionalBoundsOn (A := A) (closedBall o R) K)
    (T : InterpTree X) (hT : T.LeavesIn (ball o R))
    (c : ℝ) (hc₀ : 0 < c) (hcc : c < Real.exp (-K*R^2/2)) :
    CoversSmallBalls (outputs g₀ T) (T.value g₀) c := by
  apply constructed_tree_imageBall A hs hg hΓ hnonpos hdist hK hsec T hT c hc₀
  refine hcc.trans_le (Real.exp_le_exp.mpr ?_)
  nlinarith only [mul_nonneg hK (sq_nonneg (dist (T.value g₀) o))]

/-- The binary output-ball estimate for interior endpoints of a geodesically
convex curvature region, using the actual minimizing interpolation. -/
theorem constructed_split_imageBall {U : Set X} {K : ℝ}
    (hK : 0 ≤ K) (hsec : OriginalSectionalBoundsOn (A := A) U K)
    (hU : SegmentClosed (g₀).interp U) {a b : X}
    (ha : a ∈ interior U) (hb : b ∈ interior U)
    {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {P Q : ℝ → Set X} {u v c : ℝ} (hu : 0 < u) (hv : 0 < v) (hc₀ : 0 < c)
    (hP : CoversSmallBalls P a u) (hQ : CoversSmallBalls Q b v)
    (hcap : c < endpointFactor K (dist a b) (1 - (p : ℝ)) * u +
      endpointFactor K (dist a b) p * v) :
    CoversSmallBalls
      (fun r => {z | ∃ a' ∈ P r, ∃ b' ∈ Q r, (g₀).interp a' b' p = z})
      ((g₀).interp a b p) c := by
  obtain ⟨ra, hra, haU⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ha)
  obtain ⟨rb, hrb, hbU⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hb)
  let η := min ra rb / 3
  have hmin : 0 < min ra rb := lt_min hra hrb
  have hη : 0 < η := div_pos hmin (by norm_num)
  have haClosed : closedBall a (2 * η) ⊆ U := by
    intro x hx
    apply haU
    have hle := Metric.mem_closedBall.mp hx
    have hminle := min_le_left ra rb
    exact Metric.mem_ball.mpr (by dsimp [η] at hle; linarith)
  have hbClosed : closedBall b (2 * η) ⊆ U := by
    intro x hx
    apply hbU
    have hle := Metric.mem_closedBall.mp hx
    have hminle := min_le_right ra rb
    exact Metric.mem_ball.mpr (by dsimp [η] at hle; linarith)
  have hΓ₂ (i y) (hy : y ∈ (A.chart i).target) :
      ContDiffAt ℝ 2 (A.metric i).Γ y :=
    (hΓ i y hy).of_le (WithTop.coe_le_coe.mpr le_top)
  let N := normalAtlasData hs G₀ hg hΓ₂ hdist
  let hcenter := fun x => (G₀ x).center
  let hN := normalAtlas_nonpositive hs G₀ hg hΓ₂ hnonpos
  have hcat : CatZeroVertexComparison g₀ :=
    global_normal_atlas_cat_zero B₀ Sum.inr N hcenter hN
  have hc : LowerSquareComparison g₀ := by
    intro b x y p
    have hh := hcat b x y p
    unfold euclideanModelSq at hh
    unfold splitCost
    linarith only [hh]
  have hspeed : EndpointSpeed g₀ := global_normal_atlas_endpoint_speed B₀ Sum.inr N hcenter hN
  exact imageBall_split hc hspeed (constructed_radial_lifts A hs hg hΓ hnonpos hdist hK hsec hU)
    hη haClosed hbClosed hp₀ hp₁ hu hv hc₀ hP hQ hcap

end ConstructedLifts

end
end KKM.NestedHullsEndpoint

#print axioms KKM.NestedHullsEndpoint.imageBall_split
#print axioms KKM.NestedHullsEndpoint.tree_imageBall_cost
#print axioms KKM.NestedHullsEndpoint.tree_imageBall_variance
#print axioms KKM.NestedHullsEndpoint.constructed_radial_lifts
#print axioms KKM.NestedHullsEndpoint.constructed_tree_imageBall
#print axioms KKM.NestedHullsEndpoint.constructed_tree_imageBall_uniform
#print axioms KKM.NestedHullsEndpoint.constructed_split_imageBall
