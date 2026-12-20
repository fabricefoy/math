import InterpolationTreeSampling
import InterpolationDepthConstants
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! The depth estimate from the local comparison and finite logarithm inputs. -/

open Set Metric
open scoped BigOperators unitInterval

namespace KKM.InterpolationTreeClipping.Depth

noncomputable section

open Tree FiniteSampling HullStageDescent

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One logarithm representation suffices for a finite family of tests. -/
def FiniteLogComparison (g : Interpolation X) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : Prop :=
  ∀ (p : X) (A : Set X), A.Finite →
    ∃ log : X → E, (∀ x ∈ A, ‖log x‖ = dist x p) ∧
      (∀ x ∈ A, ∀ z ∈ A, ‖log x-log z‖ ≤ dist x z) ∧
      (∀ b ∈ A, ∀ x ∈ A, FirstVariation g p b log x)

private def nodes (g : Interpolation X) : Tree X → Set X
  | .leaf x => {x}
  | .join t l r => insert ((.join t l r : Tree X).value g) (nodes g l ∪ nodes g r)

private theorem nodes_finite (g : Interpolation X) (T : Tree X) : (nodes g T).Finite := by
  induction T with
  | leaf x => exact finite_singleton x
  | join t l r il ir => exact (il.union ir).insert _

private theorem nodesIn_iff {g : Interpolation X} {A : Set X} (T : Tree X) :
    T.NodesIn g A ↔ nodes g T ⊆ A := by
  induction T with
  | leaf x => simp [nodes,Tree.NodesIn]
  | join t l r il ir =>
    simp only [nodes,Tree.NodesIn,insert_subset_iff,union_subset_iff,il,ir]

private theorem nodesIn_inter {g : Interpolation X} {A B : Set X} {T : Tree X}
    (hA : T.NodesIn g A) (hB : T.NodesIn g B) : T.NodesIn g (A ∩ B) :=
  (nodesIn_iff T).2 (fun _ hx => ⟨(nodesIn_iff T).1 hA hx,(nodesIn_iff T).1 hB hx⟩)

private theorem draw_nodes_ball {ι : Type*} (g : Interpolation X) (x : ι → X) {p : X}
    {δ : ℝ} (hx : ∀ i, x i ∈ closedBall p δ) (d : ℕ) :
    ∀ s : Draw ι d, (drawTree x d s).NodesIn g (closedBall p δ) := by
  induction d with
  | zero => exact hx
  | succ d ih =>
    intro s
    have h₁ := ih s.1
    have h₂ := ih s.2
    exact ⟨g.mem_closedBall (value_mem_of_nodesIn h₁) (value_mem_of_nodesIn h₂) half,h₁,h₂⟩

private theorem replacement_mem_stage {ι : Type*} (g : Interpolation X) {S : Set X}
    (x : ι → X) (f : X → X) {m : ℕ} (hf : ∀ i, f (x i) ∈ stage g.interp S m)
    (d : ℕ) : ∀ s : Draw ι d, ((drawTree x d s).replace f).value g ∈ stage g.interp S (m+d) := by
  induction d with
  | zero => exact hf
  | succ d ih =>
    intro s
    exact Or.inr ⟨_,ih s.1,_,ih s.2,half,rfl⟩

/-- Average the pointwise estimate using a common finite logarithm representation
for the original tree and all sampled trees and output tests. -/
theorem sampling_expectation_bound {g : Interpolation X} {K δ : ℝ}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) (hlog : FiniteLogComparison g E)
    (hK : 0 ≤ K) (hδ : 0 < δ) (T : Tree X) (d : ℕ) (f : X → X) :
    let p := T.value g
    let y := fun s : Draw T.LeafIndex d => ((drawTree T.leafLabel d s).replace f).value g
    let V := T.average (fun x => dist x p^2)
    T.NodesIn g (closedBall p δ) → (∀ s, δ ≤ dist (y s) p) →
      expect (drawWeight T.leafWeight d) (fun s => dist (y s) p) ≤
        T.average (fun x => dist x (f x))+Real.sqrt (V/(2:ℝ)^d)+(5*K/3)*δ*V := by
  dsimp only
  intro hT hy
  let p := T.value g
  let U := drawTree T.leafLabel d
  let y := fun s => ((U s).replace f).value g
  let b := fun s => outputTest g p (y s) δ
  let A := nodes g T ∪ ⋃ s : Draw T.LeafIndex d, nodes g (U s) ∪ {y s,b s}
  have hA : A.Finite := (nodes_finite g T).union
    (Set.finite_iUnion fun s => (nodes_finite g (U s)).union
      ((finite_singleton (b s)).insert (y s)))
  obtain ⟨log,hnorm,hangle,hfirst⟩ := hlog p A hA
  have hU (s : Draw T.LeafIndex d) : nodes g (U s) ∪ {y s,b s} ⊆ A :=
    fun _ hx => Or.inr (mem_iUnion.2 ⟨s,hx⟩)
  have hT' : T.NodesIn g (closedBall p δ ∩ A) := nodesIn_inter hT
    ((nodesIn_iff T).2 (fun _ hx => Or.inl hx))
  let v := fun x => dist x p^2
  let V := T.average v
  let e := fun x => dist x (f x)
  let w := drawWeight T.leafWeight d
  let err := fun s => ‖(U s).vectorAverage log-T.vectorAverage log‖
  have hpoint (s : Draw T.LeafIndex d) :
      dist (y s) p ≤ (U s).average e + err s + (5*K*δ/6)*(V+(U s).average v) := by
    have hb : b s ∈ A := hU s (Or.inr (by simp))
    exact pointwise_replacement_bound hc hs hK hδ T (U s) f log A hT'
      (nodesIn_inter (draw_nodes_ball g T.leafLabel
        (leafLabel_mem (leavesIn_of_nodesIn hT)) d s)
        ((nodesIn_iff (U s)).2 (fun _ hx => hU s (Or.inl hx))))
      (hU s (Or.inr (show y s ∈ {y s,b s} from by simp))) hb (hy s) hnorm hangle
      (fun x hx => hfirst (b s) hb x hx.2)
  have hw : ∀ s, 0 ≤ w s := drawWeight_nonneg T.leafWeight_nonneg d
  have hw₁ : ∑ s, w s = 1 := drawWeight_total T.leafWeight_total d
  have hAvg (F : X → ℝ) : expect w (fun s => (U s).average F) = T.average F :=
    (expect_scalar_draw T.leafWeight_total T.leafLabel F d).trans (leaf_expect_scalar T F)
  have hnormSq : expect T.leafWeight (fun i => ‖log (T.leafLabel i)‖^2) = V := by
    change _ = T.average v
    rw [← leaf_expect_scalar T v]
    congr 1
    funext i
    exact congrArg (fun r : ℝ => r^2) (hnorm _ (leafLabel_mem (leavesIn_of_nodesIn hT') i).2)
  have hErr : expect w err ≤ Real.sqrt (V/(2:ℝ)^d) := by
    have h := mean_error_le T.leafWeight_nonneg T.leafWeight_total T.leafLabel log d
    rw [leaf_expect_vector,hnormSq] at h
    exact h
  change expect w (fun s => dist (y s) p) ≤ T.average e+_+_
  calc
    _ ≤ expect w (fun s => (U s).average e+err s+(5*K*δ/6) • (V+(U s).average v)) :=
      expect_mono hw hpoint
    _ ≤ _ := by
      rw [expect_add,expect_add,expect_smul,expect_add,expect_const hw₁,hAvg e,hAvg v]
      change T.average e+expect w err+(5*K*δ/6)*(V+V) ≤ _
      linarith only [hErr]

/-- The squared-distance potential based at a fixed hull point. -/
def potential (D : ℝ) (o x : X) : ℝ := 2*D^2-dist x o^2

private theorem potential_bounds {D : ℝ} {o x : X} (h : dist x o ≤ D) :
    D^2 ≤ potential D o x ∧ potential D o x ≤ 2*D^2 := by
  have hs := pow_le_pow_left₀ (dist_nonneg (x := x) (y := o)) h 2
  unfold potential
  constructor <;> linarith only [hs,sq_nonneg (dist x o)]

private theorem active_step {g : Interpolation X} {K D : ℝ} {S : Set X} {p o : X} {k : ℕ}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) (hlog : FiniteLogComparison g E)
    (hK : 0 ≤ K) (hD : 0 < D) (hk : 1 ≤ k) (hlarge : (constant K D)^2 < (k:ℝ)+1)
    (ho : o ∈ hull g.interp S) (hp : p ∈ hull g.interp S)
    (hdiam : ∀ x ∈ hull g.interp S, ∀ z ∈ hull g.interp S, dist x z ≤ D)
    (ih : ∀ x ∈ hull g.interp S, ∃ y ∈ stage g.interp S (schedule k),
      dist x y ≤ coefficient K D k * potential D o x) :
    ∃ y ∈ stage g.interp S (schedule (k+1)),
      dist p y ≤ coefficient K D ((k:ℝ)+1) * potential D o p := by
  classical
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hb : 0 ≤ coefficient K D k := (coefficient_pos hK hD (zero_lt_one.trans_le hkR)).le
  let δ := radius D k
  have hδ : 0 < δ := radius_pos hD (zero_lt_one.trans_le hkR)
  have hW := potential_bounds (hdiam p hp o ho)
  by_cases hnear : ∃ y ∈ stage g.interp S (schedule (k+1)), dist p y ≤ δ
  · obtain ⟨y,hy,hd⟩ := hnear
    exact ⟨y,hy,hd.trans (near_bound hK hD hkR hW.1)⟩
  push_neg at hnear
  obtain ⟨T,hroot,hT,hSphere,hHull⟩ := exists_clipped_of_mem_hull g hp hδ.le
  let V := T.average (fun x => dist x p^2)
  let mass := S.indicator (fun _ => (1:ℝ))
  let massAvg := T.average mass
  let W := potential D o
  let a := K*δ^2/3
  have hV₀ : 0 ≤ V := by
    rw [← average_const T 0]
    exact average_mono_on_leaves hHull (fun x _ => sq_nonneg (dist x p))
  have hV₁ : V ≤ δ^2 := by
    rw [← average_const T (δ^2)]
    exact average_mono_on_leaves (leavesIn_of_nodesIn hT)
      (fun x hx => pow_le_pow_left₀ (dist_nonneg (x := x) (y := p)) hx 2)
  have hMass : 0 ≤ massAvg := by
    rw [← average_const T 0]
    exact average_mono_on_leaves hHull (fun x _ => by
      dsimp only [mass]; by_cases hx : x ∈ S <;> simp [hx])
  have hMoment : (1-massAvg)*δ^2 ≤ V := sphere_leaf_second_moment hSphere
  have hPot : T.average W ≤ W p-V/(1+a) := by
    have hlow := average_dist_sq_lower hc T o
    rw [hroot] at hlow
    have hupper := average_dist_sq_upper hc hT
    rw [hroot,dist_self,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] at hupper
    change V ≤ (1+a)*T.cost g at hupper
    have h : V/(1+a) ≤ T.cost g := (div_le_iff₀ (show 0 < 1+a by dsimp [a]; positivity)).2
      (by rw [mul_comm]; exact hupper)
    change T.average (fun x => 2*D^2-dist x o^2) ≤ 2*D^2-dist p o^2-V/(1+a)
    rw [show (fun x => 2*D^2-dist x o^2) = (fun x => 2*D^2+(-1)*dist x o^2) by
          funext x; ring,average_add,average_const,average_mul]
    linarith only [hlow,h]
  let f (x : X) := if x ∈ S then x else if hx : x ∈ hull g.interp S then
    Classical.choose (ih x hx) else x
  have hgen {x : X} (hx : x ∈ S) : x ∈ stage g.interp S (schedule k) :=
    stage_mono g.interp S (Nat.zero_le _) hx
  have hreplace {x : X} (hx : x ∈ hull g.interp S) : f x ∈ stage g.interp S (schedule k) := by
    by_cases hS : x ∈ S
    · simpa [f,hS] using hgen hS
    · simpa [f,hS,hx] using (Classical.choose_spec (ih x hx)).1
  have hErr : T.average (fun x => dist x (f x)) ≤
      coefficient K D k*(W p-V/(1+a)-massAvg*D^2) := by
    have h₁ : T.average (fun x => dist x (f x)) ≤
        T.average (fun x => coefficient K D k*(W x-mass x*D^2)) := by
      apply average_mono_on_leaves hHull
      intro x hx
      by_cases hS : x ∈ S
      · have h := mul_nonneg hb (sub_nonneg.mpr (potential_bounds (hdiam x hx o ho)).1)
        simpa [f,hS,mass] using h
      · simpa [f,hS,hx,mass] using (Classical.choose_spec (ih x hx)).2
    have he : T.average (fun x => coefficient K D k*(W x-mass x*D^2)) =
        coefficient K D k*(T.average W-massAvg*D^2) := by
      simp only [sub_eq_add_neg,show ∀ x, -(mass x*D^2) = (-D^2)*mass x by intro; ring,
        average_mul,average_add,massAvg]
      ring
    rw [he] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hPot _) hb)
  let d := Nat.clog 2 (k^2)
  let y := fun s : Draw T.LeafIndex d => ((drawTree T.leafLabel d s).replace f).value g
  have hy (s : Draw T.LeafIndex d) : y s ∈ stage g.interp S (schedule (k+1)) :=
    replacement_mem_stage g T.leafLabel f (fun i => hreplace (leafLabel_mem hHull i)) d s
  have hfar (s : Draw T.LeafIndex d) : δ ≤ dist (y s) p := by
    rw [dist_comm]
    exact (hnear _ (hy s)).le
  have hmean : expect (drawWeight T.leafWeight d) (fun s => dist (y s) p) ≤
      T.average (fun x => dist x (f x))+Real.sqrt (V/(2:ℝ)^d)+(5*K/3)*δ*V := by
    have hf' : ∀ s, δ ≤ dist (y s) (T.value g) := by simpa only [hroot] using hfar
    have hT' : T.NodesIn g (closedBall (T.value g) δ) := by simpa only [hroot] using hT
    simpa only [hroot] using sampling_expectation_bound hc hs hlog hK hδ T d f hT' hf'
  have hsample : Real.sqrt (V/(2:ℝ)^d) ≤ δ/k := by
    have hN : (k:ℝ)^2 ≤ (2:ℝ)^d := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (k^2)
    have hk' : (0:ℝ) < k := zero_lt_one.trans_le hkR
    refine Real.sqrt_le_iff.2 ⟨div_nonneg hδ.le hk'.le,?_⟩
    rw [div_pow]
    exact (div_le_div_of_nonneg_right hV₁ (by positivity)).trans
      (div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) hN)
  obtain ⟨s,hs'⟩ := exists_le_expect (drawWeight_nonneg T.leafWeight_nonneg d)
    (drawWeight_total T.leafWeight_total d) (f := fun s => dist (y s) p)
  refine ⟨y s,hy s,?_⟩
  rw [dist_comm p (y s)]
  refine hs'.trans (hmean.trans (le_trans ?_ (step_bound hK hD hkR hlarge hV₀ hMass hW.1 hW.2 hMoment)))
  change _ ≤ coefficient K D k*(W p-V/(1+a)-massAvg*D^2)+(5*K/3)*δ*V+δ/k
  linarith only [hErr,hsample]

/-- Every ordinary hull point has the stated approximation at the scheduled
depth. The local geometric comparison and finite logarithms are inputs. -/
theorem depth_approximation {g : Interpolation X} {K D : ℝ} {S : Set X} {o : X}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) (hlog : FiniteLogComparison g E)
    (hK : 0 ≤ K) (hD : 0 < D) (hS : S.Nonempty) (ho : o ∈ hull g.interp S)
    (hdiam : ∀ x ∈ hull g.interp S, ∀ z ∈ hull g.interp S, dist x z ≤ D) :
    ∀ k : ℕ, 1 ≤ k → ∀ p ∈ hull g.interp S, ∃ y ∈ stage g.interp S (schedule k),
      dist p y ≤ coefficient K D k * potential D o p := by
  obtain ⟨z,hz⟩ := hS
  have hzH : z ∈ hull g.interp S := mem_iUnion.2 ⟨0,hz⟩
  have hbase (n : ℕ) (hn : 1 ≤ n) (hsmall : (n:ℝ) ≤ (constant K D)^2) (p : X)
      (hp : p ∈ hull g.interp S) :
      ∃ y ∈ stage g.interp S (schedule n), dist p y ≤ coefficient K D n * potential D o p := by
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨z,stage_mono g.interp S (Nat.zero_le _) hz,
      (hdiam p hp z hzH).trans (base_bound hK hD (zero_lt_one.trans_le hn') hsmall
        (potential_bounds (hdiam p hp o ho)).1)⟩
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro hk p hp
    by_cases hsmall : ((k+1:ℕ):ℝ) ≤ (constant K D)^2
    · exact hbase _ hk hsmall p hp
    have hk' : 1 ≤ k := by
      by_contra! h
      have hz' : k = 0 := by omega
      subst k
      apply hsmall
      rw [Nat.zero_add,Nat.cast_one]
      exact one_le_pow₀ ((by norm_num : (1:ℝ) ≤ 16).trans (constant_ge hK))
    push_neg at hsmall
    rw [Nat.cast_add,Nat.cast_one] at hsmall ⊢
    exact active_step hc hs hlog hK hD hk' hsmall ho hp hdiam (ih hk')

/-- The finite-stage estimate extends to the closed hull by continuity of
distance to the stage. -/
theorem hausdorff_depth_bound {g : Interpolation X} {K D : ℝ} {S : Set X} {o : X}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) (hlog : FiniteLogComparison g E)
    (hK : 0 ≤ K) (hD : 0 < D) (hS : S.Nonempty) (ho : o ∈ hull g.interp S)
    (hdiam : ∀ x ∈ hull g.interp S, ∀ z ∈ hull g.interp S, dist x z ≤ D)
    {k : ℕ} (hk : 1 ≤ k) :
    hausdorffDist (stage g.interp S (schedule k)) (closure (hull g.interp S)) ≤
      min D (2*constant K D*D/Real.sqrt k) := by
  let H := hull g.interp S
  let M := stage g.interp S (schedule k)
  let R := min D (2*constant K D*D/Real.sqrt k)
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hB : 0 ≤ constant K D := (by norm_num : (0:ℝ) ≤ 16).trans (constant_ge hK)
  have hR : 0 ≤ R := le_min hD.le (by positivity)
  have hsub : M ⊆ H := fun _ hx => mem_iUnion.2 ⟨schedule k,hx⟩
  have hclosed : IsClosed {p | infDist p M ≤ R} :=
    isClosed_le (continuous_infDist_pt M) continuous_const
  refine hausdorffDist_le_of_infDist hR (fun x hx => ?_) (fun x hx => ?_)
  · have h := infDist_le_dist_of_mem (x := x) (subset_closure (hsub hx))
    rw [dist_self] at h
    exact h.trans hR
  · refine closure_minimal (s := H) (t := {p | infDist p M ≤ R}) (fun p hp => ?_) hclosed hx
    obtain ⟨y,hy,he⟩ := depth_approximation hc hs hlog hK hD hS ho hdiam k hk p hp
    have hW := (potential_bounds (hdiam p hp o ho)).2
    have hCoef := (coefficient_pos hK hD (zero_lt_one.trans_le hkR)).le
    have hsimp : coefficient K D k*(2*D^2) = 2*constant K D*D/Real.sqrt k := by
      unfold coefficient
      field_simp [hD.ne']; ring
    change infDist p M ≤ min D _
    rw [← hsimp]
    exact (infDist_le_dist_of_mem hy).trans
      (le_min (hdiam p hp y (hsub hy)) (he.trans (mul_le_mul_of_nonneg_left hW hCoef)))

end

end KKM.InterpolationTreeClipping.Depth

#print axioms KKM.InterpolationTreeClipping.Depth.sampling_expectation_bound

#print axioms KKM.InterpolationTreeClipping.Depth.depth_approximation

#print axioms KKM.InterpolationTreeClipping.Depth.hausdorff_depth_bound
