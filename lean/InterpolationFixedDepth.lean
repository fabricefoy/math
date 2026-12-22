import InterpolationFourthMoment
import InterpolationExactGrouping
import InterpolationTreeRegrouping

/-! Realize exact grouping by midpoint blocks of fixed depth. -/

open Set Metric
open scoped unitInterval BigOperators InnerProductSpace

namespace KKM.InterpolationTreeClipping

open Tree FiniteSampling HullStageDescent

noncomputable section

variable {X : Type*}

private def blockSplit (L : ℕ) : Fin (2^L) ⊕ Fin (2^L) ≃ Fin (2^(L+1)) :=
  finSumFinEquiv.trans (finCongr (by rw [pow_succ,Nat.mul_two]))

/-- Order the two consecutive halves at each midpoint split. -/
def balancedBlock : (L : ℕ) → Block X (2^L) → Tree X
  | 0, a => .leaf (a 0)
  | L+1, a => .join half (balancedBlock L (a ∘ blockSplit L ∘ Sum.inl))
                         (balancedBlock L (a ∘ blockSplit L ∘ Sum.inr))

private theorem blockMean_split {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : X → E) (L : ℕ) (a : Block X (2^(L+1))) :
    blockMean f a = (1/2:ℝ) • blockMean f (a ∘ blockSplit L ∘ Sum.inl)+
      (1/2:ℝ) • blockMean f (a ∘ blockSplit L ∘ Sum.inr) := by
  unfold blockMean
  rw [← Equiv.sum_comp (blockSplit L) (fun i => f (a i)),Fintype.sum_sum_type,smul_add]
  simp only [Function.comp_apply,smul_smul]
  have hs : ((2^(L+1):ℕ):ℝ)⁻¹ = (1/2:ℝ)*((2^L:ℕ):ℝ)⁻¹ := by
    push_cast
    rw [pow_succ]
    field_simp
    ring
  rw [hs]

theorem balancedBlock_average (f : X → ℝ) (L : ℕ) (a : Block X (2^L)) :
    (balancedBlock L a).average f = blockMean f a := by
  induction L with
  | zero => simp [balancedBlock,blockMean,average,Fin.sum_univ_one]
  | succ L ih =>
    change (1-(1/2:ℝ))*(balancedBlock L (a ∘ blockSplit L ∘ Sum.inl)).average f+
      (1/2:ℝ)*(balancedBlock L (a ∘ blockSplit L ∘ Sum.inr)).average f = _
    rw [ih,ih,blockMean_split]
    simp only [smul_eq_mul]
    ring

private theorem balancedBlock_vectorAverage {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : X → E) (L : ℕ) (a : Block X (2^L)) :
    (balancedBlock L a).vectorAverage f = blockMean f a := by
  induction L with
  | zero => simp [balancedBlock,blockMean,vectorAverage,Fin.sum_univ_one]
  | succ L ih =>
    change (1-(1/2:ℝ)) • (balancedBlock L (a ∘ blockSplit L ∘ Sum.inl)).vectorAverage f+
      (1/2:ℝ) • (balancedBlock L (a ∘ blockSplit L ∘ Sum.inr)).vectorAverage f = _
    rw [ih,ih,blockMean_split,show (1-(1/2:ℝ)) = 1/2 by norm_num]

private theorem balancedBlock_leaves {A : Set X} (L : ℕ) (a : Block X (2^L))
    (ha : ∀ i, a i ∈ A) : (balancedBlock L a).LeavesIn A := by
  induction L with
  | zero => exact ha 0
  | succ L ih => exact ⟨ih _ (fun i => ha _),ih _ (fun i => ha _)⟩

private theorem balancedBlock_stage [MetricSpace X] (g : Interpolation X) {S : Set X}
    (m L : ℕ) (a : Block X (2^L)) (ha : ∀ i, a i ∈ stage g.interp S m) :
    (balancedBlock L a).value g ∈ stage g.interp S (m+L) := by
  induction L with
  | zero => exact ha 0
  | succ L ih => exact Or.inr ⟨_,ih _ (fun i => ha _),_,ih _ (fun i => ha _),half,rfl⟩

/-- Substitute trees for the labels of a tree of blocks. -/
def expand {A : Type*} (P : Tree A) (F : A → Tree X) : Tree X :=
  match P with
  | .leaf a => F a
  | .join t l r => .join t (expand l F) (expand r F)

private theorem expand_average {A : Type*} (P : Tree A) (F : A → Tree X) (f : X → ℝ) :
    (expand P F).average f = P.average (fun a => (F a).average f) := by
  induction P with
  | leaf _ => rfl
  | join t l r il ir => simp only [expand,average,il,ir]

private theorem expand_roots_value {A : Type*} [MetricSpace X]
    (g : Interpolation X) (P : Tree A) (F : A → Tree X) :
    (expand P (fun a => .leaf ((F a).value g))).value g = (expand P F).value g := by
  induction P with
  | leaf _ => rfl
  | join t l r il ir => simp only [expand,value,il,ir]

private theorem expand_leaves {A : Type*} {P : Tree A} {S : Set A} (hP : P.LeavesIn S)
    {F : A → Tree X} {C : Set X} (hF : ∀ a ∈ S, (F a).LeavesIn C) :
    (expand P F).LeavesIn C := by
  induction P with
  | leaf a => exact hF a hP
  | join t l r il ir => exact ⟨il hP.1,ir hP.2⟩

variable [MetricSpace X]

private theorem root_distance_sq_le_log_sq {g : Interpolation X} {K R : ℝ}
    (hc : SquareComparison g K) (hK : 0 ≤ K) (hR : 0 ≤ R)
    {q x y : X} (hx : dist x q ≤ R) (hy : dist y q ≤ R)
    {log : X → LogHilbert} (hnx : ‖log x‖ = dist x q) (hny : ‖log y‖ = dist y q)
    (hfirst : FirstVariation g q x log y) :
    dist x y^2 ≤ ‖log x-log y‖^2+(4*K/3)*R^4 := by
  have h := (directionalError_bounds_of_le hc hR hx (by rwa [dist_comm]) hfirst).2
  have hr := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hy 2)
    (show 0 ≤ 4*(K*R^2/3) by positivity)
  rw [norm_sub_sq_real,hnx,hny]
  unfold directionalError at h
  rw [dist_comm q y] at h
  linarith only [h,hr]

/-- Logarithms at the root of a tree have mean of norm at most √K R². -/
theorem mean_log_norm_le {g : Interpolation X} {K R : ℝ}
    (hc : SquareComparison g K) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (T : Tree X) {log : X → LogHilbert} {A : Set X}
    (hT : T.NodesIn g (closedBall (T.value g) R ∩ A))
    (hnorm : ∀ x ∈ A, ‖log x‖ = dist x (T.value g))
    (hfirst : ∀ x ∈ A, ∀ y ∈ A, FirstVariation g (T.value g) x log y) :
    ‖T.vectorAverage log‖ ≤ Real.sqrt K*R^2 := by
  let q := T.value g
  let V := T.average (fun x => dist x q^2)
  let μ := T.vectorAverage log
  let cost := T.cost g
  have hLeaves := leavesIn_of_nodesIn hT
  have hV : V ≤ R^2 := by
    change T.average (fun x => dist x q^2) ≤ R^2
    rw [← average_const T (R^2)]
    exact average_mono_on_leaves hLeaves (fun x hx => pow_le_pow_left₀ dist_nonneg hx.1 2)
  have hV₁ : cost ≤ V := by simpa [q,V,cost] using T.average_dist_sq_lower hc q
  have hV₂ : V ≤ (1+K*R^2/3)*cost := by
    have h := average_dist_sq_upper hc (nodesIn_mono hT inter_subset_left)
    simpa [q,V,cost] using h
  have hpair : 2*cost ≤ T.average (fun x => T.average (fun y => dist x y^2)) := by
    have h := average_mono_on_leaves hLeaves
      (f := fun x => cost+dist x q^2) (g := fun x => T.average (fun y => dist x y^2)) (by
        intro x _
        have h := T.average_dist_sq_lower hc x
        simp_rw [dist_comm x]
        change cost ≤ _ - dist q x^2 at h
        linarith only [h])
    rw [average_add,average_const] at h
    change cost+V ≤ _ at h
    linarith only [h,hV₁]
  have hcompare :
      T.average (fun x => T.average (fun y => dist x y^2)) ≤
        T.average (fun x => T.average (fun y => ‖log x-log y‖^2))+(4*K/3)*R^4 := by
    have h := average_mono_on_leaves hLeaves (f := fun x => T.average (fun y => dist x y^2))
      (g := fun x => T.average (fun y => ‖log x-log y‖^2)+(4*K/3)*R^4) (by
        intro x hx
        have h := average_mono_on_leaves hLeaves (f := fun y => dist x y^2)
          (g := fun y => ‖log x-log y‖^2+(4*K/3)*R^4) (fun y hy =>
            root_distance_sq_le_log_sq hc hK hR hx.1 hy.1 (hnorm _ hx.2)
              (hnorm _ hy.2) (hfirst _ hx.2 _ hy.2))
        rwa [average_add,average_const] at h)
    rwa [average_add,average_const] at h
  have hnormAvg : T.average (fun x => ‖log x‖^2) = V := by
    apply le_antisymm
    · exact average_mono_on_leaves hLeaves (fun x hx => by rw [hnorm _ hx.2])
    · exact average_mono_on_leaves hLeaves (fun x hx => by rw [hnorm _ hx.2])
  have happly (x : X) :
      T.average (fun y => ‖log x-log y‖^2) = ‖log x‖^2-(2:ℝ)*⟪log x,μ⟫_ℝ+V := by
    simp_rw [norm_sub_sq_real]
    rw [average_add,average_sub,average_const,average_mul,hnormAvg,inner_vectorAverage]
  have hvar : T.average (fun x => T.average (fun y => ‖log x-log y‖^2)) =
      2*V-2*‖μ‖^2 := by
    simp only [happly,average_add,average_sub,average_const,average_mul,hnormAvg]
    simp_rw [real_inner_comm (μ)]
    rw [← inner_vectorAverage,real_inner_self_eq_norm_sq]
    ring
  rw [hvar] at hcompare
  have hcost := mul_le_mul_of_nonneg_left (hV₁.trans hV) (show 0 ≤ K*R^2/3 by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  change ‖μ‖^2 ≤ _
  rw [mul_pow,Real.sq_sqrt hK]
  linarith only [hcost,hV₂,hpair,hcompare]

/-- Under explicit radius and block-size bounds, preserve the law exactly
while putting each new leaf in stage m+L and within δ/2 of the new root.
The expanded outer tree has the same root and the original leaf law. -/
theorem fixed_depth_regrouping_blocks {g : Interpolation X} {K R δ : ℝ}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) (hK : 0 ≤ K)
    (hR : 0 ≤ R) (hδ : 0 < δ)
    (T : Tree X) (S : Set X) (m L : ℕ)
    (hT : T.LeavesIn (closedBall (T.value g) R ∩ stage g.interp S m))
    (hsize : 2*R/Real.sqrt ((2^L:ℕ):ℝ)+Real.sqrt K*R^2 ≤ δ/8)
    (hcurv : (5*K/6)*R^4 ≤ δ^2/64) :
    ∃ P : Tree (Block T.LeafIndex (2^L)),
      let F := fun a : Block T.LeafIndex (2^L) => balancedBlock L (T.leafLabel ∘ a)
      let U := expand P (fun a => .leaf ((F a).value g))
      let V := expand P F
      U.LeavesIn (stage g.interp S (m+L) ∩ closedBall (U.value g) (δ/2)) ∧
      dist (U.value g) (T.value g) ≤ δ/4 ∧
      U.value g = V.value g ∧ SameLeafLaw T V := by
  classical
  let q := T.value g
  let F := fun a : Block T.LeafIndex (2^L) => balancedBlock L (T.leafLabel ∘ a)
  have hTB := nodes_of_leaves_ball g (leaves_mono hT inter_subset_left)
  have hFB (a) : (F a).NodesIn g (closedBall q R) :=
    nodes_of_leaves_ball g (balancedBlock_leaves L _ (fun i => (leafLabel_mem hT (a i)).1))
  have hFS (a) : (F a).value g ∈ stage g.interp S (m+L) :=
    balancedBlock_stage g m L _ (fun i => (leafLabel_mem hT (a i)).2)
  obtain ⟨A,hA,hAT⟩ := finite_nodes g T
  have hfinite (a : Block T.LeafIndex (2^L)) : ∃ C : Set X, C.Finite ∧ (F a).NodesIn g C :=
    finite_nodes g (F a)
  choose C hC hCF using hfinite
  let Z := A ∪ ⋃ a, C a
  have hZ : Z.Finite := hA.union (Set.finite_iUnion hC)
  have hTZ : T.NodesIn g Z := nodesIn_mono hAT subset_union_left
  have hFZ (a) : (F a).NodesIn g Z :=
    nodesIn_mono (hCF a) ((subset_iUnion C a).trans subset_union_right)
  obtain ⟨log,hnorm,_,hfirst⟩ := finiteLogComparison_of_squareComparison hc hs hK q Z hZ
  have hμ := mean_log_norm_le hc hK hR T (nodesIn_inter hTB hTZ) hnorm hfirst
  have hleaf (i : T.LeafIndex) : ‖log (T.leafLabel i)‖ ≤ R :=
    (hnorm _ (leafLabel_mem (leavesIn_of_nodesIn hTZ) i)).trans_le (leafLabel_mem hT i).1
  obtain ⟨w,hw,hlaw,hgroup⟩ := exact_grouping_leafLaw T (N := 2^L) (by positivity) log hR hleaf
  have hblock (a) (ha : 0 < w a) : dist ((F a).value g) q ≤ δ/4 := by
    let x := (F a).value g
    let d := dist x q
    let μ := (F a).vectorAverage log
    have hμ₁ : ‖μ-T.vectorAverage log‖ ≤ 2*R/Real.sqrt ((2^L:ℕ):ℝ) := by
      dsimp only [μ,F]
      rw [balancedBlock_vectorAverage]
      exact hgroup a ha
    have hμ₂ : ‖μ‖ ≤ δ/8 := by
      have hh := norm_add_le (μ-T.vectorAverage log) (T.vectorAverage log)
      rw [sub_add_cancel] at hh
      exact (hh.trans (add_le_add hμ₁ hμ)).trans hsize
    have hxR : d ≤ R := value_mem_of_nodesIn (hFB a)
    have hxZ : x ∈ Z := value_mem_of_nodesIn (hFZ a)
    have hnormx : ‖log x‖ = d := hnorm x hxZ
    have hnodes := nodesIn_mono (nodesIn_inter (hFB a) (hFZ a))
      (B := {y | y ∈ closedBall q R ∧ FirstVariation g q x log y})
      (fun y hy => ⟨hy.1,hfirst x hxZ y hy.2⟩)
    have hh := tree_directional_inner_bound hc hK hR hxR hnodes
    have hV : (F a).average (fun y => dist y q^2) ≤ R^2 := by
      rw [← average_const (F a) (R^2)]
      exact average_mono_on_leaves (leavesIn_of_nodesIn (hFB a))
        (fun y hy => pow_le_pow_left₀ dist_nonneg hy 2)
    have herr : |⟪log x, μ-log x⟫_ℝ| ≤ (5*K/6)*R^4 := hh.trans ((mul_le_mul_of_nonneg_left hV
      (show 0 ≤ 5*K*R^2/6 by positivity)).trans_eq (by ring))
    have hlo := (abs_le.mp herr).1
    change -_ ≤ ⟪log x,μ-log x⟫_ℝ at hlo
    rw [inner_sub_right,real_inner_self_eq_norm_sq,hnormx] at hlo
    have hi := real_inner_le_norm (log x) μ
    rw [hnormx] at hi
    have hd₀ : 0 ≤ d := dist_nonneg
    have hi' := hi.trans (mul_le_mul_of_nonneg_left hμ₂ hd₀)
    have hsq : d^2 ≤ d*(δ/8)+δ^2/64 := by linarith only [hlo,hi',hcurv]
    by_contra! hgt
    have hm := mul_pos (sub_pos.mpr hgt) (show 0 < d+δ/8 by positivity)
    nlinarith only [hsq,hm,sq_pos_of_pos hδ]
  let support := Finset.univ.filter (fun a => 0 < w a)
  have hsum (f : Block T.LeafIndex (2^L) → ℝ) :
      ∑ a ∈ support, w a*f a = expect w f := by
    unfold expect
    simp only [smul_eq_mul]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a ha hnot
    have hz : w a = 0 := le_antisymm
      (le_of_not_gt (fun hpos => hnot (Finset.mem_filter.2 ⟨ha,hpos⟩))) (hw.1 a)
    simp only [hz,zero_mul]
  have htotal : ∑ a ∈ support, w a = 1 := by
    simpa only [mul_one,expect,smul_eq_mul,hw.2] using hsum (fun _ => 1)
  obtain ⟨P,hP,hPA⟩ := tree_of_weights id support w (fun a _ => hw.1 a) htotal
  let U := expand P (fun a => .leaf ((F a).value g))
  let V := expand P F
  have hPos (a) (ha : a ∈ id '' (support : Set (Block T.LeafIndex (2^L)))) : 0 < w a := by
    obtain ⟨a',ha',rfl⟩ := ha
    exact (Finset.mem_filter.1 ha').2
  have hUB : U.LeavesIn (closedBall q (δ/4)) :=
    expand_leaves hP (fun a ha => hblock a (hPos a ha))
  have hroot : dist (U.value g) q ≤ δ/4 :=
    value_mem_of_nodesIn (nodes_of_leaves_ball g hUB)
  refine ⟨P,?_,hroot,expand_roots_value g P F,?_⟩
  · apply expand_leaves hP
    intro a ha
    refine ⟨hFS a,?_⟩
    change dist ((F a).value g) (U.value g) ≤ δ/2
    have hh := dist_triangle ((F a).value g) q (U.value g)
    rw [dist_comm q (U.value g)] at hh
    linarith only [hh,hblock a (hPos a ha),hroot]
  · intro f
    symm
    change (expand P F).average f = _
    rw [expand_average,hPA]
    simp only [id_eq,F,balancedBlock_average]
    exact (hsum _).trans (hlaw f)

/-- Forget the balanced blocks and keep the two regrouped trees. -/
theorem fixed_depth_regrouping {g : Interpolation X} {K R δ : ℝ}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) (hK : 0 ≤ K)
    (hR : 0 ≤ R) (hδ : 0 < δ)
    (T : Tree X) (S : Set X) (m L : ℕ)
    (hT : T.LeavesIn (closedBall (T.value g) R ∩ stage g.interp S m))
    (hsize : 2*R/Real.sqrt ((2^L:ℕ):ℝ)+Real.sqrt K*R^2 ≤ δ/8)
    (hcurv : (5*K/6)*R^4 ≤ δ^2/64) :
    ∃ U V : Tree X,
      U.LeavesIn (stage g.interp S (m+L) ∩ closedBall (U.value g) (δ/2)) ∧
      dist (U.value g) (T.value g) ≤ δ/4 ∧
      U.value g = V.value g ∧ SameLeafLaw T V := by
  obtain ⟨P, hP⟩ := fixed_depth_regrouping_blocks hc hs hK hR hδ T S m L hT hsize hcurv
  exact ⟨_, _, hP⟩

/-- With radii proportional to k⁻¹ᐟ², one block depth works for every
sufficiently large k and every input tree. -/
theorem fixed_depth_regrouping_uniform_blocks {K B : ℝ}
    (hK : 0 ≤ K) (hB : 0 ≤ B) :
    ∃ (L : ℕ) (k₀ : ℝ), 1 ≤ k₀ ∧
      ∀ {Y : Type*} [MetricSpace Y] {g : Interpolation Y},
        SquareComparison g K → EndpointSpeed g →
      ∀ k ≥ k₀, ∀ (T : Tree Y) (S : Set Y) (m : ℕ),
        T.LeavesIn (closedBall (T.value g) ((4+2*B)/Real.sqrt k) ∩ stage g.interp S m) →
        ∃ P : Tree (Block T.LeafIndex (2^L)),
          let F := fun a : Block T.LeafIndex (2^L) => balancedBlock L (T.leafLabel ∘ a)
          let U := expand P (fun a => .leaf ((F a).value g))
          let V := expand P F
          U.LeavesIn (stage g.interp S (m+L) ∩ closedBall (U.value g) (2/Real.sqrt k)) ∧
          dist (U.value g) (T.value g) ≤ 1/Real.sqrt k ∧
          U.value g = V.value g ∧ SameLeafLaw T V := by
  let A := 4+2*B
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((8*A)^2)
  let L := Nat.clog 2 n
  have hpow : (n : ℝ) ≤ ((2^L:ℕ):ℝ) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  have hL := Real.le_sqrt_of_sq_le (hn.le.trans hpow)
  let k₀ := max 1 ((4*Real.sqrt K*A^2)^2)
  refine ⟨L,k₀,le_max_left _ _,?_⟩
  intro Y _ g hc hs k hk T S m hT
  have hkpos : 0 < k := zero_lt_one.trans_le ((le_max_left _ _).trans hk)
  have hsqrt : 0 < Real.sqrt k := Real.sqrt_pos.2 hkpos
  let R := A/Real.sqrt k
  let δ := 4/Real.sqrt k
  have hR : 0 ≤ R := div_nonneg hA hsqrt.le
  have hδ : 0 < δ := div_pos (by norm_num) hsqrt
  have hk' : 4*Real.sqrt K*A^2 ≤ Real.sqrt k :=
    Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hk)
  have hsample : 2*R/Real.sqrt ((2^L:ℕ):ℝ) ≤ δ/16 := by
    rw [div_le_iff₀ (by positivity : 0 < Real.sqrt ((2^L:ℕ):ℝ))]
    have h := mul_le_mul_of_nonneg_left hL (div_nonneg (by norm_num : (0:ℝ) ≤ 1/4) hsqrt.le)
    dsimp only [R,δ]
    convert h using 1 <;> ring
  have hcurvature : Real.sqrt K*R^2 ≤ δ/16 := by
    have h := (div_le_div_iff_of_pos_right (show 0 < 4*(Real.sqrt k)^2 by positivity)).2 hk'
    dsimp only [R,δ]
    convert h using 1 <;> field_simp <;> nlinarith only [Real.sq_sqrt hkpos.le]
  have hsquared := pow_le_pow_left₀ (show 0 ≤ Real.sqrt K*R^2 by positivity) hcurvature 2
  rw [mul_pow, Real.sq_sqrt hK, ← pow_mul] at hsquared
  norm_num at hsquared
  have hcurv : (5*K/6)*R^4 ≤ δ^2/64 := by
    nlinarith only [hsquared, sq_nonneg δ]
  have hsize : 2*R/Real.sqrt ((2^L:ℕ):ℝ)+Real.sqrt K*R^2 ≤ δ/8 := by
    linarith only [hsample,hcurvature]
  obtain ⟨P, hP⟩ := fixed_depth_regrouping_blocks hc hs hK hR hδ T S m L hT hsize hcurv
  have hhalf : δ/2 = 2/Real.sqrt k := by dsimp [δ]; ring
  have hquarter : δ/4 = 1/Real.sqrt k := by dsimp [δ]; ring
  exact ⟨P, by simpa only [hhalf, hquarter] using hP⟩

/-- The uniform regrouping estimate with the block data forgotten. -/
theorem fixed_depth_regrouping_uniform {K B : ℝ}
    (hK : 0 ≤ K) (hB : 0 ≤ B) :
    ∃ (L : ℕ) (k₀ : ℝ), 1 ≤ k₀ ∧
      ∀ {Y : Type*} [MetricSpace Y] {g : Interpolation Y},
        SquareComparison g K → EndpointSpeed g →
      ∀ k ≥ k₀, ∀ (T : Tree Y) (S : Set Y) (m : ℕ),
        T.LeavesIn (closedBall (T.value g) ((4+2*B)/Real.sqrt k) ∩ stage g.interp S m) →
        ∃ U V : Tree Y,
          U.LeavesIn (stage g.interp S (m+L) ∩ closedBall (U.value g) (2/Real.sqrt k)) ∧
          dist (U.value g) (T.value g) ≤ 1/Real.sqrt k ∧
          U.value g = V.value g ∧ SameLeafLaw T V := by
  obtain ⟨L, k₀, hk₀, h⟩ := fixed_depth_regrouping_uniform_blocks hK hB
  refine ⟨L, k₀, hk₀, fun hc hs k hk T S m hT => ?_⟩
  obtain ⟨P, hP⟩ := h hc hs k hk T S m hT
  exact ⟨_, _, hP⟩

/-- Specialise the uniform choice of block depth and starting index to one space. -/
theorem fixed_depth_regrouping_at_scale {g : Interpolation X} {K B : ℝ}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) (hK : 0 ≤ K) (hB : 0 ≤ B) :
    ∃ (L : ℕ) (k₀ : ℝ), 1 ≤ k₀ ∧
      ∀ k ≥ k₀, ∀ (T : Tree X) (S : Set X) (m : ℕ),
        T.LeavesIn (closedBall (T.value g) ((4+2*B)/Real.sqrt k) ∩ stage g.interp S m) →
        ∃ U V : Tree X,
          U.LeavesIn (stage g.interp S (m+L) ∩ closedBall (U.value g) (2/Real.sqrt k)) ∧
          dist (U.value g) (T.value g) ≤ 1/Real.sqrt k ∧
          U.value g = V.value g ∧ SameLeafLaw T V := by
  obtain ⟨L, k₀, hk₀, h⟩ := fixed_depth_regrouping_uniform hK hB
  exact ⟨L, k₀, hk₀, h hc hs⟩

end
end KKM.InterpolationTreeClipping

#print axioms KKM.InterpolationTreeClipping.mean_log_norm_le
#print axioms KKM.InterpolationTreeClipping.fixed_depth_regrouping

#print axioms KKM.InterpolationTreeClipping.fixed_depth_regrouping_at_scale
#print axioms KKM.InterpolationTreeClipping.fixed_depth_regrouping_uniform_blocks
