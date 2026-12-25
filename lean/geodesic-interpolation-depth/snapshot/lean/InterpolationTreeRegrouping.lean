import InterpolationTreeSampling

/-! The fourth-moment estimate for changing a tree while preserving its leaf law. -/

open Set
open scoped BigOperators unitInterval

namespace KKM.InterpolationTreeClipping

namespace Tree

variable {X : Type*}

/-- Equal weighted expectations for every test. Leaf occurrences with the same
label contribute additively, and the tree shapes may differ. -/
def SameLeafLaw (T U : Tree X) : Prop := ∀ f : X → ℝ, T.average f = U.average f

/-- Total mass assigned to a label. -/
noncomputable def leafMass (T : Tree X) (x : X) : ℝ :=
  T.average (({x} : Set X).indicator (fun _ => 1))

private theorem average_eq_sum_leafMass (T : Tree X) (f : X → ℝ) (s : Finset X)
    (hs : ∀ i : T.LeafIndex, T.leafLabel i ∈ s) :
    T.average f = ∑ x ∈ s, T.leafMass x * f x := by
  classical
  simp only [leafMass,← leaf_expect_scalar,FiniteSampling.expect,smul_eq_mul,
    Function.comp_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (T.leafLabel i)]
  · simp
  · intro x _ hx
    have hx' : T.leafLabel i ≠ x := Ne.symm hx
    simp [hx']
  · exact fun h => (h (hs i)).elim

/-- Equality of the total weights of each label is exactly equality of the
weighted leaf laws. This allows repeated labels with different multiplicities. -/
theorem sameLeafLaw_iff_leafMass_eq (T U : Tree X) :
    T.SameLeafLaw U ↔ ∀ x, T.leafMass x = U.leafMass x := by
  classical
  constructor
  · intro h x
    exact h _
  · intro h f
    let s := (Finset.univ.image T.leafLabel) ∪ (Finset.univ.image U.leafLabel)
    rw [average_eq_sum_leafMass T f s (fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
      average_eq_sum_leafMass U f s (fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
    simp only [h]

variable [MetricSpace X]

private theorem splitCost_nonneg (x y : X) (t : I) : 0 ≤ splitCost x y t :=
  mul_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) t.2.1) (sq_nonneg _)

/-- The fourth-power drop controls the squared radius of the farther child
times the split cost. -/
theorem fourth_moment_split {g : Interpolation X} {K : ℝ} (hc : SquareComparison g K)
    (p x y : X) (t : I) :
    splitCost x y t * (max (dist x p) (dist y p))^2 / 2 ≤
      (1-(t:ℝ))*dist x p^4+(t:ℝ)*dist y p^4-dist (g.interp x y t) p^4 := by
  let a := dist x p
  let b := dist y p
  let c := dist (g.interp x y t) p
  let s : ℝ := t
  let u := (1-s)*a^2+s*b^2
  let h := splitCost x y t
  have ha : 0 ≤ a := dist_nonneg
  have hb : 0 ≤ b := dist_nonneg
  have hs : 0 ≤ s := t.2.1
  have hs' : 0 ≤ 1-s := sub_nonneg.mpr t.2.2
  have hh : 0 ≤ h := splitCost_nonneg x y t
  have hu : 0 ≤ u := add_nonneg (mul_nonneg hs' (sq_nonneg a)) (mul_nonneg hs (sq_nonneg b))
  have hlow : h ≤ u-c^2 := hc.lower p x y t
  have h₁ := mul_le_mul_of_nonneg_right hlow (add_nonneg hu (sq_nonneg c))
  have h₂ := mul_nonneg hh (sq_nonneg c)
  have hdrop : h*u+s*(1-s)*(a^2-b^2)^2 ≤ (1-s)*a^4+s*b^4-c^4 := by
    dsimp only [u] at h₁ ⊢
    linarith only [h₁,h₂]
  have hab : dist x y ≤ a+b := by simpa only [a,b,dist_comm p y] using dist_triangle x p y
  have hsq : dist x y^2 ≤ (a+b)^2 := pow_le_pow_left₀ dist_nonneg hab 2
  have hΔ : h*(a-b)^2 ≤ s*(1-s)*(a^2-b^2)^2 := calc
    _ = (s*(1-s)*(a-b)^2)*dist x y^2 := by dsimp [h,splitCost,s]; ring
    _ ≤ (s*(1-s)*(a-b)^2)*(a+b)^2 :=
      mul_le_mul_of_nonneg_left hsq (mul_nonneg (mul_nonneg hs hs') (sq_nonneg _))
    _ = _ := by ring
  have hR : (max a b)^2/2 ≤ u+(a-b)^2 := by
    rcases le_total a b with hab' | hba
    · rw [max_eq_right hab']
      have hsq' := pow_le_pow_left₀ ha hab' 2
      have h := mul_nonneg hs (sub_nonneg.mpr hsq')
      dsimp only [u]
      nlinarith only [h,sq_nonneg (2*a-b)]
    · rw [max_eq_left hba]
      have hsq' := pow_le_pow_left₀ hb hba 2
      have h := mul_nonneg hs' (sub_nonneg.mpr hsq')
      dsimp only [u]
      nlinarith only [h,sq_nonneg (2*b-a)]
  have hmul := mul_le_mul_of_nonneg_left hR hh
  change h*(max a b)^2/2 ≤ (1-s)*a^4+s*b^4-c^4
  calc
    _ = h*((max a b)^2/2) := by ring
    _ ≤ _ := hmul
    _ ≤ _ := by linarith only [hdrop,hΔ]

private noncomputable def momentPotential (K : ℝ) (p b z : X) : ℝ :=
  (2*K/3)*(dist p b^2*dist z p^2+2*dist z p^4)

private def squareDifference (p b z : X) : ℝ := dist z b^2-dist z p^2

/-- Both signs of the square-difference defect are bounded by one
moment-potential drop at a split. -/
private theorem difference_split {g : Interpolation X} {K : ℝ}
    (hc : SquareComparison g K) (hK : 0 ≤ K) (p b x y : X) (t : I) :
    |(1-(t:ℝ))*squareDifference p b x+(t:ℝ)*squareDifference p b y-
        squareDifference p b (g.interp x y t)| ≤
      (1-(t:ℝ))*momentPotential K p b x+(t:ℝ)*momentPotential K p b y-
        momentPotential K p b (g.interp x y t) := by
  let R := max (dist x p) (dist y p)
  let L := dist p b
  let h := splitCost x y t
  have hx : dist x p ≤ R := le_max_left _ _
  have hy : dist y p ≤ R := le_max_right _ _
  have hL : 0 ≤ L := dist_nonneg
  have hxb : dist x b ≤ L+R := by linarith only [dist_triangle x p b,hx]
  have hyb : dist y b ≤ L+R := by linarith only [dist_triangle y p b,hy]
  have hxp : dist x p ≤ L+R := by linarith
  have hyp : dist y p ≤ L+R := by linarith
  have hpb := hc.upper b x y t (L+R) hxb hyb
  have hpp := hc.upper p x y t (L+R) hxp hyp
  have hlb := hc.lower b x y t
  have hlp := hc.lower p x y t
  have hbound :
      |(1-(t:ℝ))*squareDifference p b x+(t:ℝ)*squareDifference p b y-
        squareDifference p b (g.interp x y t)| ≤ (K/3)*(L+R)^2*h := by
    rw [abs_le]
    dsimp only [squareDifference]
    exact ⟨by linarith only [hlb,hpp],by linarith only [hpb,hlp]⟩
  have hh : 0 ≤ h := splitCost_nonneg _ _ _
  have hle := mul_le_mul_of_nonneg_left
    (show (L+R)^2 ≤ 2*(L^2+R^2) by nlinarith only [sq_nonneg (L-R)])
    (show 0 ≤ (K/3)*h by positivity)
  have hm₂ := mul_le_mul_of_nonneg_left hlp (sq_nonneg L)
  have hm₄ := fourth_moment_split hc p x y t
  have hpot := mul_le_mul_of_nonneg_left
    (add_le_add hm₂ (mul_le_mul_of_nonneg_left hm₄ (by norm_num : (0:ℝ) ≤ 2)))
    (show 0 ≤ 2*K/3 by positivity)
  refine hbound.trans ?_
  change _ ≤ (1-(t:ℝ))*((2*K/3)*(L^2*dist x p^2+2*dist x p^4))+
    (t:ℝ)*((2*K/3)*(L^2*dist y p^2+2*dist y p^4))-
    (2*K/3)*(L^2*dist (g.interp x y t) p^2+2*dist (g.interp x y t) p^4)
  change (2*K/3)*(L^2*h+2*(h*R^2/2)) ≤ _ at hpot
  linarith only [hle,hpot]

private theorem difference_tree {g : Interpolation X} {K : ℝ}
    (hc : SquareComparison g K) (hK : 0 ≤ K) (p b : X) (T : Tree X) :
    |T.average (squareDifference p b)-squareDifference p b (T.value g)| ≤
      T.average (momentPotential K p b)-momentPotential K p b (T.value g) := by
  induction T with
  | leaf x => simp [average,value]
  | join t L R ihL ihR =>
    have hs := difference_split hc hK p b (L.value g) (R.value g) t
    have hl := abs_le.mp ihL
    have hr := abs_le.mp ihR
    have hh := abs_le.mp hs
    have h₀ : 0 ≤ 1-(t:ℝ) := sub_nonneg.mpr t.2.2
    rw [abs_le]
    simp only [average,value]
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left hl.1 h₀,
        mul_le_mul_of_nonneg_left hr.1 t.2.1,hh.1],
      by linarith only [mul_le_mul_of_nonneg_left hl.2 h₀,
        mul_le_mul_of_nonneg_left hr.2 t.2.1,hh.2]⟩

/-- Equation (C). Two trees with the same weighted leaf law have a controlled
change in their root's squared-distance differences. -/
theorem sameLeafLaw_regrouping {g : Interpolation X} {K : ℝ}
    (hc : SquareComparison g K) (hK : 0 ≤ K) {T U : Tree X}
    (hLaw : T.SameLeafLaw U) (b : X) :
    let q := T.value g
    let q' := U.value g
    let V := T.average (fun z => dist z q^2)
    let M := T.average (fun z => dist z q^4)
    |dist b q'^2-dist q q'^2-dist b q^2| ≤ (4*K/3)*(dist q b^2*V+2*M) := by
  dsimp only
  let q := T.value g
  let q' := U.value g
  let F := squareDifference q b
  let P := momentPotential K q b
  have hT := abs_le.mp (difference_tree hc hK q b T)
  have hU := abs_le.mp (difference_tree hc hK q b U)
  change -(U.average P-P q') ≤ U.average F-F q' ∧ U.average F-F q' ≤ U.average P-P q' at hU
  rw [← hLaw P,← hLaw F] at hU
  have h₀ : P q = 0 := by simp [P,momentPotential]
  have h₁ : 0 ≤ P q' := by dsimp [P,momentPotential]; positivity
  have hP : T.average P = (2*K/3)*(dist q b^2*T.average (fun z => dist z q^2)+
      2*T.average (fun z => dist z q^4)) := by
    change T.average (fun z => (2*K/3)*(dist q b^2*dist z q^2+2*dist z q^4)) = _
    simp only [average_mul,average_add]
  change -(T.average P-P q) ≤ T.average F-F q ∧ T.average F-F q ≤ T.average P-P q at hT
  rw [h₀,sub_zero] at hT
  rw [abs_le]
  change -(4*K/3*(dist q b^2*T.average (fun z => dist z q^2)+
      2*T.average (fun z => dist z q^4))) ≤ dist b q'^2-dist q q'^2-dist b q^2 ∧ _
  have hF : F q'-F q = dist b q'^2-dist q q'^2-dist b q^2 := by
    simp only [F,squareDifference,dist_self,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero]
    rw [dist_comm q' b,dist_comm q' q,dist_comm q b]
  rw [← hF]
  constructor <;> linarith only [hT.1,hT.2,hU.1,hU.2,hP,h₁]

/-- At zero curvature the root is determined by the weighted leaf law. -/
theorem root_eq_of_sameLeafLaw_zero {g : Interpolation X} (hc : SquareComparison g 0)
    {T U : Tree X} (hLaw : T.SameLeafLaw U) : T.value g = U.value g := by
  have h := sameLeafLaw_regrouping hc le_rfl hLaw (U.value g)
  simp only [dist_self,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,zero_div,abs_le] at h
  have hs : dist (T.value g) (U.value g)^2 ≤ 0 := by
    rw [dist_comm (U.value g) (T.value g)] at h
    linarith only [h.1]
  exact dist_eq_zero.mp (pow_eq_zero (le_antisymm hs (sq_nonneg _)))

omit [MetricSpace X] in
/-- A single label may appear twice in a comb and once in the other tree,
with the same total mass. -/
theorem repeated_label_sameLeafLaw (x y : X) :
    (join FiniteSampling.half (leaf x) (join FiniteSampling.half (leaf x) (leaf y))).SameLeafLaw
      (join ⟨1/4,by norm_num,by norm_num⟩ (leaf x) (leaf y)) := by
  intro f
  change (1-(1/2:ℝ))*f x+(1/2:ℝ)*((1-(1/2:ℝ))*f x+(1/2:ℝ)*f y) =
    (1-(1/4:ℝ))*f x+(1/4:ℝ)*f y
  ring

/-- The repeated zero label has total weight 3/4 in the comb. The two
different trees both have root 1 on the Euclidean line. -/
theorem repeated_label_flat_example :
    let T : Tree ℝ := join FiniteSampling.half (leaf 0)
      (join FiniteSampling.half (leaf 0) (leaf 4))
    let U : Tree ℝ := join ⟨1/4,by norm_num,by norm_num⟩ (leaf 0) (leaf 4)
    T.leafMass 0 = 3/4 ∧ U.leafMass 0 = 3/4 ∧
      T.value (euclidean ℝ) = 1 ∧ U.value (euclidean ℝ) = 1 := by
  dsimp only
  let T : Tree ℝ := join FiniteSampling.half (leaf 0)
    (join FiniteSampling.half (leaf 0) (leaf 4))
  let U : Tree ℝ := join ⟨1/4,by norm_num,by norm_num⟩ (leaf 0) (leaf 4)
  have hLaw : T.SameLeafLaw U := repeated_label_sameLeafLaw 0 4
  have hU : U.leafMass 0 = 3/4 := by
    simp [U,leafMass,average,Set.indicator]
    norm_num
  have hc : SquareComparison (euclidean ℝ) 0 := by
    constructor
    · intro b x y t
      rw [euclidean_flat ℝ x y b t]
      unfold splitCost
      ring_nf
      exact le_rfl
    · intro b x y t R _ _
      rw [euclidean_flat ℝ x y b t]
      unfold splitCost
      ring_nf
      exact le_rfl
  have hval : U.value (euclidean ℝ) = 1 := by
    change (1-(1/4:ℝ))*0+(1/4:ℝ)*4 = 1
    norm_num
  exact ⟨((sameLeafLaw_iff_leafMass_eq T U).1 hLaw 0).trans hU,hU,
    (root_eq_of_sameLeafLaw_zero hc hLaw).trans hval,hval⟩

end Tree
end KKM.InterpolationTreeClipping

#print axioms KKM.InterpolationTreeClipping.Tree.sameLeafLaw_iff_leafMass_eq
#print axioms KKM.InterpolationTreeClipping.Tree.sameLeafLaw_regrouping
#print axioms KKM.InterpolationTreeClipping.Tree.root_eq_of_sameLeafLaw_zero
#print axioms KKM.InterpolationTreeClipping.Tree.repeated_label_sameLeafLaw
#print axioms KKM.InterpolationTreeClipping.Tree.repeated_label_flat_example
