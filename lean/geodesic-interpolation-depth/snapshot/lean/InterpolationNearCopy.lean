import InterpolationThreeLive

/-! Three-slot near-copy replays, their variance cost, and target access. -/

open Set Metric
open scoped unitInterval BigOperators

namespace KKM.InterpolationTreeClipping.Oracle.ThreeLive

noncomputable section

variable {X : Type*} [MetricSpace X]

open private subsegment_distance from InterpolationDepthOracle in
/-- For a reference on the actual chord, the variance charge is exactly
a bound on the signed parameter change in absolute value. -/
theorem chord_reference_defect_le_variance_iff {g : Interpolation X} (hs : EndpointSpeed g)
    {x y : X} (hxy : x ≠ y) (s t : I) (C : ℝ) :
    dist (g.interp x y s) (g.interp x y t) ≤ C * splitCost x y t ↔
      |(s : ℝ) - t| ≤ C * (1 - (t : ℝ)) * (t : ℝ) * dist x y := by
  have hdist : dist (g.interp x y s) (g.interp x y t) =
      |(s : ℝ) - t| * dist x y := by
    rcases le_total s t with h | h
    · rw [subsegment_distance g hs x y s t h, abs_of_nonpos (sub_nonpos.mpr (show (s : ℝ) ≤ (t : ℝ) from h))]
      ring
    · rw [dist_comm, subsegment_distance g hs x y t s h, abs_of_nonneg (sub_nonneg.mpr (show (t : ℝ) ≤ (s : ℝ) from h))]
  rw [hdist, show C * splitCost x y t =
    (C * (1 - (t : ℝ)) * (t : ℝ) * dist x y) * dist x y by unfold splitCost; ring]
  exact mul_le_mul_right (dist_pos.mpr hxy)

/-- A reference which literally copies the dominant parent has a defect
linear in the step length. Making the fraction small cannot eliminate the
inverse parent-distance factor in its variance cost. -/
theorem copy_defect_le_variance_iff {g : Interpolation X} (hs : EndpointSpeed g)
    {x y : X} (hxy : x ≠ y) (t : I) (ht : 0 < (t : ℝ)) (C : ℝ) :
    dist x (g.interp x y t) ≤ C * splitCost x y t ↔
      1 ≤ C * (1 - (t : ℝ)) * dist x y := by
  rw [dist_comm, (hs x y t).1]
  have hp : 0 < (t : ℝ) * dist x y := mul_pos ht (dist_pos.mpr hxy)
  rw [show C * splitCost x y t = (C * (1 - (t : ℝ)) * dist x y) *
      ((t : ℝ) * dist x y) by unfold splitCost; ring]
  nth_rw 1 [← one_mul ((t : ℝ) * dist x y)]
  exact mul_le_mul_right hp

/-- At a positive, nontrivial near-copy step, the variance coefficient
for a literal copy is at least the inverse of the diameter bound. -/
theorem copy_defect_forces_diameter_budget {g : Interpolation X} (hs : EndpointSpeed g)
    {x y : X} (hxy : x ≠ y) (t : I) (ht : 0 < (t : ℝ)) {C D : ℝ}
    (hC : 0 ≤ C) (hD : dist x y ≤ D)
    (h : dist x (g.interp x y t) ≤ C * splitCost x y t) :
    1 ≤ C * D := by
  refine ((copy_defect_le_variance_iff hs hxy t ht C).mp h).trans ?_
  calc
    _ = C * ((1 - (t : ℝ)) * dist x y) := mul_assoc _ _ _
    _ ≤ C * dist x y := mul_le_mul_of_nonneg_left
      (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (sub_le_self 1 t.2.1) (dist_nonneg : 0 ≤ dist x y)) hC
    _ ≤ _ := mul_le_mul_of_nonneg_left hD hC

/-- A schedule with uniformly small minority weights can advance from a
dominant ancestral generator only by the cumulative fraction of mass leaving
that ancestry. The dominant parent can vary with both slot and layer. -/
theorem exists_seed_dist_le_of_near_copy (g : Interpolation X)
    (input : Fin 3 → X) (step : ℕ → Fin 3 → JoinInstruction (Fin 3))
    (η : ℕ → ℝ) {D : ℝ} (hD : ∀ i j, dist (input i) (input j) ≤ D)
    (hη : ∀ k, η k ∈ Icc (0 : ℝ) 1) (m : ℕ)
    (hstep : ∀ k < m, ∀ i, (step k i).fraction.val ≤ η k ∨
      1 - (step k i).fraction.val ≤ η k) (a : Fin 3) :
    ∃ b : Fin 3, dist (ReplayFlow.values g input id step m a) (input b) ≤
      D * (1 - ∏ k ∈ Finset.range m, (1 - η k)) := by
  have Dnon : 0 ≤ D := dist_nonneg.trans (hD 0 0)
  have ball (k : ℕ) (b i : Fin 3) :
      dist (ReplayFlow.values g input id step k i) (input b) ≤ D := by
    simpa only [zero_add] using suffix_dist_le (g := g) input step 0 k (input b) (fun j => hD j b) i
  induction m generalizing a with
  | zero => exact ⟨a, by simp [ReplayFlow.values]⟩
  | succ k ih =>
    let s := (step k a).fraction
    let p := ∏ j ∈ Finset.range k, (1 - η j)
    have hp : 0 ≤ p := Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hη j).2
    have hprefix j (hj : j < k) := hstep j (Nat.lt_succ_of_lt hj)
    let x := ReplayFlow.values g input id step k (step k a).left
    let y := ReplayFlow.values g input id step k (step k a).right
    have compare (b : Fin 3) :
        dist (ReplayFlow.values g input id step (k+1) a) (input b) ≤
          (1 - (s : ℝ)) * dist x (input b) + (s : ℝ) * dist y (input b) := by
      exact g.dist_le x y (input b) s.property
    rw [Finset.prod_range_succ]
    rcases hstep k (Nat.lt_succ_self k) a with ht | ht
    · obtain ⟨b,hb⟩ := ih hprefix (step k a).left
      refine ⟨b, (compare b).trans ?_⟩
      calc
        _ ≤ (1 - (s : ℝ)) * (D * (1 - p)) + (s : ℝ) * D :=
          add_le_add (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr s.2.2))
            (mul_le_mul_of_nonneg_left (ball _ b _) s.2.1)
        _ = D * (1 - p * (1 - (s : ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_left ht 1) hp) 1) Dnon
    · obtain ⟨b,hb⟩ := ih hprefix (step k a).right
      refine ⟨b, (compare b).trans ?_⟩
      calc
        _ ≤ (1 - (s : ℝ)) * D + (s : ℝ) * (D * (1 - p)) :=
          add_le_add (mul_le_mul_of_nonneg_left (ball _ b _) (sub_nonneg.mpr s.2.2))
            (mul_le_mul_of_nonneg_left hb s.2.1)
        _ = D * (1 - p * (s : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (sub_le_sub_left (mul_le_mul_of_nonneg_left (by change 1 - η k ≤ (s : ℝ); linarith only [ht]) hp) 1) Dnon

/-- A single in-place interpolation up to the midpoint can be factored
into n short moves with minority fractions at most 1/n. It leaves the
other live values in their slots. -/
theorem exists_near_copy_block (g : Interpolation X) (input : Fin 3 → X)
    {a b : Fin 3} (hab : a ≠ b) (t : I) (ht : (t : ℝ) ≤ 1/2)
    (n : ℕ) (hn : 0 < n) :
    ∃ step : ℕ → Fin 3 → JoinInstruction (Fin 3),
      (∀ j i, (step j i).left = i ∧ (step j i).fraction.val ≤ 1/(n : ℝ)) ∧
      (∀ i, ReplayFlow.values g input id step n i =
        if i = a then g.interp (input a) (input b) t else input i) ∧
      ∃ P : JoinProgram (Fin 3) ↥(ReplayFlow.support (fun _ : Fin 3 => 1)),
        P.gateCount ≤ 3*n ∧
        ∀ i, P.eval g input i = ReplayFlow.values g input id step n i := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  let u (j : ℕ) : ℝ := (j : ℝ)*t/(n : ℝ)
  have hu {j : ℕ} (hj : j ≤ n) : u j ≤ (t : ℝ) := by
    apply (div_le_iff₀ hnR).2
    have hjR : (j : ℝ) ≤ n := by exact_mod_cast hj
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hjR t.2.1
  have hu₀ (j : ℕ) : 0 ≤ u j :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg j) t.2.1) hnR.le
  let f (j : ℕ) : ℝ := (t / (n : ℝ)) / (1-u j)
  have hf {j : ℕ} (hj : j ≤ n) : 0 ≤ f j ∧ f j ≤ 1/(n : ℝ) := by
    have hd : 0 < 1-u j := by linarith only [hu hj,ht]
    refine ⟨div_nonneg (div_nonneg t.2.1 hnR.le) hd.le,?_⟩
    apply (div_le_iff₀ hd).2
    rw [one_div_mul_eq_div]
    exact (div_le_div_iff_of_pos_right hnR).2 (by linarith only [hu hj,ht])
  have hrec (j : ℕ) (hj : j ≤ n) : (1 - f j)*u j + f j = u (j+1) := by
    have hd : 1-u j ≠ 0 := by linarith only [hu hj,ht]
    calc
      _ = u j + f j*(1-u j) := by ring
      _ = u j + t/(n : ℝ) := by dsimp only [f]; rw [div_mul_cancel₀ _ hd]
      _ = _ := by simp only [u, Nat.cast_succ, add_mul, one_mul, add_div]
  let zero : I := ⟨0, by norm_num, by norm_num⟩
  let step (j : ℕ) (i : Fin 3) : JoinInstruction (Fin 3) :=
    if hj : j < n then
      if i = a then ⟨a,b,⟨f j,(hf hj.le).1,(hf hj.le).2.trans
        ((div_le_one hnR).2 (by exact_mod_cast hn))⟩⟩ else ⟨i,i,zero⟩
    else ⟨i,i,zero⟩
  refine ⟨step, ?_, ?_, ?_⟩
  · intro j i
    by_cases hj : j < n
    · by_cases hi : i = a
      · subst i
        exact ⟨by simp [step,hj], by simpa [step,hj] using (hf hj.le).2⟩
      · simp [step,hj,hi,zero,hnR.le]
    · simp [step,hj,zero,hnR.le]
  · have hval (j : ℕ) (hj : j ≤ n) (i : Fin 3) :
        ReplayFlow.values g input id step j i =
          if i = a then g.point (input a) (input b) (u j) else input i := by
      induction j generalizing i with
      | zero => by_cases hi : i = a <;> simp [ReplayFlow.values,hi,u,g.left]
      | succ j ih =>
        have hj' : j < n := lt_of_lt_of_le (Nat.lt_succ_self j) hj
        by_cases hi : i = a
        · subst i
          have hF : f j ∈ Icc (0 : ℝ) 1 := ⟨(hf hj'.le).1,
            (hf hj'.le).2.trans ((div_le_one hnR).2 (by exact_mod_cast hn))⟩
          have hU : u j ∈ Icc (0 : ℝ) 1 := ⟨hu₀ j,(hu hj'.le).trans t.2.2⟩
          have hins : step j a = ⟨a,b,⟨f j,hF⟩⟩ := by simp [step,hj']
          simp only [ReplayFlow.values, hins, if_true, Interpolation.interp,
            ih hj'.le, if_neg hab.symm]
          have h := g.subsegment (input a) (input b) hU (show (1 : ℝ) ∈ Icc 0 1 by simp) hU.2 hF
          rw [g.right, mul_one, hrec j hj'.le] at h
          exact h
        · have hins : step j i = ⟨i,i,zero⟩ := by simp [step,hj',hi]
          simp only [ReplayFlow.values, hins, zero, if_neg hi, Interpolation.interp, g.left]
          simpa only [if_neg hi] using ih hj'.le i
    intro i
    have huN : u n = (t : ℝ) := by dsimp [u]; exact mul_div_cancel_left₀ _ hnR.ne'
    simpa only [huN, Interpolation.interp] using hval n le_rfl i
  · have hwidth (k : ℕ) (w : Fin 3 → ℝ) : ReplayFlow.HasWidth step 3 k w := by
      induction k generalizing w with
      | zero => trivial
      | succ k ih => exact ⟨ih _, by simpa using Finset.card_le_univ (ReplayFlow.support w)⟩
    obtain ⟨P,hcount,hval⟩ := ReplayFlow.exists_live_program g input id step n (fun _ => 1)
      (fun _ => zero_le_one)
    refine ⟨P, ?_, hval⟩
    rw [hcount, Nat.mul_comm]
    exact ReplayFlow.gateCount_le_of_width step (hwidth n _)

/-- The harmonic minority schedule has residual diameter exactly bounded by
the initial diameter divided by the number of steps plus one. -/
theorem harmonic_product (k : ℕ) :
    (∏ a ∈ Finset.range k, (1 - (1 : ℝ)/((a : ℝ)+2))) =
      (1 : ℝ)/((k : ℝ)+1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.cast_succ]
    have hk₁ : (0 : ℝ) < (k : ℝ)+1 := by positivity
    have hk₂ : (0 : ℝ) < (k : ℝ)+2 := by positivity
    rw [show (k : ℝ) + 1 + 1 = k + 2 by ring]
    field_simp [hk₁.ne', hk₂.ne']
    ring

end

end KKM.InterpolationTreeClipping.Oracle.ThreeLive

namespace KKM.InterpolationSharpness

open Set Metric HullStageDescent InterpolationTreeClipping
open InterpolationTreeClipping.Oracle InterpolationTreeClipping.Oracle.ThreeLive

open private values_mem_stage from InterpolationReplayFlow in
/-- Even a lower bound on mixing that tends to zero can prevent target
access. The harmonic lower bound leaves too little diameter for some
actual pinched depth witnesses. -/
theorem harmonic_three_live_obstruction :
    ∃ c > (0 : ℝ), ∀ (K D : ℝ), 0 < K → 0 < D → K*D^2 ≤ 1 →
      ∃ k : ℕ, ∃ (M ι : Type) (d : MetricSpace M) (H : @HadamardThreeAtlas ι M d),
        letI : MetricSpace M := d
        H.pinched K ∧ ∃ S : Set M, S.ncard = 3 ∧ diam S ≤ D ∧
          ∃ N : ℕ, ∃ z ∈ stage H.interpolation.interp S N,
            ∀ (input : Fin 3 → M) (_ : range input = S)
              (step : ℕ → Fin 3 → JoinInstruction (Fin 3)) (m : ℕ) (a : Fin 3),
              (∀ j < min m k, Mixes (step j) (1/((j : ℝ)+2))) →
              (c*K*D^3/Real.sqrt ((k : ℝ)+1))/2 ≤
                dist z (ReplayFlow.values H.interpolation input id step m a) := by
  obtain ⟨c,hc,hw⟩ := hadamard_depth_sharpness
  refine ⟨c,hc,?_⟩
  intro K D hK hD hKD
  let b := c*K*D^2/2
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt ((1/b)^2)
  have hpos : 0 < (k : ℝ)+1 := by positivity
  have hroot : 1/b ≤ Real.sqrt ((k : ℝ)+1) :=
    (Real.le_sqrt (by positivity) hpos.le).2 (hk.le.trans (le_add_of_nonneg_right zero_le_one))
  have hroot' : 1 ≤ b * Real.sqrt ((k : ℝ)+1) := by
    linarith only [(div_le_iff₀ hb).1 hroot]
  have htail : D/((k : ℝ)+1) ≤ (c*K*D^3/Real.sqrt ((k : ℝ)+1))/2 := by
    have hr : 0 < Real.sqrt ((k : ℝ)+1) := Real.sqrt_pos.2 hpos
    rw [show (c*K*D^3/Real.sqrt ((k : ℝ)+1))/2 = D*b/Real.sqrt ((k : ℝ)+1) by
      dsimp [b]; ring]
    apply (div_le_div_iff₀ hpos hr).2
    calc
      _ ≤ (D * Real.sqrt ((k : ℝ)+1)) * (b * Real.sqrt ((k : ℝ)+1)) := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hroot' (mul_nonneg hD.le hr.le)
      _ = _ := by linear_combination D*b * (Real.sq_sqrt hpos.le)
  obtain ⟨M,ι,d,H,hpin,S,hcard,hdiam,N,z,hz,hbound,_⟩ := hw K D hK hD hKD k
  letI : MetricSpace M := d
  letI := H.complete
  letI := H.simplyConnected
  obtain ⟨hcompare,hs⟩ : SquareComparison H.interpolation K ∧ EndpointSpeed H.interpolation :=
    InterpolationManifoldExactQueries.constructed_comparison H.atlas H.transitions
      H.metricRegular H.christoffelRegular H.nonpositive H.distance_eq hK.le
      (H.sectionalBoundsOn hpin univ)
  refine ⟨k,M,ι,d,H,hpin,S,hcard,hdiam,N,z,hz,?_⟩
  intro input hinput step m a hmix
  by_cases hm : k ≤ m
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hm
    have hdiam' (i j : Fin 3) : dist (input i) (input j) ≤ D := by
      have hS : Bornology.IsBounded S := hinput ▸ (Set.finite_range input).isBounded
      exact (dist_le_diam_of_mem hS (hinput ▸ ⟨i,rfl⟩) (hinput ▸ ⟨j,rfl⟩)).trans hdiam
    have hpref : ∀ j < k, Mixes (step j) (1/((j : ℝ)+2)) := by
      simpa only [min_eq_right hm] using hmix
    have hgap := target_dist_ge_of_mixing_prefix hcompare.lower hs input step
      (fun j => 1/((j : ℝ)+2)) hdiam' k l hpref z a
    rw [hinput, harmonic_product, mul_one_div] at hgap
    linarith only [hgap, hbound, htail]
  · have hm' : m ≤ k := (lt_of_not_ge hm).le
    have hmem := (values_mem_stage input id step m a :
      ReplayFlow.values H.interpolation input id step m a ∈
        stage H.interpolation.interp (range input) m)
    rw [hinput] at hmem
    have hle := infDist_le_dist_of_mem (x := z) (stage_mono _ _ hm' hmem)
    have hnon : 0 ≤ c*K*D^3/Real.sqrt ((k : ℝ)+1) := by positivity
    linarith only [hbound, hle, hnon]

end KKM.InterpolationSharpness

namespace KKM.InterpolationTreeClipping.Oracle.ThreeLive

noncomputable section

/-- Transfer the same mass in each cyclic direction, using a fraction
inversely proportional to the weight of the source slot. -/
def stationaryStep (w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i)
    (h : ℕ → ℝ) (h₀ : ∀ j, 0 ≤ h j) (h₁ : ∀ j i, h j ≤ w i) :
    ℕ → Fin 3 → JoinInstruction (Fin 3) :=
  fun j i => ⟨i, i + 1, ⟨h j/w i, div_nonneg (h₀ j) (hw i).le,
    (div_le_one (hw i)).2 (h₁ j i)⟩⟩

section Flat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The weighted mean is unchanged in an affine interpolation chart. -/
theorem stationaryStep_preserves_mean {g : Interpolation E}
    (haff : ∀ x y (t : I), g.interp x y t = (1-(t : ℝ)) • x + (t : ℝ) • y)
    (x : Fin 3 → E) (w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i)
    (h : ℕ → ℝ) (h₀ : ∀ j, 0 ≤ h j) (h₁ : ∀ j i, h j ≤ w i) (m : ℕ) :
    (∑ i, w i • ReplayFlow.values g x id (stationaryStep w hw h h₀ h₁) m i) =
      ∑ i, w i • x i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← ih]
    let v := ReplayFlow.values g x id (stationaryStep w hw h h₀ h₁) m
    have row (i : Fin 3) : w i • ReplayFlow.values g x id (stationaryStep w hw h h₀ h₁) (m+1) i =
        (w i - h m) • v i + h m • v (i+1) := by
      simp only [ReplayFlow.values, haff, smul_add, smul_smul]
      change (w i * (1-h m/w i)) • v i + (w i * (h m/w i)) • v (i+1) = _
      have hmul : w i * (h m/w i) = h m := by field_simp [(hw i).ne']
      rw [mul_sub, mul_one, hmul]
    simp_rw [row, sub_smul]
    change (∑ i, (w i • v i - h m • v i + h m • v (i+1))) = ∑ i, w i • v i
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change (w 0 • v 0 - h m • v 0 + h m • v 1) +
      ((w 1 • v 1 - h m • v 1 + h m • v 2) +
        (w 2 • v 2 - h m • v 2 + h m • v 0)) =
      w 0 • v 0 + (w 1 • v 1 + w 2 • v 2)
    abel

/-- With positive barycentric coordinates for the target, any desired
sequence of minority upper bounds permits a three-slot affine replay.
Its first m layers use only those fractions, then two layers recover the
target exactly. The gate bound counts the pass-through in the last pair
of layers. -/
theorem exists_affine_near_copy_replay {g : Interpolation E}
    (haff : ∀ x y (t : I), g.interp x y t = (1-(t : ℝ)) • x + (t : ℝ) • y)
    (x : Fin 3 → E) (w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i)
    (hw₁ : ∑ i, w i = 1) (η : ℕ → ℝ) (hη : ∀ j, 0 < η j ∧ η j ≤ 1/2) (m : ℕ) :
    ∃ step : ℕ → Fin 3 → JoinInstruction (Fin 3),
      (∀ j i, (step j i).left = i ∧ (step j i).right = i+1 ∧
        0 < (step j i).fraction.val ∧ (step j i).fraction.val ≤ η j) ∧
      ∃ (Q : JoinProgram (Fin 3) (Fin 3)) (first : Fin 2 → JoinInstruction (Fin 3))
        (last : Unit → JoinInstruction (Fin 2)),
        (∀ i, Q.eval g x i = ReplayFlow.values g x id step m i) ∧
        ((Q.layer first).layer last).gateCount = 3*m+3 ∧
        ((Q.layer first).layer last).eval g x () = ∑ i, w i • x i := by
  let μ := min (w 0) (min (w 1) (w 2))
  have hμ : 0 < μ := lt_min (hw 0) (lt_min (hw 1) (hw 2))
  have hμle (i : Fin 3) : μ ≤ w i := by
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hflow₁ (j : ℕ) (i : Fin 3) : μ * η j ≤ w i := calc
    _ ≤ μ * 1 := mul_le_mul_of_nonneg_left ((hη j).2.trans (by norm_num)) hμ.le
    _ ≤ _ := by simpa only [mul_one] using hμle i
  let step := stationaryStep w hw (fun j => μ * η j)
    (fun j => mul_nonneg hμ.le (hη j).1.le) hflow₁
  refine ⟨step, fun j i => ⟨rfl,rfl,div_pos (mul_pos hμ (hη j).1) (hw i),?_⟩,?_⟩
  · apply (div_le_iff₀ (hw i)).2
    exact mul_le_mul_of_nonneg_right (hμle i) (hη j).1.le |>.trans_eq (mul_comm _ _)
  let v := w 0 + w 1
  have hv : 0 < v := add_pos (hw 0) (hw 1)
  have hsum : v + w 2 = 1 := by
    simpa [v, Fin.sum_univ_succ, add_assoc] using hw₁
  let s : I := ⟨w 1/v,(div_pos (hw 1) hv).le,(div_le_one hv).2 (by dsimp [v]; linarith [hw 0])⟩
  let t : I := ⟨w 2,(hw 2).le,by linarith⟩
  let first : Fin 2 → JoinInstruction (Fin 3) := fun i =>
    if i = 0 then ⟨0,1,s⟩ else ⟨2,2,⟨0,by norm_num,by norm_num⟩⟩
  let last : Unit → JoinInstruction (Fin 2) := fun _ => ⟨0,1,t⟩
  have hprog (k : ℕ) : ∃ Q : JoinProgram (Fin 3) (Fin 3), Q.gateCount = 3*k ∧
      ∀ i, Q.eval g x i = ReplayFlow.values g x id step k i := by
    induction k with
    | zero => exact ⟨.inputs id, rfl, fun _ => rfl⟩
    | succ k ih =>
      obtain ⟨Q, hQ, hval⟩ := ih
      refine ⟨.layer Q (step k), ?_, fun i => ?_⟩
      · simp only [JoinProgram.gateCount, hQ, Fintype.card_fin]
        omega
      · simp only [JoinProgram.eval, hval, ReplayFlow.values]
  obtain ⟨Q, hQ, hval⟩ := hprog m
  refine ⟨Q,first,last,hval,by simp [JoinProgram.gateCount, hQ, add_assoc],?_⟩
  simp only [JoinProgram.eval, first, last, show (1 : Fin 2) ≠ 0 by decide, if_false, if_true]
  have hcopy : g.interp (Q.eval g x (2 : Fin 3)) (Q.eval g x 2) ⟨0,by norm_num,by norm_num⟩ =
      Q.eval g x 2 := g.left _ _
  rw [haff, hcopy, haff]
  change (1-w 2) • ((1-w 1/v) • Q.eval g x 0 + (w 1/v) • Q.eval g x 1) +
    w 2 • Q.eval g x 2 = _
  rw [show 1-w 2 = v by linarith, smul_add, smul_smul, smul_smul]
  rw [show v*(1-w 1/v) = w 0 by field_simp [hv.ne']; dsimp [v]; ring,
      show v*(w 1/v) = w 1 by field_simp [hv.ne']]
  simp_rw [hval]
  rw [← stationaryStep_preserves_mean haff x w hw (fun j => μ * η j)
    (fun j => mul_nonneg hμ.le (hη j).1.le) hflow₁ m]
  simp [step, Fin.sum_univ_succ, add_assoc]

end Flat
end

end KKM.InterpolationTreeClipping.Oracle.ThreeLive
