import InterpolationShortDonorSelection

/-! A two-sided fraction budget for long donor joins in a three-slot replay. -/

open Set Metric
open scoped unitInterval BigOperators

namespace KKM.InterpolationTreeClipping.Oracle.ThreeLive

open HullStageDescent

variable {X : Type*} [MetricSpace X]

/-- The fraction lost when a join is replaced by a copy of the more
heavily weighted parent. -/
noncomputable def minority (t : I) : ℝ := min (t : ℝ) (1-(t : ℝ))

theorem minority_nonneg (t : I) : 0 ≤ minority t :=
  le_min t.2.1 (sub_nonneg.mpr t.2.2)

theorem half_minority_le_fractionVariance (t : I) :
    minority t/2 ≤ (1-(t : ℝ))*(t : ℝ) := by
  rcases le_total (t : ℝ) (1-(t : ℝ)) with h | h
  · rw [minority,min_eq_left h]
    linarith only [mul_le_mul_of_nonneg_right (show (1/2 : ℝ) ≤ 1-t by linarith) t.2.1]
  · rw [minority,min_eq_right h]
    linarith only [mul_le_mul_of_nonneg_left (show (1/2 : ℝ) ≤ (t : ℝ) by linarith)
      (sub_nonneg.mpr t.2.2)]

noncomputable def dominant (s : JoinInstruction (Fin 3)) : Fin 3 :=
  if s.fraction.val ≤ 1/2 then s.left else s.right

private theorem distance_to_dominant {g : Interpolation X} (hs : EndpointSpeed g)
    (x : Fin 3 → X) (s : JoinInstruction (Fin 3)) :
    dist (g.interp (x s.left) (x s.right) s.fraction) (x (dominant s)) =
      minority s.fraction * dist (x s.left) (x s.right) := by
  by_cases h : s.fraction.val ≤ 1/2
  · rw [dominant,if_pos h,(hs _ _ _).1,minority,min_eq_left (by linarith)]
  · rw [dominant,if_neg h,(hs _ _ _).2,minority,min_eq_right (by linarith [lt_of_not_ge h])]

/-- Round only long joins whose minority fraction is small. Decisions use
the original parent chords, before any rounding. -/
noncomputable def roundWeakLong (g : Interpolation X) (input : Fin 3 → X)
    (step : ℕ → Fin 3 → JoinInstruction (Fin 3)) (L η : ℝ) (j : ℕ) (i : Fin 3) :
    JoinInstruction (Fin 3) :=
  if L < ReplayFlow.parentDistance g input step j i ∧ minority (step j i).fraction ≤ η then
    ⟨dominant (step j i),dominant (step j i),⟨0,by norm_num,by norm_num⟩⟩
  else step j i

open private values_mem_stage from InterpolationReplayFlow in
theorem replay_diameter_le (g : Interpolation X) (input : Fin 3 → X)
    (step : ℕ → Fin 3 → JoinInstruction (Fin 3)) {D : ℝ}
    (hD : ∀ i j, dist (input i) (input j) ≤ D) (j : ℕ) (i b : Fin 3) :
    dist (ReplayFlow.values g input id step j i) (ReplayFlow.values g input id step j b) ≤ D := by
  have h (v : Fin 3) : ReplayFlow.values g input id step j v ∈ closure (hull g.interp (range input)) :=
    subset_closure (mem_iUnion.2 ⟨j,values_mem_stage input id step j v⟩)
  apply closure_hull_dist_le (g := g) _ _ (h i) _ (h b)
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  exact hD i j

/-- Rounding all designated gates up to a cut costs at most the number of
layers times the per-move displacement cap. -/
theorem roundWeakLong_dist_le {g : Interpolation X} (hc : LowerSquareComparison g)
    (hs : EndpointSpeed g) (input : Fin 3 → X) (step : ℕ → Fin 3 → JoinInstruction (Fin 3))
    {D L η : ℝ} (hη : 0 ≤ η) (hD : ∀ i b, dist (input i) (input b) ≤ D) (n : ℕ) (a : Fin 3) :
    dist (ReplayFlow.values g input id step n a)
      (ReplayFlow.values g input id (roundWeakLong g input step L η) n a) ≤ (n : ℝ)*η*D := by
  let v := ReplayFlow.values g input id (roundWeakLong g input step L η)
  let x := ReplayFlow.values g input id step
  change dist (x n a) (v n a) ≤ _
  have hD₀ : 0 ≤ D := dist_nonneg.trans (hD 0 0)
  induction n generalizing a with
  | zero => simp [x,v,ReplayFlow.values]
  | succ n ih =>
    let s := step n a
    by_cases h : L < ReplayFlow.parentDistance g input step n a ∧ minority s.fraction ≤ η
    · have hv : v (n+1) a = v n (dominant s) := by
        simp only [v,ReplayFlow.values,roundWeakLong,if_pos h,Interpolation.interp,g.left,s]
      rw [hv]
      have hh := distance_to_dominant hs (x n) s
      have hstep : dist (x (n+1) a) (x n (dominant s)) ≤ η*D :=
        hh.trans_le (mul_le_mul h.2 (replay_diameter_le g input step hD n _ _) dist_nonneg hη)
      have htri := dist_triangle (x (n+1) a) (x n (dominant s)) (v n (dominant s))
      rw [Nat.cast_succ]
      linarith only [hstep,htri,ih (dominant s)]
    · have hv : v (n+1) a = g.interp (v n s.left) (v n s.right) s.fraction := by
        simp only [v,ReplayFlow.values,roundWeakLong,if_neg h,s]
      have hd := paired_dist_le_of_lower hc hs (x n s.left) (x n s.right) (v n s.left) (v n s.right)
        s.fraction
      rw [hv]
      calc
        _ ≤ (1-s.fraction.val)*dist (x n s.left) (v n s.left) +
              s.fraction.val*dist (x n s.right) (v n s.right) := hd
        _ ≤ (1-s.fraction.val)*((n : ℝ)*η*D) + s.fraction.val*((n : ℝ)*η*D) :=
          add_le_add (mul_le_mul_of_nonneg_left (ih s.left) (sub_nonneg.mpr s.fraction.2.2))
            (mul_le_mul_of_nonneg_left (ih s.right) s.fraction.2.1)
        _ = (n : ℝ)*η*D := by ring
        _ ≤ _ := by rw [Nat.cast_succ]; nlinarith only [mul_nonneg hη hD₀]

/-- Mark exactly the layers with a long join that survives rounding. -/
noncomputable def survivingLongLayers (g : Interpolation X) (input : Fin 3 → X)
    (step : ℕ → Fin 3 → JoinInstruction (Fin 3)) (L η : ℝ) (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter fun j => ∃ i, L < ReplayFlow.parentDistance g input step j i ∧
    η < minority (step j i).fraction

theorem rounded_short_layer {g : Interpolation X} (hc : LowerSquareComparison g)
    (hs : EndpointSpeed g) (input : Fin 3 → X) (step : ℕ → Fin 3 → JoinInstruction (Fin 3))
    {D L η R : ℝ} (hη : 0 ≤ η) (hD : ∀ i b, dist (input i) (input b) ≤ D)
    {n j : ℕ} (hj : j < n) (hR : (n : ℝ)*η*D ≤ R)
    (h : j ∉ survivingLongLayers g input step L η n) :
    ShortDonorLayer g (L+2*R) (ReplayFlow.values g input id (roundWeakLong g input step L η) j)
      (ReplayFlow.values g input id (roundWeakLong g input step L η) (j+1)) := by
  classical
  let x := ReplayFlow.values g input id step j
  let v := ReplayFlow.values g input id (roundWeakLong g input step L η) j
  have hδ (i : Fin 3) : dist (x i) (v i) ≤ R := (roundWeakLong_dist_le hc hs input step hη hD j i).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) hη)
      (dist_nonneg.trans (hD i i))).trans hR)
  intro i
  by_cases hlong : L < ReplayFlow.parentDistance g input step j i
  · have ht : minority (step j i).fraction ≤ η :=
      le_of_not_gt fun hh => h (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj,i,hlong,hh⟩)
    exact Or.inl ⟨dominant (step j i),by
      simp [ReplayFlow.values,roundWeakLong,hlong,ht,Interpolation.interp,g.left]⟩
  · refine Or.inr ⟨(step j i).left,(step j i).right,(step j i).fraction,?_,?_⟩
    · let a := (step j i).left
      let b := (step j i).right
      have ht := dist_triangle (v a) (x a) (v b)
      have hu := dist_triangle (x a) (x b) (v b)
      have hp : dist (x a) (x b) ≤ L := le_of_not_gt hlong
      change dist (v a) (v b) ≤ _
      linarith only [ht,hu,hp,hδ a,hδ b,dist_comm (v a) (x a)]
    · simp only [ReplayFlow.values,roundWeakLong,hlong,false_and,if_false]

/-- Replacing all three values at a cut within r changes the output of a
fixed suffix by at most r. -/
theorem replay_sup_distance {g : Interpolation X} (hc : LowerSquareComparison g)
    (hs : EndpointSpeed g) (x y : Fin 3 → X) (step : ℕ → Fin 3 → JoinInstruction (Fin 3))
    {r : ℝ} (h : ∀ i, dist (x i) (y i) ≤ r) (n : ℕ) (a : Fin 3) :
    dist (ReplayFlow.values g x id step n a) (ReplayFlow.values g y id step n a) ≤ r := by
  induction n generalizing a with
  | zero => exact h _
  | succ n ih =>
    let t := (step n a).fraction
    have hh := paired_dist_le_of_lower hc hs
      (ReplayFlow.values g x id step n (step n a).left) (ReplayFlow.values g x id step n (step n a).right)
      (ReplayFlow.values g y id step n (step n a).left) (ReplayFlow.values g y id step n (step n a).right) t
    have hb := add_le_add
      (mul_le_mul_of_nonneg_left (ih (step n a).left) (sub_nonneg.mpr t.2.2))
      (mul_le_mul_of_nonneg_left (ih (step n a).right) t.2.1)
    exact hh.trans (hb.trans_eq (by ring))

end KKM.InterpolationTreeClipping.Oracle.ThreeLive

namespace KKM.InterpolationSharpness

open HullStageDescent InterpolationTreeClipping InterpolationTreeClipping.Oracle
open InterpolationTreeClipping.Oracle.ThreeLive

variable {X : Type} [MetricSpace X]

private theorem replay_values_shift (g : Interpolation X) (input : Fin 3 → X)
    (step : ℕ → Fin 3 → JoinInstruction (Fin 3)) (j n : ℕ) (a : Fin 3) :
    ReplayFlow.values g (ReplayFlow.values g input id step j) id (fun b => step (j+b)) n a =
      ReplayFlow.values g input id step (j+n) a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Nat.add_succ,ReplayFlow.values,ih]; rfl

private theorem cutWeight_shift (step : ℕ → Fin 3 → JoinInstruction (Fin 3))
    (j n : ℕ) (w : Fin 3 → ℝ) :
    ReplayFlow.cutWeight (fun b => step (j+b)) 0 n w = ReplayFlow.cutWeight step j n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [ReplayFlow.cutWeight,zero_add,ih]

/-- If a cut can be shadowed by shallow values, each original slot must
carry output mass. This estimate allows the shadow to follow a different
schedule before the cut. -/
private theorem mass_lower_from_shallow_shadow {g : Interpolation X}
    (hc : LowerSquareComparison g) (hs : EndpointSpeed g)
    (input : Fin 3 → X) (step : ℕ → Fin 3 → JoinInstruction (Fin 3)) (j n : ℕ) (hj : j ≤ n)
    (a i : Fin 3) (shadow : Fin 3 → X) {S : Set X} (k : ℕ)
    (hshadow : ∀ i, shadow i ∈ stage g.interp S k) {z : X} {e D R : ℝ}
    (hD : 0 < D) (hdiam : ∀ i i', dist (shadow i) (shadow i') ≤ D)
    (hclose : ∀ i, dist (ReplayFlow.values g input id step j i) (shadow i) ≤ R)
    (hgap : ∀ y ∈ stage g.interp S (k+1), e ≤ dist z y)
    (hR : R ≤ e/4) (herr : dist z (ReplayFlow.values g input id step n a) ≤ e/2) :
    e/(4*D) ≤ donorMass step n a j i := by
  let substep (l : ℕ) := step (j+l)
  let l := n-j
  let w := ReplayFlow.values g shadow id substep l a
  let y := ReplayFlow.values g input id step n a
  have hnear := replay_sup_distance hc hs (ReplayFlow.values g input id step j) shadow substep
    hclose l a
  have hy : ReplayFlow.values g (ReplayFlow.values g input id step j) id substep l a = y := by
    rw [show ReplayFlow.values g (ReplayFlow.values g input id step j) id substep l a =
      ReplayFlow.values g input id step (j+l) a from replay_values_shift g input step j l a]
    dsimp [l,y]
    rw [Nat.add_sub_of_le hj]
  change dist _ w ≤ R at hnear
  rw [hy] at hnear
  obtain ⟨p,hp,hdis⟩ := merge_slot_at_cut hc hs shadow substep 0 l a i (i+1)
    (by decide +revert) k hshadow
  simp only [zero_add,ReplayFlow.values] at hdis
  change dist w p ≤ ReplayFlow.cutWeight (fun b => step (j+b)) 0 l (ReplayFlow.targetWeight a) i *
    dist (shadow i) (shadow (i+1)) at hdis
  rw [cutWeight_shift] at hdis
  have hbound : dist w p ≤ donorMass step n a j i * D :=
    hdis.trans (mul_le_mul_of_nonneg_left (hdiam _ _) (donorMass_nonneg step n a j i))
  have hsep := hgap p hp
  change dist z y ≤ _ at herr
  apply (div_le_iff₀ (by positivity : 0 < 4*D)).2
  linarith only [hsep,hbound,hnear,herr,hR,dist_triangle z y p,dist_triangle y w p]

open private prefix_card_eq from InterpolationShortDonorSelection in
/-- After rounding weak long moves, a successful replay still needs q
exceptional layers. One surviving long gate from each of the first q
layers has controlled total minority fraction. -/
theorem interleaved_long_donor_budget {ι : Type} (H : HadamardThreeAtlas ι X)
    {K D L η R e : ℝ} (hK : 0 ≤ K) (hpin : H.pinched K) (hD : 0 < D) (hL : 0 < L)
    (hη : 0 ≤ η) (hR₀ : 0 ≤ R) (he : 0 < e) (hR : R ≤ e/4)
    (htail : donorTailError K (2*(L+2*R)) < e/4)
    (input : Fin 3 → X) (step : ℕ → Fin 3 → JoinInstruction (Fin 3))
    (m q n : ℕ) (a : Fin 3) (hq : 2*q+3 ≤ m) (z : X)
    (hround : (n : ℝ)*η*D ≤ R)
    (hdiam : ∀ i j, dist (input i) (input j) ≤ D)
    (hgap : ∀ w ∈ stage H.interpolation.interp (range input) m, e ≤ dist z w)
    (herr : dist z (ReplayFlow.values H.interpolation input id step n a) ≤ e/2) :
    ∃ P : Finset ℕ, P ⊆ survivingLongLayers H.interpolation input step L η n ∧ P.card = q ∧
      ∃ b : ℕ → Fin 3,
        (∀ j ∈ P, L < ReplayFlow.parentDistance H.interpolation input step j (b j) ∧
          η < minority (step j (b j)).fraction ∧ e/(4*D) ≤ donorMass step n a (j+1) (b j)) ∧
        (∑ j ∈ P, minority (step j (b j)).fraction) ≤ 8*D^3/(e*L^2) := by
  classical
  letI := H.complete
  letI := H.simplyConnected
  let g := H.interpolation
  let S := range input
  let s := roundWeakLong g input step L η
  let x := ReplayFlow.values g input id step
  let y := ReplayFlow.values g input id s
  let E := survivingLongLayers g input step L η n
  let L' := L+2*R
  have hL' : 0 < L' := by dsimp [L']; linarith
  obtain ⟨hc,hs⟩ : SquareComparison g K ∧ EndpointSpeed g :=
    InterpolationManifoldExactQueries.constructed_comparison H.atlas H.transitions
      H.metricRegular H.christoffelRegular H.nonpositive H.distance_eq hK
      (H.sectionalBoundsOn hpin univ)
  have hD₀ (j : ℕ) (hj : j ≤ n) (i : Fin 3) : dist (x j i) (y j i) ≤ R :=
    (roundWeakLong_dist_le hc.lower hs input step hη hdiam j i).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hη) hD.le).trans hround)
  have hyerr : dist z (y n a) ≤ e/2+R :=
    (dist_triangle z (x n a) (y n a)).trans (add_le_add herr (hD₀ n le_rfl a))
  have hin (i : Fin 3) : y 0 i ∈ stage g.interp S 0 := by
    change input i ∈ range input
    exact ⟨i,rfl⟩
  have hshort (j : ℕ) (hj : j < n) (hj' : j ∉ E) : ShortDonorLayer g L' (y j) (y (j+1)) :=
    rounded_short_layer (g := g) hc.lower hs input step hη hdiam hj hround hj'
  have hnoSmall (j : ℕ) (hj : j ≤ n) (k : ℕ) (hk : k+2 ≤ m)
      (hstage : ∀ i, y j i ∈ stage g.interp S k) (hdiam' : ∀ i b, dist (y j i) (y j b) ≤ 2*L') : False := by
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hj
    obtain ⟨w,hw,happrox⟩ := small_cut_suffix_near_stage (X := X) (ι := ι) H (r := 2*L') hK hpin
      (mul_pos (by norm_num) hL') input s j l a (S := S) k hstage hdiam'
    have h := hgap w (stage_mono _ _ hk hw)
    rw [← hl] at happrox
    change dist w (y n a) ≤ donorTailError K (2*L') at happrox
    change donorTailError K (2*L') < e/4 at htail
    linarith only [h,happrox,htail,hyerr,hR,dist_triangle z (y n a) w,dist_comm w (y n a)]
  have hcount : q ≤ E.card := by
    by_contra! h
    obtain ⟨w,hw,he'⟩ := few_long_donor_layers_near_stage H hK hpin hL' input s 0 n a (S := S) 0 E hin
      (fun j hj hj' => by simpa only [zero_add] using hshort j hj (by simpa only [zero_add] using hj'))
    have hh := hgap w (stage_mono _ _ (by omega) hw)
    simp only [zero_add] at he'
    change dist w (y n a) ≤ donorTailError K (2*L') at he'
    change donorTailError K (2*L') < e/4 at htail
    linarith only [hh,he',hyerr,hR,htail,dist_triangle z (y n a) w,dist_comm w (y n a)]
  have hE : E ⊆ Finset.range n := Finset.filter_subset _ _
  have hnorm : (Finset.range n).filter (· ∈ E) = E := by
    ext j
    exact ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨hE h,h⟩⟩
  obtain ⟨p,hp,hpcount⟩ := prefix_card_eq (E := E) (n := n) (q := q) (by rwa [hnorm])
  let P := (Finset.range p).filter (· ∈ E)
  have hP : P ⊆ E := fun j hj => (Finset.mem_filter.1 hj).2
  have hmass (j : ℕ) (hj : j ∈ P) (i : Fin 3) : e/(4*D) ≤ donorMass step n a (j+1) i := by
    have hjp : j < p := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
    let F := (Finset.range (j+1)).filter (· ∈ E)
    have hF : F ⊆ P := Finset.filter_subset_filter _ (Finset.range_mono (Nat.succ_le_of_lt hjp))
    have hFc : F.card ≤ q := (Finset.card_le_card hF).trans_eq hpcount
    have hloc (l : ℕ) (hl : l < j+1) (hnF : 0+l ∉ F) : ShortDonorLayer g L' (y (0+l)) (y (0+(l+1))) := by
      simpa only [zero_add] using hshort l (by omega)
        (fun h => hnF (by simpa [F] using And.intro hl h))
    rcases few_long_donor_layers_shallow_or_small hc.lower hs hL'.le input s 0 (j+1) 0 F hin hloc
        with hcut | ⟨v,hv,hvstage,hvdiam⟩
    · have hcut' (b : Fin 3) : y (j+1) b ∈ stage g.interp S (2*F.card+1) := by
        simpa only [zero_add] using hcut b
      refine mass_lower_from_shallow_shadow hc.lower hs input step (j+1) n (by omega) a i
        (y (j+1)) (2*F.card+1) hcut' hD (replay_diameter_le g input s hdiam (j+1))
        (hD₀ (j+1) (by omega)) (fun w hw => hgap w (stage_mono _ _ (by omega) hw)) hR herr
    · exact (hnoSmall v (by omega) (2*F.card+1) (by omega)
        (by simpa only [zero_add] using hvstage) (by simpa only [zero_add] using hvdiam)).elim
  have hex (j : ℕ) (hj : j ∈ P) : ∃ i, L < ReplayFlow.parentDistance g input step j i ∧
      η < minority (step j i).fraction := (Finset.mem_filter.1 (hP hj)).2
  have hb (j : ℕ) : ∃ i : Fin 3, j ∈ P → L < ReplayFlow.parentDistance g input step j i ∧
      η < minority (step j i).fraction := by
    by_cases hp : j ∈ P
    · obtain ⟨i,hi⟩ := hex j hp
      exact ⟨i,fun _ => hi⟩
    · exact ⟨0, fun hj => (hp hj).elim⟩
  choose b hb using hb
  refine ⟨P,hP,hpcount,b,fun j hj => ⟨(hb j hj).1,(hb j hj).2,hmass j hj _⟩,?_⟩
  let v := e*L^2/(8*D)
  have hv : 0 < v := by dsimp [v]; positivity
  have hprice (j : ℕ) (hj : j ∈ P) :
      v*minority (step j (b j)).fraction ≤ donorLayerEnergy g input step n a j := by
    let i := b j
    let t := (step j i).fraction
    let ell := ReplayFlow.parentDistance g input step j i
    have hterm : (minority t/2)*L^2 ≤ (1-(t : ℝ))*(t : ℝ)*ell^2 :=
      mul_le_mul (half_minority_le_fractionVariance t) (pow_le_pow_left₀ hL.le (hb j hj).1.le 2)
        (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr t.2.2) t.2.1)
    have hu : (e/(4*D))*((minority t/2)*L^2) ≤
        donorMass step n a (j+1) i*((1-(t : ℝ))*(t : ℝ)*ell^2) :=
      mul_le_mul (hmass j hj i) hterm (by have := minority_nonneg t; positivity)
        (donorMass_nonneg step n a (j+1) i)
    have hsingle : donorMass step n a (j+1) i*((1-(t : ℝ))*(t : ℝ)*ell^2) ≤
        donorLayerEnergy g input step n a j := by
      unfold donorLayerEnergy
      exact Finset.single_le_sum (f := fun b => donorMass step n a (j+1) b *
        ((1-(step j b).fraction.val)*(step j b).fraction.val*ReplayFlow.parentDistance g input step j b^2))
        (fun b _ => mul_nonneg (donorMass_nonneg step n a (j+1) b)
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr (step j b).fraction.2.2)
          (step j b).fraction.2.1) (sq_nonneg _))) (Finset.mem_univ i)
    rw [show v*minority (step j (b j)).fraction = (e/(4*D))*((minority t/2)*L^2) by
      dsimp [v,t,i]; ring]
    exact hu.trans hsingle
  have hP' : P ⊆ Finset.range n := hP.trans hE
  have hsum : v*(∑ j ∈ P, minority (step j (b j)).fraction) ≤ D^2 := calc
    _ = ∑ j ∈ P, v*minority (step j (b j)).fraction := Finset.mul_sum _ _ _
    _ ≤ ∑ j ∈ P, donorLayerEnergy g input step n a j := Finset.sum_le_sum hprice
    _ ≤ ∑ j ∈ Finset.range n, donorLayerEnergy g input step n a j :=
      Finset.sum_le_sum_of_subset_of_nonneg hP' (fun j _ _ => donorLayerEnergy_nonneg g input step n a j)
    _ ≤ _ := sum_donorLayerEnergy_le hc.lower input step n a (input a) (fun i => hdiam i a)
  have h : (∑ j ∈ P, minority (step j (b j)).fraction) ≤ D^2/v :=
    (le_div_iff₀ hv).2 (by rw [mul_comm]; exact hsum)
  refine h.trans_eq ?_
  dsimp [v]
  field_simp [hD.ne',he.ne',hL.ne']
  ring

set_option maxHeartbeats 650000 in
open private stage_gap_from_fraction_gap from InterpolationShortDonorSelection in
/-- The pinched witness requires both short split activity and linearly
many long joins above the rounding threshold. On the selected long layers
the mean minority fraction is at most a constant times m^(-1/6). -/
theorem pinched_interleaved_donor_budget :
    ∃ (c ρ : ℝ), 0 < c ∧ 0 < ρ ∧
      ∀ (K D : ℝ), 0 < K → 0 < D → K*D^2 ≤ 1 → ∀ N₀ : ℕ, ∃ s ≥ N₀,
        let q : ℕ := s^6
        let m : ℕ := 4*q
        let L := ρ*D/(s : ℝ)
        let e := c*K*D^3/Real.sqrt ((m : ℝ)+1)
        ∃ (M ι : Type) (d : MetricSpace M) (H : @HadamardThreeAtlas ι M d),
          letI : MetricSpace M := d
          H.pinched K ∧ ∃ S : Set M, S.ncard = 3 ∧ diam S ≤ D ∧
            ∃ N : ℕ, ∃ z ∈ stage H.interpolation.interp S N,
              ∀ (input : Fin 3 → M), range input = S →
                ∀ (step : ℕ → Fin 3 → JoinInstruction (Fin 3)) (n : ℕ) (a : Fin 3),
                  let g := H.interpolation
                  let t := ReplayFlow.trimCoincident g input step
                  (dist z (ReplayFlow.values g input id step n a) ≤ e/2 ∨
                    ∃ (ref : ℕ → Fin 3 → M) (o : M) (R C : ℝ), ref 0 = input ∧ ref n a = z ∧
                      0 ≤ C ∧ 2*R*C < 1 ∧ C/(1-2*R*C)*R^2 ≤ e/2 ∧ (∀ j i, dist (ref j i) o ≤ R) ∧
                      ∀ j i, let r := step j i
                        ∃ y', g.interp (ref j r.left) y' r.fraction = ref (j+1) i ∧
                          dist y' (ref j r.right) ≤ C*(1-r.fraction.val)*dist (ref j r.left) (ref j r.right)^2) →
                    (∀ α r : ℝ, 0 ≤ α → 0 < r → (n : ℝ)*α ≤ (m : ℝ)/16 →
                      8*D^2 ≤ r^2*(m : ℝ) →
                      (m : ℝ)/4 < ReplayFlow.total t (ReplayFlow.activeShort g input t α r)
                        n (ReplayFlow.targetWeight a)) ∧
                    ∀ η : ℝ, 0 ≤ η → (n : ℝ)*η*D ≤ e/4 →
                      ∃ P : Finset ℕ, P ⊆ Finset.range n ∧ P.card = q ∧ ∃ b : ℕ → Fin 3,
                        (∀ j ∈ P, L < ReplayFlow.parentDistance g input step j (b j) ∧
                          η < minority (step j (b j)).fraction ∧
                          e/(4*D) ≤ donorMass step n a (j+1) (b j)) ∧
                        (∑ j ∈ P, minority (step j (b j)).fraction) ≤
                          (q : ℝ)*(24/(c*ρ^2*K*D^2*(s : ℝ))) := by
  obtain ⟨c,B,hc,hB,hw⟩ := linear_depth_fraction_variance_witness
  let ρ := min (1/3 : ℝ) (c/1000)
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ₁ : ρ ≤ 1/3 := min_le_left _ _
  have hρ₂ : ρ ≤ c/1000 := min_le_right _ _
  refine ⟨c,ρ,hc,hρ,?_⟩
  intro K D hK hD hKD N₀
  obtain ⟨b,hb⟩ := exists_nat_gt (c/ρ)
  let s := b+N₀+2
  have hs : 2 ≤ s := by dsimp [s]; omega
  have hsN : N₀ ≤ s := by dsimp [s]; omega
  have hsb : (b : ℝ) ≤ s := by exact_mod_cast (show b ≤ s by dsimp [s]; omega)
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hs₀ : 0 < (s : ℝ) := zero_lt_one.trans_le hsR
  let q := s^6
  let m := 4*q
  have hq : 2 ≤ q := hs.trans (Nat.le_self_pow (by decide : 6 ≠ 0) s)
  have hqm : 2*q+3 ≤ m := by dsimp [m]; omega
  let L := ρ*D/(s : ℝ)
  have hL : 0 < L := by dsimp [L]; positivity
  let e := c*K*D^3/Real.sqrt ((m : ℝ)+1)
  have he : 0 < e := by dsimp [e]; positivity
  have hroot₁ : 2*(s : ℝ)^3 ≤ Real.sqrt ((m : ℝ)+1) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    push_cast [m,q]
    nlinarith
  have hroot₂ : Real.sqrt ((m : ℝ)+1) ≤ 3*(s : ℝ)^3 := by
    apply (Real.sqrt_le_left (by positivity)).2
    have hs6 : (1 : ℝ) ≤ (s : ℝ)^6 := one_le_pow₀ hsR
    push_cast [m,q]
    nlinarith only [hs6]
  have he₁ : c*K*D^3/(3*(s : ℝ)^3) ≤ e :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hroot₂
  have heL : e ≤ L := by
    apply (div_le_div_of_nonneg_left (by positivity : 0 ≤ c*K*D^3) (by positivity) hroot₁).trans
    have hsρ : c < ρ*s := by linarith only [(div_lt_iff₀ hρ).1 (hb.trans_le hsb)]
    have hss : (s : ℝ) ≤ (s : ℝ)^2 := by
      simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hsR hs₀.le
    have hmul : c*K*D^2 ≤ 2*ρ*(s : ℝ)^2 := by
      have h₁ := mul_le_mul_of_nonneg_left hKD hc.le
      have h₂ := mul_le_mul_of_nonneg_left hss hρ.le
      linarith only [h₁,h₂,hsρ,show 0 ≤ ρ*(s : ℝ)^2 by positivity]
    dsimp [L]
    apply (div_le_div_iff₀ (by positivity : 0 < 2*(s : ℝ)^3) hs₀).2
    have h := mul_le_mul_of_nonneg_right hmul (show 0 ≤ D*(s : ℝ) by positivity)
    nlinarith only [h]
  have h3L : 3*L ≤ D := by
    dsimp [L]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hs₀).2
    nlinarith only [mul_le_mul_of_nonneg_right hρ₁ hD.le,
      mul_le_mul_of_nonneg_left hsR hD.le]
  have htail : donorTailError K (2*(L+2*(e/4))) < e/4 := by
    let r := 2*(L+2*(e/4))
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hrL : r ≤ 3*L := by dsimp [r]; linarith only [heL]
    have hfactor : 1+K*r^2/3 ≤ 2 := by
      have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr (hrL.trans h3L) 2) hK.le
      linarith only [hsq,hKD]
    have hρsq : ρ^2 ≤ 1/9 := by nlinarith only [pow_le_pow_left₀ hρ.le hρ₁ 2]
    have hρcube : ρ^3 ≤ c/9000 := by
      have hm := mul_le_mul_of_nonneg_left hρsq hρ.le
      nlinarith only [hm,hρ₂]
    calc
      donorTailError K r ≤ (5/3 : ℝ)*2*K*r^3 := by
        unfold donorTailError
        have h := mul_le_mul_of_nonneg_right hfactor (show 0 ≤ (5/3 : ℝ)*K*r^3 by positivity)
        nlinarith only [h]
      _ ≤ (5/3 : ℝ)*2*K*(3*L)^3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrL _) (by positivity)
      _ = 90*K*D^3*ρ^3/(s : ℝ)^3 := by dsimp [L]; ring
      _ ≤ 90*K*D^3*(c/9000)/(s : ℝ)^3 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hρcube (by positivity)) (by positivity)
      _ < e/4 := by
        rw [show 90*K*D^3*(c/9000)/(s : ℝ)^3 = (c*K*D^3/(3*(s : ℝ)^3))*3/100 by ring]
        linarith only [he₁,he]
  obtain ⟨M,ι,d,H,hpin,S,hcard,hdiam,z,hz,hgap⟩ := hw K D hK hD hKD m (by omega)
  letI : MetricSpace M := d
  letI := H.complete
  letI := H.simplyConnected
  let g := H.interpolation
  obtain ⟨hcompare,hspeed⟩ : SquareComparison g K ∧ EndpointSpeed g :=
    InterpolationManifoldExactQueries.constructed_comparison H.atlas H.transitions
      H.metricRegular H.christoffelRegular H.nonpositive H.distance_eq hK.le
      (H.sectionalBoundsOn hpin univ)
  refine ⟨s,hsN,M,ι,d,H,hpin,S,hcard,hdiam,B*(m+1),z,hz,?_⟩
  intro input hinput step n a g' t hsuccess
  have herr : dist z (ReplayFlow.values g input id step n a) ≤ e/2 := by
    rcases hsuccess with h | ⟨ref,o,R,C,hseed,hend,hC,hsmall,hε,hball,hendpoints⟩
    · exact h
    · have hcost := ReplayFlow.reference_defect_le_of_endpoint_tolerance
        hcompare.lower hspeed ref step n a hC hsmall hball hendpoints
      have htotal := ReplayFlow.target_dist_le_total_referenceDefect
        hcompare.lower hspeed (ref 0) step ref n a
      calc
        _ = dist (ref n a) (ReplayFlow.values g (ref 0) id step n a) := by rw [hseed,hend]
        _ ≤ _ := htotal.trans (hcost.trans hε)
  have hf : Bornology.IsBounded S := hinput ▸ (Set.finite_range input).isBounded
  have hD' (i j : Fin 3) : dist (input i) (input j) ≤ D :=
    (dist_le_diam_of_mem hf (hinput ▸ ⟨i,rfl⟩) (hinput ▸ ⟨j,rfl⟩)).trans hdiam
  rw [← hinput] at hgap
  constructor
  · intro α r hα hr hsmall hscale
    have hb : (m : ℝ)/4 < ReplayFlow.total t (ReplayFlow.fractionCost t) n (ReplayFlow.targetWeight a) := by
      by_contra! hv
      rw [← ReplayFlow.expanded_target_splitVariance input t] at hv
      have hh := hgap _ (ReplayFlow.expanded_leaves input t n a) hv
      rw [ReplayFlow.expanded_value, ReplayFlow.trimCoincident_values] at hh
      change e ≤ dist z (ReplayFlow.values g input id step n a) at hh
      linarith only [hh,herr,he]
    exact ReplayFlow.activeShort_gt_of_fraction_budget g hcompare.lower input t n a
      (fun i => hD' i a) hα hr hsmall hscale
      (fun j i h => ReplayFlow.trimCoincident_fraction_eq_zero g input step j i (dist_eq_zero.mp h)) hb
  · intro η hη hround
    obtain ⟨P,hP,hcard,b,hb,hbSum⟩ := interleaved_long_donor_budget H hK.le hpin hD hL
      hη (by positivity) he le_rfl htail input step m q n a hqm z hround hD'
      (fun w hw => stage_gap_from_fraction_gap hgap le_rfl hw) herr
    refine ⟨P,hP.trans (Finset.filter_subset _ _),hcard,b,hb,hbSum.trans ?_⟩
    calc
      _ ≤ 8*D^3/((c*K*D^3/(3*(s : ℝ)^3))*L^2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_right he₁ (sq_nonneg _))
      _ = _ := by
        dsimp [L,q]
        push_cast
        field_simp [hc.ne',hρ.ne',hK.ne',hD.ne',hs₀.ne']
        ring

/-- At least half of a selected family lies below twice the upper bound
on its mean minority fraction. -/
theorem half_selected_donors_le_twice_mean (P : Finset ℕ) (f : ℕ → ℝ) {A : ℝ}
    (hA : 0 < A) (hnon : ∀ j ∈ P, 0 ≤ f j) (hmean : (∑ j ∈ P, f j) ≤ (P.card : ℝ)*A) :
    (P.card : ℝ) ≤ 2*((P.filter (fun j => f j ≤ 2*A)).card : ℝ) := by
  classical
  let Q := P.filter (fun j => f j ≤ 2*A)
  let T := P.filter (fun j => ¬f j ≤ 2*A)
  have hcard : Q.card+T.card = P.card :=
    Finset.filter_card_add_filter_neg_card_eq_card (s := P) _
  have hcR : (Q.card : ℝ)+(T.card : ℝ) = P.card := by exact_mod_cast hcard
  have hlower : (T.card : ℝ)*(2*A) ≤ (P.card : ℝ)*A := calc
    _ = ∑ _ ∈ T, (2*A) := by simp
    _ ≤ ∑ j ∈ T, f j := Finset.sum_le_sum fun j hj =>
      le_of_lt (lt_of_not_ge ((Finset.mem_filter.1 hj).2))
    _ ≤ ∑ j ∈ P, f j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun j hj _ => hnon j hj)
    _ ≤ _ := hmean
  have h := (mul_le_mul_right hA).1 (show 2*(T.card : ℝ)*A ≤ (P.card : ℝ)*A by
    linarith only [hlower])
  linarith only [h,hcR]

end KKM.InterpolationSharpness
