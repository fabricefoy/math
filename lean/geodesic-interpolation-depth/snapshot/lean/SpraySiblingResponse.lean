import SprayTreeReweighting
import SprayTreeCutoffError

/-! Root selection and the limits of subtree estimates for fixed-ratio join trees. -/

open scoped unitInterval Topology
open Filter

namespace KKM.SpraySiblingResponse

open SprayAuxiliaryIntervals (chord)

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Recipe (E F : Type*) := InterpolationTreeClipping.Tree (E × F)

def root (P : E → F) (T : Recipe E F) : E × F :=
  T.evalJoin (fun p q t => chord P p q t)

def Valid (P : E → F) (allows : (E × F) → (E × F) → Prop) (S : Set (E × F)) :
    Recipe E F → Prop
  | .leaf p => p ∈ S
  | .join _ l r => Valid P allows S l ∧ Valid P allows S r ∧ allows (root P l) (root P r)

inductive Contains {X : Type*} (U : InterpolationTreeClipping.Tree X) : InterpolationTreeClipping.Tree X → Prop
  | self : Contains U U
  | left {t : I} {l r} (ht : (t : ℝ) < 1) : Contains U l → Contains U (.join t l r)
  | right {t : I} {l r} (ht : 0 < (t : ℝ)) : Contains U r → Contains U (.join t l r)

/-- The physical normal coordinate can differ from the corrected normal by a
function of the projection. -/
def allowsRatio (N : E × F → F) (L : ℝ) (p q : E × F) : Prop :=
  p.1 = q.1 ∨ ‖N q - N p‖ ≤ L * ‖q.1 - p.1‖

theorem vertical_chord (P : E → F) (hP : P 0 = 0) (p q : E × F)
    (hx : p.1 = q.1) (t : ℝ) :
    chord P p q t = (p.1, (1-t) • p.2+t • q.2) := by
  apply Prod.ext
  · change (1-t) • p.1 + t • q.1 = p.1
    rw [← hx]
    module
  · simp [chord, ← hx, hP]

/-- Insert any admissible tree at the same projection with arbitrarily small
change of the root, while retaining it at positive weight. -/
theorem insert_near_root (P : E → F) (hP : P 0 = 0) (N : E × F → F) (L : ℝ)
    (S : Set (E × F)) {T U : Recipe E F}
    (hT : Valid P (allowsRatio N L) S T) (hU : Valid P (allowsRatio N L) S U)
    (hx : (root P T).1 = (root P U).1) {ε : ℝ} (hε : 0 < ε) :
    ∃ W, Valid P (allowsRatio N L) S W ∧ Contains U W ∧
      (root P W).1 = (root P T).1 ∧ ‖(root P W).2 - (root P T).2‖ < ε := by
  let D := ‖(root P U).2 - (root P T).2‖
  let a := min (1/2 : ℝ) (ε / (1+D))
  have ha : 0 < a := lt_min (by norm_num) (div_pos hε (by dsimp [D]; positivity))
  have ha1 : a ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let t : I := ⟨a,ha.le,ha1⟩
  have hroot : root P (.join t T U) =
      ((root P T).1,(1-a) • (root P T).2+a • (root P U).2) := by
    change chord P (root P T) (root P U) a = _
    exact vertical_chord P hP _ _ hx _
  refine ⟨.join t T U, ⟨hT,hU,Or.inl hx⟩, .right ha .self, ?_, ?_⟩
  · simp [hroot]
  · rw [hroot]
    change ‖((1-a) • (root P T).2+a • (root P U).2)-(root P T).2‖ < ε
    rw [show ((1-a) • (root P T).2+a • (root P U).2)-(root P T).2 =
      a • ((root P U).2-(root P T).2) by module, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    change a*D < ε
    have hD : 0 ≤ D := norm_nonneg _
    calc
      a*D < a*(1+D) := mul_lt_mul_of_pos_left (by linarith) ha
      _ ≤ (ε/(1+D))*(1+D) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = ε := div_mul_cancel₀ _ (by positivity)

/-- A leaf or a split with distinct projections and two positive weights. -/
def ReducedRoot (P : E → F) : Recipe E F → Prop
  | .leaf _ => True
  | .join t l r => 0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ (root P l).1 ≠ (root P r).1

/-- Climb out of vertical and zero-weight root joins without decreasing any
chosen linear normal objective at that projection. -/
theorem select_root (P : E → F) (hP : P 0 = 0)
    (allows : (E × F) → (E × F) → Prop) (S : Set (E × F))
    (score : F →ₗ[ℝ] ℝ) (T : Recipe E F) (hT : Valid P allows S T) :
    ∃ U, Valid P allows S U ∧ Contains U T ∧ ReducedRoot P U ∧
      (root P U).1 = (root P T).1 ∧ score (root P T).2 ≤ score (root P U).2 := by
  induction T with
  | leaf p => exact ⟨.leaf p,hT,.self,trivial,rfl,le_rfl⟩
  | join t l r il ir =>
    obtain ⟨hl,hr,ha⟩ := hT
    by_cases h0 : (t : ℝ) = 0
    · have H : root P (.join t l r) = root P l := by
        change chord P (root P l) (root P r) t = _
        simp [chord,h0]
      obtain ⟨U,hU,hC,hR,hx,hs⟩ := il hl
      exact ⟨U,hU,.left (t:=t) (by linarith) hC,hR,by simpa only [H] using hx,by simpa only [H] using hs⟩
    by_cases h1 : (t : ℝ) = 1
    · have H : root P (.join t l r) = root P r := by
        change chord P (root P l) (root P r) t = _
        simp [chord,h1]
      obtain ⟨U,hU,hC,hR,hx,hs⟩ := ir hr
      exact ⟨U,hU,.right (t:=t) (by linarith) hC,hR,by simpa only [H] using hx,by simpa only [H] using hs⟩
    have ht₀ : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm h0)
    have ht₁ : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 h1
    by_cases hx : (root P l).1 = (root P r).1
    · have H : root P (.join t l r) = ((root P l).1,
          (1-(t : ℝ)) • (root P l).2+(t : ℝ) • (root P r).2) := by
        change chord P (root P l) (root P r) t = _
        exact vertical_chord P hP _ _ hx _
      have hs : score (root P (.join t l r)).2 =
          (1-(t : ℝ))*score (root P l).2+(t : ℝ)*score (root P r).2 := by
        simp [H,map_add,map_smul,smul_eq_mul]
      rcases le_total (score (root P l).2) (score (root P r).2) with h | h
      · obtain ⟨U,hU,hC,hR,hu,hu'⟩ := ir hr
        refine ⟨U,hU,.right ht₀ hC,hR,by rw [hu,H,hx],?_⟩
        rw [hs]
        have hh := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht₁.le)
        linarith only [hh,hu']
      · obtain ⟨U,hU,hC,hR,hu,hu'⟩ := il hl
        refine ⟨U,hU,.left ht₁ hC,hR,by rw [hu,H],?_⟩
        rw [hs]
        have hh := mul_le_mul_of_nonneg_left h ht₀.le
        linarith only [hh,hu']
    · exact ⟨.join t l r,⟨hl,hr,ha⟩,.self,⟨ht₀,ht₁,hx⟩,rfl,le_rfl⟩

/-- Normal values of finite recipes over the exact projection. -/
def fiber (P : E → F) (allows : (E × F) → (E × F) → Prop) (S : Set (E × F))
    (x : E) (keep : Recipe E F → Prop) : Set F :=
  {z | ∃ T, Valid P allows S T ∧ (root P T).1 = x ∧ (root P T).2 = z ∧ keep T}

/-- Every endpoint of the exact upper interval can be approached by recipes whose
root is reduced. The choice of sign selects either auxiliary endpoint. -/
theorem upper_endpoint_in_reduced_closure (P : E → ℝ × ℝ) (hP : P 0 = 0)
    (allows : (E × (ℝ × ℝ)) → (E × (ℝ × ℝ)) → Prop)
    (S : Set (E × (ℝ × ℝ))) (x : E) (z : ℝ × ℝ) (sign M : ℝ)
    (hsign : |sign| = 1)
    (K : Set (ℝ × ℝ)) (hK : K = closure (fiber P allows S x (fun _ => True)))
    (hcompact : IsCompact K) (hz : z ∈ K)
    (hM : ∀ w ∈ K, |w.1| ≤ M) (hroof : ∀ w ∈ K, w.2 ≤ z.2)
    (hedge : ∀ w ∈ K, w.2 = z.2 → sign*w.1 ≤ sign*z.1) :
    z ∈ closure (fiber P allows S x (ReducedRoot P)) := by
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have he₁ (n : ℕ) : e n ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    simp
  let score (n : ℕ) : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.snd ℝ ℝ ℝ + (e n*sign) • LinearMap.fst ℝ ℝ ℝ
  have hscore (n : ℕ) (w : ℝ × ℝ) : score n w = w.2+e n*(sign*w.1) := by
    simp [score,smul_eq_mul,mul_assoc]
  have hchoose (n : ℕ) :
      ∃ w ∈ fiber P allows S x (ReducedRoot P),
        z.2+e n*(sign*z.1)-(e n)^2 ≤ w.2+e n*(sign*w.1) := by
    rw [hK, Metric.mem_closure_iff] at hz
    obtain ⟨v,⟨T,hT,hx,hv,_⟩,hd⟩ := hz ((e n)^2/2) (by positivity)
    obtain ⟨U,hU,_,hR,hx',hs⟩ := select_root P hP allows S (score n) T hT
    refine ⟨(root P U).2,⟨U,hU,hx'.trans hx,rfl,hR⟩,?_⟩
    rw [hv,hscore,hscore] at hs
    rw [dist_eq_norm] at hd
    have hA : |z.1-v.1| < (e n)^2/2 := (norm_fst_le (z-v)).trans_lt hd
    have hB : |z.2-v.2| < (e n)^2/2 := (norm_snd_le (z-v)).trans_lt hd
    have ha : sign*z.1-sign*v.1 ≤ (e n)^2/2 := by
      rw [← mul_sub]
      calc
        _ ≤ |sign*(z.1-v.1)| := le_abs_self _
        _ = |z.1-v.1| := by rw [abs_mul,hsign,one_mul]
        _ ≤ _ := hA.le
    have hh := mul_le_mul_of_nonneg_left ha (he n).le
    have hsmall := mul_le_mul_of_nonneg_right (he₁ n) (show 0 ≤ (e n)^2/2 by positivity)
    linarith only [hh,hsmall,hs,(le_abs_self (z.2-v.2)).trans hB.le]
  choose w hw hs using hchoose
  have hmem (n : ℕ) : w n ∈ K := by
    rw [hK]
    obtain ⟨T,hT,hx',hz',_⟩ := hw n
    exact subset_closure ⟨T,hT,hx',hz',trivial⟩
  obtain ⟨v,hv,φ,hφ,hlim⟩ := hcompact.isSeqCompact hmem
  have he0 : Tendsto (e ∘ φ) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hA (a : ℝ × ℝ) (ha : a ∈ K) : sign*a.1 ≤ M := by
    calc
      _ ≤ |sign*a.1| := le_abs_self _
      _ = |a.1| := by rw [abs_mul,hsign,one_mul]
      _ ≤ _ := hM _ ha
  have hB : z.2 ≤ v.2 := by
    have ht : Tendsto (fun n => (w (φ n)).2+e (φ n)*M-e (φ n)*(sign*z.1)+(e (φ n))^2)
        atTop (𝓝 v.2) := by
      have hh := ((continuous_snd.tendsto v).comp hlim).add (he0.mul_const M)
      have hh' := (hh.sub (he0.mul_const (sign*z.1))).add (he0.pow 2)
      simpa [Function.comp_def] using hh'
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds ht
    intro n
    have hh := mul_le_mul_of_nonneg_left (hA _ (hmem (φ n))) (he (φ n)).le
    linarith only [hs (φ n),hh]
  have hV : v.2 = z.2 := (hroof _ hv).antisymm hB
  have hA' : sign*z.1 ≤ sign*v.1 := by
    have ht : Tendsto (fun n => sign*(w (φ n)).1+e (φ n)) atTop (𝓝 (sign*v.1)) := by
      have hh := (((continuous_fst.tendsto v).comp hlim).const_mul sign).add he0
      simpa [Function.comp_def] using hh
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds ht
    intro n
    have hh : e (φ n)*(sign*z.1) ≤ e (φ n)*(sign*(w (φ n)).1+e (φ n)) := by
      nlinarith only [hs (φ n),hroof _ (hmem (φ n))]
    exact le_of_mul_le_mul_left hh (he (φ n))
  have hn : sign ≠ 0 := by
    intro h
    simp [h] at hsign
  have hvz : v = z :=
    Prod.ext (mul_left_cancel₀ hn (le_antisymm (hedge v hv hV) hA')) hV
  rw [← hvz]
  exact isClosed_closure.mem_of_tendsto hlim
    (Eventually.of_forall fun n => subset_closure (hw (φ n)))

/-- The same insertion can have a reduced root. A continuous family of seeds
keeps the output projection fixed and a strict long-join margin persists. -/
theorem insert_with_reduced_root (P : E → F) (N : E × F → F) (L : ℝ)
    (S : Set (E × F)) (U : Recipe E F) (hU : Valid P (allowsRatio N L) S U)
    (seed : ℝ → E × F) (hseed : ContinuousAt seed 0) (hN : Continuous N)
    (hP : ContinuousAt P ((root P U).1-(seed 0).1))
    (hx : (seed 0).1 ≠ (root P U).1)
    (hmargin : ‖N (root P U)-N (seed 0)‖ < L*‖(root P U).1-(seed 0).1‖)
    (hreal : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∃ T, Valid P (allowsRatio N L) S T ∧ root P T = seed t)
    (hproj : ∀ᶠ t : ℝ in 𝓝[>] 0, (chord P (seed t) (root P U) t).1 = (seed 0).1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ W, Valid P (allowsRatio N L) S W ∧ Contains U W ∧ ReducedRoot P W ∧
      (root P W).1 = (seed 0).1 ∧ ‖(root P W).2-(seed 0).2‖ < ε := by
  let v := root P U
  have hu : ContinuousAt (fun t => v.1-(seed t).1) 0 := continuousAt_const.sub hseed.fst
  have hkeep : ∀ᶠ t : ℝ in 𝓝 0, (seed t).1 ≠ v.1 :=
    hseed.fst.tendsto.eventually_ne hx
  have hallow : ∀ᶠ t : ℝ in 𝓝 0, ‖N v-N (seed t)‖ < L*‖v.1-(seed t).1‖ :=
    ((continuousAt_const.sub (hN.continuousAt.comp hseed)).norm.tendsto.eventually_lt
      (hu.norm.const_mul L) hmargin)
  have hb : ContinuousAt (fun t : ℝ => P (v.1-(seed t).1)) 0 := by
    change ContinuousAt (P ∘ fun t : ℝ => v.1-(seed t).1) 0
    exact hP.tendsto.comp hu.tendsto
  have hch : ContinuousAt (fun t : ℝ => (chord P (seed t) v t).2) 0 := by
    change ContinuousAt (fun t : ℝ => (1-t) • (seed t).2+t • v.2+
      (t*(1-t)) • P (v.1-(seed t).1)) 0
    have h1 : ContinuousAt (fun t : ℝ => 1-t) 0 := continuousAt_const.sub continuousAt_id
    exact ((h1.smul hseed.snd).add (continuousAt_id.smul continuousAt_const)).add
      ((continuousAt_id.mul h1).smul hb)
  have hdist : ContinuousAt (fun t : ℝ => ‖(chord P (seed t) v t).2-(seed 0).2‖) 0 :=
    (hch.sub continuousAt_const).norm
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ‖(chord P (seed t) v t).2-(seed 0).2‖ < ε :=
    hdist.tendsto.eventually_lt_const (by simpa [chord] using hε)
  have ht₁ : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), t < 1 := eventually_lt_nhds (by norm_num)
  have hgood : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ W, Valid P (allowsRatio N L) S W ∧
      Contains U W ∧ ReducedRoot P W ∧ (root P W).1 = (seed 0).1 ∧
      ‖(root P W).2-(seed 0).2‖ < ε := by
    filter_upwards [hreal,hproj,hkeep.filter_mono nhdsWithin_le_nhds,
      hallow.filter_mono nhdsWithin_le_nhds,hnear.filter_mono nhdsWithin_le_nhds,
      ht₁.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with
      t ⟨T,hT,hT'⟩ hp hk ha hn ht₁' ht₀
    have ht₀' : 0 < t := ht₀
    let τ : I := ⟨t, ht₀'.le, ht₁'.le⟩
    have hW : root P (.join τ T U) = chord P (seed t) v t := by
      change chord P (root P T) (root P U) t = _
      rw [hT']
    refine ⟨.join τ T U,⟨hT,hU,Or.inr ?_⟩,.right ht₀' .self,
      ⟨ht₀',ht₁',?_⟩,by rw [hW]; exact hp,by rw [hW]; exact hn⟩
    · simpa only [hT'] using ha.le
    · simpa only [hT'] using hk
  obtain ⟨_,h⟩ := hgood.exists
  exact h

/-- At unchanged projections the bend cancels, so a common sibling response
costs no ratio slack and only the response difference enters the test. -/
theorem sibling_replacement (P : E → F) (Q : E → F) {L m t : ℝ}
    (p q : E × F) (a b : F)
    (hslack : ‖(q.2+Q q.1)-(p.2+Q p.1)‖ + m ≤ L*‖q.1-p.1‖)
    (hd : ‖b-a‖ ≤ m) :
    allowsRatio (fun x => x.2+Q x.1) L (p.1,p.2+a) (q.1,q.2+b) ∧
      (chord P (p.1,p.2+a) (q.1,q.2+b) t).2 - (chord P p q t).2 =
        (1-t) • a+t • b := by
  constructor
  · right
    change ‖(q.2+b+Q q.1)-(p.2+a+Q p.1)‖ ≤ _
    rw [show (q.2+b+Q q.1)-(p.2+a+Q p.1) =
      ((q.2+Q q.1)-(p.2+Q p.1))+(b-a) by abel]
    exact (norm_add_le _ _).trans ((add_le_add_left hd _).trans hslack)
  · simp only [chord]
    module


/-- The distance of the two exact upper intervals is attained, and only
the facing endpoints contribute when the intervals are disjoint. -/
theorem interval_gap {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    let gap := max 0 (max (c-b) (a-d))
    (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, gap ≤ |y-x|) ∧
      ∃ x ∈ Set.Icc a b, ∃ y ∈ Set.Icc c d, |y-x| = gap := by
  dsimp only
  refine ⟨?_,?_⟩
  · intro x hx y hy
    exact max_le (abs_nonneg _) (max_le
      ((sub_le_sub hy.1 hx.2).trans (le_abs_self _))
      ((sub_le_sub hx.1 hy.2).trans (by rw [← abs_sub_comm]; exact le_abs_self _)))
  by_cases hbc : b < c
  · refine ⟨b,⟨hab,le_rfl⟩,c,⟨le_rfl,hcd⟩,?_⟩
    rw [abs_of_pos (sub_pos.mpr hbc), max_eq_left (show a-d ≤ c-b by linarith),
      max_eq_right (sub_nonneg.mpr hbc.le)]
  by_cases hda : d < a
  · refine ⟨a,⟨le_rfl,hab⟩,d,⟨hcd,le_rfl⟩,?_⟩
    rw [abs_of_neg (sub_neg.mpr hda), max_eq_right (show c-b ≤ a-d by linarith),
      max_eq_right (sub_nonneg.mpr hda.le)]
    ring
  · have hb : max a c ≤ b := max_le hab (le_of_not_gt hbc)
    have hd : max a c ≤ d := max_le (le_of_not_gt hda) hcd
    exact ⟨max a c,⟨le_max_left _ _,hb⟩,max a c,⟨le_max_right _ _,hd⟩,
      by rw [sub_self, abs_zero, max_eq_left (max_le
        (sub_nonpos.mpr (le_of_not_gt hbc)) (sub_nonpos.mpr (le_of_not_gt hda)))]⟩

open SprayTreeReweighting in
/-- The actual sibling response difference, after subtracting the original
difference, has unbounded size relative to the original projected separation. -/
theorem actual_response_diverges {e : ℝ} (he : 8+e ≠ 0) (he' : 16+e ≠ 0)
    (ht : apexFraction e ≠ 0) (hd : discrepancy e ≠ 0) (C : ℝ) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), C*|δ/2| <
      |(aux (rightTree e δ)-aux (rightTree 0 δ)) -
        (aux (leftTree e 0)-aux (leftTree 0 0))| := by
  let f (δ : ℝ) := (aux (rightTree e δ)-aux (rightTree 0 δ)) -
        (aux (leftTree e 0)-aux (leftTree 0 0))
  have hf : ContinuousAt f 0 :=
    ((right_aux_continuous he he' ht).sub
      (right_aux_continuous (by norm_num) (by norm_num) (by norm_num [apexFraction]))).sub
      continuousAt_const
  have hzero : f 0 = discrepancy e := by
    have hp := project_both he he' 0
    have H := (difference he he').1
    dsimp only [f]
    rw [coincident]
    unfold aux
    rw [hp.1,hp.2]
    linarith only [H]
  have hc : ContinuousAt (fun δ : ℝ => C*|δ/2|) 0 := by fun_prop
  have h := (hf.abs.sub hc).tendsto.eventually_const_lt
    (show 0 < |f 0|-C*|(0 : ℝ)/2| by simpa [hzero] using abs_pos.mpr hd)
  filter_upwards [h] with δ hh
  change 0 < |f δ|-C*|δ/2| at hh
  dsimp [f] at hh
  linarith only [hh]

end
end KKM.SpraySiblingResponse

#print axioms KKM.SpraySiblingResponse.insert_near_root
#print axioms KKM.SpraySiblingResponse.select_root
#print axioms KKM.SpraySiblingResponse.sibling_replacement

#print axioms KKM.SpraySiblingResponse.upper_endpoint_in_reduced_closure

#print axioms KKM.SpraySiblingResponse.insert_with_reduced_root

#print axioms KKM.SpraySiblingResponse.actual_response_diverges

#print axioms KKM.SpraySiblingResponse.interval_gap
