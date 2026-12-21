import StationaryNormalizationSymbol
import EinsteinFourJetTaylor
import AnalyticCurvatureJets
import NonlinearRicciPullback

open Filter Set
open scoped Topology BigOperators Matrix
set_option maxHeartbeats 2000000
noncomputable section
namespace KKM.StationaryPullbackCancellation
open CoordinateMetricJet GaussianMetricPullback EinsteinFourJetTaylor
open StationaryNormalizationSymbol AnalyticDirectionalJets ShortGeodesicChart
open private KKM.NormalCurvaturePolynomial.D_coord from NormalCurvaturePolynomial
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Fourth-order Taylor coefficients of one output component. -/
def outputJet (S : I → I → I → I → I → ℝ) (i : I) : FourthPart I :=
  fun a b c d _ _ => S a b c d i

private theorem quartic_component (S : I → I → I → I → I → ℝ) (i : I) :
    (fun x => quarticChart S x i) =
      fun x => x i - correction 0 0 (outputJet S i) x i i := by
  funext x
  change x i - (∑ a, ∑ b, ∑ c, ∑ d, S a b c d i * x a * x b * x c * x d) / 24 =
    x i - ((∑ a, x a * ∑ b, x b * (0 / 2)) +
      (∑ a, x a * ∑ b, x b * ∑ c, x c * (0 / 6)) +
      (∑ a, x a * ∑ b, x b * ∑ c, x c * ∑ d, x d * (S a b c d i / 24)))
  simp only [zero_div, mul_zero, Finset.sum_const_zero, zero_add]
  congr 1
  simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  ring

private theorem coord_D (a i : I) : D a (fun x : Coords I => x i) =
    fun _ => if a = i then 1 else 0 := by
  funext x
  exact KKM.NormalCurvaturePolynomial.D_coord a i x

private theorem coord_D2 (a b i : I) : D2 a b (fun x : Coords I => x i) = 0 := by
  rw [D2, coord_D, D_const]

private theorem outputJet_symm (S : I → I → I → I → I → ℝ) (i : I)
    (h₁ : ∀ a b c d e, S a b c d e = S b a c d e)
    (h₂ : ∀ a b c d e, S a b c d e = S a c b d e)
    (h₃ : ∀ a b c d e, S a b c d e = S a b d c e) :
    FourthSymm (outputJet S i) := by
  intro a b c d j k
  exact ⟨h₁ _ _ _ _ _, h₂ _ _ _ _ _, h₃ _ _ _ _ _⟩

private theorem corr_analytic (S : I → I → I → I → I → ℝ) (i : I) (x : Coords I) :
    AnalyticAt ℝ (fun y => correction 0 0 (outputJet S i) y i i) x :=
  correction_analytic (x := fun y : Coords I => y)
    (A := fun _ => (0 : MetricSecondPart I)) (C := fun _ => 0)
    (B := fun _ => outputJet S i) analyticAt_id
    (fun _ _ _ _ => analyticAt_const) (fun _ _ _ _ _ => analyticAt_const)
    (fun _ _ _ _ _ _ => analyticAt_const) i i

private theorem corr_parts (S : I → I → I → I → I → ℝ) (i : I)
    (hB : FourthSymm (outputJet S i)) (a b c d : I) :
    D a (fun x => correction 0 0 (outputJet S i) x i i) 0 = 0 ∧
    D2 a b (fun x => correction 0 0 (outputJet S i) x i i) 0 = 0 ∧
    D3 a b c (fun x => correction 0 0 (outputJet S i) x i i) 0 = 0 ∧
    D2 a b (D2 c d (fun x => correction 0 0 (outputJet S i) x i i)) 0 = S a b c d i := by
  have hA : SecondSymm (0 : MetricSecondPart I) := by intro a b i j; rfl
  have hC : ThirdSymm (0 : ThirdPart I) := by intro a b c i j; exact ⟨rfl, rfl⟩
  exact correction_partials hA hC hB a b c d i i

/-- The chart agrees with the identity through third order, and its fourth
coordinate derivative is minus the supplied symmetric symbol. -/
theorem quarticChart_partials (S : I → I → I → I → I → ℝ) (i a b c d : I)
    (hB : FourthSymm (outputJet S i)) :
    D a (fun x => quarticChart S x i) 0 = (if a = i then 1 else 0) ∧
    D2 a b (fun x => quarticChart S x i) 0 = 0 ∧
    D3 a b c (fun x => quarticChart S x i) 0 = 0 ∧
    D2 a b (D2 c d (fun x => quarticChart S x i)) 0 = -S a b c d i := by
  let f := fun x => correction 0 0 (outputJet S i) x i i
  have hf (x : Coords I) : AnalyticAt ℝ f x := corr_analytic S i x
  have hx (x : Coords I) : AnalyticAt ℝ (fun y : Coords I => y i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).analyticAt x
  have he : (fun x => quarticChart S x i) = fun x => x i - f x := quartic_component S i
  have h₁ := (D_sub_near a (hx 0).contDiffAt (hf 0).contDiffAt).self_of_nhds
  have h₂ := (D2_sub_near a b (hx 0).contDiffAt (hf 0).contDiffAt).self_of_nhds
  have h₃ := (D3_sub_near a b c (hx 0).contDiffAt (hf 0).contDiffAt).self_of_nhds
  have h₄ : D2 a b (D2 c d (fun x => x i - f x)) 0 = -S a b c d i := by
    have he' := D2_sub_near c d (hx 0).contDiffAt (hf 0).contDiffAt
    rw [(D2_congr a b he').self_of_nhds]
    rw [(D2_sub_near a b
      (D2_smooth c d (show ContDiffAt ℝ (2 + 1 + 1) _ 0 from (hx 0).contDiffAt))
      (D2_smooth c d (show ContDiffAt ℝ (2 + 1 + 1) _ 0 from (hf 0).contDiffAt))).self_of_nhds]
    rw [coord_D2]
    have h := (corr_parts S i hB a b c d).2.2.2
    change D2 a b (D2 c d (fun x => correction 0 0 (outputJet S i) x i i)) 0 = _ at h
    change D2 a b (0 : Coords I → ℝ) 0 -
      D2 a b (D2 c d (fun x => correction 0 0 (outputJet S i) x i i)) 0 = _
    have hz : D2 a b (0 : Coords I → ℝ) = 0 := D2_const a b 0
    rw [hz]
    simpa only [Pi.zero_apply, zero_sub] using congrArg Neg.neg h
  simp only [f] at h₁ h₂ h₃
  rw [he]
  refine ⟨?_, ?_, ?_, h₄⟩
  · simpa only [coord_D, (corr_parts S i hB a b c d).1, sub_zero] using h₁
  · rw [h₂]
    simp only [coord_D2, Pi.zero_apply, (corr_parts S i hB a b c d).2.1, sub_zero]
  · rw [h₃]
    simp only [(corr_parts S i hB a b c d).2.2.1, sub_zero]
    have hz : D3 a b c (fun x : Coords I => x i) = 0 := by
      unfold D3
      rw [coord_D2]
      exact D_const a 0
    rw [hz]
    simp



open KKM.AnalyticCurvatureJets (EqJet)
private structure Match (n : ℕ) (x : Coords I) (f g : Coords I → ℝ) : Prop where
  left : AnalyticAt ℝ f x
  right : AnalyticAt ℝ g x
  jets : EqJet n x f g

private theorem Match.agree {n : ℕ} {x : Coords I} {f g : Coords I → ℝ}
    (h : Match n x f g) (w : List I) (hw : w.length ≤ n) : Agree axis w x f g :=
  fun z hz => h.jets z (hz.length_le.trans hw)

private theorem Match.mono {n m : ℕ} {x : Coords I} {f g : Coords I → ℝ}
    (h : Match n x f g) (hm : m ≤ n) : Match m x f g :=
  ⟨h.left, h.right, fun w hw => h.jets w (hw.trans hm)⟩

private theorem Match.partial {n : ℕ} {x : Coords I} {f g : Coords I → ℝ}
    (h : Match (n+1) x f g) (a : I) : Match n x (D a f) (D a g) :=
  ⟨analytic_d h.left _, analytic_d h.right _,
    fun w hw => h.jets (a :: w) (Nat.succ_le_succ hw)⟩

private theorem Match.const {n : ℕ} {x : Coords I} (c : ℝ) :
    Match n x (fun _ => c) (fun _ => c) :=
  ⟨analyticAt_const, analyticAt_const, fun _ _ => rfl⟩

private theorem Match.add {n : ℕ} {x : Coords I} {f f' g g' : Coords I → ℝ}
    (hf : Match n x f f') (hg : Match n x g g') :
    Match n x (fun y => f y + g y) (fun y => f' y + g' y) :=
  ⟨hf.left.add hg.left, hf.right.add hg.right, fun w hw =>
    ((hf.agree w hw).add (hg.agree w hw) hf.left hg.left hf.right hg.right) w (List.Sublist.refl _)⟩

private theorem Match.bin {n : ℕ} {x : Coords I} {f f' g g' : Coords I → ℝ}
    (hf : Match n x f f') (hg : Match n x g g') {B : ℝ × ℝ → ℝ}
    (hB : AnalyticAt ℝ B (f x, g x)) :
    Match n x (fun y => B (f y, g y)) (fun y => B (f' y, g' y)) := by
  have hval : (f x, g x) = (f' x, g' x) :=
    Prod.ext (hf.jets [] (Nat.zero_le _)) (hg.jets [] (Nat.zero_le _))
  have hB' : AnalyticAt ℝ B (f' x, g' x) := hval ▸ hB
  exact ⟨AnalyticAt.comp (f := fun y => (f y,g y)) (g := B) hB (hf.left.prod hg.left),
    AnalyticAt.comp (f := fun y => (f' y,g' y)) (g := B) hB' (hf.right.prod hg.right),
    fun w hw => (((hf.agree w hw).prod (hg.agree w hw) hf.left hf.right hg.left hg.right).comp w
      (hf.left.prod hg.left) (hf.right.prod hg.right) hB) w (List.Sublist.refl _)⟩

private theorem Match.sub {n : ℕ} {x : Coords I} {f f' g g' : Coords I → ℝ}
    (hf : Match n x f f') (hg : Match n x g g') :
    Match n x (fun y => f y - g y) (fun y => f' y - g' y) :=
  hf.bin hg (B := fun a => a.1-a.2) (analyticAt_fst.sub analyticAt_snd)

private theorem Match.mul {n : ℕ} {x : Coords I} {f f' g g' : Coords I → ℝ}
    (hf : Match n x f f') (hg : Match n x g g') :
    Match n x (fun y => f y * g y) (fun y => f' y * g' y) :=
  hf.bin hg (B := fun a => a.1*a.2) (analyticAt_fst.mul analyticAt_snd)

private theorem Match.sum {n : ℕ} {x : Coords I} {ι : Type*}
    (s : Finset ι) {f g : ι → Coords I → ℝ} (h : ∀ i, Match n x (f i) (g i)) :
    Match n x (fun y => ∑ i ∈ s, f i y) (fun y => ∑ i ∈ s, g i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Match.const (n := n) (x := x) 0)
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih



private theorem match_three {f g : Coords I → ℝ}
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (h0 : f 0 = g 0) (h1 : ∀ a, D a f 0 = D a g 0)
    (h2 : ∀ a b, D2 a b f 0 = D2 a b g 0)
    (h3 : ∀ a b c, D3 a b c f 0 = D3 a b c g 0) : Match 3 0 f g := by
  refine ⟨hf, hg, ?_⟩
  intro w hw
  cases w with
  | nil => exact h0
  | cons a w =>
    cases w with
    | nil => exact h1 a
    | cons b w =>
      cases w with
      | nil => exact h2 b a
      | cons c w =>
        cases w with
        | nil => exact h3 c b a
        | cons d w => simp at hw

private def cubic (S : I → I → I → I → I → ℝ) (i j : I) : Coords I → ℝ :=
  fun x => (if i = j then 1 else 0) -
    correction 0 (fun a b c _ _ => S a b c i j) 0 x i j

private theorem cubic_parts (S : I → I → I → I → I → ℝ) (i j : I)
    (h₁ : ∀ a b c, S a b c i j = S b a c i j)
    (h₂ : ∀ a b c, S a b c i j = S a c b i j) (a b c : I) :
    D a (cubic S i j) 0 = 0 ∧ D2 a b (cubic S i j) 0 = 0 ∧
    D3 a b c (cubic S i j) 0 = -S a b c i j := by
  let C : ThirdPart I := fun a b c _ _ => S a b c i j
  have hA : SecondSymm (0 : MetricSecondPart I) := by intro a b k l; rfl
  have hC : ThirdSymm C := by intro a b c k l; exact ⟨h₁ _ _ _, h₂ _ _ _⟩
  have hB : FourthSymm (0 : FourthPart I) := by intro a b c d k l; exact ⟨rfl, rfl, rfl⟩
  have hc (x : Coords I) : AnalyticAt ℝ (fun y => correction 0 C 0 y i j) x :=
    correction_analytic (x := fun y : Coords I => y) (A := fun _ => 0)
      (C := fun _ => C) (B := fun _ => 0) analyticAt_id
      (fun _ _ _ _ => analyticAt_const) (fun _ _ _ _ _ => analyticAt_const)
      (fun _ _ _ _ _ _ => analyticAt_const) i j
  have hk (x : Coords I) : ContDiffAt ℝ 3 (fun _ : Coords I => if i = j then (1 : ℝ) else 0) x :=
    contDiffAt_const
  have hp := correction_partials hA hC hB a b c c i j
  change D a (fun x => correction 0 C 0 x i j) 0 = 0 ∧
    D2 a b (fun x => correction 0 C 0 x i j) 0 = 0 ∧
    D3 a b c (fun x => correction 0 C 0 x i j) 0 = S a b c i j ∧ _ at hp
  have hcd := (hc 0).contDiffAt (n := 3)
  change D a (fun x => (if i = j then 1 else 0) - correction 0 C 0 x i j) 0 = 0 ∧
    D2 a b (fun x => (if i = j then 1 else 0) - correction 0 C 0 x i j) 0 = 0 ∧
    D3 a b c (fun x => (if i = j then 1 else 0) - correction 0 C 0 x i j) 0 = _
  rw [(D_sub_near a ((hk 0).of_le (by decide)) (hcd.of_le (by decide))).self_of_nhds,
    (D2_sub_near a b ((hk 0).of_le (by decide)) (hcd.of_le (by decide))).self_of_nhds,
    (D3_sub_near a b c (hk 0) hcd).self_of_nhds]
  simp only [D_const, D2_const, D3_const, Pi.zero_apply, hp.1, hp.2.1, hp.2.2.1,
    sub_self, zero_sub, and_self]


private theorem cubic_analytic (S : I → I → I → I → I → ℝ) (i j : I) (x : Coords I) :
    AnalyticAt ℝ (cubic S i j) x := by
  apply AnalyticAt.sub analyticAt_const
  exact correction_analytic (x := fun y : Coords I => y) (A := fun _ => 0)
    (C := fun _ a b c _ _ => S a b c i j) (B := fun _ => 0) analyticAt_id
    (fun _ _ _ _ => analyticAt_const) (fun _ _ _ _ _ => analyticAt_const)
    (fun _ _ _ _ _ _ => analyticAt_const) i j

private theorem dq_match (S : I → I → I → I → I → ℝ)
    (h₁ : ∀ a b c d e, S a b c d e = S b a c d e)
    (h₂ : ∀ a b c d e, S a b c d e = S a c b d e)
    (h₃ : ∀ a b c d e, S a b c d e = S a b d c e) (i j : I) :
    Match 3 0 (D i (fun x => quarticChart S x j)) (cubic S i j) := by
  have hp (a b c : I) := quarticChart_partials S j a b c i
    (outputJet_symm S j h₁ h₂ h₃)
  have hc (a b c : I) := cubic_parts S i j (fun a b c => h₁ a b c i j)
    (fun a b c => h₂ a b c i j) a b c
  apply match_three
    (analytic_d (by
      have h := corr_analytic S j (0 : Coords I)
      have he := quartic_component S j
      rw [he]
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) j).analyticAt _).sub h) _)
    (cubic_analytic S i j 0)
  · change D i (fun x => quarticChart S x j) 0 = cubic S i j 0
    rw [(hp i i i).1]
    simp [cubic, correction_at_zero, eq_comm]
  · intro a
    change D2 a i (fun x => quarticChart S x j) 0 = _
    rw [(hp a i a).2.1, (hc a a a).1]
  · intro a b
    change D3 a b i (fun x => quarticChart S x j) 0 = _
    rw [(hp a b i).2.2.1, (hc a b a).2.1]
  · intro a b c
    change D2 a b (D2 c i (fun x => quarticChart S x j)) 0 = _
    rw [(hp a b c).2.2.2, (hc a b c).2.2]


private theorem coord_analytic (j : I) (x : Coords I) :
    AnalyticAt ℝ (fun y : Coords I => y j) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) j).analyticAt x

private theorem coord_D3 (a b c j : I) : D3 a b c (fun x : Coords I => x j) = 0 := by
  rw [D3, coord_D2]
  exact D_const a 0

private theorem coord_match (S : I → I → I → I → I → ℝ)
    (h₁ : ∀ a b c d e, S a b c d e = S b a c d e)
    (h₂ : ∀ a b c d e, S a b c d e = S a c b d e)
    (h₃ : ∀ a b c d e, S a b c d e = S a b d c e) (j : I) :
    Match 3 0 (fun x => quarticChart S x j) (fun x => x j) := by
  have hp (a b c d : I) := quarticChart_partials S j a b c d (outputJet_symm S j h₁ h₂ h₃)
  refine match_three ?_ (coord_analytic j 0) ?_ ?_ ?_ ?_
  · rw [quartic_component]
    exact (coord_analytic j 0).sub (corr_analytic S j 0)
  · rw [quarticChart_zero]
  · intro a
    rw [(hp a a a a).1, coord_D]
  · intro a b
    rw [(hp a b b b).2.1, coord_D2]
    rfl
  · intro a b c
    rw [(hp a b c c).2.2.1, coord_D3]
    rfl

private theorem entry_dq (S : I → I → I → I → I → ℝ) (i j : I) :
    (fun x => d (axis i) (quarticChart S) x j) = D i (fun x => quarticChart S x j) := by
  funext x
  change (fderiv ℝ (quarticChart S) x (axis i)) j = _
  have h := (hasFDerivAt_apply (𝕜 := ℝ) j (quarticChart S x)).comp x
    (quarticChart_analytic S x).differentiableAt.hasFDerivAt
  exact (congrArg (fun L : Coords I →L[ℝ] ℝ => L (axis i)) h.fderiv).symm


private theorem chart_agree (S : I → I → I → I → I → ℝ)
    (h₁ : ∀ a b c d e, S a b c d e = S b a c d e)
    (h₂ : ∀ a b c d e, S a b c d e = S a c b d e)
    (h₃ : ∀ a b c d e, S a b c d e = S a b d c e)
    (w : List I) (hw : w.length ≤ 3) :
    Agree axis w 0 (quarticChart S) id :=
  Agree.pi (quarticChart_analytic S 0) analyticAt_id fun j =>
    (coord_match S h₁ h₂ h₃ j).agree w hw

private theorem metric_match (S : I → I → I → I → I → ℝ)
    (h₁ : ∀ a b c d e, S a b c d e = S b a c d e)
    (h₂ : ∀ a b c d e, S a b c d e = S a c b d e)
    (h₃ : ∀ a b c d e, S a b c d e = S a b d c e)
    (g : Coords I → Matrix I I ℝ) (hg : ∀ a b, AnalyticAt ℝ (fun x => g x a b) 0)
    (i j : I) :
    Match 3 0 (fun x => pullback g (quarticChart S) x i j)
      (fun x => ∑ a, ∑ b, cubic S i a x * (cubic S j b x * g x a b)) := by
  have hm (a b : I) : Match 3 0 (fun x => g (quarticChart S x) a b) (fun x => g x a b) := by
    refine ⟨?_, hg a b, fun w hw => ?_⟩
    · simpa only [quarticChart_zero, Function.comp_def] using
        ((show AnalyticAt ℝ (fun x => g x a b) (quarticChart S 0) by
          rw [quarticChart_zero]; exact hg a b).comp (quarticChart_analytic S 0))
    · exact ((chart_agree S h₁ h₂ h₃ w hw).comp w (quarticChart_analytic S 0)
        analyticAt_id (by rw [quarticChart_zero]; exact hg a b)) w (List.Sublist.refl _)
  have hd (a b : I) : Match 3 0 (fun x => d (axis a) (quarticChart S) x b) (cubic S a b) := by
    rw [entry_dq]
    exact dq_match S h₁ h₂ h₃ a b
  have hs (a : I) : Match 3 0
      (fun x => ∑ b, g (quarticChart S x) a b * d (axis j) (quarticChart S) x b)
      (fun x => ∑ b, cubic S j b x * g x a b) := by
    simpa only [mul_comm] using (Match.sum Finset.univ fun b => (hm a b).mul (hd j b))
  have hh := Match.sum Finset.univ fun a => (hd i a).mul (hs a)
  simpa only [pullback, metricPairing_eq_dotProduct, dotProduct, Matrix.mulVec,
    Finset.mul_sum] using hh


private theorem flat_mul {f g : Coords I → ℝ}
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (h1 : ∀ a, D a f 0 = 0) (h2 : ∀ a b, D2 a b f 0 = 0) (a b c : I) :
    D a (fun x => f x * g x) 0 = f 0 * D a g 0 ∧
    D2 a b (fun x => f x * g x) 0 = f 0 * D2 a b g 0 ∧
    D3 a b c (fun x => f x * g x) 0 = D3 a b c f 0 * g 0 + f 0 * D3 a b c g 0 := by
  have hf1 := hf.contDiffAt (n := 1)
  have hg1 := hg.contDiffAt (n := 1)
  have hf2 := hf.contDiffAt (n := 2)
  have hg2 := hg.contDiffAt (n := 2)
  have hf3 := hf.contDiffAt (n := 3)
  have hg3 := hg.contDiffAt (n := 3)
  rw [D_mul a hf.differentiableAt hg.differentiableAt,
    (D2_mul_near a b hf2 hg2).self_of_nhds, (D3_mul_near a b c hf3 hg3).self_of_nhds]
  simp only [h1, h2, zero_mul, mul_zero, add_zero, zero_add, true_and]

private theorem D3_sum {κ : Type} [Fintype κ] (a b c : I) {f : κ → Coords I → ℝ}
    (hf : ∀ k, AnalyticAt ℝ (f k) 0) :
    D3 a b c (fun x => ∑ k, f k x) 0 = ∑ k, D3 a b c (f k) 0 := by
  have he := D_congr a (D2_sum_near b c (fun k => (hf k).contDiffAt (n := 2)))
  have hs (k : κ) : ContDiffAt ℝ 1 (D2 b c (f k)) 0 :=
    D2_smooth b c (by simpa using (hf k).contDiffAt (n := 3))
  exact he.self_of_nhds.trans (D_sum a (fun k => (hs k).differentiableAt (by norm_num)))


private theorem triple_parts (S : I → I → I → I → I → ℝ)
    (h₁ : ∀ a b c d e, S a b c d e = S b a c d e)
    (h₂ : ∀ a b c d e, S a b c d e = S a c b d e)
    (i j k l : I) {g : Coords I → ℝ} (hg : AnalyticAt ℝ g 0) (a b c : I) :
    D a (fun x => cubic S i k x * (cubic S j l x * g x)) 0 =
      (if i = k then 1 else 0) * (if j = l then 1 else 0) * D a g 0 ∧
    D3 a b c (fun x => cubic S i k x * (cubic S j l x * g x)) 0 =
      -S a b c i k * (if j = l then 1 else 0) * g 0 +
      (if i = k then 1 else 0) *
        (-S a b c j l * g 0 + (if j = l then 1 else 0) * D3 a b c g 0) := by
  have cp (u v : I) (a b c : I) := cubic_parts S u v (fun a b c => h₁ a b c u v)
    (fun a b c => h₂ a b c u v) a b c
  have cv (u v : I) : cubic S u v 0 = (if u = v then 1 else 0) := by
    simp [cubic]
  have cj (a b c : I) := flat_mul (cubic_analytic S j l 0) hg
    (fun a => (cp j l a a a).1) (fun a b => (cp j l a b b).2.1) a b c
  have ci (a b c : I) := flat_mul (cubic_analytic S i k 0)
    ((cubic_analytic S j l 0).mul hg)
    (fun a => (cp i k a a a).1) (fun a b => (cp i k a b b).2.1) a b c
  have hi := ci a b c
  have he : cubic S j l * g = (fun x => cubic S j l x * g x) := rfl
  rw [he] at hi
  constructor
  · rw [hi.1, (cj a b c).1, cv, cv]
    ring
  · rw [hi.2.2, (cj a b c).2.2, (cp i k a b c).2.2,
      (cp j l a b c).2.2, cv, cv]
    simp only [cv]
    ring


/-- The actual pullback has the prescribed lowered third metric jet. -/
theorem pullback_quartic_jet (S : I → I → I → I → I → ℝ)
    (h₁ : ∀ a b c d e, S a b c d e = S b a c d e)
    (h₂ : ∀ a b c d e, S a b c d e = S a c b d e)
    (h₃ : ∀ a b c d e, S a b c d e = S a b d c e)
    (g : Coords I → Matrix I I ℝ) (hg : ∀ a b, AnalyticAt ℝ (fun x => g x a b) 0)
    (hg0 : g 0 = 1) (i j a b c : I) :
    pullback g (quarticChart S) 0 i j = (1 : Matrix I I ℝ) i j ∧
    D a (fun x => pullback g (quarticChart S) x i j) 0 = D a (fun x => g x i j) 0 ∧
    D3 a b c (fun x => pullback g (quarticChart S) x i j) 0 =
      D3 a b c (fun x => g x i j) 0 - S a b c i j - S a b c j i := by
  have hm := metric_match S h₁ h₂ h₃ g hg i j
  let M := fun x => ∑ k, ∑ l, cubic S i k x * (cubic S j l x * g x k l)
  have hm0 : pullback g (quarticChart S) 0 i j = M 0 := hm.jets [] (by simp)
  have hm1 : D a (fun x => pullback g (quarticChart S) x i j) 0 = D a M 0 :=
    hm.jets [a] (by simp)
  have hm3 : D3 a b c (fun x => pullback g (quarticChart S) x i j) 0 = D3 a b c M 0 :=
    hm.jets [c,b,a] (by simp)
  have ha (k l : I) : AnalyticAt ℝ
      (fun x => cubic S i k x * (cubic S j l x * g x k l)) 0 :=
    (cubic_analytic S i k 0).mul ((cubic_analytic S j l 0).mul (hg k l))
  have ht (k l : I) := triple_parts S h₁ h₂ i j k l (hg k l) a b c
  have hval (k l : I) : cubic S i k 0 = (if i = k then 1 else 0) := by simp [cubic]
  have hval' (k l : I) : cubic S j l 0 = (if j = l then 1 else 0) := by simp [cubic]
  constructor
  · rw [hm0]
    simp [M, cubic, hg0, Matrix.one_apply, mul_ite, ite_mul, eq_comm]
  constructor
  · rw [hm1]
    change D a (fun x => ∑ k, ∑ l, cubic S i k x * (cubic S j l x * g x k l)) 0 = _
    have ha' (k : I) : DifferentiableAt ℝ
        (fun x => ∑ l, cubic S i k x * (cubic S j l x * g x k l)) 0 :=
      (Finset.analyticAt_sum _ fun l _ => ha k l).differentiableAt
    rw [D_sum a ha']
    simp_rw [D_sum a (fun l => (ha _ l).differentiableAt)]
    simp_rw [(ht _ _).1]
    simp [ite_mul, mul_ite, eq_comm]
  · rw [hm3]
    change D3 a b c (fun x => ∑ k, ∑ l, cubic S i k x * (cubic S j l x * g x k l)) 0 = _
    have ha' (k : I) : AnalyticAt ℝ
        (fun x => ∑ l, cubic S i k x * (cubic S j l x * g x k l)) 0 :=
      Finset.analyticAt_sum _ fun l _ => ha k l
    rw [D3_sum a b c ha']
    simp_rw [D3_sum a b c (ha _)]
    simp_rw [(ht _ _).2]
    simp [hg0, Matrix.one_apply, mul_ite, ite_mul, mul_add, Finset.sum_add_distrib, eq_comm]
    <;> ring



/-- Quartic normalization of a stationary analytic marked metric germ.
The chart fixes the point and its differential is the identity in the given frame. -/
theorem stationary_pullback_normalized
    (g : Coords I → Matrix I I ℝ)
    (hp : ∀ᶠ x in 𝓝 (0 : Coords I), (g x).PosDef)
    (hg : ∀ a b, AnalyticAt ℝ (fun x => g x a b) 0)
    (hg0 : g 0 = 1) (hD : ∀ a i j, D a (fun x => g x i j) 0 = 0)
    (hR : ∀ m a b c d, derivativeComponent g m a b c d 0 = 0) :
    ∃ q : Coords I → Coords I, AnalyticAt ℝ q 0 ∧ q 0 = 0 ∧
      HasFDerivAt q (ContinuousLinearMap.id ℝ (Coords I)) 0 ∧
      pullback g q 0 = 1 ∧
      (∀ a i j, D a (fun x => pullback g q x i j) 0 = 0) ∧
      (∀ a b c i j, D3 a b c (fun x => pullback g q x i j) 0 = 0) := by
  let T := fun a b c i j => D3 a b c (fun x => g x i j) 0
  let S := symbol T
  obtain ⟨hs₁, hs₂, hs₃, ht⟩ := stationary_metric_symbol hp
    (fun i j => (hg i j).contDiffAt (n := 3)) hg0 hD hR
  change (∀ a b c d e, S a b c d e = S b a c d e) at hs₁
  change (∀ a b c d e, S a b c d e = S a c b d e) at hs₂
  change (∀ a b c d e, S a b c d e = S a b d c e) at hs₃
  change (∀ a b c d e, T a b c d e = S a b c d e + S a b c e d) at ht
  refine ⟨quarticChart S, quarticChart_analytic S 0, quarticChart_zero S,
    quarticChart_hasFDerivAt S, ?_, ?_, ?_⟩
  · ext i j
    exact (pullback_quartic_jet S hs₁ hs₂ hs₃ g hg hg0 i j i i i).1
  · intro a i j
    rw [(pullback_quartic_jet S hs₁ hs₂ hs₃ g hg hg0 i j a a a).2.1, hD]
  · intro a b c i j
    rw [(pullback_quartic_jet S hs₁ hs₂ hs₃ g hg hg0 i j a b c).2.2]
    change T a b c i j - S a b c i j - S a b c j i = 0
    rw [ht]
    ring



/-- The quartic chart has a local analytic inverse and preserves the Einstein
constant under the actual nonlinear metric pullback. -/
theorem quartic_einstein_covariance (S : I → I → I → I → I → ℝ)
    (g : Coords I → Matrix I I ℝ) (lam : ℝ)
    (hg : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0)
    (hp : ∀ᶠ x in 𝓝 (0 : Coords I), (g x).PosDef) :
    ∃ e : PartialHomeomorph (Coords I) (Coords I),
      (0 : Coords I) ∈ e.source ∧ (e : Coords I → Coords I) = quarticChart S ∧
      AnalyticAt ℝ e.symm 0 ∧
      KKM.NonlinearRicciPullback.einsteinDefect (pullback g (quarticChart S)) lam =ᶠ[𝓝 0]
        pullback (KKM.NonlinearRicciPullback.einsteinDefect g lam) (quarticChart S) := by
  obtain ⟨e, he, hq, hψ⟩ := quarticChart_inverse S
  have hz : e (0 : Coords I) = 0 := by rw [hq, quarticChart_zero]
  have hL : (e.symm : Coords I → Coords I) ∘ e =ᶠ[𝓝 0] id :=
    Filter.Eventually.mono (show ∀ᶠ x in 𝓝 (0 : Coords I), x ∈ e.source from
      e.open_source.mem_nhds he) fun x hx => e.left_inv hx
  have hR : (e : Coords I → Coords I) ∘ e.symm =ᶠ[𝓝 (e 0)] id :=
    Filter.Eventually.mono (show ∀ᶠ x in 𝓝 (e 0), x ∈ e.target from
      e.open_target.mem_nhds (e.map_source he)) fun x hx => e.right_inv hx
  have hc : KKM.NonlinearRicciPullback.einsteinDefect (pullback g e) lam =ᶠ[𝓝 0]
      pullback (KKM.NonlinearRicciPullback.einsteinDefect g lam) e :=
    KKM.NonlinearRicciPullback.einstein_defect_pullback lam
      (by rw [hq]; exact quarticChart_analytic S 0) (by rw [hz]; exact hψ)
      hL hR (by rw [hz]; exact hg) (by rw [hz]; exact hp)
  rw [hq] at hc
  exact ⟨e, he, hq, hψ, hc⟩

#print axioms quarticChart_partials
#print axioms pullback_quartic_jet
#print axioms stationary_pullback_normalized
#print axioms quartic_einstein_covariance
end KKM.StationaryPullbackCancellation
