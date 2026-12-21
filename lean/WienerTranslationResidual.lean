import WienerTranslationJets

open Filter Set
open scoped Topology KKM.RealFourier.Wiener
open KKM.RealFourier KKM.PeriodicDecay KKM.PeriodicLift
open KKM.CoordinateMetricJet KKM.ScalarComposition KKM.HarmonicRicci KKM.CoordinateRicci

noncomputable section
namespace KKM.WienerPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "X" => (ι → ℝ)

/-- The Ricci-sign polynomial at the actual scalar composition jets. -/
def translatedCleared (g : X → Matrix ι ι ℝ) (φ : X → X) (μ : ℝ)
    (x : X) (i j : ι) : ℝ :=
  let J := jac φ x
  let N := KKM.RawEinsteinJet.rawP J (fun l c d => D l (fun y => g (φ y) c d) x)
  let H := KKM.RawEinsteinJet.rawH J (fun l m c d => D2 l m (fun y => g (φ y) c d) x) N
    (fun s l m => D2 l m (fun y => φ y s) x)
  KKM.RawEinsteinJet.cleared (g (φ x)) J N H μ i j

private theorem translatedCleared_congr (g : X → Matrix ι ι ℝ) {φ ψ : X → X} {x : X}
    (h : φ =ᶠ[𝓝 x] ψ) (μ : ℝ) (i j : ι) :
    translatedCleared g φ μ x i j = translatedCleared g ψ μ x i j := by
  have hj : jac φ x = jac ψ x := by
    ext a b
    exact (D_congr b (h.fun_comp fun z => z a)).self_of_nhds
  have h₁ (l c d : ι) : D l (fun y => g (φ y) c d) x = D l (fun y => g (ψ y) c d) x :=
    (D_congr l (h.fun_comp fun z => g z c d)).self_of_nhds
  have h₂ (l m c d : ι) :
      D2 l m (fun y => g (φ y) c d) x = D2 l m (fun y => g (ψ y) c d) x :=
    (D2_congr l m (h.fun_comp fun z => g z c d)).self_of_nhds
  have ht (s l m : ι) : D2 l m (fun y => φ y s) x = D2 l m (fun y => ψ y s) x :=
    (D2_congr l m (h.fun_comp fun z => z s)).self_of_nhds
  simp only [translatedCleared]
  rw [hj, show φ x = ψ x from h.self_of_nhds]
  simp only [h₁, h₂, ht]

omit [Fintype ι] [DecidableEq ι] in
private theorem displacement_zero_near {χ : X → ℝ} {x : X} (hx : x ∉ tsupport χ)
    (t : X) : displacement χ t =ᶠ[𝓝 x] id := by
  filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
  have hz : χ y = 0 := by
    by_contra h
    exact hy (subset_tsupport _ h)
  simp [displacement, hz]

/-- A translation supported wholly in the harmonic Einstein region leaves
the cleared periodic residual unchanged. Off the support all composition
jets are unchanged, and inside the support the actual equation vanishes. -/
theorem localized_residual_eventually_constant (a : X) (χ : X → ℝ)
    (hχ : ContDiff ℝ 2 χ) (ha : χ a = 0)
    (χ₁ : ι → W ι) (χ₂ : ι → ι → W ι)
    (hχ₁ : ∀ x l, evalHom (torus x) (χ₁ l) = (D l χ x : ℂ))
    (hχ₂ : ∀ x l m, evalHom (torus x) (χ₂ l m) = (D2 l m χ x : ℂ))
    (g : X → Matrix ι ι ℝ) (hg : ∀ i j, ContDiff ℝ 2 (fun x => g x i j))
    (C : X → ι → ι → C(UnitAddTorus ι, ℂ)) (hC : JointlyRegular C)
    (hval : ∀ t x i j, C t i j (projection x) =
      ((g (displacement χ t x) i j - if i = j then 1 else 0 : ℝ) : ℂ))
    (μ : ℝ)
    (hgood : ∀ᶠ t : X in 𝓝 0, ∀ x ∈ tsupport χ,
      let φ := displacement χ t
      (jac φ x).det ≠ 0 ∧
      (∀ᶠ y in 𝓝 (φ x), (g y).PosDef) ∧
      (∀ᶠ y in 𝓝 (φ x), ∀ b, harmonicGauge g y b = 0) ∧
      ∀ i j, ricci g (φ x) (axis i) (axis j) = μ * g (φ x) i j) :
    ∀ᶠ t : X in 𝓝 0, rawOperator (singleZero 1) (torus a) χ₁ χ₂ (t, μ, localizedForcing a C hC t) =
      rawOperator (singleZero 1) (torus a) χ₁ χ₂ (0, μ, localizedForcing a C hC 0) := by
  have hg0 := hgood.self_of_nhds
  filter_upwards [hgood] with t ht
  funext i j
  apply synthesis_injective
  ext z
  obtain ⟨x,hxz⟩ := projection_surjective z
  rw [← hxz]
  simp only [synthesis_apply]
  change evalHom (torus x) _ = evalHom (torus x) _
  have h₁ := eval_translated_metric a χ hχ χ₁ χ₂ hχ₁ hχ₂ g hg C hC hval t x μ i j
  have h₀ := eval_translated_metric a χ hχ χ₁ χ₂ hχ₁ hχ₂ g hg C hC hval 0 x μ i j
  change evalHom (torus x) _ =
    ((-2 * translatedCleared g (displacement χ t) μ x i j -
      (if i = j then 2 * μ else 0) : ℝ) : ℂ) + C t i j (projection a) at h₁
  change evalHom (torus x) _ =
    ((-2 * translatedCleared g (displacement χ 0) μ x i j -
      (if i = j then 2 * μ else 0) : ℝ) : ℂ) + C 0 i j (projection a) at h₀
  rw [h₁, h₀]
  have hac : C t i j (projection a) = C 0 i j (projection a) := by
    rw [hval, hval]
    simp [displacement, ha]
  rw [hac]
  congr 3
  by_cases hx : x ∈ tsupport χ
  · have hz (s : X) (hs : let φ := displacement χ s
        (jac φ x).det ≠ 0 ∧
        (∀ᶠ y in 𝓝 (φ x), (g y).PosDef) ∧
        (∀ᶠ y in 𝓝 (φ x), ∀ b, harmonicGauge g y b = 0) ∧
        ∀ i j, ricci g (φ x) (axis i) (axis j) = μ * g (φ x) i j) :
        translatedCleared g (displacement χ s) μ x i j = 0 := by
      obtain ⟨hj,hp,hgauge,hr⟩ := hs
      unfold translatedCleared
      rw [cleared_metric_eq μ (displacement_regular hχ s).contDiffAt
        hj hp (fun i j => (hg i j).contDiffAt) hgauge i j, hr i j, sub_self, mul_zero]
    rw [hz t (ht x hx), hz 0 (hg0 x hx)]
  · have hz : id =ᶠ[𝓝 x] displacement χ 0 := Filter.Eventually.of_forall fun y => by
      simp [displacement]
    have he := (displacement_zero_near hx t).trans hz
    rw [translatedCleared_congr g he μ i j]

end KKM.WienerPolynomial
