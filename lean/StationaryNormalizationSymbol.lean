import EinsteinJetRealization

/-! The pure gauge third metric jet at a stationary normalized point. -/

open scoped Topology

noncomputable section

namespace KKM.StationaryNormalizationSymbol

variable {I : Type*}

/-- The lowered second derivative of the Christoffel symbols at a point
where the first metric derivatives vanish. -/
def symbol (T : I → I → I → I → I → ℝ) (a b c d e : I) : ℝ :=
  (T a b c d e + T a b d c e - T a b e c d) / 2

/-- The derivative of the lowered curvature symbol, in the same slot order. -/
def curvatureSymbol (T : I → I → I → I → I → ℝ) (a b c d e : I) : ℝ :=
  T a b d c e - T a c d b e - T a b e c d + T a c e b d

theorem symbol_swap₁ (T : I → I → I → I → I → ℝ)
    (h₁ : ∀ a b c d e, T a b c d e = T b a c d e) (a b c d e : I) :
    symbol T a b c d e = symbol T b a c d e := by
  simp only [symbol, h₁ a b]

theorem symbol_swap₃ (T : I → I → I → I → I → ℝ)
    (h₂ : ∀ a b c d e, T a b c d e = T a c b d e)
    (h₃ : ∀ a b c d e, T a b c d e = T a b c e d) (a b c d e : I) :
    symbol T a b c d e = symbol T a b d c e := by
  unfold symbol
  rw [h₂ a b d c e]
  rw [h₃ a b e d c]
  ring

theorem symbol_swap₂ (T : I → I → I → I → I → ℝ)
    (h₂ : ∀ a b c d e, T a b c d e = T a c b d e)
    (hR : ∀ a b c d e, curvatureSymbol T a b c d e = 0) (a b c d e : I) :
    symbol T a b c d e = symbol T a c b d e := by
  unfold symbol
  rw [h₂ a b c d e]
  have h := hR a b c d e
  unfold curvatureSymbol at h
  linarith

/-- In the kernel of the curvature symbol the third metric jet is the
symmetrized gradient of a fourth-order coordinate change. -/
theorem pure_gauge (T : I → I → I → I → I → ℝ)
    (h₃ : ∀ a b c d e, T a b c d e = T a b c e d)
    (a b c d e : I) :
    T a b c d e = symbol T a b c d e + symbol T a b c e d := by
  unfold symbol
  rw [h₃ a b c e d]
  ring

open Filter KKM.CoordinateMetricJet KKM.EinsteinJetRealization

/-- Vanishing of the actual covariant curvature derivative in normalized
coordinates gives precisely the kernel condition for the gauge symbol. -/
theorem curvatureSymbol_zero_of_stationary
    {I : Type*} [Fintype I] [DecidableEq I] {g : Coords I → Matrix I I ℝ}
    {x : Coords I} (hp : ∀ᶠ y in 𝓝 x, (g y).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 3 (fun y => g y i j) x)
    (hI : g x = 1) (hD : ∀ i j k, D i (fun y => g y j k) x = 0)
    (hR : ∀ m a b c d, derivativeComponent g m a b c d x = 0)
    (m a b c d : I) :
    curvatureSymbol (fun i j k l n => D3 i j k (fun y => g y l n) x) m a b c d = 0 := by
  have h := (normal_jet_symbol hp hg hI hD a b c d m).2
  rw [hR] at h
  unfold curvatureFromSecond at h
  unfold curvatureSymbol
  change 0 = (D3 m a d (fun y => g y b c) x - D3 m b d (fun y => g y a c) x -
    D3 m a c (fun y => g y b d) x + D3 m b c (fun y => g y a d) x) / 2 at h
  linarith

theorem D3_swap12 {I : Type*} [Fintype I] [DecidableEq I] {f : Coords I → ℝ} {x : Coords I}
    (hf : ContDiffAt ℝ 3 f x) (a b c : I) :
    D3 a b c f x = D3 b a c f x := by
  have hc : ContDiffAt ℝ 2 (D c f) x := D_smooth c (by simpa using hf)
  exact (D2_swap_near a b hc).self_of_nhds

theorem D3_swap23 {I : Type*} [Fintype I] [DecidableEq I] {f : Coords I → ℝ} {x : Coords I}
    (hf : ContDiffAt ℝ 3 f x) (a b c : I) :
    D3 a b c f x = D3 a c b f x := by
  exact (D_congr a (D2_swap_near b c (hf.of_le (by decide)))).self_of_nhds

/-- The gauge symbol of an actual stationary normalized metric has four
symmetric coordinate slots and reconstructs its third metric partials. -/
theorem stationary_metric_symbol
    {I : Type*} [Fintype I] [DecidableEq I] {g : Coords I → Matrix I I ℝ} {x : Coords I}
    (hp : ∀ᶠ y in 𝓝 x, (g y).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 3 (fun y => g y i j) x)
    (hI : g x = 1) (hD : ∀ i j k, D i (fun y => g y j k) x = 0)
    (hR : ∀ m a b c d, derivativeComponent g m a b c d x = 0) :
    let T := fun i j k l n => D3 i j k (fun y => g y l n) x
    (∀ a b c d e, symbol T a b c d e = symbol T b a c d e) ∧
    (∀ a b c d e, symbol T a b c d e = symbol T a c b d e) ∧
    (∀ a b c d e, symbol T a b c d e = symbol T a b d c e) ∧
    (∀ a b c d e, T a b c d e = symbol T a b c d e + symbol T a b c e d) := by
  let T := fun i j k l n => D3 i j k (fun y => g y l n) x
  have h₁ (a b c d e : I) : T a b c d e = T b a c d e := D3_swap12 (hg d e) a b c
  have h₂ (a b c d e : I) : T a b c d e = T a c b d e := D3_swap23 (hg d e) a b c
  have h₃ (a b c d e : I) : T a b c d e = T a b c e d := by
    have he : (fun y => g y d e) =ᶠ[𝓝 x] (fun y => g y e d) :=
      hp.mono fun y hy => by simpa using (hy.isHermitian.apply e d)
    exact (D3_congr a b c he).self_of_nhds
  have hK (a b c d e : I) : curvatureSymbol T a b c d e = 0 :=
    curvatureSymbol_zero_of_stationary hp hg hI hD hR a b c d e
  exact ⟨symbol_swap₁ T h₁, symbol_swap₂ T h₂ hK, symbol_swap₃ T h₂ h₃, pure_gauge T h₃⟩

/-- A quartic change of coordinates with the given lowered symbol.
Its linear part is the identity, so it preserves the marked frame. -/
noncomputable def quarticChart {I : Type*} [Fintype I]
    (S : I → I → I → I → I → ℝ) (x : Coords I) : Coords I :=
  fun i => x i - (∑ a, ∑ b, ∑ c, ∑ d, S a b c d i * x a * x b * x c * x d) / 24

theorem quarticChart_analytic {I : Type*} [Fintype I]
    (S : I → I → I → I → I → ℝ) (x : Coords I) :
    AnalyticAt ℝ (quarticChart S) x := by
  apply AnalyticAt.pi
  intro i
  have hc (a : I) : AnalyticAt ℝ (fun x : Coords I => x a) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) a).analyticAt x
  have hs : AnalyticAt ℝ (fun x : Coords I => ∑ a, ∑ b, ∑ c, ∑ d,
      S a b c d i * x a * x b * x c * x d) x :=
    Finset.analyticAt_sum _ fun a _ => Finset.analyticAt_sum _ fun b _ =>
      Finset.analyticAt_sum _ fun c _ => Finset.analyticAt_sum _ fun d _ =>
        ((((analyticAt_const (v := S a b c d i)).mul (hc a)).mul (hc b)).mul (hc c)).mul (hc d)
  simpa only [quarticChart, div_eq_mul_inv] using
    (hc i).sub (hs.mul (analyticAt_const (v := (24 : ℝ)⁻¹)))


theorem quarticChart_zero {I : Type*} [Fintype I] (S : I → I → I → I → I → ℝ) :
    quarticChart S 0 = 0 := by
  ext i
  simp [quarticChart]

theorem quarticChart_hasFDerivAt {I : Type*} [Fintype I]
    (S : I → I → I → I → I → ℝ) :
    HasFDerivAt (quarticChart S) (ContinuousLinearMap.id ℝ (Coords I)) 0 := by
  have hc (a : I) : HasFDerivAt (fun x : Coords I => x a)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) a) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) a).hasFDerivAt
  have ht (a b c d i : I) : HasFDerivAt
      (fun x : Coords I => S a b c d i * x a * x b * x c * x d) (0 : Coords I →L[ℝ] ℝ) 0 := by
    simpa using (((((hasFDerivAt_const (S a b c d i) (0 : Coords I)).mul (hc a)).mul
      (hc b)).mul (hc c)).mul (hc d))
  have hi (i : I) : HasFDerivAt (fun x : Coords I => quarticChart S x i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i) 0 := by
    have hsum : HasFDerivAt (fun x : Coords I => ∑ a, ∑ b, ∑ c, ∑ d,
        S a b c d i * x a * x b * x c * x d) (0 : Coords I →L[ℝ] ℝ) 0 := by
      simpa using HasFDerivAt.sum (u := Finset.univ) (fun a _ =>
        HasFDerivAt.sum (u := Finset.univ) (fun b _ =>
          HasFDerivAt.sum (u := Finset.univ) (fun c _ =>
            HasFDerivAt.sum (u := Finset.univ) (fun d _ => ht a b c d i))))
    simpa [quarticChart, div_eq_mul_inv] using (hc i).sub (hsum.mul_const (24 : ℝ)⁻¹)
  exact hasFDerivAt_pi.mpr hi

/-- The quartic chart is analytically invertible at the marked point. -/
theorem quarticChart_inverse {I : Type*} [Fintype I]
    (S : I → I → I → I → I → ℝ) :
    ∃ e : PartialHomeomorph (Coords I) (Coords I), (0 : Coords I) ∈ e.source ∧
      (e : Coords I → Coords I) = quarticChart S ∧
      AnalyticAt ℝ e.symm 0 := by
  have hs : HasStrictFDerivAt (quarticChart S)
      ((ContinuousLinearEquiv.refl ℝ (Coords I)) : Coords I →L[ℝ] Coords I) 0 := by
    change HasStrictFDerivAt (quarticChart S) (ContinuousLinearMap.id ℝ (Coords I)) 0
    rw [← (quarticChart_hasFDerivAt S).fderiv]
    exact ((quarticChart_analytic S 0).contDiffAt (n := 1)).hasStrictFDerivAt le_rfl
  let e := hs.toPartialHomeomorph (quarticChart S)
  have he : (0 : Coords I) ∈ e.source := hs.mem_toPartialHomeomorph_source
  refine ⟨e, he, rfl, ?_⟩
  rw [← quarticChart_zero S]
  exact e.analyticAt_symm' (i := ContinuousLinearEquiv.refl ℝ (Coords I)) he
    (quarticChart_analytic S 0) (quarticChart_hasFDerivAt S).fderiv

#print axioms quarticChart_analytic
#print axioms quarticChart_hasFDerivAt
#print axioms quarticChart_inverse
#print axioms stationary_metric_symbol
#print axioms curvatureSymbol_zero_of_stationary
#print axioms symbol_swap₁
#print axioms symbol_swap₂
#print axioms symbol_swap₃
#print axioms pure_gauge

end KKM.StationaryNormalizationSymbol
