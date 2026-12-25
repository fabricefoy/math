import CoordinateCurvature

/-! Coordinate partials and curvature jets in coordinates with vanishing first metric derivatives. -/

open Filter Set
open scoped Topology BigOperators

namespace KKM.CoordinateMetricJet

open KKM.ShortGeodesicChart KKM.CoordinateCurvature

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Coords (ι : Type*) := ι → ℝ

noncomputable def axis (i : ι) : Coords ι := Pi.single i 1

noncomputable def D (i : ι) (f : Coords ι → ℝ) (x : Coords ι) : ℝ :=
  fderiv ℝ f x (axis i)

theorem D_congr {f g : Coords ι → ℝ} {x : Coords ι} (i : ι)
    (h : f =ᶠ[𝓝 x] g) : D i f =ᶠ[𝓝 x] D i g :=
  h.fderiv.mono fun _ hx => congrArg (fun L : Coords ι →L[ℝ] ℝ => L (axis i)) hx

theorem D_smooth {n : WithTop ℕ∞} {f : Coords ι → ℝ} {x : Coords ι}
    (i : ι) (hf : ContDiffAt ℝ (n + 1) f x) : ContDiffAt ℝ n (D i f) x :=
  (hf.fderiv_right le_rfl).clm_apply contDiffAt_const

theorem D_diff {f : Coords ι → ℝ} {x : Coords ι} (i : ι)
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (D i f) x :=
  (D_smooth (n := 1) i (by simpa using hf)).differentiableAt (by norm_num)

theorem D_const (i : ι) (c : ℝ) : D i (fun _ => c) = 0 := by ext x; simp [D]

theorem D_add (i : ι) {f g : Coords ι → ℝ} {x : Coords ι}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    D i (fun y => f y + g y) x = D i f x + D i g x := by
  simp only [D, fderiv_add hf hg, ContinuousLinearMap.add_apply]

theorem D_sub (i : ι) {f g : Coords ι → ℝ} {x : Coords ι}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    D i (fun y => f y - g y) x = D i f x - D i g x := by
  simp only [D, fderiv_sub hf hg, ContinuousLinearMap.sub_apply]

theorem D_mul (i : ι) {f g : Coords ι → ℝ} {x : Coords ι}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    D i (fun y => f y * g y) x = D i f x * g x + f x * D i g x := by
  simp only [D, fderiv_mul hf hg, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  ring

theorem D_scale (i : ι) (c : ℝ) {f : Coords ι → ℝ} {x : Coords ι}
    (hf : DifferentiableAt ℝ f x) : D i (fun y => c * f y) x = c * D i f x := by
  simpa only [D, smul_eq_mul, ContinuousLinearMap.smul_apply] using
    congrArg (fun L : Coords ι →L[ℝ] ℝ => L (axis i)) (fderiv_const_smul hf c)

theorem D_sum {κ : Type*} [Fintype κ] (i : ι) {f : κ → Coords ι → ℝ} {x : Coords ι}
    (hf : ∀ j, DifferentiableAt ℝ (f j) x) :
    D i (fun y => ∑ j, f j y) x = ∑ j, D i (f j) x := by
  simp only [D, fderiv_sum (fun j _ => hf j), ContinuousLinearMap.sum_apply]

omit [DecidableEq ι] in
theorem near_diff {n : WithTop ℕ∞} {f : Coords ι → ℝ} {x : Coords ι}
    (hf : ContDiffAt ℝ n f x) (hn : 1 ≤ n) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  ((hf.of_le hn).eventually (by norm_num)).mono fun _ hy => hy.differentiableAt (by norm_num)

theorem D_mul_near (i : ι) {f g : Coords ι → ℝ} {x : Coords ι}
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x) :
    D i (fun y => f y * g y) =ᶠ[𝓝 x] fun y => D i f y * g y + f y * D i g y :=
  (near_diff hf le_rfl).mp ((near_diff hg le_rfl).mono fun _ hy hx => D_mul i hx hy)

theorem D_add_near (i : ι) {f g : Coords ι → ℝ} {x : Coords ι}
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x) :
    D i (fun y => f y + g y) =ᶠ[𝓝 x] fun y => D i f y + D i g y :=
  (near_diff hf le_rfl).mp ((near_diff hg le_rfl).mono fun _ hy hx => D_add i hx hy)

theorem D_sub_near (i : ι) {f g : Coords ι → ℝ} {x : Coords ι}
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x) :
    D i (fun y => f y - g y) =ᶠ[𝓝 x] fun y => D i f y - D i g y :=
  (near_diff hf le_rfl).mp ((near_diff hg le_rfl).mono fun _ hy hx => D_sub i hx hy)

theorem D_scale_near (i : ι) (c : ℝ) {f : Coords ι → ℝ} {x : Coords ι}
    (hf : ContDiffAt ℝ 1 f x) :
    D i (fun y => c * f y) =ᶠ[𝓝 x] fun y => c * D i f y :=
  (near_diff hf le_rfl).mono fun _ h => D_scale i c h

theorem D_sum_near {κ : Type*} [Fintype κ] (i : ι)
    {f : κ → Coords ι → ℝ} {x : Coords ι} (hf : ∀ j, ContDiffAt ℝ 1 (f j) x) :
    D i (fun y => ∑ j, f j y) =ᶠ[𝓝 x] fun y => ∑ j, D i (f j) y :=
  (Filter.eventually_all.mpr fun j => near_diff (hf j) le_rfl).mono fun _ h => D_sum i h

noncomputable def D2 (i j : ι) (f : Coords ι → ℝ) := D i (D j f)
noncomputable def D3 (i j k : ι) (f : Coords ι → ℝ) := D i (D2 j k f)

theorem D2_smooth {n : WithTop ℕ∞} {f : Coords ι → ℝ} {x : Coords ι}
    (i j : ι) (hf : ContDiffAt ℝ (n + 1 + 1) f x) : ContDiffAt ℝ n (D2 i j f) x :=
  D_smooth i (D_smooth j hf)

theorem D2_congr {f g : Coords ι → ℝ} {x : Coords ι} (i j : ι)
    (h : f =ᶠ[𝓝 x] g) : D2 i j f =ᶠ[𝓝 x] D2 i j g := D_congr i (D_congr j h)

theorem D3_congr {f g : Coords ι → ℝ} {x : Coords ι} (i j k : ι)
    (h : f =ᶠ[𝓝 x] g) : D3 i j k f =ᶠ[𝓝 x] D3 i j k g := D_congr i (D2_congr j k h)

@[simp] theorem D2_const (i j : ι) (c : ℝ) : D2 i j (fun _ => c) = 0 := by
  rw [D2, D_const]
  exact D_const i 0

@[simp] theorem D3_const (i j k : ι) (c : ℝ) : D3 i j k (fun _ => c) = 0 := by
  rw [D3, D2_const]
  exact D_const i 0

theorem D2_add_near (i j : ι) {f g : Coords ι → ℝ} {x : Coords ι}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    D2 i j (fun y => f y + g y) =ᶠ[𝓝 x] fun y => D2 i j f y + D2 i j g y := by
  have h₁ := D_congr i (D_add_near j (hf.of_le (by norm_num)) (hg.of_le (by norm_num)))
  have hf' : ContDiffAt ℝ 1 (D j f) x := D_smooth j (by simpa using hf)
  have hg' : ContDiffAt ℝ 1 (D j g) x := D_smooth j (by simpa using hg)
  exact h₁.trans (D_add_near i hf' hg')

theorem D3_add_near (i j k : ι) {f g : Coords ι → ℝ} {x : Coords ι}
    (hf : ContDiffAt ℝ 3 f x) (hg : ContDiffAt ℝ 3 g x) :
    D3 i j k (fun y => f y + g y) =ᶠ[𝓝 x] fun y => D3 i j k f y + D3 i j k g y := by
  have h₁ := D_congr i (D2_add_near j k (hf.of_le (by exact_mod_cast (show (2 : ℕ) ≤ 3 by decide)))
    (hg.of_le (by exact_mod_cast (show (2 : ℕ) ≤ 3 by decide))))
  have hf' : ContDiffAt ℝ 1 (D2 j k f) x := D2_smooth j k (by simpa using hf)
  have hg' : ContDiffAt ℝ 1 (D2 j k g) x := D2_smooth j k (by simpa using hg)
  exact h₁.trans (D_add_near i hf' hg')

theorem D2_sub_near (i j : ι) {f g : Coords ι → ℝ} {x : Coords ι}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    D2 i j (fun y => f y - g y) =ᶠ[𝓝 x] fun y => D2 i j f y - D2 i j g y := by
  have h₁ := D_congr i (D_sub_near j (hf.of_le (by norm_num)) (hg.of_le (by norm_num)))
  have hf' : ContDiffAt ℝ 1 (D j f) x := D_smooth j (by simpa using hf)
  have hg' : ContDiffAt ℝ 1 (D j g) x := D_smooth j (by simpa using hg)
  exact h₁.trans (D_sub_near i hf' hg')

theorem D3_sub_near (i j k : ι) {f g : Coords ι → ℝ} {x : Coords ι}
    (hf : ContDiffAt ℝ 3 f x) (hg : ContDiffAt ℝ 3 g x) :
    D3 i j k (fun y => f y - g y) =ᶠ[𝓝 x] fun y => D3 i j k f y - D3 i j k g y := by
  have h₁ := D_congr i (D2_sub_near j k (hf.of_le (by exact_mod_cast (show (2 : ℕ) ≤ 3 by decide)))
    (hg.of_le (by exact_mod_cast (show (2 : ℕ) ≤ 3 by decide))))
  have hf' : ContDiffAt ℝ 1 (D2 j k f) x := D2_smooth j k (by simpa using hf)
  have hg' : ContDiffAt ℝ 1 (D2 j k g) x := D2_smooth j k (by simpa using hg)
  exact h₁.trans (D_sub_near i hf' hg')

theorem D2_scale_near (i j : ι) (c : ℝ) {f : Coords ι → ℝ} {x : Coords ι}
    (hf : ContDiffAt ℝ 2 f x) :
    D2 i j (fun y => c * f y) =ᶠ[𝓝 x] fun y => c * D2 i j f y := by
  have h₁ := D_congr i (D_scale_near j c (hf.of_le (by norm_num)))
  have hf' : ContDiffAt ℝ 1 (D j f) x := D_smooth j (by simpa using hf)
  exact h₁.trans (D_scale_near i c hf')

theorem D3_scale_near (i j k : ι) (c : ℝ) {f : Coords ι → ℝ} {x : Coords ι}
    (hf : ContDiffAt ℝ 3 f x) :
    D3 i j k (fun y => c * f y) =ᶠ[𝓝 x] fun y => c * D3 i j k f y := by
  have h₁ := D_congr i (D2_scale_near j k c (hf.of_le (by exact_mod_cast (show (2 : ℕ) ≤ 3 by decide))))
  have hf' : ContDiffAt ℝ 1 (D2 j k f) x := D2_smooth j k (by simpa using hf)
  exact h₁.trans (D_scale_near i c hf')

theorem D2_mul_near (i j : ι) {f g : Coords ι → ℝ} {x : Coords ι}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    D2 i j (fun y => f y * g y) =ᶠ[𝓝 x] fun y =>
      (D2 i j f y * g y + D j f y * D i g y) + (D i f y * D j g y + f y * D2 i j g y) := by
  have hf₁ := hf.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hg₁ := hg.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have df : ContDiffAt ℝ 1 (D j f) x := D_smooth j (by simpa using hf)
  have dg : ContDiffAt ℝ 1 (D j g) x := D_smooth j (by simpa using hg)
  filter_upwards [D_congr i (D_mul_near j hf₁ hg₁),
    D_add_near i (df.mul hg₁) (hf₁.mul dg), D_mul_near i df hg₁, D_mul_near i hf₁ dg] with y h₀ h₁ h₂ h₃
  exact h₀.trans (h₁.trans (congrArg₂ (· + ·) h₂ h₃))

theorem D3_mul_near (i j k : ι) {f g : Coords ι → ℝ} {x : Coords ι}
    (hf : ContDiffAt ℝ 3 f x) (hg : ContDiffAt ℝ 3 g x) :
    D3 i j k (fun y => f y * g y) =ᶠ[𝓝 x] fun y =>
      ((D3 i j k f y * g y + D2 j k f y * D i g y) +
        (D2 i k f y * D j g y + D k f y * D2 i j g y)) +
      ((D2 i j f y * D k g y + D j f y * D2 i k g y) +
        (D i f y * D2 j k g y + f y * D3 i j k g y)) := by
  have hf₂ := hf.of_le (show (2 : WithTop ℕ∞) ≤ 3 by exact_mod_cast (show (2 : ℕ) ≤ 3 by decide))
  have hg₂ := hg.of_le (show (2 : WithTop ℕ∞) ≤ 3 by exact_mod_cast (show (2 : ℕ) ≤ 3 by decide))
  have f₀ := hf.of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)
  have g₀ := hg.of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)
  have fj : ContDiffAt ℝ 1 (D j f) x := D_smooth j (by simpa using hf₂)
  have fk : ContDiffAt ℝ 1 (D k f) x := D_smooth k (by simpa using hf₂)
  have gj : ContDiffAt ℝ 1 (D j g) x := D_smooth j (by simpa using hg₂)
  have gk : ContDiffAt ℝ 1 (D k g) x := D_smooth k (by simpa using hg₂)
  have fjk : ContDiffAt ℝ 1 (D2 j k f) x := D2_smooth j k (by simpa using hf)
  have gjk : ContDiffAt ℝ 1 (D2 j k g) x := D2_smooth j k (by simpa using hg)
  have pa := fjk.mul g₀
  have pb := fk.mul gj
  have pc := fj.mul gk
  have pd := f₀.mul gjk
  filter_upwards [D_congr i (D2_mul_near j k hf₂ hg₂),
    D_add_near i (pa.add pb) (pc.add pd), D_add_near i pa pb, D_add_near i pc pd,
    D_mul_near i fjk g₀, D_mul_near i fk gj, D_mul_near i fj gk, D_mul_near i f₀ gjk] with y h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact h₀.trans (h₁.trans (congrArg₂ (· + ·)
    (h₂.trans (congrArg₂ (· + ·) h₄ h₅)) (h₃.trans (congrArg₂ (· + ·) h₆ h₇))))

theorem D2_sum_near {κ : Type*} [Fintype κ] (i j : ι)
    {f : κ → Coords ι → ℝ} {x : Coords ι} (hf : ∀ k, ContDiffAt ℝ 2 (f k) x) :
    D2 i j (fun y => ∑ k, f k y) =ᶠ[𝓝 x] fun y => ∑ k, D2 i j (f k) y := by
  have h₁ := D_congr i (D_sum_near j (fun k => (hf k).of_le (by norm_num)))
  have hs (k : κ) : ContDiffAt ℝ 1 (D j (f k)) x := D_smooth j (by simpa using hf k)
  exact h₁.trans (D_sum_near i hs)

/-- The ordered scalar partials are the evaluations of the Hessian. -/
theorem D2_hessian (i j : ι) {f : Coords ι → ℝ} {x : Coords ι}
    (hf : ContDiffAt ℝ 2 f x) :
    D2 i j f x = fderiv ℝ (fderiv ℝ f) x (axis i) (axis j) := by
  let ev : (Coords ι →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (axis j)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num))).differentiableAt (by norm_num)
  have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (E := Coords ι) (F := Coords ι →L[ℝ] ℝ) hdf
  have hev : HasFDerivAt (⇑ev) ev (fderiv ℝ f x) := ev.hasFDerivAt
  have h : HasFDerivAt (D j f) (ev.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    HasFDerivAt.comp (𝕜 := ℝ) (F := Coords ι →L[ℝ] ℝ) x hev hd
  change fderiv ℝ (D j f) x (axis i) = _
  rw [h.fderiv]
  rfl

theorem D2_swap_near (i j : ι) {f : Coords ι → ℝ} {x : Coords ι}
    (hf : ContDiffAt ℝ 2 f x) : D2 i j f =ᶠ[𝓝 x] D2 j i f :=
  (hf.eventually (by norm_num)).mono fun _ hy => by
    rw [D2_hessian i j hy, D2_hessian j i hy]
    exact (hy.isSymmSndFDerivAt (by simp)).eq _ _

/-- Riemann tensor components in the coordinate frame, using the order
(a,b,c,d) = g(e_c,R(e_a,e_b)e_d). -/
noncomputable def component (g : Coords ι → Matrix ι ι ℝ) (a b c d : ι) (x : Coords ι) : ℝ :=
  metricPairing g x (axis c) (riemann (metricChristoffel g) x (axis a) (axis b) (axis d))

/-- The derivative of the four-covariant curvature tensor in the
coordinate frame, with the connection acting on all four slots. -/
noncomputable def derivativeComponent (g : Coords ι → Matrix ι ι ℝ)
    (m a b c d : ι) (x : Coords ι) : ℝ :=
  D m (component g a b c d) x -
    ∑ k, (christoffelEntry g k m a x * component g k b c d x +
      christoffelEntry g k m b x * component g a k c d x +
      christoffelEntry g k m c x * component g a b k d x +
      christoffelEntry g k m d x * component g a b c k x)

theorem christoffel_zero {g : Coords ι → Matrix ι ι ℝ} {x : Coords ι}
    (hzero : ∀ i j k, D i (fun y => g y j k) x = 0) (k i j : ι) :
    christoffelEntry g k i j x = 0 := by
  have hs (a b c : ι) : metricPartial g a b c x = 0 := hzero a b c
  simp only [christoffelEntry, hs, add_zero, sub_zero, mul_zero, Finset.sum_const_zero, zero_div]

theorem christoffel_component_deriv {g : Coords ι → Matrix ι ι ℝ} {x : Coords ι}
    (hΓ : DifferentiableAt ℝ (metricChristoffel g) x) (a b d k : ι) :
    fderiv ℝ (metricChristoffel g) x (axis a) (axis b) (axis d) k =
      D a (christoffelEntry g k b d) x := by
  let Γ := metricChristoffel g
  let ev : (Coords ι →L[ℝ] Coords ι →L[ℝ] Coords ι) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) k).comp
      ((ContinuousLinearMap.apply ℝ (Coords ι) (axis d)).comp
        (ContinuousLinearMap.apply ℝ (Coords ι →L[ℝ] Coords ι) (axis b)))
  have he : HasFDerivAt (⇑ev) ev (Γ x) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := Coords ι →L[ℝ] Coords ι →L[ℝ] Coords ι) (F := ℝ) ev
  have hd : HasFDerivAt Γ (fderiv ℝ Γ x) x :=
    DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (E := Coords ι) (F := Coords ι →L[ℝ] Coords ι →L[ℝ] Coords ι) hΓ
  have h := HasFDerivAt.comp (𝕜 := ℝ) (E := Coords ι)
    (F := Coords ι →L[ℝ] Coords ι →L[ℝ] Coords ι) (G := ℝ) x he hd
  have heq : (⇑ev ∘ Γ) = christoffelEntry g k b d := by
    funext y
    exact christoffel_basis g y b d k
  rw [heq] at h
  rw [D, h.fderiv]
  rfl

private noncomputable def upperComponent (g : Coords ι → Matrix ι ι ℝ) (a b d k : ι) (x : Coords ι) : ℝ :=
  D a (christoffelEntry g k b d) x - D b (christoffelEntry g k a d) x +
    ((∑ l, christoffelEntry g k a l x * christoffelEntry g l b d x) -
      ∑ l, christoffelEntry g k b l x * christoffelEntry g l a d x)

private theorem component_eq {g : Coords ι → Matrix ι ι ℝ} {x : Coords ι}
    (hΓ : DifferentiableAt ℝ (metricChristoffel g) x) (a b c d : ι) :
    component g a b c d x = ∑ k, g x c k * upperComponent g a b d k x := by
  rw [component, metricPairing_eq_dotProduct, dotProduct, Finset.sum_eq_single c]
  · have hcc : axis c c = 1 := by simp [axis]
    simp only [hcc, one_mul, Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    rw [riemann]
    simp only [Pi.add_apply, Pi.sub_apply, christoffel_component_deriv hΓ, upperComponent]
    have he (i : ι) (v : Coords ι) :
        metricChristoffel g x (axis i) v k = ∑ l, christoffelEntry g k i l x * v l := by
      rw [metricChristoffel_apply, Finset.sum_eq_single i]
      · simp [axis]
      · intro l _ hne
        simp [axis, Pi.single_apply, Ne.symm hne]
      · simp
    rw [he, he]
    simp_rw [show ∀ i j l, metricChristoffel g x (axis i) (axis j) l = christoffelEntry g l i j x
      from christoffel_basis g x]
    ring
  · intro k _ hne
    simp [axis, Pi.single_apply, Ne.symm hne]
  · simp

/-- In coordinates with identity metric and vanishing first derivatives at
the point, the curvature and its first covariant derivative are obtained
from the second and third metric partials with the same sign convention. -/
theorem normal_metric_curvature_jet {g : Coords ι → Matrix ι ι ℝ} {x : Coords ι}
    (hpos : ∀ᶠ y in 𝓝 x, (g y).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 3 (fun y => g y i j) x)
    (hI : g x = 1) (hzero : ∀ i j k, D i (fun y => g y j k) x = 0)
    (a b c d m : ι) :
    let f := fun i j k l : ι => D2 k l (fun y => g y i j)
    let B := fun y => (f b c a d y - f a c b d y - f b d a c y + f a d b c y) / 2
    component g a b c d x = B x ∧ derivativeComponent g m a b c d x = D m B x := by
  let C := christoffelEntry g
  let E (i j : ι) := fun y => g y i j
  let L (k i j : ι) := fun y => ∑ l, E k l y * C l i j y
  let K (k i j : ι) := fun y => (1 / 2 : ℝ) * (D i (E j k) y + D j (E i k) y - D k (E i j) y)
  have hg₂ (i j : ι) : ContDiffAt ℝ 2 (E i j) x :=
    (hg i j).of_le (by exact_mod_cast (show (2 : ℕ) ≤ 3 by decide))
  have hg₁ (i j : ι) : ContDiffAt ℝ 1 (E i j) x := (hg₂ i j).of_le (by norm_num)
  have hC (k i j : ι) : ContDiffAt ℝ 2 (C k i j) x :=
    christoffelEntry_contDiffAt_succ hpos.self_of_nhds (fun i j => by simpa using hg i j) k i j
  have hC₁ (k i j : ι) : ContDiffAt ℝ 1 (C k i j) x := (hC k i j).of_le (by norm_num)
  have hc0 (k i j : ι) : C k i j x = 0 := christoffel_zero hzero k i j
  have hΓ : ContDiffAt ℝ 2 (metricChristoffel g) x :=
    metricChristoffel_contDiffAt_succ hpos.self_of_nhds (fun i j => by simpa using hg i j)
  have hcomp : component g a b c d =ᶠ[𝓝 x] fun y => ∑ k, E c k y * upperComponent g a b d k y :=
    (hΓ.eventually (by norm_num)).mono fun _ h =>
      component_eq (h.differentiableAt (by norm_num)) a b c d
  have hL (k i j : ι) : L k i j =ᶠ[𝓝 x] K k i j := by
    filter_upwards [hpos] with y hy
    -- The first-kind formula itself is the inverse-metric contraction.
    have h := christoffel_lowered (g := g) hy i j k
    change (∑ l, E k l y * C l i j y) =
      (D i (E j k) y + D j (E i k) y - D k (E i j) y) / 2 at h
    change (∑ l, E k l y * C l i j y) = _
    rw [h]
    ring
  have hI' (i j : ι) : E i j x = if i = j then 1 else 0 := by
    change g x i j = _
    rw [hI, Matrix.one_apply]
  have hFirst (r k i j : ι) : D r (L k i j) x = D r (C k i j) x := by
    change D r (fun y => ∑ l, E k l y * C l i j y) x = _
    rw [D_sum r (fun l => ((hg₁ k l).mul (hC₁ l i j)).differentiableAt le_rfl)]
    have hh (l : ι) : D r (fun y => E k l y * C l i j y) x = E k l x * D r (C l i j) x := by
      rw [D_mul r ((hg₁ k l).differentiableAt le_rfl) ((hC₁ l i j).differentiableAt le_rfl),
        hc0, mul_zero, zero_add]
    simp_rw [hh, hI', ite_mul, one_mul, zero_mul]
    simp
  have hSecond (r s k i j : ι) : D2 r s (L k i j) x = D2 r s (C k i j) x := by
    have hh := (D2_sum_near r s (f := fun l y => E k l y * C l i j y)
      (fun l => (hg₂ k l).mul (hC l i j))).self_of_nhds
    change D2 r s (L k i j) x = _ at hh
    rw [hh]
    have hl (l : ι) : D2 r s (fun y => E k l y * C l i j y) x = E k l x * D2 r s (C l i j) x := by
      rw [(D2_mul_near r s (hg₂ k l) (hC l i j)).self_of_nhds]
      simp only [hc0, show ∀ r, D r (E k l) x = 0 from fun r => hzero r k l,
        mul_zero, zero_mul, zero_add, add_zero]
    simp_rw [hl, hI', ite_mul, one_mul, zero_mul]
    simp
  have hUp (k : ι) : upperComponent g a b d k x = D a (C k b d) x - D b (C k a d) x := by
    simp only [upperComponent, C, hc0, mul_zero, Finset.sum_const_zero, sub_self, add_zero]
  have hUp₁ (k : ι) : ContDiffAt ℝ 1 (upperComponent g a b d k) x := by
    unfold upperComponent
    exact ((D_smooth (n := 1) a (by simpa using hC k b d)).sub
      (D_smooth (n := 1) b (by simpa using hC k a d))).add
      ((ContDiffAt.sum fun l _ => (hC₁ k a l).mul (hC₁ l b d)).sub
        (ContDiffAt.sum fun l _ => (hC₁ k b l).mul (hC₁ l a d)))
  have hUpD (k : ι) : D m (upperComponent g a b d k) x = D2 m a (C k b d) x - D2 m b (C k a d) x := by
    let A := fun y => D a (C k b d) y - D b (C k a d) y
    let P := fun y => ∑ l, C k a l y * C l b d y
    let Q := fun y => ∑ l, C k b l y * C l a d y
    have hf := D_diff a (hC k b d)
    have hh := D_diff b (hC k a d)
    have hp (l : ι) := ((hC₁ k a l).mul (hC₁ l b d)).differentiableAt le_rfl
    have hq (l : ι) := ((hC₁ k b l).mul (hC₁ l a d)).differentiableAt le_rfl
    have pD : D m P x = 0 := by
      change D m (fun y => ∑ l, C k a l y * C l b d y) x = 0
      rw [D_sum m hp]
      simp_rw [D_mul m ((hC₁ k a _).differentiableAt le_rfl) ((hC₁ _ b d).differentiableAt le_rfl),
        hc0, zero_mul, mul_zero, zero_add, Finset.sum_const_zero]
    have qD : D m Q x = 0 := by
      change D m (fun y => ∑ l, C k b l y * C l a d y) x = 0
      rw [D_sum m hq]
      simp_rw [D_mul m ((hC₁ k b _).differentiableAt le_rfl) ((hC₁ _ a d).differentiableAt le_rfl),
        hc0, zero_mul, mul_zero, zero_add, Finset.sum_const_zero]
    change D m (fun y => A y + (P y - Q y)) x = _
    rw [D_add m (hf.sub hh) ((DifferentiableAt.sum fun l _ => hp l).sub
      (DifferentiableAt.sum fun l _ => hq l)), D_sub m (DifferentiableAt.sum fun l _ => hp l)
      (DifferentiableAt.sum fun l _ => hq l), pD, qD, sub_zero, add_zero]
    exact D_sub m hf hh
  have hcv : component g a b c d x = upperComponent g a b d c x := by
    rw [hcomp.self_of_nhds]
    simp [hI']
  have hcd : D m (component g a b c d) x = D m (upperComponent g a b d c) x := by
    rw [(D_congr m hcomp).self_of_nhds, D_sum m
      (fun k => ((hg₁ c k).mul (hUp₁ k)).differentiableAt le_rfl)]
    simp_rw [D_mul m ((hg₁ c _).differentiableAt le_rfl) ((hUp₁ _).differentiableAt le_rfl),
      show ∀ k, D m (E c k) x = 0 from hzero m c, zero_mul, zero_add, hI',
      ite_mul, one_mul]
    simp
  have hLK (i j k : ι) : D i (L c j k) =ᶠ[𝓝 x] D i (K c j k) := D_congr i (hL c j k)
  have hK (i j k : ι) :
      D i (K c j k) =ᶠ[𝓝 x] fun y =>
        (1 / 2 : ℝ) * (D2 i j (E k c) y + D2 i k (E j c) y - D2 i c (E j k) y) := by
    have h₁ : ContDiffAt ℝ 1 (D j (E k c)) x := D_smooth _ (by simpa using hg₂ k c)
    have h₂ : ContDiffAt ℝ 1 (D k (E j c)) x := D_smooth _ (by simpa using hg₂ j c)
    have h₃ : ContDiffAt ℝ 1 (D c (E j k)) x := D_smooth _ (by simpa using hg₂ j k)
    filter_upwards [D_scale_near i (1 / 2) ((h₁.add h₂).sub h₃), D_sub_near i (h₁.add h₂) h₃,
      D_add_near i h₁ h₂] with y hs hd ha
    change D i (fun y => (1 / 2 : ℝ) * (D j (E k c) y + D k (E j c) y - D c (E j k) y)) y = _
    rw [hs, hd, ha]
    rfl
  have hKdiff : (fun y => D a (L c b d) y - D b (L c a d) y) =ᶠ[𝓝 x]
      fun y => (D2 a d (E b c) y - D2 b d (E a c) y -
        D2 a c (E b d) y + D2 b c (E a d) y) / 2 := by
    filter_upwards [hLK a b d, hLK b a d, hK a b d, hK b a d, D2_swap_near a b (hg₂ d c)]
      with y h₁ h₂ h₃ h₄ hs
    rw [h₁, h₂, h₃, h₄, hs]
    ring
  have hDdiff (i j : ι) : DifferentiableAt ℝ (D i (L c j d)) x :=
    D_diff i (ContDiffAt.sum fun k _ => (hg₂ c k).mul (hC k j d))
  dsimp only
  constructor
  · rw [hcv, hUp, ← hFirst a, ← hFirst b]
    exact hKdiff.self_of_nhds
  · unfold derivativeComponent
    simp only [hc0, C, zero_mul, add_zero, Finset.sum_const_zero, sub_zero]
    rw [hcd, hUpD, ← hSecond m a, ← hSecond m b]
    have hh := (D_congr m hKdiff).self_of_nhds
    rw [D_sub m (hDdiff a b) (hDdiff b a)] at hh
    exact hh

private noncomputable def loweredSymbol
    (g : Coords ι → Matrix ι ι ℝ) (c i j : ι) (x : Coords ι) : ℝ :=
  (D i (fun y => g y j c) x + D j (fun y => g y i c) x - D c (fun y => g y i j) x) / 2

private theorem loweredSymbol_smooth {g : Coords ι → Matrix ι ι ℝ} {x : Coords ι}
    {n : WithTop ℕ∞} (hg : ∀ i j, ContDiffAt ℝ (n + 1) (fun y => g y i j) x)
    (c i j : ι) : ContDiffAt ℝ n (loweredSymbol g c i j) x :=
  (((D_smooth i (hg j c)).add (D_smooth j (hg i c))).sub (D_smooth c (hg i j))).div_const _

private theorem loweredSymbol_deriv {g : Coords ι → Matrix ι ι ℝ} {x : Coords ι}
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x)
    (r c i j : ι) :
    D r (loweredSymbol g c i j) =ᶠ[𝓝 x] fun y =>
      (D2 r i (fun z => g z j c) y + D2 r j (fun z => g z i c) y -
        D2 r c (fun z => g z i j) y) / 2 := by
  have hi : ContDiffAt ℝ 1 (D i (fun y => g y j c)) x := D_smooth i (by simpa using hg j c)
  have hj : ContDiffAt ℝ 1 (D j (fun y => g y i c)) x := D_smooth j (by simpa using hg i c)
  have hc : ContDiffAt ℝ 1 (D c (fun y => g y i j)) x := D_smooth c (by simpa using hg i j)
  filter_upwards [D_scale_near r (1 / 2) ((hi.add hj).sub hc), D_sub_near r (hi.add hj) hc,
    D_add_near r hi hj] with y hscale hsub hadd
  change D r (fun z => (D i (fun w => g w j c) z + D j (fun w => g w i c) z -
    D c (fun w => g w i j) z) / 2) y = _
  rw [show (fun z => (D i (fun w => g w j c) z + D j (fun w => g w i c) z -
      D c (fun w => g w i j) z) / 2) =
      (fun z => (1 / 2 : ℝ) * (D i (fun w => g w j c) z + D j (fun w => g w i c) z -
        D c (fun w => g w i j) z)) from funext (fun _ => by ring), hscale, hsub, hadd]
  unfold D2
  ring

private noncomputable def curvaturePrincipal
    (g : Coords ι → Matrix ι ι ℝ) (a b c d : ι) (x : Coords ι) : ℝ :=
  (D2 a d (fun y => g y b c) x - D2 b d (fun y => g y a c) x -
    D2 a c (fun y => g y b d) x + D2 b c (fun y => g y a d) x) / 2

private noncomputable def curvatureFactor
    (g : Coords ι → Matrix ι ι ℝ) (c a k : ι) (x : Coords ι) : ℝ :=
  loweredSymbol g c a k x - D a (fun y => g y c k) x

private noncomputable def curvatureQuadratic
    (g : Coords ι → Matrix ι ι ℝ) (a b c d : ι) (x : Coords ι) : ℝ :=
  (∑ k, curvatureFactor g c a k x * christoffelEntry g k b d x) -
    ∑ k, curvatureFactor g c b k x * christoffelEntry g k a d x

private theorem component_split {g : Coords ι → Matrix ι ι ℝ} {x : Coords ι}
    (hpos : ∀ᶠ y in 𝓝 x, (g y).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x) (a b c d : ι) :
    component g a b c d =ᶠ[𝓝 x] fun y =>
      curvaturePrincipal g a b c d y + curvatureQuadratic g a b c d y := by
  have hl (i j : ι) : (fun y => ∑ k, g y c k * christoffelEntry g k i j y) =ᶠ[𝓝 x]
      loweredSymbol g c i j := hpos.mono fun _ h => christoffel_lowered h i j c
  have hΓ : ContDiffAt ℝ 1 (metricChristoffel g) x :=
    metricChristoffel_contDiffAt_succ hpos.self_of_nhds (fun i j => by simpa using hg i j)
  have hgd : ∀ᶠ y in 𝓝 x, ∀ i j, ContDiffAt ℝ 2 (fun z => g z i j) y := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro j
    exact (hg i j).eventually (by norm_num)
  filter_upwards [hpos, hgd, hΓ.eventually (by norm_num),
    D_congr a (hl b d), D_congr b (hl a d), loweredSymbol_deriv hg a c b d,
    loweredSymbol_deriv hg b c a d, D2_swap_near a b (hg d c)] with y hy hgy hΓy hA hB hDa hDb hSwap
  have hDer (r i : ι) (he : D r (fun z => ∑ k, g z c k * christoffelEntry g k i d z) y =
      D r (loweredSymbol g c i d) y) :
      (∑ k, g y c k * D r (christoffelEntry g k i d) y) =
        D r (loweredSymbol g c i d) y - ∑ k, D r (fun z => g z c k) y * christoffelEntry g k i d y := by
    have hg' (k : ι) := (hgy c k).differentiableAt (by norm_num)
    have hC (k : ι) : DifferentiableAt ℝ (christoffelEntry g k i d) y :=
      (christoffelEntry_contDiffAt_succ (n := 1) hy (fun i j => by simpa using hgy i j) k i d).differentiableAt le_rfl
    rw [D_sum r (fun k => (hg' k).mul (hC k))] at he
    simp_rw [D_mul r (hg' _) (hC _), Finset.sum_add_distrib] at he
    linarith
  have hProd (r i : ι) :
      (∑ k, g y c k * ∑ l, christoffelEntry g k r l y * christoffelEntry g l i d y) =
        ∑ l, loweredSymbol g c r l y * christoffelEntry g l i d y := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => congrArg (fun z => z * christoffelEntry g j i d y)
      (christoffel_lowered hy r j c))
  rw [component_eq (hΓy.differentiableAt le_rfl)]
  simp only [upperComponent, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hDer a b hA, hDer b a hB, hProd a b, hProd b a, hDa, hDb, hSwap]
  simp only [curvaturePrincipal, curvatureQuadratic, curvatureFactor, sub_mul, Finset.sum_sub_distrib]
  ring

/-- Four-index second metric partials, with derivative slots first. -/
abbrev MetricSecondPart (ι : Type*) := ι → ι → ι → ι → ℝ

noncomputable def metricSecondPart (g : Coords ι → Matrix ι ι ℝ) (x : Coords ι) :
    MetricSecondPart ι := fun m n i j => D2 m n (fun y => g y i j) x

noncomputable def curvatureFromSecond (A : MetricSecondPart ι) (a b c d : ι) : ℝ :=
  (A a d b c - A b d a c - A a c b d + A b c a d) / 2

/-- Lowering the output index makes the second-part term explicit.
The remaining terms involve only first metric partials and the connection. -/
theorem component_eq_secondPart_add_firstOrder
    {g : Coords ι → Matrix ι ι ℝ} {x : Coords ι}
    (hp : ∀ᶠ y in 𝓝 x, (g y).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x) (a b c d : ι) :
    let P := fun r i j => D r (fun y => g y i j) x
    let C := fun c i j => (P i j c + P j i c - P c i j) / 2
    component g a b c d x = curvatureFromSecond (metricSecondPart g x) a b c d +
      ((∑ k, (C c a k - P a c k) * christoffelEntry g k b d x) -
        ∑ k, (C c b k - P b c k) * christoffelEntry g k a d x) :=
  (component_split hp hg a b c d).self_of_nhds

noncomputable def symbolFromSecond (A : MetricSecondPart ι) (r c i j : ι) : ℝ :=
  (A r i j c + A r j i c - A r c i j) / 2

private theorem symbol_deriv_normal {g : Coords ι → Matrix ι ι ℝ} {x : Coords ι}
    (hpos : ∀ᶠ y in 𝓝 x, (g y).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x)
    (hI : g x = 1) (hzero : ∀ i j k, D i (fun y => g y j k) x = 0) (r c i j : ι) :
    D r (christoffelEntry g c i j) x = symbolFromSecond (metricSecondPart g x) r c i j := by
  have hl : (fun y => ∑ k, g y c k * christoffelEntry g k i j y) =ᶠ[𝓝 x]
      loweredSymbol g c i j := hpos.mono fun _ h => christoffel_lowered h i j c
  have h := (D_congr r hl).self_of_nhds
  have hg' (k : ι) := (hg c k).differentiableAt (by norm_num)
  have hC (k : ι) : DifferentiableAt ℝ (christoffelEntry g k i j) x :=
    (christoffelEntry_contDiffAt_succ (n := 1) hpos.self_of_nhds
      (fun i j => by simpa using hg i j) k i j).differentiableAt le_rfl
  rw [D_sum r (fun k => (hg' k).mul (hC k))] at h
  simp_rw [D_mul r (hg' _) (hC _), hzero, zero_mul, zero_add] at h
  have h' : D r (christoffelEntry g c i j) x = D r (loweredSymbol g c i j) x := by
    simpa [hI, Matrix.one_apply, ite_mul] using h
  exact h'.trans (loweredSymbol_deriv hg r c i j).self_of_nhds

private noncomputable def quadraticSide (A : MetricSecondPart ι) (m n a b c d : ι) : ℝ :=
  ∑ k, ((symbolFromSecond A n c a k - A n a c k) * symbolFromSecond A m k b d +
    (symbolFromSecond A m c a k - A m a c k) * symbolFromSecond A n k b d)

/-- The part of the second covariant curvature derivative determined
entirely by the second metric partials in normal coordinates. -/
noncomputable def secondCurvatureLower (A : MetricSecondPart ι) (m n a b c d : ι) : ℝ :=
  quadraticSide A m n a b c d - quadraticSide A m n b a c d -
    ∑ k, (symbolFromSecond A m k n a * curvatureFromSecond A k b c d +
      symbolFromSecond A m k n b * curvatureFromSecond A a k c d +
      symbolFromSecond A m k n c * curvatureFromSecond A a b k d +
      symbolFromSecond A m k n d * curvatureFromSecond A a b c k)

omit [DecidableEq ι] in
/-- The quadratic term is smooth along every entrywise smooth family. -/
theorem contDiff_secondCurvatureLower {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N : WithTop ℕ∞} (A : E → MetricSecondPart ι)
    (hA : ∀ m n a b, ContDiff ℝ N (fun x => A x m n a b)) (m n a b c d : ι) :
    ContDiff ℝ N (fun x => secondCurvatureLower (A x) m n a b c d) := by
  unfold secondCurvatureLower quadraticSide symbolFromSecond curvatureFromSecond
  repeat' first
    | (apply ContDiff.sum; intro k hk)
    | apply ContDiff.mul
    | apply ContDiff.add
    | apply ContDiff.sub
    | apply ContDiff.div_const
    | apply ContDiff.neg
    | exact contDiff_const
    | exact hA _ _ _ _


/-- The covariant derivative of the five-covariant curvature derivative.
The connection acts on the derivative slot `n` and on all curvature slots. -/
noncomputable def secondDerivativeComponent (g : Coords ι → Matrix ι ι ℝ)
    (m n a b c d : ι) (x : Coords ι) : ℝ :=
  D m (derivativeComponent g n a b c d) x -
    ∑ k, (christoffelEntry g k m n x * derivativeComponent g k a b c d x +
      christoffelEntry g k m a x * derivativeComponent g n k b c d x +
      christoffelEntry g k m b x * derivativeComponent g n a k c d x +
      christoffelEntry g k m c x * derivativeComponent g n a b k d x +
      christoffelEntry g k m d x * derivativeComponent g n a b c k x)

/-- Four successive ordered partials, arranged as the fourth metric jet. -/
noncomputable def metricFourthPart (g : Coords ι → Matrix ι ι ℝ) (x : Coords ι) :
    ι → ι → MetricSecondPart ι := fun m n r s i j => D2 m n (D2 r s (fun y => g y i j)) x

/-- For a smooth metric in coordinates normalized at a point, the actual
second covariant curvature derivative is linear in the fourth partials.
The lower-order term only uses the second metric partials. -/
theorem normal_metric_second_curvature_jet {g : Coords ι → Matrix ι ι ℝ} {x : Coords ι}
    (hpos : ∀ᶠ y in 𝓝 x, (g y).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 4 (fun y => g y i j) x)
    (hI : g x = 1) (hzero : ∀ i j k, D i (fun y => g y j k) x = 0)
    (m n a b c d : ι) :
    secondDerivativeComponent g m n a b c d x =
      curvatureFromSecond (metricFourthPart g x m n) a b c d +
      secondCurvatureLower (metricSecondPart g x) m n a b c d := by
  let E (i j : ι) := fun y => g y i j
  let C := christoffelEntry g
  let A := metricSecondPart g x
  have hg₂ (i j : ι) : ContDiffAt ℝ 2 (E i j) x :=
    (hg i j).of_le (by exact_mod_cast (show (2 : ℕ) ≤ 4 by decide))
  have hg₃ (i j : ι) : ContDiffAt ℝ 3 (E i j) x :=
    (hg i j).of_le (by exact_mod_cast (show (3 : ℕ) ≤ 4 by decide))
  have hC (k i j : ι) : ContDiffAt ℝ 2 (C k i j) x :=
    christoffelEntry_contDiffAt_succ hpos.self_of_nhds (fun i j => by simpa using hg₃ i j) k i j
  have hC0 (k i j : ι) : C k i j x = 0 := christoffel_zero hzero k i j
  have hCD (r k i j : ι) : D r (C k i j) x = symbolFromSecond A r k i j :=
    symbol_deriv_normal hpos hg₂ hI hzero r k i j
  have hh (r s i j : ι) : ContDiffAt ℝ 2 (D2 r s (E i j)) x :=
    D2_smooth r s (by simpa using hg i j)
  have hP (a b c d : ι) : ContDiffAt ℝ 2 (curvaturePrincipal g a b c d) x :=
    ((((hh a d b c).sub (hh b d a c)).sub (hh a c b d)).add (hh b c a d)).div_const _
  have hK (c a k : ι) : ContDiffAt ℝ 2 (curvatureFactor g c a k) x :=
    (loweredSymbol_smooth (fun i j => by simpa using hg₃ i j) c a k).sub
      (D_smooth a (by simpa using hg₃ c k))
  have hQ (a b c d : ι) : ContDiffAt ℝ 2 (curvatureQuadratic g a b c d) x :=
    (ContDiffAt.sum fun k _ => (hK c a k).mul (hC k b d)).sub
      (ContDiffAt.sum fun k _ => (hK c b k).mul (hC k a d))
  have hR (a b c d : ι) : ContDiffAt ℝ 2 (component g a b c d) x :=
    ((hP a b c d).add (hQ a b c d)).congr_of_eventuallyEq (component_split hpos hg₂ a b c d)
  have hKv (c a k : ι) : curvatureFactor g c a k x = 0 := by
    simp [curvatureFactor, loweredSymbol, hzero]
  have hKd (r c a k : ι) : D r (curvatureFactor g c a k) x =
      symbolFromSecond A r c a k - A r a c k := by
    unfold curvatureFactor
    rw [D_sub r ((loweredSymbol_smooth (n := 1) hg₂ c a k).differentiableAt le_rfl)
      (D_diff a (hg₂ c k)), (loweredSymbol_deriv hg₂ r c a k).self_of_nhds]
    rfl
  have hSide (a b c d : ι) :
      D2 m n (fun y => ∑ k, curvatureFactor g c a k y * C k b d y) x =
        quadraticSide A m n a b c d := by
    rw [(D2_sum_near m n (fun k => (hK c a k).mul (hC k b d))).self_of_nhds]
    unfold quadraticSide
    apply Finset.sum_congr rfl
    intro k _
    rw [(D2_mul_near m n (hK c a k) (hC k b d)).self_of_nhds]
    simp [hKv, hC0, hKd, hCD]
  have hPrincipal : D2 m n (curvaturePrincipal g a b c d) x =
      curvatureFromSecond (metricFourthPart g x m n) a b c d := by
    let X := D2 a d (E b c)
    let Y := D2 b d (E a c)
    let Z := D2 a c (E b d)
    let W := D2 b c (E a d)
    have hx : ContDiffAt ℝ 2 X x := hh a d b c
    have hy : ContDiffAt ℝ 2 Y x := hh b d a c
    have hz : ContDiffAt ℝ 2 Z x := hh a c b d
    have hw : ContDiffAt ℝ 2 W x := hh b c a d
    change D2 m n (fun y => (X y - Y y - Z y + W y) / 2) x = _
    rw [show (fun y => (X y - Y y - Z y + W y) / 2) =
      (fun y => (1 / 2 : ℝ) * (X y - Y y - Z y + W y)) from funext (fun _ => by ring),
      (D2_scale_near m n (1 / 2) (((hx.sub hy).sub hz).add hw)).self_of_nhds]
    dsimp only
    rw [(D2_add_near m n ((hx.sub hy).sub hz) hw).self_of_nhds]
    dsimp only
    rw [(D2_sub_near m n (hx.sub hy) hz).self_of_nhds]
    dsimp only
    rw [(D2_sub_near m n hx hy).self_of_nhds]
    unfold curvatureFromSecond metricFourthPart
    change (1 / 2 : ℝ) * (D2 m n X x - D2 m n Y x - D2 m n Z x + D2 m n W x) = _
    ring
  have hComp : D2 m n (component g a b c d) x =
      curvatureFromSecond (metricFourthPart g x m n) a b c d +
      (quadraticSide A m n a b c d - quadraticSide A m n b a c d) := by
    rw [(D2_congr m n (component_split hpos hg₂ a b c d)).self_of_nhds,
      (D2_add_near m n (hP a b c d) (hQ a b c d)).self_of_nhds]
    dsimp only
    rw [hPrincipal]
    unfold curvatureQuadratic
    rw [(D2_sub_near m n (ContDiffAt.sum fun k _ => (hK c a k).mul (hC k b d))
      (ContDiffAt.sum fun k _ => (hK c b k).mul (hC k a d))).self_of_nhds]
    dsimp only
    rw [hSide a b c d, hSide b a c d]
  have hR0 (a b c d : ι) : component g a b c d x = curvatureFromSecond A a b c d :=
    (normal_metric_curvature_jet hpos hg₃ hI hzero a b c d m).1
  let term (k : ι) (y : Coords ι) := C k n a y * component g k b c d y +
      C k n b y * component g a k c d y + C k n c y * component g a b k d y +
        C k n d y * component g a b c k y
  have ht (k : ι) : DifferentiableAt ℝ (term k) x :=
    (((((hC k n a).mul (hR k b c d)).add ((hC k n b).mul (hR a k c d))).add
      ((hC k n c).mul (hR a b k d))).add ((hC k n d).mul (hR a b c k))).differentiableAt (by norm_num)
  have htD (k : ι) : D m (term k) x =
      symbolFromSecond A m k n a * curvatureFromSecond A k b c d +
      symbolFromSecond A m k n b * curvatureFromSecond A a k c d +
      symbolFromSecond A m k n c * curvatureFromSecond A a b k d +
      symbolFromSecond A m k n d * curvatureFromSecond A a b c k := by
    let f₁ := fun y => C k n a y * component g k b c d y
    let f₂ := fun y => C k n b y * component g a k c d y
    let f₃ := fun y => C k n c y * component g a b k d y
    let f₄ := fun y => C k n d y * component g a b c k y
    have h₁ : ContDiffAt ℝ 2 f₁ x := (hC k n a).mul (hR k b c d)
    have h₂ : ContDiffAt ℝ 2 f₂ x := (hC k n b).mul (hR a k c d)
    have h₃ : ContDiffAt ℝ 2 f₃ x := (hC k n c).mul (hR a b k d)
    have h₄ : ContDiffAt ℝ 2 f₄ x := (hC k n d).mul (hR a b c k)
    change D m (fun y => f₁ y + f₂ y + f₃ y + f₄ y) x = _
    rw [D_add m (((h₁.add h₂).add h₃).differentiableAt (by norm_num))
      (h₄.differentiableAt (by norm_num)),
      D_add m ((h₁.add h₂).differentiableAt (by norm_num)) (h₃.differentiableAt (by norm_num)),
      D_add m (h₁.differentiableAt (by norm_num)) (h₂.differentiableAt (by norm_num))]
    have diffC (i : ι) := (hC k n i).differentiableAt (by norm_num)
    have diffR (a b c d : ι) := (hR a b c d).differentiableAt (by norm_num)
    unfold f₁ f₂ f₃ f₄
    rw [D_mul m (diffC a) (diffR k b c d), D_mul m (diffC b) (diffR a k c d),
      D_mul m (diffC c) (diffR a b k d), D_mul m (diffC d) (diffR a b c k)]
    simp [hC0, hCD, hR0]
  unfold secondDerivativeComponent
  simp only [show ∀ k i j, christoffelEntry g k i j x = 0 from hC0,
    zero_mul, add_zero, Finset.sum_const_zero, sub_zero]
  change D m (fun y => D n (component g a b c d) y - ∑ k, term k y) x = _
  rw [D_sub m (D_diff n (hR a b c d)) (DifferentiableAt.sum (fun k _ => ht k)),
    D_sum m ht, show D m (D n (component g a b c d)) x = D2 m n (component g a b c d) x from rfl,
    hComp]
  simp_rw [htD]
  unfold secondCurvatureLower
  ring

end KKM.CoordinateMetricJet

#print axioms KKM.CoordinateMetricJet.normal_metric_curvature_jet
