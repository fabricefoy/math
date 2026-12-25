import AffineCubicHull
import PseudoRiemannianHullRigidity

/-! Six fixed Lorentzian planes detect the curvature tensor modulo the
space-form line. The auxiliary Euclidean norm is used only for local hulls. -/

open Filter Set
open scoped Topology ContDiff

namespace KKM.LorentzianSixPlane

noncomputable section

abbrev V := Fin 4 → ℝ
abbrev Coefficients := Fin 20 → ℝ
abbrev TestIndex := Fin 6 × Fin 2 × Fin 2

/-- Signature `(-,+,+,+)` in the chosen Lorentz frame. -/
def eta (a b : V) : ℝ := -(a 0 * b 0) + a 1 * b 1 + a 2 * b 2 + a 3 * b 3

def lo : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
def hi : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

def wedge (a b : V) (i : Fin 6) : ℝ := a (lo i) * b (hi i) - a (hi i) * b (lo i)

/-- The symmetric bivector array, with the first Bianchi identity solved for
the `(03,12)` entry. The other twenty upper triangle entries are free. -/
def coefficients (c : Coefficients) : Fin 6 → Fin 6 → ℝ :=
  ![![c 0, c 1, c 2, c 3, c 4, c 5],
    ![c 1, c 6, c 7, c 8, c 9, c 10],
    ![c 2, c 7, c 11, c 9 - c 5, c 12, c 13],
    ![c 3, c 8, c 9 - c 5, c 14, c 15, c 16],
    ![c 4, c 9, c 12, c 15, c 17, c 18],
    ![c 5, c 10, c 13, c 16, c 18, c 19]]

def tensor (c : Coefficients) (a b u v : V) : ℝ :=
  ∑ i : Fin 6, wedge a b i * (∑ j : Fin 6, coefficients c i j * wedge u v j)

def planeA : Fin 6 → V :=
  ![![0, 1, 0, 1],
    ![0, 0, 1, 0],
    ![0, 1, 0, 0],
    ![0, 0, 0, 1],
    ![0, 0, 0, 1],
    ![0, 0, 1, 1]]
def planeB : Fin 6 → V :=
  ![![1, 0, 2, 0],
    ![0, 1, 0, 1],
    ![1, 0, 0, 0],
    ![0, 0, 1, 0],
    ![0, 1, 1, 0],
    ![1, 0, 0, 0]]
def normal : Fin 6 → Fin 2 → V :=
  ![![![0, 1, 0, -1],
    ![2, 0, 1, 0]],
    ![![1, 0, 0, 0],
    ![0, 1, 0, -1]],
    ![![0, 0, 1, 0],
    ![0, 0, 0, 1]],
    ![![1, 0, 0, 0],
    ![0, 1, 0, 0]],
    ![![1, 0, 0, 0],
    ![0, 1, -1, 0]],
    ![![0, 1, 0, 0],
    ![0, 0, 1, -1]]]

def direction (i : Fin 6) (j : Fin 2) : V := ![planeA i, planeB i] j

def evaluate (c : Coefficients) (i : TestIndex) : ℝ :=
  tensor c (planeA i.1) (planeB i.1) (direction i.1 i.2.1) (normal i.1 i.2.2)

def tests : Coefficients →ₗ[ℝ] (TestIndex → ℝ) where
  toFun c := evaluate c
  map_add' c d := by
    funext i
    have H (j k : Fin 6) :
        coefficients (c + d) j k = coefficients c j k + coefficients d j k := by
      fin_cases j <;> fin_cases k <;> simp [coefficients] <;> ring
    simp only [Pi.add_apply, evaluate, tensor, H, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' s c := by
    funext i
    have H (j k : Fin 6) : coefficients (s • c) j k = s * coefficients c j k := by
      fin_cases j <;> fin_cases k <;> simp [coefficients] <;> ring
    simp only [RingHom.id_apply, evaluate, tensor, H, smul_eq_mul, Pi.smul_apply]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- Coefficients of the lowered tensor of sectional curvature `+1`. -/
def spaceForm : Coefficients := ![1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, -1, 0, -1]

set_option maxHeartbeats 1400000 in
private theorem eq_spaceForm_of_tests_zero (c : Coefficients) (h : tests c = 0) :
    c = c 0 • spaceForm := by
  have hz (i : TestIndex) : evaluate c i = 0 := congrFun h i
  have h0 := hz (0,0,0)
  have h1 := hz (0,0,1)
  have h2 := hz (0,1,0)
  have h3 := hz (0,1,1)
  have h4 := hz (1,0,0)
  have h5 := hz (1,0,1)
  have h6 := hz (1,1,0)
  have h7 := hz (1,1,1)
  have h8 := hz (2,0,0)
  have h9 := hz (2,0,1)
  have h10 := hz (2,1,0)
  have h11 := hz (2,1,1)
  have h12 := hz (3,0,0)
  have h13 := hz (3,0,1)
  have h14 := hz (3,1,0)
  have h15 := hz (3,1,1)
  have h17 := hz (4,0,1)
  have h18 := hz (4,1,0)
  have h23 := hz (5,1,1)
  simp [-neg_eq_zero, evaluate, tensor, Fin.sum_univ_succ, wedge, lo, hi, planeA, planeB,
    direction, normal, coefficients, Matrix.cons_val_two, Matrix.cons_val_three] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h17 h18 h23
  funext i
  fin_cases i <;> simp [spaceForm, Pi.smul_apply]
  · linear_combination -h10
  · linear_combination -h11
  · linear_combination -h8
  · linear_combination -h9
  · linear_combination (-1 / 3 : ℝ) * h6 + (-1 / 3 : ℝ) * h8 + (1 / 3 : ℝ) * h9 + (-1 / 3 : ℝ) * h12 + (-1 / 3 : ℝ) * h14 + (1 / 3 : ℝ) * h18
  · linear_combination h2 + 4 * h5 + 4 * h8 - 4 * h12 - h23
  · linear_combination (1 / 3 : ℝ) * h3 + 2 * h4 + h10
  · linear_combination h4 + h14
  · linear_combination (1 / 3 : ℝ) * h6 + (1 / 3 : ℝ) * h8 + (2 / 3 : ℝ) * h9 + (1 / 3 : ℝ) * h12 + (-2 / 3 : ℝ) * h14 + (2 / 3 : ℝ) * h18
  · linear_combination h14
  · linear_combination h2 + 4 * h5 + 4 * h8 - 4 * h12
  · linear_combination (1 / 2 : ℝ) * h0 + h7 + h9
  · linear_combination h12
  · linear_combination (1 / 4 : ℝ) * h1 + (-1 / 2 : ℝ) * h2 + (-3 / 2 : ℝ) * h5 + (5 / 4 : ℝ) * h6 - 2 * h8 + h11 + 2 * h12 + h15
  · linear_combination (1 / 2 : ℝ) * h7 + h13
  · linear_combination h15
  · linear_combination (1 / 4 : ℝ) * h1 + (-1 / 2 : ℝ) * h2 + (-5 / 2 : ℝ) * h5 + (5 / 4 : ℝ) * h6 - 2 * h8 + h11 + 2 * h12 + h15 + h17
  · linear_combination h13
  · linear_combination (1 / 4 : ℝ) * h1 + (-1 / 2 : ℝ) * h2 + (-5 / 2 : ℝ) * h5 + (5 / 4 : ℝ) * h6 - 2 * h8 + h11 + 2 * h12 + h15

open AffineProjectiveRigidity CoordinateCurvature GaussLemma

private def e (i : Fin 4) : V := Pi.single i 1

private theorem expand_pair (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hs : ∀ a b, B a b = -B b a) (a b : V) :
    B a b = ∑ i : Fin 6, wedge a b i * B (e (lo i)) (e (hi i)) := by
  have he (v : V) : (∑ i, v i • e i) = v := by
    funext i
    simp [e, Finset.sum_apply, Pi.single_apply, mul_ite]
  have hz (i : Fin 4) : B (e i) (e i) = 0 := by linarith only [hs (e i) (e i)]
  calc
    B a b = ∑ i : Fin 4, ∑ j : Fin 4, a i * b j * B (e i) (e j) := by
      conv_lhs => rw [← he a, ← he b]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
      simp only [mul_left_comm]
    _ = _ := by
      simp [Fin.sum_univ_succ, wedge, lo, hi, hz, hs (e 1) (e 0), hs (e 2) (e 0),
        hs (e 2) (e 1), hs (e 3) (e 0), hs (e 3) (e 1), hs (e 3) (e 2)]
      ring

private abbrev FourForm := V → V → V → V → ℝ

private theorem pair_exchange (T : FourForm)
    (h₁ : ∀ a b c d, T a b c d = -T b a c d)
    (h₂ : ∀ a b c d, T a b c d = -T a b d c)
    (hb : ∀ a b c d, T a b c d + T b c a d + T c a b d = 0)
    (a b c d : V) : T a b c d = T c d a b := by
  linarith only [hb a b c d, hb a b d c, hb c d a b, hb c d b a,
    h₁ c a b d, h₁ d a b c, h₁ b c a d, h₁ b d a c,
    h₂ a b d c, h₂ c d b a, h₂ d a c b, h₂ a c d b,
    h₂ d b c a, h₂ b c d a]

private def entries (T : FourForm) (i j : Fin 6) : ℝ :=
  T (e (lo i)) (e (hi i)) (e (lo j)) (e (hi j))

private def encode (T : FourForm) : Coefficients :=
  ![entries T 0 0, entries T 0 1, entries T 0 2, entries T 0 3, entries T 0 4, entries T 0 5, entries T 1 1, entries T 1 2, entries T 1 3, entries T 1 4, entries T 1 5, entries T 2 2, entries T 2 4, entries T 2 5, entries T 3 3, entries T 3 4, entries T 3 5, entries T 4 4, entries T 4 5, entries T 5 5]

private theorem coefficients_encode (T : FourForm)
    (hs : ∀ a b c d, T a b c d = T c d a b)
    (hb : entries T 2 3 = entries T 1 4 - entries T 0 5)
    (i j : Fin 6) : coefficients (encode T) i j = entries T i j := by
  have hs' (p q : Fin 6) : entries T p q = entries T q p := hs _ _ _ _
  fin_cases i <;> fin_cases j <;> first | rfl | exact hb.symm | exact hb.symm.trans (hs' 2 3) | exact hs' _ _

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 4096 in
private theorem wedge_basis (i j : Fin 6) :
    wedge (e (lo i)) (e (hi i)) j = if j = i then 1 else 0 := by
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  fin_cases i <;> fin_cases j <;> norm_num [e,lo,hi,wedge,Pi.single_apply, Fin.reduceEq,
    Matrix.cons_val_succ,Matrix.cons_val_zero,Matrix.cons_val_two,Matrix.cons_val_three,
    h02,h03,h12,h13,h23,Ne.symm h02,Ne.symm h03,Ne.symm h12,Ne.symm h13,Ne.symm h23]

private theorem entries_tensor (c : Coefficients) (i j : Fin 6) :
    entries (tensor c) i j = coefficients c i j := by
  simp [entries,tensor,wedge_basis,ite_mul,mul_ite]

/-- Every free array is recovered from the tensor it specifies. -/
theorem encode_tensor (c : Coefficients) : encode (tensor c) = c := by
  funext i
  fin_cases i <;> simp [encode,entries_tensor,coefficients]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem spaceForm_evaluate (s : ℝ) (a b u v : V) :
    tensor (s • spaceForm) a b u v =
      s * (eta b u * eta a v - eta a u * eta b v) := by
  simp [tensor, Fin.sum_univ_succ, wedge, lo, hi, coefficients, spaceForm, eta]
  ring

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem tensor_bianchi (c : Coefficients) (a b u v : V) :
    tensor c a b u v + tensor c b u a v + tensor c u a b v = 0 := by
  simp [tensor, Fin.sum_univ_succ, wedge, lo, hi, coefficients, Matrix.cons_val_succ]
  ring

private theorem plane_normal_A (i : Fin 6) (j : Fin 2) : eta (planeA i) (normal i j) = 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [eta, planeA, normal, Matrix.cons_val_two, Matrix.cons_val_three]

private theorem plane_normal_B (i : Fin 6) (j : Fin 2) : eta (planeB i) (normal i j) = 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [eta, planeB, normal, Matrix.cons_val_two, Matrix.cons_val_three]

private theorem plane_orthogonal (i : Fin 6) : eta (planeA i) (planeB i) = 0 := by
  fin_cases i <;> norm_num [eta, planeA, planeB, Matrix.cons_val_two, Matrix.cons_val_three]

private theorem plane_norms (i : Fin 6) :
    eta (planeA i) (planeA i) ≠ 0 ∧ eta (planeB i) (planeB i) ≠ 0 := by
  fin_cases i <;> norm_num [eta, planeA, planeB, Matrix.cons_val_two, Matrix.cons_val_three]

/-- The two test vectors in the orthogonal complement are orthogonal and
nonnull, so they give independent scalar readings on the quotient. -/
theorem normal_pair (i : Fin 6) :
    eta (normal i 0) (normal i 1) = 0 ∧
      eta (normal i 0) (normal i 0) ≠ 0 ∧ eta (normal i 1) (normal i 1) ≠ 0 := by
  fin_cases i <;> norm_num [eta, normal, Matrix.cons_val_two, Matrix.cons_val_three]

private theorem spaceForm_zero : tests spaceForm = 0 := by
  funext ⟨i,j,k⟩
  change evaluate spaceForm (i,j,k) = 0
  have h := spaceForm_evaluate 1 (planeA i) (planeB i) (direction i j) (normal i k)
  have h' : (1 : ℝ) • spaceForm = spaceForm := one_smul _ _
  rw [h'] at h
  rw [evaluate, h, plane_normal_A, plane_normal_B]
  ring

theorem ker_tests : LinearMap.ker tests = ℝ ∙ spaceForm := by
  ext c
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro h
    exact ⟨c 0, (eq_spaceForm_of_tests_zero c h).symm⟩
  · rintro ⟨s,rfl⟩
    simp [spaceForm_zero]

theorem rank_tests : Module.finrank ℝ (LinearMap.range tests) = 19 := by
  have hn : spaceForm ≠ 0 := by
    intro he
    have h := congrFun he 0
    norm_num [spaceForm] at h
  have h := LinearMap.finrank_range_add_finrank_ker tests
  rw [ker_tests, finrank_span_singleton hn, Module.finrank_fin_fun] at h
  omega

section Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def actual (m : MetricConnection E) (x : E) (f : V ≃ₗ[ℝ] E) : FourForm :=
  fun a b u v => m.g x (riemann m.Γ x (f a) (f b) (f u)) (f v)

private theorem actual_tensor (m : MetricConnection E) (x : E) (f : V ≃ₗ[ℝ] E)
    (hx : m.domain ∈ 𝓝 x) (hg : ContDiffAt ℝ 2 m.g x)
    (hΓ : DifferentiableAt ℝ m.Γ x) (a b u v : V) :
    actual m x f a b u v = tensor (encode (actual m x f)) a b u v := by
  let T := actual m x f
  have h₀ := mem_of_mem_nhds hx
  have h₁ (a b u v : V) : T a b u v = -T b a u v := by
    simp [T, actual, riemann_swap m.Γ x (f a) (f b)]
  have h₂ (a b u v : V) : T a b u v = -T a b v u := by
    have he := riemann_metric_skew m hx hg hΓ (f a) (f b) (f u) (f v)
    rw [m.symmetric x h₀ (f u)] at he
    exact eq_neg_of_add_eq_zero_left he
  have hb (a b u v : V) : T a b u v + T b u a v + T u a b v = 0 := by
    have he := riemann_bianchi hΓ (eventually_of_mem hx (m.torsion_free)) (f a) (f b) (f u)
    simpa [T,actual] using congrArg (fun z => m.g x z (f v)) he
  have hs := pair_exchange T h₁ h₂ hb
  have hm : entries T 2 3 = entries T 1 4 - entries T 0 5 := by
    have H := hb (e 0) (e 1) (e 2) (e 3)
    rw [hs (e 1) (e 2) (e 0) (e 3), h₁ (e 2) (e 0) (e 1) (e 3)] at H
    change entries T 0 5 + entries T 2 3 + -entries T 1 4 = 0 at H
    linarith only [H]
  let R := curvature m.Γ x
  let B (u v : V) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b => T a b u v)
      (by intros; simp [T,actual,show ∀ a b u, riemann m.Γ x a b u = R a b u from fun _ _ _ => rfl])
      (by intros; simp [T,actual,show ∀ a b u, riemann m.Γ x a b u = R a b u from fun _ _ _ => rfl,smul_eq_mul])
      (by intros; simp [T,actual,riemann_add_middle])
      (by intros; simp [T,actual,riemann_smul_middle,smul_eq_mul])
  change T a b u v = _
  have hfirst := expand_pair (B u v) (fun a b => h₁ a b u v) a b
  change T a b u v = ∑ i : Fin 6, wedge a b i * T (e (lo i)) (e (hi i)) u v at hfirst
  rw [hfirst]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [hs]
  have hsecond := expand_pair (B (e (lo i)) (e (hi i)))
    (fun a b => h₁ a b (e (lo i)) (e (hi i))) u v
  change T u v (e (lo i)) (e (hi i)) =
    ∑ j : Fin 6, wedge u v j * T (e (lo j)) (e (hi j)) (e (lo i)) (e (hi i)) at hsecond
  rw [hsecond]
  apply Finset.sum_congr rfl
  intro j _
  rw [coefficients_encode T hs hm, mul_comm]
  exact congrArg (fun x => x * wedge u v j) (hs _ _ _ _)

/-- Every lowered metric curvature tensor admits the bivector coordinates. -/
theorem actual_has_coefficients (m : MetricConnection E) (x : E) (f : V ≃ₗ[ℝ] E)
    (hx : m.domain ∈ 𝓝 x) (hg : ContDiffAt ℝ 2 m.g x)
    (hΓ : DifferentiableAt ℝ m.Γ x) :
    ∃ c : Coefficients, ∀ a b u v, actual m x f a b u v = tensor c a b u v :=
  ⟨_, actual_tensor m x f hx hg hΓ⟩

/-- A metric curvature tensor outside the space-form line has a nonzero
actual transverse evaluation on at least one of the six planes. -/
theorem detects_actual_curvature (m : MetricConnection E) (x : E) (f : V ≃ₗ[ℝ] E)
    (hf : ∀ a b, m.g x (f a) (f b) = eta a b)
    (hx : m.domain ∈ 𝓝 x) (hg : ContDiffAt ℝ 2 m.g x)
    (hΓ : DifferentiableAt ℝ m.Γ x)
    (h : ¬ ∃ s, PseudoRiemannianHullRigidity.SpaceFormAt m x s) :
    ∃ i : Fin 6, ∃ j : Fin 2, ∃ k : Fin 2,
      actual m x f (planeA i) (planeB i) (direction i j) (normal i k) ≠ 0 := by
  by_contra! hn
  let c := encode (actual m x f)
  have hc : tests c = 0 := by
    funext ⟨i,j,k⟩
    exact (actual_tensor m x f hx hg hΓ _ _ _ _).symm.trans (hn i j k)
  have he := eq_spaceForm_of_tests_zero c hc
  apply h
  refine ⟨c 0,?_⟩
  intro a b u
  obtain ⟨a,rfl⟩ := f.surjective a
  obtain ⟨b,rfl⟩ := f.surjective b
  obtain ⟨u,rfl⟩ := f.surjective u
  have hnd (w : V) (hw : ∀ v, eta w v = 0) : w = 0 := by
    have h0 := hw ![1,0,0,0]
    have h1 := hw ![0,1,0,0]
    have h2 := hw ![0,0,1,0]
    have h3 := hw ![0,0,0,1]
    norm_num [eta,Matrix.cons_val_two,Matrix.cons_val_three] at h0 h1 h2 h3
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  let Z := riemann m.Γ x (f a) (f b) (f u) -
    c 0 • (m.g x (f b) (f u) • f a - m.g x (f a) (f u) • f b)
  have hZ : (f.symm Z) = 0 := by
    apply hnd
    intro v
    rw [← hf, f.apply_symm_apply]
    have hr := actual_tensor m x f hx hg hΓ a b u v
    change actual m x f a b u v = tensor c a b u v at hr
    rw [he, spaceForm_evaluate] at hr
    change m.g x (riemann m.Γ x (f a) (f b) (f u)) (f v) = _ at hr
    simp [Z,hr,hf,smul_eq_mul]
  have hh := congrArg f hZ
  simpa [Z,sub_eq_zero] using hh

end Metric

section Hulls

open ShortGeodesicChart HullInterpolation AffineHullTrapping AffineCoordinateChange
open PseudoRiemannianHullRigidity CubicHullHeightLimit ShortHullTrapping

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [ProperSpace E]

/-- Transfer the cubic obstruction for a prescribed transverse curvature
evaluation to the short chords in the original coordinates. -/
theorem eventually_nonclosed_hulls_of_transverse
    {Γ : E → E →L[ℝ] E →L[ℝ] E} (p a b : E) (height : E →L[ℝ] ℝ)
    (hΓ : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ Γ x)
    (hSym : ∀ᶠ x in 𝓝 p, ∀ u v, Γ x u v = Γ x v u)
    (ha : a ≠ 0) (hb : ∀ s : ℝ, b ≠ s • a)
    (hha : height a = 0) (hhb : height b = 0)
    (hcurv : height (riemann Γ p a b a) ≠ 0 ∨ height (riemann Γ p a b b) ≠ 0) :
    ∃ g : ShortExponential (christoffelAcceleration Γ) p,
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let H := shortHull g ({p, g.endpoint (p,r • a), g.endpoint (p,r • b)} : Set E)
        IsCompact (closure H) ∧ ¬ IsClosed H := by
  have hd := hΓ.self_of_nhds.differentiableAt (by simp)
  obtain ⟨g,q,Λ,hq₀,hqp,hExp,hq,hi,hI,hconn,hΛ,hzero,hsym,hrad⟩ :=
    CurvedNormalChart.exists_normal_affine_coordinates hΓ hSym
  obtain ⟨g₀⟩ := exists_christoffel_shortExponential (hΛ.of_le (by decide))
  have haff : ∀ᶠ x in 𝓝 (0:E), ConnectionLaw Γ Λ q x := by
    filter_upwards [q.open_source.mem_nhds hq₀] with x hx
    exact connection_law_of_pullback q hx ((hq x hx).differentiableAt (by decide))
      ((hi _ (q.map_source hx)).differentiableAt (by decide)) (hconn x hx)
  have hRn (u : E) : riemann Γ p a b u = riemann Λ 0 a b u := by
    have hc := CubicHullCurvatureOverlap.riemann_coordinate_change
      ((hq 0 hq₀).of_le (by decide)) (hΛ.differentiableAt (by decide)) (hqp.symm ▸ hd) haff a b u
    simpa [hqp,hI.fderiv] using hc
  rw [hRn a,hRn b] at hcurv
  have hnear := eventually_segment_coordinate_change g₀ g hqp
    ((hq 0 hq₀).of_le (by decide)) (hqp.symm ▸ hΓ.self_of_nhds.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)) haff
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp hnear
  let N := A ∩ B ∩ q.source
  have hN : N ∈ 𝓝 (0:E) := inter_mem (inter_mem hA hB) (q.open_source.mem_nhds hq₀)
  refine ⟨g,?_⟩
  obtain hcub := AffineCubicHull.eventually_affine_hull_nonclosed g₀ g₀ hΛ hzero hsym hrad
    a b ha hb height hha hhb hcurv hN
  have ht := AffineCubicHull.eventually_radial_affine_hulls g₀ g₀ (hΛ.of_le (by decide)) a b hN
  filter_upwards [hcub,ht] with r hc ht
  let G := radialGenerators r a b
  let H := shortHull g₀ G
  obtain ⟨hDN,_,hGD,htrap,hEq⟩ := ht
  have hQ := (compact_closed_shortHull (ContinuousLinearEquiv.refl ℝ E) g₀ hGD
    (fun ab ha hb => ⟨(htrap ab ha hb).1,fun t ht => ((htrap ab ha hb).2.2 t ht).1⟩)).1.trans hDN
  have hHN : H ⊆ N := subset_closure.trans hQ
  have hT : closure H ⊆ q.source := fun x hx => (hQ hx).2
  obtain ⟨_,_,_,z,hz⟩ := hc
  have hz' := hz univ univ (subset_univ _) (subset_univ _)
  dsimp only at hz'
  rw [(hEq univ (subset_univ _)).1] at hz'
  obtain ⟨_,hcompact,_,hzQ,hzH,_⟩ := hz'
  have himage : q '' H = shortHull g ({p,q (r • a),q (r • b)} : Set E) := by
    have he := shortHull_image_of_segment_map (q : E → E) g₀ g G (by
      intro x hx y hy
      have hh := hAB (show (x,y) ∈ A ×ˢ B from ⟨(hHN hx).1.1,(hHN hy).1.2⟩)
      exact ⟨hh.1,hh.2.1,fun t ht => (hh.2.2 ht).symm⟩)
    simpa only [G,H,radialGenerators,Set.image_insert_eq,Set.image_singleton,hqp] using he
  have hclosure : closure (q '' H) = q '' closure H := by
    apply le_antisymm
    · exact closure_minimal (image_mono subset_closure)
        (hcompact.image_of_continuousOn (q.continuousOn.mono hT)).isClosed
    · exact (q.continuousOn.mono hT).image_closure
  let G' : Set E := {p, g.endpoint (p,r • a), g.endpoint (p,r • b)}
  change IsCompact (closure (shortHull g G')) ∧ ¬ IsClosed (shortHull g G')
  have himage' : shortHull g G' = q '' H := by
    simpa only [G', hExp] using himage.symm
  rw [himage', hclosure]
  refine ⟨hcompact.image_of_continuousOn (q.continuousOn.mono hT), ?_⟩
  intro hclosed
  have hmem : q z ∈ q '' H := by
    rw [← hclosed.closure_eq,hclosure]
    exact mem_image_of_mem q hzQ
  obtain ⟨y,hy, hyz⟩ := hmem
  exact hzH (q.injOn (hT (subset_closure hy)) (hT hzQ) hyz ▸ hy)

/-- One of the six fixed Lorentz-frame directions gives nonclosed ordinary hulls
with compact closure at every sufficiently small positive exponential radius. -/
theorem eventually_nonclosed_hulls (m : MetricConnection E) (p : E) (f : V ≃ₗ[ℝ] E)
    (hf : ∀ a b, m.g p (f a) (f b) = eta a b)
    (hx : m.domain ∈ 𝓝 p) (hg : ContDiffAt ℝ 2 m.g p)
    (hΓ : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ m.Γ x)
    (h : ¬ ∃ s, SpaceFormAt m p s) :
    ∃ (g : ShortExponential (christoffelAcceleration m.Γ) p) (i : Fin 6),
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let H := shortHull g ({p, g.endpoint (p,r • f (planeA i)),
          g.endpoint (p,r • f (planeB i))} : Set E)
        IsCompact (closure H) ∧ ¬ IsClosed H := by
  have hd := hΓ.self_of_nhds.differentiableAt (by simp)
  obtain ⟨i,j,k,hR⟩ := detects_actual_curvature m p f hf hx hg hd h
  let a := f (planeA i)
  let b := f (planeB i)
  let height : E →L[ℝ] ℝ := (m.g p).flip (f (normal i k))
  have hha : height a = 0 := (hf _ _).trans (plane_normal_A i k)
  have hhb : height b = 0 := (hf _ _).trans (plane_normal_B i k)
  obtain ⟨hna,hnb⟩ := plane_norms i
  have ha : a ≠ 0 := by
    intro hz
    apply hna
    rw [← hf]
    change m.g p a a = 0
    simp [hz]
  have hb (s : ℝ) : b ≠ s • a := by
    intro hz
    apply hnb
    have hba : m.g p a b = 0 := (hf _ _).trans (plane_orthogonal i)
    rw [← hf]
    change m.g p b b = 0
    calc
      m.g p b b = m.g p (s • a) b := congrArg (fun y => m.g p y b) hz
      _ = 0 := by simp [hba, ContinuousLinearMap.smul_apply]
  have hcurv : height (riemann m.Γ p a b a) ≠ 0 ∨ height (riemann m.Γ p a b b) ≠ 0 := by
    fin_cases j
    · left
      exact hR
    · right
      exact hR
  obtain ⟨g,hg⟩ := eventually_nonclosed_hulls_of_transverse p a b height hΓ
    (eventually_of_mem hx m.torsion_free) ha hb hha hhb hcurv
  exact ⟨g,i,hg⟩

end Hulls

end
end KKM.LorentzianSixPlane

#print axioms KKM.LorentzianSixPlane.rank_tests
#print axioms KKM.LorentzianSixPlane.eventually_nonclosed_hulls
