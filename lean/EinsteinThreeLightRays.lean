import LorentzianSixPlane

/-! A three-null-ray test for curvature of an Einstein Lorentzian four-metric. -/

open Filter Set
open scoped Topology ContDiff

namespace KKM.EinsteinThreeLightRays

open LorentzianSixPlane
open AffineProjectiveRigidity CoordinateCurvature GaussLemma
open ShortGeodesicChart HullInterpolation PseudoRiemannianHullRigidity

noncomputable section

/-- Coordinates in the frame consisting of three normalized null vectors
with mutual product `-1`, followed by a unit spacelike normal. -/
def adaptedMetric (u v : V) : ℝ :=
  -(u 0 * v 1 + u 0 * v 2 + u 1 * v 0 + u 1 * v 2 + u 2 * v 0 + u 2 * v 1) + u 3 * v 3

def axis : Fin 4 → V := ![![1,0,0,0], ![0,1,0,0], ![0,0,1,0], ![0,0,0,1]]

/-- The rows of the inverse Gram matrix. -/
def dual : Fin 4 → V :=
  ![![1/2,-1/2,-1/2,0], ![-1/2,1/2,-1/2,0], ![-1/2,-1/2,1/2,0], ![0,0,0,1]]

def ricciEntries (c : Coefficients) (u v : V) : ℝ :=
  ∑ i, tensor c (axis i) u v (dual i)

def first : Fin 3 → Fin 4 := ![0,0,1]
def second : Fin 3 → Fin 4 := ![1,2,2]
def testNormal : Fin 3 → Fin 2 → V :=
  ![![![1,1,-1,0], axis 3], ![![1,-1,1,0], axis 3], ![![-1,1,1,0], axis 3]]

def test (c : Coefficients) (i : Fin 3) (j l : Fin 2) : ℝ :=
  tensor c (axis (first i)) (axis (second i)) (![axis (first i),axis (second i)] j) (testNormal i l)

/-- The coefficient vector for unit space-form curvature in the adapted basis. -/
def adaptedSpaceForm : Coefficients := ![1, 1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0]

set_option maxHeartbeats 2500000 in
theorem eq_adaptedSpaceForm_of_tests_zero (c : Coefficients) (lam : ℝ)
    (hRic : ∀ i j, ricciEntries c (axis i) (axis j) = lam * adaptedMetric (axis i) (axis j))
    (hP : ∀ i j l, test c i j l = 0) : c = (lam/3) • adaptedSpaceForm := by
  have p000 := hP 0 0 0
  have p001 := hP 0 0 1
  have p010 := hP 0 1 0
  have p011 := hP 0 1 1
  have p100 := hP 1 0 0
  have p101 := hP 1 0 1
  have p110 := hP 1 1 0
  have p111 := hP 1 1 1
  have p200 := hP 2 0 0
  have p201 := hP 2 0 1
  have p211 := hP 2 1 1
  have r00 := hRic 0 0
  have r01 := hRic 0 1
  have r02 := hRic 0 2
  have r03 := hRic 0 3
  have r11 := hRic 1 1
  have r12 := hRic 1 2
  have r13 := hRic 1 3
  have r22 := hRic 2 2
  have r33 := hRic 3 3
  simp [-neg_eq_zero, test, first, second, testNormal, ricciEntries, adaptedMetric, axis, dual,
    tensor, Fin.sum_univ_succ, wedge, lo, hi, coefficients, Matrix.cons_val_two, Matrix.cons_val_three]
    at p000 p001 p010 p011 p100 p101 p110 p111 p200 p201 p211 r00 r01 r02 r03 r11 r12 r13 r22 r33
  funext i
  fin_cases i <;> simp [adaptedSpaceForm, Pi.smul_apply]
  · linear_combination (2 / 3 : ℝ) * p000 + (-1 / 3 : ℝ) * p010 + (-1 / 3 : ℝ) * p100
      + (-1 / 3 : ℝ) * p110 + (1 / 12 : ℝ) * r00 + (-1 / 6 : ℝ) * r01 + (-1 / 6 : ℝ) * r02
      + (1 / 12 : ℝ) * r11 + (-1 / 6 : ℝ) * r12 + (1 / 12 : ℝ) * r22 + (-1 / 6 : ℝ) * r33
  · linear_combination (-1 / 3 : ℝ) * p000 + (-1 / 3 : ℝ) * p010 + (-1 / 3 : ℝ) * p100
      + (-1 / 3 : ℝ) * p110 + (1 / 12 : ℝ) * r00 + (-1 / 6 : ℝ) * r01 + (-1 / 6 : ℝ) * r02
      + (1 / 12 : ℝ) * r11 + (-1 / 6 : ℝ) * r12 + (1 / 12 : ℝ) * r22 + (-1 / 6 : ℝ) * r33
  · linear_combination p001
  · linear_combination (-2 / 3 : ℝ) * p000 + (-2 / 3 : ℝ) * p010 + (1 / 3 : ℝ) * p100
      + (1 / 3 : ℝ) * p110 + (-1 / 12 : ℝ) * r00 + (1 / 6 : ℝ) * r01 + (1 / 6 : ℝ) * r02
      + (-1 / 12 : ℝ) * r11 + (1 / 6 : ℝ) * r12 + (-1 / 12 : ℝ) * r22 + (1 / 6 : ℝ) * r33
  · linear_combination p011
  · linear_combination (-1 / 3 : ℝ) * p101 + (1 / 3 : ℝ) * p111 + (1 / 3 : ℝ) * p201
      + (-1 / 3 : ℝ) * p211 + (-2 / 3 : ℝ) * r03 + (2 / 3 : ℝ) * r13
  · linear_combination (-1 / 3 : ℝ) * p000 + (-1 / 3 : ℝ) * p010 + (2 / 3 : ℝ) * p100
      + (-1 / 3 : ℝ) * p110 + (1 / 12 : ℝ) * r00 + (-1 / 6 : ℝ) * r01 + (-1 / 6 : ℝ) * r02
      + (1 / 12 : ℝ) * r11 + (-1 / 6 : ℝ) * r12 + (1 / 12 : ℝ) * r22 + (-1 / 6 : ℝ) * r33
  · linear_combination p101
  · linear_combination (-1 / 3 : ℝ) * p000 + (-1 / 3 : ℝ) * p010 + (2 / 3 : ℝ) * p100
      + (2 / 3 : ℝ) * p110 + (1 / 12 : ℝ) * r00 + (-1 / 6 : ℝ) * r01 + (-1 / 6 : ℝ) * r02
      + (1 / 12 : ℝ) * r11 + (-1 / 6 : ℝ) * r12 + (1 / 12 : ℝ) * r22 + (-1 / 6 : ℝ) * r33
  · linear_combination -p001 + p011 + (-2 / 3 : ℝ) * p101 + (2 / 3 : ℝ) * p111 + (-1 / 3 : ℝ) * p201
      + (1 / 3 : ℝ) * p211 + (-4 / 3 : ℝ) * r03 + (-2 / 3 : ℝ) * r13
  · linear_combination p111
  · linear_combination (-1 / 2 : ℝ) * p000 + (-1 / 2 : ℝ) * p100 + -r00
  · linear_combination (-1 / 3 : ℝ) * p000 + (1 / 6 : ℝ) * p010 + (1 / 6 : ℝ) * p100
      + (1 / 6 : ℝ) * p110 + (-1 / 6 : ℝ) * r00 + (-2 / 3 : ℝ) * r01 + (1 / 3 : ℝ) * r02
      + (-1 / 6 : ℝ) * r11 + (1 / 3 : ℝ) * r12 + (-1 / 6 : ℝ) * r22 + (1 / 3 : ℝ) * r33
  · linear_combination (1 / 6 : ℝ) * p000 + (1 / 6 : ℝ) * p010 + (-1 / 3 : ℝ) * p100
      + (1 / 6 : ℝ) * p110 + (-1 / 6 : ℝ) * r00 + (1 / 3 : ℝ) * r01 + (-2 / 3 : ℝ) * r02
      + (-1 / 6 : ℝ) * r11 + (1 / 3 : ℝ) * r12 + (-1 / 6 : ℝ) * r22 + (1 / 3 : ℝ) * r33
  · linear_combination (2 / 3 : ℝ) * p000 + (2 / 3 : ℝ) * p010 + (-1 / 3 : ℝ) * p100
      + (-1 / 3 : ℝ) * p110 + p200 + (1 / 12 : ℝ) * r00 + (-1 / 6 : ℝ) * r01 + (-1 / 6 : ℝ) * r02
      + (1 / 12 : ℝ) * r11 + (-1 / 6 : ℝ) * r12 + (1 / 12 : ℝ) * r22 + (-1 / 6 : ℝ) * r33
  · linear_combination p201
  · linear_combination p211
  · linear_combination (1 / 2 : ℝ) * p010 + (-1 / 2 : ℝ) * p200 + -r11
  · linear_combination (-1 / 3 : ℝ) * p000 + (-1 / 3 : ℝ) * p010 + (1 / 6 : ℝ) * p100
      + (1 / 6 : ℝ) * p110 + (-1 / 2 : ℝ) * p200 + (-1 / 6 : ℝ) * r00 + (1 / 3 : ℝ) * r01
      + (1 / 3 : ℝ) * r02 + (-1 / 6 : ℝ) * r11 + (-2 / 3 : ℝ) * r12 + (-1 / 6 : ℝ) * r22
      + (1 / 3 : ℝ) * r33
  · linear_combination (-1 / 2 : ℝ) * p000 + (-1 / 2 : ℝ) * p010 + (1 / 2 : ℝ) * p100 + p110
      + (-1 / 2 : ℝ) * p200 + -r22

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem adaptedSpaceForm_eval (s : ℝ) (a b u v : V) :
    tensor (s • adaptedSpaceForm) a b u v =
      s * (adaptedMetric b u * adaptedMetric a v - adaptedMetric a u * adaptedMetric b v) := by
  simp [tensor, Fin.sum_univ_succ, wedge, lo, hi, coefficients, adaptedSpaceForm, adaptedMetric]
  ring

private theorem adapted_dual (u : V) (i : Fin 4) : adaptedMetric u (dual i) = u i := by
  fin_cases i <;> simp [adaptedMetric, dual, Matrix.cons_val_two,Matrix.cons_val_three] <;> ring

private theorem normals_annihilate (i : Fin 3) (l : Fin 2) :
    adaptedMetric (axis (first i)) (testNormal i l) = 0 ∧
      adaptedMetric (axis (second i)) (testNormal i l) = 0 := by
  fin_cases i <;> fin_cases l <;>
    norm_num [adaptedMetric, first, second, testNormal, axis, Matrix.cons_val_two, Matrix.cons_val_three]

/-- A space-form tensor gives zero on every transverse test. -/
theorem space_form_test_zero (s : ℝ) (i : Fin 3) (j l : Fin 2) :
    test (s • adaptedSpaceForm) i j l = 0 := by
  obtain ⟨h₁,h₂⟩ := normals_annihilate i l
  rw [test,adaptedSpaceForm_eval,h₁,h₂]
  ring

private theorem eta_symm (u v : V) : eta u v = eta v u := by unfold eta; ring

private theorem eta_add_left (u v w : V) : eta (u+v) w = eta u w + eta v w := by
  simp only [eta, Pi.add_apply]; ring

private theorem eta_add_right (u v w : V) : eta u (v+w) = eta u v + eta u w := by
  rw [eta_symm u, eta_add_left, eta_symm v u, eta_symm w u]

private theorem eta_smul_left (s : ℝ) (u v : V) : eta (s • u) v = s * eta u v := by
  simp only [eta, Pi.smul_apply, smul_eq_mul]; ring

private theorem eta_smul_right (s : ℝ) (u v : V) : eta u (s • v) = s * eta u v := by
  rw [eta_symm u, eta_smul_left, eta_symm v]

/-- Distinct future null rays have strictly negative mutual product. -/
theorem eta_lt_zero_of_distinct_future_null (u v : V)
    (hu : eta u u = 0) (hv : eta v v = 0) (hu0 : 0 < u 0) (hv0 : 0 < v 0)
    (hne : ∀ s : ℝ, v ≠ s • u) : eta u v < 0 := by
  by_contra! hnonneg
  have hs : (u 0*v 1-v 0*u 1)^2 + (u 0*v 2-v 0*u 2)^2 + (u 0*v 3-v 0*u 3)^2 +
      (2*u 0*v 0)*eta u v = 0 := by
    simp only [eta] at hu hv ⊢
    linear_combination (u 0)^2 * hv + (v 0)^2 * hu
  have hp : 0 ≤ (2*u 0*v 0)*eta u v := by positivity
  have h1 : u 0*v 1-v 0*u 1 = 0 := by
    nlinarith only [hs,hp,sq_nonneg (u 0*v 1-v 0*u 1),sq_nonneg (u 0*v 2-v 0*u 2),
      sq_nonneg (u 0*v 3-v 0*u 3)]
  have h2 : u 0*v 2-v 0*u 2 = 0 := by
    nlinarith only [hs,hp,sq_nonneg (u 0*v 1-v 0*u 1),sq_nonneg (u 0*v 2-v 0*u 2),
      sq_nonneg (u 0*v 3-v 0*u 3)]
  have h3 : u 0*v 3-v 0*u 3 = 0 := by
    nlinarith only [hs,hp,sq_nonneg (u 0*v 1-v 0*u 1),sq_nonneg (u 0*v 2-v 0*u 2),
      sq_nonneg (u 0*v 3-v 0*u 3)]
  apply hne (v 0 / u 0)
  funext i
  change v i = v 0 / u 0 * u i
  rw [div_mul_eq_mul_div, eq_div_iff hu0.ne']
  fin_cases i
  · change v 0 * u 0 = v 0 * u 0
    rfl
  · change v 1 * u 0 = v 0 * u 1
    nlinarith only [h1]
  · change v 2 * u 0 = v 0 * u 2
    nlinarith only [h2]
  · change v 3 * u 0 = v 0 * u 3
    nlinarith only [h3]

private theorem spacelike_of_timelike_orthogonal (t n : V)
    (ht : eta t t < 0) (ho : eta t n = 0) (hn : n ≠ 0) : 0 < eta n n := by
  have ht0 : t 0 ≠ 0 := by
    intro h
    simp only [eta,h,zero_mul,neg_zero,zero_add] at ht
    nlinarith only [ht,mul_self_nonneg (t 1),mul_self_nonneg (t 2),mul_self_nonneg (t 3)]
  let q := (n 1)^2 + (n 2)^2 + (n 3)^2
  have hq : 0 < q := by
    by_contra! h
    dsimp [q] at h
    have h1 : n 1 = 0 := by nlinarith only [h,sq_nonneg (n 1),sq_nonneg (n 2),sq_nonneg (n 3)]
    have h2 : n 2 = 0 := by nlinarith only [h,sq_nonneg (n 1),sq_nonneg (n 2),sq_nonneg (n 3)]
    have h3 : n 3 = 0 := by nlinarith only [h,sq_nonneg (n 1),sq_nonneg (n 2),sq_nonneg (n 3)]
    have h0 : n 0 = 0 := by
      simp [eta,h1,h2,h3,ht0] at ho
      exact ho
    apply hn
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have H : (t 0)^2 * eta n n = -eta t t * q + (t 1*n 2-t 2*n 1)^2 +
      (t 1*n 3-t 3*n 1)^2 + (t 2*n 3-t 3*n 2)^2 := by
    simp only [eta] at ho
    simp only [q,eta]
    linear_combination (t 0*n 0 + t 1*n 1+t 2*n 2+t 3*n 3) * ho
  have hpos : 0 < -eta t t * q := mul_pos (neg_pos.mpr ht) hq
  by_contra! h
  have hnonpos : (t 0)^2 * eta n n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h
  linarith only [H,hpos,hnonpos,sq_nonneg (t 1*n 2-t 2*n 1),sq_nonneg (t 1*n 3-t 3*n 1),
    sq_nonneg (t 2*n 3-t 3*n 2)]

private theorem exists_normal_spacelike (u v w : V) (ht : eta (u+v) (u+v) < 0) :
    ∃ n : V, eta u n = 0 ∧ eta v n = 0 ∧ eta w n = 0 ∧ eta n n = 1 := by
  let F : V →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun n => ![eta u n, eta v n, eta w n]
      map_add' := by intros; funext i; fin_cases i <;> simp [eta_add_right]
      map_smul' := by intros; funext i; fin_cases i <;> simp [eta_smul_right] }
  have hker : LinearMap.ker F ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp [Module.finrank_fin_fun])
  obtain ⟨n,hn,hn0⟩ := (Submodule.ne_bot_iff _).mp hker
  rw [LinearMap.mem_ker] at hn
  have hu : eta u n = 0 := congrFun hn 0
  have hv : eta v n = 0 := congrFun hn 1
  have hw : eta w n = 0 := congrFun hn 2
  have hpos := spacelike_of_timelike_orthogonal (u+v) n ht
    (by rw [eta_add_left,hu,hv,add_zero]) hn0
  let s := Real.sqrt (eta n n)
  have hs : 0 < s := Real.sqrt_pos.2 hpos
  have ss : s*s = eta n n := by simpa [pow_two,s] using Real.sq_sqrt hpos.le
  refine ⟨s⁻¹ • n, ?_, ?_, ?_, ?_⟩
  · rw [eta_smul_right,hu,mul_zero]
  · rw [eta_smul_right,hv,mul_zero]
  · rw [eta_smul_right,hw,mul_zero]
  · rw [eta_smul_left,eta_smul_right,← ss]
    field_simp [hs.ne']

private theorem mk_frame (u v w n : V)
    (hu : eta u u = 0) (hv : eta v v = 0) (hw : eta w w = 0)
    (huv : eta u v = -1) (huw : eta u w = -1) (hvw : eta v w = -1)
    (hun : eta u n = 0) (hvn : eta v n = 0) (hwn : eta w n = 0) (hn : eta n n = 1) :
    ∃ L : V ≃ₗ[ℝ] V, (∀ a b, eta (L a) (L b) = adaptedMetric a b) ∧
      L (axis 0) = u ∧ L (axis 1) = v ∧ L (axis 2) = w := by
  let L : V →ₗ[ℝ] V :=
    { toFun := fun a => a 0 • u + a 1 • v + a 2 • w + a 3 • n
      map_add' := by intros; simp only [Pi.add_apply,add_smul]; abel
      map_smul' := by intros; simp [Pi.smul_apply,smul_eq_mul,smul_smul,smul_add] }
  have hm (a b : V) : eta (L a) (L b) = adaptedMetric a b := by
    change eta (a 0 • u+a 1 • v+a 2 • w+a 3 • n) (b 0 • u+b 1 • v+b 2 • w+b 3 • n) = _
    simp only [eta_add_left,eta_add_right,eta_smul_left,eta_smul_right,hu,hv,hw,hn,
      huv,huw,hvw,hun,hvn,hwn,eta_symm v u,eta_symm w u,eta_symm w v,
      eta_symm n u,eta_symm n v,eta_symm n w,adaptedMetric]
    ring
  have hInj : Function.Injective L := by
    intro a b h
    funext i
    simpa only [hm,adapted_dual] using congrArg (fun x => eta x (L (dual i))) h
  refine ⟨LinearEquiv.ofBijective L ⟨hInj, (LinearMap.injective_iff_surjective).1 hInj⟩,
    hm, ?_, ?_, ?_⟩
  all_goals
    simp [L,axis,Matrix.cons_val_two,Matrix.cons_val_three]

/-- Any ordered triple of distinct future null rays gives the same adapted
Gram matrix after positive rescaling and adjoining a unit normal. -/
theorem exists_adapted_frame (k : Fin 3 → V) (hNull : ∀ i, eta (k i) (k i) = 0)
    (hFuture : ∀ i, 0 < k i 0)
    (hDistinct : ∀ i j, i ≠ j → ∀ s : ℝ, k j ≠ s • k i) :
    ∃ (L : V ≃ₗ[ℝ] V) (s : Fin 3 → ℝ), (∀ i, 0 < s i) ∧
      (∀ a b, eta (L a) (L b) = adaptedMetric a b) ∧
      ∀ i : Fin 3, L (axis i.castSucc) = s i • k i := by
  let a := -eta (k 1) (k 2)
  let b := -eta (k 0) (k 2)
  let c := -eta (k 0) (k 1)
  have ha : 0 < a := neg_pos.mpr
    (eta_lt_zero_of_distinct_future_null _ _ (hNull 1) (hNull 2) (hFuture 1) (hFuture 2)
      (hDistinct 1 2 (by decide)))
  have hb : 0 < b := neg_pos.mpr
    (eta_lt_zero_of_distinct_future_null _ _ (hNull 0) (hNull 2) (hFuture 0) (hFuture 2)
      (hDistinct 0 2 (by decide)))
  have hc : 0 < c := neg_pos.mpr
    (eta_lt_zero_of_distinct_future_null _ _ (hNull 0) (hNull 1) (hFuture 0) (hFuture 1)
      (hDistinct 0 1 (by decide)))
  let d := Real.sqrt (a*b*c)
  have hd : 0 < d := Real.sqrt_pos.2 (by positivity)
  have hdd : d^2 = a*b*c := Real.sq_sqrt (by positivity)
  let u := (a/d) • k 0
  let v := (b/d) • k 1
  let w := (c/d) • k 2
  have hu : eta u u = 0 := by simp [u,eta_smul_left,eta_smul_right,hNull]
  have hv : eta v v = 0 := by simp [v,eta_smul_left,eta_smul_right,hNull]
  have hw : eta w w = 0 := by simp [w,eta_smul_left,eta_smul_right,hNull]
  have huv : eta u v = -1 := by
    simp only [u,v,eta_smul_left,eta_smul_right,show eta (k 0) (k 1) = -c by simp [c]]
    field_simp [hd.ne']
    linear_combination -hdd
  have huw : eta u w = -1 := by
    simp only [u,w,eta_smul_left,eta_smul_right,show eta (k 0) (k 2) = -b by simp [b]]
    field_simp [hd.ne']
    linear_combination -hdd
  have hvw : eta v w = -1 := by
    simp only [v,w,eta_smul_left,eta_smul_right,show eta (k 1) (k 2) = -a by simp [a]]
    field_simp [hd.ne']
    linear_combination -hdd
  have ht : eta (u+v) (u+v) < 0 := by
    rw [eta_add_left,eta_add_right,eta_add_right,hu,hv,huv,eta_symm v u,huv]
    norm_num
  obtain ⟨n,hun,hvn,hwn,hn⟩ := exists_normal_spacelike u v w ht
  obtain ⟨L,hL,Lu,Lv,Lw⟩ := mk_frame u v w n hu hv hw huv huw hvw hun hvn hwn hn
  refine ⟨L, ![a/d,b/d,c/d], ?_, hL, ?_⟩
  · intro i
    fin_cases i
    · exact div_pos ha hd
    · exact div_pos hb hd
    · exact div_pos hc hd
  · intro i
    fin_cases i
    · exact Lu
    · exact Lv
    · exact Lw

private theorem axis_std (i : Fin 4) : (Pi.basisFun ℝ (Fin 4)) i = axis i := by
  rw [Pi.basisFun_apply]
  funext j
  fin_cases i <;> fin_cases j <;> norm_num [axis,Pi.single_apply,Fin.reduceEq,
    Matrix.cons_val_two,Matrix.cons_val_three]

section Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On the Einstein locus, the conformal Weyl curvature is obtained by
subtracting the space-form term with sectional curvature `lam/3`. -/
def einsteinWeyl (m : MetricConnection E) (p : E) (lam : ℝ) (a b u : E) : E :=
  riemann m.Γ p a b u - (lam/3) • (m.g p b u • a-m.g p a u • b)

/-- In dimension four the checked projective Weyl operator agrees with
the conformal Weyl operator on the Einstein locus. -/
theorem projective_weyl_eq (m : MetricConnection E) (p : E) (f : V ≃ₗ[ℝ] E)
    (hx : p ∈ m.domain) (lam : ℝ)
    (he : ∀ a b, ricci (curvature m.Γ p) a b = lam * m.g p a b) (a b u : E) :
    weyl (curvature m.Γ p) a b u = einsteinWeyl m p lam a b u := by
  have hdim : Module.finrank ℝ E = 4 := f.finrank_eq.symm.trans (Module.finrank_fin_fun ℝ)
  have hP (x y : E) : schouten (curvature m.Γ p) x y = (lam/3) * m.g p x y := by
    rw [schouten_apply,hdim,he,he,m.symmetric p hx y x]
    norm_num
    ring
  rw [weyl_apply,einsteinWeyl,hP,hP,hP,hP,m.symmetric p hx b a,sub_self,zero_smul,sub_zero]
  change _ - _ = _ - _
  congr 1
  module

private theorem ricci_in_adapted_frame (m : MetricConnection E) (p : E) (f : V ≃ₗ[ℝ] E)
    (hG : ∀ a b, m.g p (f a) (f b) = adaptedMetric a b) (c : Coefficients)
    (hC : ∀ a b u v, actual m p f a b u v = tensor c a b u v) (a b : V) :
    ricci (curvature m.Γ p) (f a) (f b) = ricciEntries c a b := by
  let B := (Pi.basisFun ℝ (Fin 4)).map f
  rw [ricci,LinearMap.trace_eq_matrix_trace ℝ B]
  unfold Matrix.trace ricciEntries
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change B.repr (riemann m.Γ p (B i) (f a) (f b)) i = tensor c (axis i) a b (dual i)
  have hAxis : B i = f (axis i) := by
    change f ((Pi.basisFun ℝ (Fin 4)) i) = f (axis i)
    rw [axis_std]
  rw [hAxis]
  let r := riemann m.Γ p (f (axis i)) (f a) (f b)
  change B.repr r i = _
  calc
    B.repr r i = f.symm r i := by simp [B,Pi.basisFun_repr]
    _ = adaptedMetric (f.symm r) (dual i) := (adapted_dual _ _).symm
    _ = m.g p r (f (dual i)) := by rw [← hG, f.apply_symm_apply]
    _ = _ := hC _ _ _ _

private theorem space_form_of_zero_null_tests (m : MetricConnection E) (p : E) (f : V ≃ₗ[ℝ] E)
    (hG : ∀ a b, m.g p (f a) (f b) = adaptedMetric a b)
    (hx : m.domain ∈ 𝓝 p) (hg : ContDiffAt ℝ 2 m.g p)
    (hΓ : DifferentiableAt ℝ m.Γ p)
    (lam : ℝ) (he : ∀ a b, ricci (curvature m.Γ p) a b = lam * m.g p a b)
    (hP : ∀ i j l, actual m p f (axis (first i)) (axis (second i))
      (![axis (first i),axis (second i)] j) (testNormal i l) = 0) :
    SpaceFormAt m p (lam/3) := by
  obtain ⟨c,hC⟩ := actual_has_coefficients m p f hx hg hΓ
  have hc := eq_adaptedSpaceForm_of_tests_zero c lam (fun i j => by
    rw [← ricci_in_adapted_frame m p f hG c hC, he, hG]) (fun i j l => by
    exact (hC _ _ _ _).symm.trans (hP i j l))
  intro a b u
  obtain ⟨a,rfl⟩ := f.surjective a
  obtain ⟨b,rfl⟩ := f.surjective b
  obtain ⟨u,rfl⟩ := f.surjective u
  apply sub_eq_zero.mp
  apply f.symm.injective
  funext i
  rw [map_zero]
  let z := riemann m.Γ p (f a) (f b) (f u) -
    (lam/3) • (m.g p (f b) (f u) • f a-m.g p (f a) (f u) • f b)
  change (f.symm z) i = 0
  rw [← adapted_dual (f.symm z) i,← hG, f.apply_symm_apply]
  have ht := hC a b u (dual i)
  rw [hc,adaptedSpaceForm_eval] at ht
  change m.g p (riemann m.Γ p (f a) (f b) (f u)) (f (dual i)) = _ at ht
  simp [z,ht,hG,smul_eq_mul]

private def firstRay (i : Fin 3) : Fin 3 := ![0,0,1] i
private def secondRay (i : Fin 3) : Fin 3 := ![1,2,2] i

private theorem firstRay_eq (i : Fin 3) : (firstRay i).castSucc = first i := by
  fin_cases i <;> rfl

private theorem secondRay_eq (i : Fin 3) : (secondRay i).castSucc = second i := by
  fin_cases i <;> rfl

private theorem rays_lt (i : Fin 3) : firstRay i < secondRay i := by
  fin_cases i <;> decide

/-- For any three distinct future rays, some pair plane has a transverse
Weyl evaluation at an Einstein point with nonzero Weyl curvature. -/
theorem detects_three_light_rays (m : MetricConnection E) (p : E) (f : V ≃ₗ[ℝ] E)
    (hf : ∀ a b, m.g p (f a) (f b) = eta a b)
    (hx : m.domain ∈ 𝓝 p) (hg : ContDiffAt ℝ 2 m.g p)
    (hΓ : DifferentiableAt ℝ m.Γ p)
    (lam : ℝ) (he : ∀ a b, ricci (curvature m.Γ p) a b = lam * m.g p a b)
    (hW : ∃ a b u, einsteinWeyl m p lam a b u ≠ 0)
    (k : Fin 3 → V) (hNull : ∀ i, eta (k i) (k i) = 0) (hFuture : ∀ i, 0 < k i 0)
    (hDistinct : ∀ i j, i ≠ j → ∀ s : ℝ, k j ≠ s • k i) :
    ∃ i j : Fin 3, i < j ∧ ∃ height : E →L[ℝ] ℝ,
      let a := f (k i)
      let b := f (k j)
      height a = 0 ∧ height b = 0 ∧
        (height (einsteinWeyl m p lam a b a) ≠ 0 ∨ height (einsteinWeyl m p lam a b b) ≠ 0) := by
  obtain ⟨L,s,hs,hL,hk⟩ := exists_adapted_frame k hNull hFuture hDistinct
  let F := L.trans f
  have hF (a b : V) : m.g p (F a) (F b) = adaptedMetric a b := (hf _ _).trans (hL a b)
  obtain ⟨u,v,w,hw⟩ := hW
  have hNot : ¬ SpaceFormAt m p (lam/3) := by
    intro h
    apply hw
    exact sub_eq_zero.mpr (h u v w)
  have hP : ∃ i j l, actual m p F (axis (first i)) (axis (second i))
      (![axis (first i),axis (second i)] j) (testNormal i l) ≠ 0 := by
    by_contra! hz
    exact hNot (space_form_of_zero_null_tests m p F hF hx hg hΓ lam he hz)
  obtain ⟨i,j,l,ht⟩ := hP
  let a := f (k (firstRay i))
  let b := f (k (secondRay i))
  let height : E →L[ℝ] ℝ := (m.g p).flip (F (testNormal i l))
  have hA : F (axis (first i)) = s (firstRay i) • a := by
    change f (L (axis (first i))) = _
    rw [← firstRay_eq, hk, map_smul]
  have hB : F (axis (second i)) = s (secondRay i) • b := by
    change f (L (axis (second i))) = _
    rw [← secondRay_eq, hk, map_smul]
  obtain ⟨hN₁,hN₂⟩ := normals_annihilate i l
  have ha : height a = 0 := by
    rw [← hF, hA] at hN₁
    change (m.g p (s (firstRay i) • a)) (F (testNormal i l)) = 0 at hN₁
    simpa only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,
      mul_eq_zero, (hs _).ne',false_or] using hN₁
  have hb : height b = 0 := by
    rw [← hF, hB] at hN₂
    change (m.g p (s (secondRay i) • b)) (F (testNormal i l)) = 0 at hN₂
    simpa only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,
      mul_eq_zero, (hs _).ne',false_or] using hN₂
  have hEq (z : E) : height (einsteinWeyl m p lam a b z) = height (riemann m.Γ p a b z) := by
    simp [einsteinWeyl,ha,hb]
  refine ⟨firstRay i,secondRay i,rays_lt i,height,ha,hb,?_⟩
  change height (einsteinWeyl m p lam a b a) ≠ 0 ∨ height (einsteinWeyl m p lam a b b) ≠ 0
  rw [hEq,hEq]
  fin_cases j
  · left
    intro hz
    apply ht
    change height (riemann m.Γ p (F (axis (first i))) (F (axis (second i))) (F (axis (first i)))) = 0
    rw [hA,hB,riemann_smul_first,riemann_smul_middle,riemann_smul_last]
    simp [hz]
  · right
    intro hz
    apply ht
    change height (riemann m.Γ p (F (axis (first i))) (F (axis (second i))) (F (axis (second i)))) = 0
    rw [hA,hB,riemann_smul_first,riemann_smul_middle,riemann_smul_last]
    simp [hz]

variable [CompleteSpace E] [FiniteDimensional ℝ E] [ProperSpace E]

/-- For three prescribed future null rays, some two of the original
representatives generate nonclosed short affine hulls at all small radii. -/
theorem eventually_nonclosed_light_ray_hulls_with_weyl (m : MetricConnection E) (p : E) (f : V ≃ₗ[ℝ] E)
    (hf : ∀ a b, m.g p (f a) (f b) = eta a b)
    (hx : m.domain ∈ 𝓝 p) (hg : ContDiffAt ℝ 2 m.g p)
    (hΓ : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ m.Γ x)
    (lam : ℝ) (he : ∀ a b, ricci (curvature m.Γ p) a b = lam * m.g p a b)
    (hW : ∃ a b u, einsteinWeyl m p lam a b u ≠ 0)
    (k : Fin 3 → V) (hNull : ∀ i, eta (k i) (k i) = 0) (hFuture : ∀ i, 0 < k i 0)
    (hDistinct : ∀ i j, i ≠ j → ∀ s : ℝ, k j ≠ s • k i) :
    ∃ (g : ShortExponential (christoffelAcceleration m.Γ) p) (i j : Fin 3), i < j ∧
      ∃ height : E →L[ℝ] ℝ, height (f (k i)) = 0 ∧ height (f (k j)) = 0 ∧
      (height (einsteinWeyl m p lam (f (k i)) (f (k j)) (f (k i))) ≠ 0 ∨
        height (einsteinWeyl m p lam (f (k i)) (f (k j)) (f (k j))) ≠ 0) ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let H := shortHull g ({p, g.endpoint (p,r • f (k i)),
          g.endpoint (p,r • f (k j))} : Set E)
        IsCompact (closure H) ∧ ¬ IsClosed H := by
  obtain ⟨i,j,hij,height,ha,hb,hWab⟩ := detects_three_light_rays m p f hf hx hg
    (hΓ.self_of_nhds.differentiableAt (by simp)) lam he hW k hNull hFuture hDistinct
  let a := f (k i)
  let b := f (k j)
  change height a = 0 at ha
  change height b = 0 at hb
  have hEq (z : E) : height (einsteinWeyl m p lam a b z) = height (riemann m.Γ p a b z) := by
    simp [einsteinWeyl,ha,hb]
  change height (einsteinWeyl m p lam a b a) ≠ 0 ∨ height (einsteinWeyl m p lam a b b) ≠ 0 at hWab
  have hRab := hWab
  rw [hEq,hEq] at hRab
  have ha₀ : a ≠ 0 := by
    intro hz
    have hf₀ : k i = 0 := f.injective (hz.trans f.map_zero.symm)
    simpa [hf₀] using hFuture i
  have hb₀ (s : ℝ) : b ≠ s • a := by
    intro hz
    apply hDistinct i j hij.ne s
    apply f.injective
    simpa only [map_smul] using hz
  obtain ⟨g,hg'⟩ := eventually_nonclosed_hulls_of_transverse p a b height hΓ
    (eventually_of_mem hx m.torsion_free) ha₀ hb₀ ha hb hRab
  exact ⟨g,i,j,hij,height,ha,hb,hWab,hg'⟩

theorem eventually_nonclosed_light_ray_hulls (m : MetricConnection E) (p : E) (f : V ≃ₗ[ℝ] E)
    (hf : ∀ a b, m.g p (f a) (f b) = eta a b)
    (hx : m.domain ∈ 𝓝 p) (hg : ContDiffAt ℝ 2 m.g p)
    (hΓ : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ m.Γ x)
    (lam : ℝ) (he : ∀ a b, ricci (curvature m.Γ p) a b = lam * m.g p a b)
    (hW : ∃ a b u, einsteinWeyl m p lam a b u ≠ 0)
    (k : Fin 3 → V) (hNull : ∀ i, eta (k i) (k i) = 0) (hFuture : ∀ i, 0 < k i 0)
    (hDistinct : ∀ i j, i ≠ j → ∀ s : ℝ, k j ≠ s • k i) :
    ∃ (g : ShortExponential (christoffelAcceleration m.Γ) p) (i j : Fin 3), i < j ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let H := shortHull g ({p, g.endpoint (p,r • f (k i)),
          g.endpoint (p,r • f (k j))} : Set E)
        IsCompact (closure H) ∧ ¬ IsClosed H := by
  obtain ⟨g,i,j,hij,_,_,_,_,hh⟩ :=
    eventually_nonclosed_light_ray_hulls_with_weyl m p f hf hx hg hΓ lam he hW
      k hNull hFuture hDistinct
  exact ⟨g,i,j,hij,hh⟩

end Metric

end
end KKM.EinsteinThreeLightRays

#print axioms KKM.EinsteinThreeLightRays.exists_adapted_frame
#print axioms KKM.EinsteinThreeLightRays.detects_three_light_rays
#print axioms KKM.EinsteinThreeLightRays.eventually_nonclosed_light_ray_hulls
