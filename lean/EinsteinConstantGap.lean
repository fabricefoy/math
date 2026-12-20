import EinsteinRepeatedKahler
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! The constant-gap case in the original Einstein connection. -/

open Filter Set ContinuousLinearMap
open scoped Topology Matrix BigOperators

set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false

namespace KKM.EinsteinConstantGap

open GaussLemma CoordinateCurvature CovariantJacobi ParallelJacobi
  WeylJacobiCompression EinsteinRepeatedJacobi EinsteinKahlerAxis EinsteinRepeatedHull
  EinsteinRepeatedKahler EinsteinWeylFrameDerivative GibbonsHawkingFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem pairing_self_pos (B : Pairing E) (e : I4 → E)
    (h : MetricFrame B e) {v : E} (hv : v ≠ 0) : 0 < B v v := by
  have he : B v v = ∑ i, (B (e i) v)^2 := by
    calc
      _ = B (∑ i, B (e i) v • e i) v := by rw [h.expand]
      _ = _ := by simp [pow_two]
  have hn : ∃ i, B (e i) v ≠ 0 := by
    by_contra! hn
    apply hv
    simpa [hn] using (h.expand v).symm
  obtain ⟨i,hi⟩ := hn
  rw [he]
  exact (sq_pos_of_ne_zero hi).trans_le
    (Finset.single_le_sum (fun j _ => sq_nonneg (B (e j) v)) (Finset.mem_univ i))

theorem parallel_of_scale_locally_constant {m hat : MetricConnection E} {κ : ℝ}
    {J : E → E →L[ℝ] E} {f : E → ℝ} {G : E → E} {simple repeated : E → ℝ} {x : E}
    (h : KahlerWeylAt m hat κ J f G simple repeated x)
    (hf : f =ᶠ[𝓝 x] fun _ => f x) (a b : E) : covariantEnd m.Γ J x a b = 0 := by
  obtain ⟨e,n,hframe,_⟩ := h.blocks
  have hp (v : E) (hv : m.g x v v = 0) : v = 0 := by
    by_contra hne
    exact (pairing_self_pos _ e hframe hne).ne' hv
  have hd : fderiv ℝ f x = 0 :=
    (hf.fderiv_eq (𝕜 := ℝ)).trans (by simp)
  have hG : G x = 0 := hp _ (by rw [h.gradient, hd, zero_apply])
  have hΓ (u v : E) : hat.Γ x u v = m.Γ x u v := by
    rw [conformal_connection m hat (mem_of_mem_nhds h.domain) h.hat_domain hp
      h.scale_diff.hasFDerivAt h.scale (G x) h.gradient,hd,hG]
    simp [conformalCorrection]
  simpa only [covariantEnd,hΓ] using h.parallel a b

variable [FiniteDimensional ℝ E]

/-- A parallel endomorphism commutes with the coordinate curvature. The
parallel equation supplies the second derivative needed for Schwarz. -/
theorem riemann_commutes_of_parallel {Γ : Symbols E} {J : E → E →L[ℝ] E} {x : E}
    (hΓ : ContDiffAt ℝ 1 Γ x)
    (hJ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ J y ∧ ∀ a b, covariantEnd Γ J y a b = 0)
    (a b c : E) : riemann Γ x a b (J x c) = J x (riemann Γ x a b c) := by
  obtain ⟨S,hS,hSo,hx⟩ := eventually_nhds_iff.mp ((hΓ.eventually (by norm_num)).and hJ)
  let D (b : E) (y : E) := (J y).comp (Γ y b) - (Γ y b).comp (J y)
  have hD (b : E) (y : E) (hy : y ∈ S) : fderiv ℝ J y b = D b y := by
    ext c
    have h := (hS y hy).2.2 b c
    simp only [covariantEnd] at h
    simp only [D,sub_apply,comp_apply]
    exact eq_sub_of_add_eq (sub_eq_zero.mp h)
  have hreg (k : WithTop ℕ∞) (hk : k ≤ 1) (hJk : ContDiffOn ℝ k J S) :
      ContDiffOn ℝ k (fderiv ℝ J) S := by
    rw [contDiffOn_clm_apply]
    intro b
    have hG : ContDiffOn ℝ k (fun y => Γ y b) S := fun y hy =>
      (((hS y hy).1.of_le hk).clm_apply contDiffAt_const).contDiffWithinAt
    exact ((hJk.clm_comp hG).sub (hG.clm_comp hJk)).congr (fun y hy => hD b y hy)
  have hd : DifferentiableOn ℝ J S := fun y hy => (hS y hy).2.1.differentiableWithinAt
  have h₁ : ContDiffOn ℝ 1 J S := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen hSo]
    exact ⟨hd,by simp,hreg 0 (by simp) (contDiffOn_zero.mpr hd.continuousOn)⟩
  have h₂ : ContDiffOn ℝ 2 J S := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen hSo]
    exact ⟨hd,by simp,hreg 1 le_rfl h₁⟩
  have hJ₂ := h₂.contDiffAt (hSo.mem_nhds hx)
  have hsym := (hJ₂.isSymmSndFDerivAt (by simp)).eq a b
  have hdiff (a b c : E) : fderiv ℝ (fderiv ℝ J) x a b c =
      fderiv ℝ J x a (Γ x b c) + J x (fderiv ℝ Γ x a b c) -
        (fderiv ℝ Γ x a b (J x c) + Γ x b (fderiv ℝ J x a c)) := by
    have hj := (hS x hx).2.1.hasFDerivAt
    have hg := (hΓ.differentiableAt (by norm_num)).hasFDerivAt
    have hG := HasFDerivAt.clm_apply (c := Γ) hg (hasFDerivAt_const b x)
    have hL := hj.clm_apply (hasFDerivAt_const c x)
    have hR := hG.clm_apply (hasFDerivAt_const c x)
    have hleft := HasFDerivAt.clm_apply (c := J) hj hR
    have hright := HasFDerivAt.clm_apply (c := fun y => Γ y b) hG hL
    have hfour := (((hJ₂.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const b x)).clm_apply
        (hasFDerivAt_const c x)
    have he : (fun y => fderiv ℝ J y b c) =ᶠ[𝓝 x]
        fun y => J y (Γ y b c) - Γ y b (J y c) := by
      filter_upwards [hSo.mem_nhds hx] with y hy
      exact congrArg (fun L : E →L[ℝ] E => L c) (hD b y hy)
    have h := congrArg (fun L : E →L[ℝ] E => L a)
      (hfour.unique ((hleft.sub hright).congr_of_eventuallyEq he))
    simp only [comp_apply,flip_apply,sub_apply,add_apply,zero_apply,map_zero,add_zero,zero_add] at h
    convert h using 1 <;> abel
  have h := congrArg (fun L : E →L[ℝ] E => L c) hsym
  change fderiv ℝ (fderiv ℝ J) x a b c = fderiv ℝ (fderiv ℝ J) x b a c at h
  rw [hdiff a b c,hdiff b a c] at h
  have hDj (a b : E) : fderiv ℝ J x a b = J x (Γ x a b) - Γ x a (J x b) :=
    congrArg (fun L : E →L[ℝ] E => L b) (hD a x hx)
  simp only [hDj,map_sub] at h
  unfold riemann
  simp only [map_add,map_sub]
  apply sub_eq_zero.mp
  convert sub_eq_zero.mpr h.symm using 1 <;> abel

/-- Two coefficients before imposing the Kähler curvature identity.
The complex part has coefficient D, so its Jacobi contribution is 3D. -/
def curvatureModel (B : Pairing E) (J : E →L[ℝ] E) (A D : ℝ) (a b c : E) : E :=
  A • (B b c • a - B a c • b) +
    D • (B (J b) c • J a - B (J a) c • J b - (2 * B (J a) b) • J c)

private theorem model_add_middle (B : Pairing E) (J : E →L[ℝ] E)
    (A D : ℝ) (a b c w : E) :
    curvatureModel B J A D a (b+c) w =
      curvatureModel B J A D a b w + curvatureModel B J A D a c w := by
  simp only [curvatureModel,map_add,add_apply,add_mul,smul_add,smul_sub,add_smul,mul_add]
  abel

private theorem model_add_last (B : Pairing E) (J : E →L[ℝ] E)
    (A D : ℝ) (a b c w : E) :
    curvatureModel B J A D a b (c+w) =
      curvatureModel B J A D a b c + curvatureModel B J A D a b w := by
  simp only [curvatureModel,map_add,smul_add,smul_sub,add_smul]
  abel

private theorem skew_complex (B : Pairing E) (J : E →L[ℝ] E)
    (hI : ∀ a b, B (J a) (J b) = B a b) (hsq : ∀ a, J (J a) = -a)
    (a b : E) : B (J a) b = -B a (J b) := by
  simpa only [hsq,map_neg,ContinuousLinearMap.neg_apply,neg_eq_iff_eq_neg] using hI a (J b)

private theorem riemann_eq_curvatureModel {m hat : MetricConnection E} {κ : ℝ}
    {J : E → E →L[ℝ] E} {f : E → ℝ} {G : E → E} {s r : E → ℝ} {x : E}
    (h : KahlerWeylAt m hat κ J f G s r x) (a b c : E) :
    riemann m.Γ x a b c = curvatureModel (m.g x) (J x) (κ/3+r x/2)
      ((s x-r x)/6) a b c := by
  obtain ⟨e,n,he,ho,_,hRic,hminus,hplus,hform⟩ := h.blocks
  let B := m.g x
  let I := J x
  let A : ℝ := κ/3+r x/2
  let D : ℝ := (s x-r x)/6
  let R := riemann m.Γ x
  let Q := curvatureModel B I A D
  have hb : ∀ u v, B u v = B v u := m.symmetric x (mem_of_mem_nhds h.domain)
  have hj (u v : E) : B (I u) v = -B (I v) u := by rw [skew_complex B I h.complex_isometric h.complex_sq,hb u (I v)]
  have hU (u : E) : B (I u) u = 0 := by linarith only [hj u u]
  have hnormal (u v : E) (hu : B u u = 1) (hv : B u v = 0) :
      R v u u = A • v + ((3*D)* B (I u) v) • I u := by
    have ha := axis_of_normalized_weyl_form B e he hb I n hform u
    have H := actual_repeated_jacobi m h.domain h.metric_smooth h.symbols_diff e he ho κ
      (s x) (r x) n hRic hminus hplus u v hu hv
    rw [← riemann_jacobi,← ha] at H
    rw [show 3*D = (s x-r x)/2 by dsimp [D]; ring]
    exact H
  have hunit (u v : E) (hu : B u u = 1) :
      R v u u = A • (v - B v u • u) + ((3*D)* B (I u) v) • I u := by
    let w := v - B v u • u
    have hw : B u w = 0 := by dsimp [w]; rw [map_sub,map_smul,hu,hb u v]; simp
    have h1 := hnormal u w hu hw
    have h2 : R w u u = R v u u := by
      change riemann m.Γ x w u u = riemann m.Γ x v u u
      rw [riemann_jacobi,riemann_jacobi]
      simp [w, ← riemann_jacobi m.Γ x u u,riemann_same]
    have h3 : B (I u) w = B (I u) v := by simp [w,hU]
    rwa [h2,h3] at h1
  have hdiag (u v : E) : R v u u = Q v u u := by
    by_cases hu : u = 0
    · subst u; simp [R,Q,curvatureModel,riemann]
    have hp := pairing_self_pos B e he hu
    let t := Real.sqrt (B u u)
    have ht : 0 < t := Real.sqrt_pos.2 hp
    have ht₂ : t^2 = B u u := Real.sq_sqrt hp.le
    let z := t⁻¹ • u
    have hz : B z z = 1 := by
      simp only [z,map_smul,smul_apply,smul_eq_mul,← ht₂,pow_two]
      field_simp [ht.ne']
    have huz : u = t • z := by simp [z,smul_smul,ht.ne']
    have H := hunit z v hz
    have hQ : Q v z z = A • (v - B v z • z) + ((3*D)* B (I z) v) • I z := by
      simp only [Q,curvatureModel,hz,hU z,zero_smul,zero_sub,hj v z,mul_neg,neg_smul]
      module
    calc
      _ = t^2 • R v z z := by
        conv_lhs => rw [huz]
        simp [R,riemann_smul_middle,riemann_smul_last,smul_smul,pow_two]
      _ = t^2 • Q v z z := by rw [H,hQ]
      _ = _ := by
        conv_rhs => rw [huz]
        simp only [Q,curvatureModel,map_smul,smul_apply,smul_eq_mul,smul_add,smul_sub,smul_smul]
        module
  have hpol (a b c : E) : R a b c + R a c b = Q a b c + Q a c b := by
    have hq : Q a (b+c) (b+c) = Q a b b + Q a b c + Q a c b + Q a c c := by
      simp only [Q,model_add_middle,model_add_last]
      abel
    have H : R a b b + R a b c + (R a c b + R a c c) =
        Q a b b + Q a b c + Q a c b + Q a c c := calc
      _ = R a (b+c) (b+c) := by
        simp only [R,riemann_add_middle,riemann_add_last]
        abel
      _ = _ := (hdiag (b+c) a).trans hq
    have H' := congrArg (fun z : E => z - R a b b - R a c c) H
    calc
      _ = (R a b b + R a b c + (R a c b + R a c c)) - R a b b - R a c c := by abel
      _ = _ := H'.trans (by rw [hdiag b a,hdiag c a]; abel)
  have hQswap (a b c : E) : Q a b c = -Q b a c := by
    unfold Q curvatureModel
    rw [hj b a]
    simp only [mul_neg,neg_smul]
    module
  have hQB : Q a b c + Q b c a + Q c a b = 0 := by
    simp only [Q,curvatureModel,hb a b,hb a c,hb b c]
    rw [hj b a,hj c a,hj c b]
    simp only [mul_neg,neg_smul]
    module
  have hRB := riemann_bianchi (x := x) h.symbols_diff (Filter.eventually_of_mem h.domain fun y hy => m.torsion_free y hy) a b c
  change R a b c + R b c a + R c a b = 0 at hRB
  have hrs : R b a c = -R a b c := riemann_swap _ _ _ _ _
  have hrc : R a c b = -R c a b := riemann_swap _ _ _ _ _
  have hpol₁ := hpol a b c
  have hpol₂ := hpol b a c
  rw [hrs,hQswap b a c] at hpol₂
  rw [hrc,hQswap a c b] at hpol₁
  change R a b c = Q a b c
  have heq : (3 : ℝ) • (R a b c - Q a b c) = 0 := by
    calc
      _ = (R a b c + R a c b - (R b a c + R b c a)) -
          (Q a b c + Q a c b - (Q b a c + Q b c a)) +
          (R a b c + R b c a + R c a b) - (Q a b c + Q b c a + Q c a b) := by
        rw [hrs, hrc, hQswap a c b, hQswap b a c]
        module
      _ = 0 := by rw [hpol a b c,hpol b a c,hRB,hQB]; abel
  exact sub_eq_zero.mp ((smul_eq_zero.mp heq).resolve_left (by norm_num))


private theorem coefficients_eq_of_commutes (B : Pairing E) (J : E →L[ℝ] E)
    (hdim : Module.finrank ℝ E = 4) (A D : ℝ) (u : E) (hu : B u u = 1)
    (he : ∀ v ≠ 0, 0 < B v v) (hs : ∀ a b, B a b = B b a)
    (hI : ∀ a b, B (J a) (J b) = B a b) (hI₂ : ∀ a, J (J a) = -a)
    (hC : ∀ a b c, curvatureModel B J A D a b (J c) = J (curvatureModel B J A D a b c)) :
    A = D := by
  classical
  let L := (B u).prod (B (J u))
  have hnot : ¬ Function.Injective L := by
    intro hi
    have hle := LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) hi
    change Module.finrank ℝ E ≤ Module.finrank ℝ (ℝ × ℝ) at hle
    simpa [hdim,Module.finrank_prod] using hle
  have hv : ∃ v : E, v ≠ 0 ∧ L v = 0 := by
    by_contra! heq
    apply hnot
    intro a b hab
    apply sub_eq_zero.mp
    by_contra h
    exact heq (a-b) h (by simp [map_sub,hab])
  obtain ⟨v,hv,hvL⟩ := hv
  have huv : B u v = 0 := congrArg Prod.fst hvL
  have hiuv : B (J u) v = 0 := congrArg Prod.snd hvL
  have huv' : B u (J v) = 0 := by
    simpa [hiuv] using (skew_complex B J hI hI₂ u v).symm
  have hvv : B v (J v) = 0 := complex_structure_orthogonal B hs J hI hI₂ v
  have hvv' : B (J v) v = 0 := (hs _ _).trans hvv
  have h := hC u v v
  unfold curvatureModel at h
  rw [hvv, huv', hI, hiuv, hvv', huv] at h
  simp only [huv,mul_zero,map_smul,zero_smul,smul_zero,sub_zero,zero_sub,neg_zero,zero_add,add_zero,map_add,map_zero] at h
  have hp := congrArg (fun w => B (J u) w) h
  simp only [huv,zero_smul,sub_zero,map_smul,smul_eq_mul,← mul_assoc,hI,hu,mul_one] at hp
  exact (mul_right_cancel₀ (he v hv).ne' hp).symm

/-- The real coefficient of a signed model. The normalized negative and
positive models have totally real curvatures -1 and +1, respectively. -/
def signedJacobi (B : Pairing E) (J : E →L[ℝ] E) (ε : ℝ) (u v : E) : E :=
  ε • (B u u • v - B u v • u + (3 * B (J u) v) • J u)

/-- On a constant-gap neighborhood the complex structure is parallel for
the Einstein metric, the Einstein constant equals the signed Hodge gap,
and the actual Jacobi endomorphism is the appropriately scaled model. -/
theorem constant_gap_jacobi_regular [CompleteSpace E] (m : MetricConnection E)
    (hdim : Module.finrank ℝ E = 4) (κ d : ℝ) (hd : d ≠ 0) (p : E) (e : E → I4 → E)
    (hE : ∀ᶠ x in 𝓝 p, EinsteinFrameAt m κ x (e x))
    (hΓ : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 2 m.Γ x)
    (he : ∀ i, ContDiffAt ℝ 1 (fun y => e y i) p)
    (hminus : ∀ᶠ x in 𝓝 p, ∀ i j, chiralBlock (metricWeylTensor m x (e x)) (-1) (-1) i j = 0)
    (hplus : ∀ᶠ x in 𝓝 p, ∃ n : I3 → ℝ, n ⬝ᵥ n = 1 ∧
      chiralBlock (metricWeylTensor m x (e x)) 1 1 = repeatedBlock n (2*d/3) (-d/3)) :
    κ = d ∧ ∃ J : E → E →L[ℝ] E, ∀ᶠ x in 𝓝 p,
      DifferentiableAt ℝ J x ∧ (∀ a, J x (J x a) = -a) ∧ (∀ a b, m.g x (J x a) (J x b) = m.g x a b) ∧
      (∀ a b, covariantEnd m.Γ J x a b = 0) ∧
      (∀ a b c, riemann m.Γ x a b c = curvatureModel (m.g x) (J x) (d/6) (d/6) a b c) ∧
      ∀ u v, curvatureOperator m.Γ x u v =
        (|d|/6) • signedJacobi (m.g x) (J x) (if 0 < d then 1 else -1) u v := by
  let g y := EinsteinWeylEigenline.gap (chiralBlock (metricWeylTensor m y (e y)) 1 1)
  obtain ⟨hat,J,f,G,hf,hK⟩ := exists_kahlerWeylAt_near m κ p e hE hΓ he hminus
    (hplus.mono fun _ ⟨n,hn,hb⟩ => ⟨n,d,hn,hd,hb⟩)
  have hgap : g =ᶠ[𝓝 p] fun _ => d := by
    filter_upwards [hplus] with y ⟨n,hn,hb⟩
    change EinsteinWeylEigenline.gap _ = d
    rw [hb,EinsteinWeylEigenline.gap_of_repeated n hn hd]
  have hf' : f =ᶠ[𝓝 p] fun _ => Real.log d/3 := by
    filter_upwards [hgap] with y hy
    exact (hf y).trans (congrArg (fun x : ℝ => Real.log x/3) hy)
  have hP : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ J x ∧ ∀ a b, covariantEnd m.Γ J x a b = 0 := by
    filter_upwards [hK,hf'.eventually_nhds] with y hy hyf
    exact ⟨hy.complex_diff,parallel_of_scale_locally_constant hy
      (hyf.mono fun _ hz => hz.trans hyf.self_of_nhds.symm)⟩
  have hκ : κ = d := by
    have hk := hK.self_of_nhds
    obtain ⟨e',n,hfr,_⟩ := hk.blocks
    have hR := riemann_eq_curvatureModel hk
    have hc := riemann_commutes_of_parallel (hΓ.self_of_nhds.of_le (by norm_num)) hP
    have hcoef := coefficients_eq_of_commutes (m.g p) (J p) hdim
      (κ/3+(-g p/3)/2) ((2*g p/3-(-g p/3))/6) (e' 0) (hfr.unit 0)
      (fun _ hv => pairing_self_pos _ e' hfr hv) (m.symmetric _ (mem_of_mem_nhds hk.domain))
      hk.complex_isometric hk.complex_sq
      (fun a b c => (hR a b (J p c)).symm.trans ((hc a b c).trans (congrArg (J p) (hR a b c))))
    change κ/3+(-g p/3)/2 = (2*g p/3-(-g p/3))/6 at hcoef
    rw [hgap.self_of_nhds] at hcoef
    linarith
  refine ⟨hκ,J,?_⟩
  filter_upwards [hK,hgap,hP] with x hx hdx hpx
  have hR (a b c : E) : riemann m.Γ x a b c =
      curvatureModel (m.g x) (J x) (d/6) (d/6) a b c := by
    have h := riemann_eq_curvatureModel hx a b c
    change riemann m.Γ x a b c =
      curvatureModel (m.g x) (J x) (κ/3+(-g x/3)/2) ((2*g x/3-(-g x/3))/6) a b c at h
    rw [hκ,hdx] at h
    convert h using 2 <;> ring
  refine ⟨hx.complex_diff,hx.complex_sq,hx.complex_isometric,hpx.2,hR,?_⟩
  intro u v
  rw [← riemann_jacobi,hR]
  let B := m.g x
  let I := J x
  have hs := m.symmetric x (mem_of_mem_nhds hx.domain)
  have hu : B (I u) u = 0 := (hs _ _).trans
    (complex_structure_orthogonal B hs I hx.complex_isometric hx.complex_sq u)
  have hsk : B (I v) u = -B (I u) v := by
    rw [skew_complex B I hx.complex_isometric hx.complex_sq,hs v (I u)]
  change curvatureModel B I (d/6) (d/6) v u u =
    (|d|/6) • signedJacobi B I (if 0 < d then 1 else -1) u v
  unfold curvatureModel signedJacobi
  rw [hu,hsk,hs v u]
  rcases lt_or_gt_of_ne hd with hn | hp
  · simp only [abs_of_neg hn,if_neg (not_lt.mpr hn.le)]
    module
  · simp only [abs_of_pos hp,if_pos hp]
    module

theorem constant_gap_jacobi_of_einstein [CompleteSpace E] (m : MetricConnection E)
    (hdim : Module.finrank ℝ E = 4) (κ d : ℝ) (hd : d ≠ 0) (p : E) (e : E → I4 → E)
    (hE : ∀ᶠ x in 𝓝 p, EinsteinFrameAt m κ x (e x))
    (hΓ : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 2 m.Γ x)
    (he : ∀ i, ContDiffAt ℝ 1 (fun y => e y i) p)
    (hminus : ∀ᶠ x in 𝓝 p, ∀ i j, chiralBlock (metricWeylTensor m x (e x)) (-1) (-1) i j = 0)
    (hplus : ∀ᶠ x in 𝓝 p, ∃ n : I3 → ℝ, n ⬝ᵥ n = 1 ∧
      chiralBlock (metricWeylTensor m x (e x)) 1 1 = repeatedBlock n (2*d/3) (-d/3)) :
    κ = d ∧ ∃ J : E → E →L[ℝ] E, ∀ᶠ x in 𝓝 p,
      (∀ a, J x (J x a) = -a) ∧ (∀ a b, m.g x (J x a) (J x b) = m.g x a b) ∧
      (∀ a b, covariantEnd m.Γ J x a b = 0) ∧
      (∀ a b c, riemann m.Γ x a b c = curvatureModel (m.g x) (J x) (d/6) (d/6) a b c) ∧
      ∀ u v, curvatureOperator m.Γ x u v =
        (|d|/6) • signedJacobi (m.g x) (J x) (if 0 < d then 1 else -1) u v := by
  obtain ⟨hk,J,h⟩ := constant_gap_jacobi_regular m hdim κ d hd p e hE hΓ he hminus hplus
  exact ⟨hk,J,h.mono fun _ hx => hx.2⟩

end KKM.EinsteinConstantGap

#print axioms KKM.EinsteinConstantGap.constant_gap_jacobi_of_einstein
