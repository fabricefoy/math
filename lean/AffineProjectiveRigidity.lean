import AffineCubicHull
import AffineCoordinateChange
import NormalMetricCoordinates
import CubicHullCurvatureOverlap
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Convex.Topology

/-! Projective curvature as the pointwise obstruction to compact small affine hulls. -/

open Filter Set
open scoped Topology InnerProductSpace ContDiff

namespace KKM.AffineProjectiveRigidity

open CoordinateCurvature CovariantJacobi AffineCubicHull CubicHullHeightLimit CubicHullTheorem
open ShortGeodesicChart HullInterpolation AffineHullTrapping AffineCoordinateChange
open ShortHullTrapping

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Both Jacobi images of an anchored plane must lie in that plane. -/
def PreservesPlanes (Γ : Symbols E) (p : E) : Prop :=
  ∀ a b, riemann Γ p a b b ∈ Submodule.span ℝ ({a,b} : Set E)

omit [FiniteDimensional ℝ E] in
private theorem eq_smul_id_of_lines {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V →ₗ[ℝ] V) (h : ∀ v, ∃ k : ℝ, L v = k • v) :
    ∃ k : ℝ, L = k • LinearMap.id := by
  by_cases hv : ∃ v : V, v ≠ 0
  · obtain ⟨v,hv⟩ := hv
    obtain ⟨k,hk⟩ := h v
    refine ⟨k,LinearMap.ext fun w => ?_⟩
    change L w = k • w
    by_cases hw : ∃ c : ℝ, w = c • v
    · obtain ⟨c,rfl⟩ := hw
      rw [map_smul,hk,smul_comm]
    · obtain ⟨j,hj⟩ := h w
      obtain ⟨s,hs⟩ := h (v+w)
      have hsep (a b : ℝ) (he : a • v + b • w = 0) : a = 0 ∧ b = 0 := by
        have hb : b = 0 := by
          by_contra hb
          apply hw
          refine ⟨b⁻¹ * (-a), ?_⟩
          have ht := congrArg (fun q : V => b⁻¹ • q) (eq_neg_of_add_eq_zero_right he)
          simpa [smul_smul,inv_mul_cancel₀ hb] using ht
        exact ⟨(smul_eq_zero.mp (by simpa [hb] using he)).resolve_right hv,hb⟩
      have he : (k-s) • v + (j-s) • w = 0 := by
        rw [map_add,hk,hj,smul_add] at hs
        rw [sub_smul,sub_smul]
        rw [← sub_eq_zero] at hs
        convert hs using 1; abel
      obtain ⟨hks,hjs⟩ := hsep _ _ he
      rw [hj,sub_eq_zero.mp hjs,← sub_eq_zero.mp hks]
  · refine ⟨0, LinearMap.ext fun w => ?_⟩
    have hw : w = 0 := not_not.mp (fun hne => hv ⟨w,hne⟩)
    simp [hw]

theorem trace_rank_one (f : E →ₗ[ℝ] ℝ) (y : E) :
    LinearMap.trace ℝ E (f.smulRight y) = f y := by
  let g : ℝ →ₗ[ℝ] E := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight y
  change LinearMap.trace ℝ E (g.comp f) = _
  rw [LinearMap.trace_comp_comm']
  have he : f.comp g = (f y) • LinearMap.id := by
    apply LinearMap.ext
    intro z
    simp [g,mul_comm]
  rw [he,map_smul,LinearMap.trace_id]
  simp

private theorem trace_of_scalar_mod_line (L : E →ₗ[ℝ] E) {y : E} (hy : y ≠ 0)
    {k c : ℝ} (h : ∀ z, ∃ l : ℝ, L z - k • z = l • y) (hyy : L y = c • y) :
    LinearMap.trace ℝ E L = (Module.finrank ℝ E : ℝ) * k + (c-k) := by
  let f : E →ₗ[ℝ] ℝ := (‖y‖ ^ 2)⁻¹ • (innerSL ℝ y).toLinearMap.comp (L-k • LinearMap.id)
  have hn : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hy)
  have hf (z) : L z - k • z = f z • y := by
    obtain ⟨l,hl⟩ := h z
    rw [hl]
    have he : f z = l := by
      change (‖y‖ ^ 2)⁻¹ * ⟪y,L z - k • z⟫_ℝ = l
      rw [hl,real_inner_smul_right,real_inner_self_eq_norm_sq]
      field_simp
    rw [he]
  have he : L = k • LinearMap.id + f.smulRight y := by
    ext z
    change L z = k • z + f z • y
    rw [← hf]
    abel
  have hfy : f y = c-k := by
    change (‖y‖ ^ 2)⁻¹ * ⟪y,L y-k • y⟫_ℝ = c-k
    rw [hyy,← sub_smul,real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  conv_lhs => rw [he]
  rw [map_add,map_smul,LinearMap.trace_id,trace_rank_one,hfy]
  simp [mul_comm]

private theorem trace_zero_jacobi_mod_line (L : E →ₗ[ℝ] E) {y : E} (hy : y ≠ 0)
    (hLy : L y = 0) (htr : LinearMap.trace ℝ E L = 0)
    (hd : 2 < Module.finrank ℝ E)
    (h : ∀ z, ∃ k l : ℝ, L z = k • z + l • y) :
    ∀ z, ∃ l : ℝ, L z = l • y := by
  let P := ℝ ∙ y
  have hp : ∀ z ∈ P, L z ∈ P := by
    intro z hz
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [map_smul,hLy,smul_zero]
    exact P.zero_mem
  let B : E ⧸ P →ₗ[ℝ] E ⧸ P := P.mapQ P L hp
  obtain ⟨k,hk⟩ := eq_smul_id_of_lines B (fun q => by
    obtain ⟨z,rfl⟩ := P.mkQ_surjective q
    obtain ⟨a,b,he⟩ := h z
    refine ⟨a, ?_⟩
    change P.mkQ (L z) = _
    rw [he,map_add,map_smul,map_smul,show P.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero P).mpr (Submodule.mem_span_singleton_self y),
      smul_zero,add_zero])
  have he (z) : ∃ l : ℝ, L z - k • z = l • y := by
    have hz := LinearMap.congr_fun hk (P.mkQ z)
    change P.mkQ (L z) = k • P.mkQ z at hz
    have hm : L z - k • z ∈ P := (Submodule.Quotient.mk_eq_zero P).mp (by
      change P.mkQ (L z - k • z) = 0
      rw [map_sub,map_smul,hz,sub_self])
    obtain ⟨l,hl⟩ := Submodule.mem_span_singleton.mp hm
    exact ⟨l,hl.symm⟩
  have ht := trace_of_scalar_mod_line L hy he (c := 0) (by simpa using hLy)
  have hn : (2 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hd
  have hk₀ : k = 0 := by
    rw [htr] at ht
    have hs : ((Module.finrank ℝ E : ℝ) - 1) * k = 0 := by linarith only [ht]
    exact (mul_eq_zero.mp hs).resolve_left (by linarith)
  simpa [hk₀] using he

abbrev Curvature (E : Type*) [AddCommGroup E] [Module ℝ E] :=
  E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E

omit [FiniteDimensional ℝ E] in
/-- The coordinate curvature, viewed as a trilinear map at a point. -/
def curvature (Γ : Symbols E) (p : E) : Curvature E :=
  LinearMap.mk₂' ℝ ℝ (fun a b =>
    { toFun := riemann Γ p a b
      map_add' := riemann_add_last Γ p a b
      map_smul' := fun c u => riemann_smul_last Γ p a b u c })
    (by
      intro a a' b
      ext v
      simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply]
      simp only [riemann,map_add,ContinuousLinearMap.add_apply]
      abel)
    (by
      intro c a b
      ext v
      exact riemann_smul_first Γ p a b v c)
    (by
      intro a b b'
      ext v
      exact riemann_add_middle Γ p a b b' v)
    (by
      intro c a b
      ext v
      exact riemann_smul_middle Γ p a b v c)

/-- Ricci contraction in the first curvature slot. -/
def ricci (R : Curvature E) (a b : E) : ℝ :=
  LinearMap.trace ℝ E ((R.flip a).flip b)

private def ricciForm (R : Curvature E) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂' ℝ ℝ (ricci R)
    (by
      intro a b z
      unfold ricci
      rw [show (R.flip (a+b)).flip z = (R.flip a).flip z + (R.flip b).flip z from
        LinearMap.ext fun _ => LinearMap.congr_fun (map_add (R _) a b) z, map_add])
    (by
      intro k a z
      unfold ricci
      rw [show (R.flip (k • a)).flip z = k • (R.flip a).flip z from
        LinearMap.ext fun v => LinearMap.congr_fun (map_smul (R v) k a) z, map_smul])
    (by intros; simp [ricci])
    (by intros; simp [ricci])

/-- The projective Schouten contraction, allowing nonsymmetric Ricci. -/
def schouten (R : Curvature E) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  let n : ℝ := Module.finrank ℝ E
  (n^2-1)⁻¹ • (n • ricciForm R + (ricciForm R).flip)

omit [FiniteDimensional ℝ E] in
theorem schouten_apply (R : Curvature E) (a b : E) :
    schouten R a b = ((Module.finrank ℝ E : ℝ) * ricci R a b + ricci R b a) /
      ((Module.finrank ℝ E : ℝ)^2-1) := by
  simp [schouten,ricciForm,div_eq_mul_inv,mul_comm,mul_add]

omit [FiniteDimensional ℝ E] in
private def schoutenPart (P : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : Curvature E := by
  refine LinearMap.mk₂' ℝ ℝ
    (fun a b => (P b).smulRight a - (P a).smulRight b -
      (P a b - P b a) • LinearMap.id) ?_ ?_ ?_ ?_
  all_goals
    intros
    apply LinearMap.ext
    intro z
    simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.smulRight_apply,LinearMap.id_apply, map_add,map_smul,smul_eq_mul]
    module

/-- The trace-free projective Weyl part of the curvature. -/
def weyl (R : Curvature E) : Curvature E :=
  R - schoutenPart (schouten R)

omit [FiniteDimensional ℝ E] in
theorem weyl_apply (R : Curvature E) (a b c : E) :
    weyl R a b c = R a b c -
      (schouten R b c • a - schouten R a c • b -
        (schouten R a b - schouten R b a) • c) := by
  classical
  simp only [weyl,schoutenPart,LinearMap.sub_apply,LinearMap.mk₂'_apply,
    LinearMap.smul_apply,LinearMap.id_apply,LinearMap.smulRight_apply]

private theorem trace_weyl (R : Curvature E) (hd : 2 < Module.finrank ℝ E) (a b : E) :
    ricci (weyl R) a b = 0 := by
  let n : ℝ := Module.finrank ℝ E
  let P := schouten R
  have he : ((weyl R).flip a).flip b =
      (R.flip a).flip b - (P a b • LinearMap.id - (P.flip b).smulRight a -
        (P.flip a - P a).smulRight b) := by
    apply LinearMap.ext
    intro z
    simp [weyl_apply,P,sub_smul]
  unfold ricci
  rw [he,map_sub,map_sub,map_sub,map_smul,LinearMap.trace_id,trace_rank_one,trace_rank_one]
  change ricci R a b - (P a b * n - P a b - (P b a - P a b)) = 0
  have hn : (2 : ℝ) < n := by dsimp [n]; exact_mod_cast hd
  have hd' : n^2-1 ≠ 0 := by nlinarith
  simp only [P,schouten_apply]
  change ricci R a b - ((n * ricci R a b + ricci R b a) / (n^2-1) * n -
    (n * ricci R a b + ricci R b a) / (n^2-1) -
    ((n * ricci R b a + ricci R a b) / (n^2-1) -
      (n * ricci R a b + ricci R b a) / (n^2-1))) = 0
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
private theorem trace_last_of_zero_ricci (T : Curvature E)
    (hB : ∀ a b c, T a b c + T b c a + T c a b = 0)
    (hA : ∀ a b c, T a b c = -T b a c) (htr : ∀ a b, ricci T a b = 0)
    (a b : E) : LinearMap.trace ℝ E (T a b) = 0 := by
  have he : T a b = (T.flip b).flip a - (T.flip a).flip b := by
    apply LinearMap.ext
    intro z
    change T a b z = T z b a - T z a b
    have hh := hB a b z
    rw [hA b z a] at hh
    rw [← sub_eq_zero]
    convert hh using 1; abel
  rw [he,map_sub]
  change ricci T b a - ricci T a b = 0
  rw [htr,htr,sub_zero]

omit [FiniteDimensional ℝ E] in
/-- A quadratic map parallel to its argument polarizes to a scalar
modulo that argument. Used for the second trace of projective curvature. -/
private theorem polar_mod_line (B : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (h : ∀ z, ∃ k : ℝ, B z z = k • z) {y : E} (hy : y ≠ 0) {k : ℝ}
    (hyk : B y y = k • y) (z : E) :
    ∃ l : ℝ, (B y + B.flip y) z - k • z = l • y := by
  by_cases hz : ∃ a : ℝ, z = a • y
  · obtain ⟨a,rfl⟩ := hz
    refine ⟨a*k, ?_⟩
    change B y (a • y) + B (a • y) y - k • (a • y) = _
    rw [map_smul,map_smul,LinearMap.smul_apply,hyk]
    module
  · have hsep : ∀ a : ℝ, z ≠ a • y := fun a he => hz ⟨a,he⟩
    let c := generatorCoordinates y z (0 : E →L[ℝ] ℝ)
    obtain ⟨hxy,hyy,hxz,hyz,_,_,_⟩ := generatorCoordinates_spec y z 0 hy hsep
    change c.x y = 1 at hxy
    change c.y y = 0 at hyy
    change c.x z = 0 at hxz
    change c.y z = 1 at hyz
    obtain ⟨m,hm⟩ := h z
    obtain ⟨a,ha⟩ := h (y+z)
    obtain ⟨b,hb⟩ := h (y-z)
    have he : a • (y+z) + b • (y-z) = (2:ℝ) • (k • y + m • z) := by
      rw [← ha,← hb,← hyk,← hm]
      simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,two_smul]
      abel
    have hx := congrArg c.x he
    have hy' := congrArg c.y he
    simp only [map_add,map_sub,map_smul,smul_eq_mul,hxy,hxz,mul_one,mul_zero,
      add_zero,sub_zero] at hx
    simp only [map_add,map_sub,map_smul,smul_eq_mul,hyy,hyz,mul_one,mul_zero,
      zero_add,zero_sub] at hy'
    have hk : a = k+m := by linarith only [hx,hy']
    refine ⟨m,?_⟩
    have hp : B y z + B z y = a • (y+z) - k • y - m • z := by
      rw [← ha]
      simp only [map_add,LinearMap.add_apply,hyk,hm]
      abel
    change B y z + B z y - k • z = _
    rw [hp,hk]
    module

private theorem trace_free_of_plane_preserving (T : Curvature E)
    (hd : 2 < Module.finrank ℝ E)
    (hB : ∀ a b c, T a b c + T b c a + T c a b = 0)
    (hA : ∀ a b c, T a b c = -T b a c)
    (htr : ∀ a b, ricci T a b = 0)
    (hP : ∀ a b, ∃ k l : ℝ, T a b b = k • a + l • b) : T = 0 := by
  have hSame (a b : E) : T a a b = 0 := by
    have he := hA a a b
    have hz : (2 : ℝ) • T a a b = 0 := by rw [two_smul, ← neg_eq_iff_add_eq_zero]; exact he.symm
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  have hline (a b : E) : ∃ k : ℝ, T a b b = k • b := by
    by_cases hb : b = 0
    · exact ⟨0,by simp [hb]⟩
    exact trace_zero_jacobi_mod_line ((T.flip b).flip b) hb (hSame b b)
      (htr b b) hd (fun z => hP z b) a
  have hJ (a b : E) : T a b b = 0 := by
    by_cases hb : b = 0
    · simp [hb]
    obtain ⟨k,hk⟩ := hline a b
    let L := T a b + (T a).flip b
    have he : (T a).flip b = -((T.flip a).flip b) := LinearMap.ext fun z => hA a z b
    have ht : LinearMap.trace ℝ E L = 0 := by
      rw [show L = T a b + (T a).flip b from rfl,map_add,he,map_neg,
        trace_last_of_zero_ricci T hB hA htr]
      change 0 + -(ricci T a b) = 0
      simp [htr]
    have hLb : L b = (2*k) • b := by
      change T a b b + T a b b = _
      rw [hk,two_mul,add_smul]
    have hformula := trace_of_scalar_mod_line L hb (polar_mod_line (T a) (hline a) hb hk) hLb
    rw [ht] at hformula
    have hn : (2 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hd
    have hz : ((Module.finrank ℝ E : ℝ) + 1) * k = 0 := by linarith only [hformula]
    have hk₀ := (mul_eq_zero.mp hz).resolve_left (by linarith)
    simp [hk,hk₀]
  have hS (a b c : E) : T a b c = -T a c b := by
    have he := hJ a (b+c)
    simp only [map_add,LinearMap.add_apply,hJ,zero_add,add_zero] at he
    exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])
  apply LinearMap.ext fun a => LinearMap.ext fun b => LinearMap.ext fun c => ?_
  change T a b c = 0
  have h₁ : T b c a = T a b c := by rw [hS b c a,hA b a c,neg_neg]
  have h₂ : T c a b = T a b c := by rw [hA c a b,hS a c b,neg_neg]
  have he := hB a b c
  rw [h₁,h₂] at he
  have hz : (3:ℝ) • T a b c = 0 := by convert he using 1; module
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

/-- In dimension at least three, preservation of all anchored planes is
equivalent to vanishing of the actual projective Weyl tensor. -/
theorem weyl_zero_iff_preserves_planes {Γ : Symbols E} {p : E}
    (hd : 2 < Module.finrank ℝ E) (hΓ : DifferentiableAt ℝ Γ p)
    (hs : ∀ᶠ y in 𝓝 p, ∀ a b, Γ y a b = Γ y b a) :
    weyl (curvature Γ p) = 0 ↔ PreservesPlanes Γ p := by
  let R := curvature Γ p
  let P := schouten R
  have hR (a b c : E) : R a b c = riemann Γ p a b c := rfl
  constructor
  · intro hz a b
    have he := weyl_apply R a b b
    rw [hz] at he
    change (0:E) = R a b b - (P b b • a - P a b • b - (P a b-P b a) • b) at he
    rw [← hR,sub_eq_zero.mp he.symm]
    exact (Submodule.span ℝ ({a,b}: Set E)).sub_mem
      ((Submodule.span ℝ ({a,b}: Set E)).sub_mem
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro hp
    refine trace_free_of_plane_preserving (weyl R) hd ?_ ?_ (trace_weyl R hd) ?_
    · intro a b c
      simp only [weyl_apply]
      have he := riemann_bianchi hΓ hs a b c
      rw [← hR,← hR,← hR] at he
      calc
        _ = R a b c + R b c a + R c a b := by module
        _ = 0 := he
    · intro a b c
      simp only [weyl_apply]
      rw [hR a b c,hR b a c,riemann_swap Γ p a b c]
      module
    · intro a b
      obtain ⟨k,l,hl⟩ := Submodule.mem_span_pair.mp (hp a b)
      refine ⟨k-P b b,l+2*P a b-P b a,?_⟩
      rw [weyl_apply,hR,← hl]
      change k • a + l • b - (P b b • a - P a b • b - (P a b-P b a) • b) = _
      module

variable [CompleteSpace E] [ProperSpace E]

/-- Compact anchored hulls at a normal-coordinate center force every Jacobi
image of a generator plane to remain in that plane. -/
theorem preserves_planes_of_normal_compact_hulls {Γ : Symbols E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (hs : ∀ᶠ x in 𝓝 (0:E), ∀ a b, Γ x a b = Γ x b a)
    (hrad : ∀ᶠ x in 𝓝 (0:E), Γ x x x = 0)
    (hcompact : ∀ a b : E, ∀ᶠ r : ℝ in 𝓝[>] 0,
      IsCompact (shortHull g (radialGenerators r a b))) : PreservesPlanes Γ 0 := by
  classical
  intro a b
  by_cases ha : a = 0
  · simp [ha,riemann]
  by_cases hb : ∃ k : ℝ, b = k • a
  · obtain ⟨k,rfl⟩ := hb
    simp [riemann_smul_middle,riemann_same]
  have hsep (k : ℝ) : b ≠ k • a := fun he => hb ⟨k,he⟩
  let c := generatorCoordinates a b (0 : E →L[ℝ] ℝ)
  obtain ⟨_,_,_,_,hna,hnb,hplane⟩ := generatorCoordinates_spec a b 0 ha hsep
  change c.normal a = 0 at hna
  change c.normal b = 0 at hnb
  change ∀ X, X - c.normal X = c.x X • a + c.y X • b at hplane
  let z := riemann Γ 0 a b b
  have hz : c.normal z = 0 := by
    by_contra hne
    let height := (innerSL ℝ (c.normal z)).comp c.normal
    have hheight : height z ≠ 0 := by
      simpa only [height,ContinuousLinearMap.comp_apply,innerSL_apply,real_inner_self_eq_norm_sq]
        using pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    have he := eventually_affine_hull_nonclosed g g hΓ hzero hs hrad a b ha hsep
      height (by simp [height,hna]) (by simp [height,hnb]) (Or.inr hheight)
      (N := univ) univ_mem
    have ht := eventually_radial_affine_hulls g g (hΓ.of_le (by decide)) a b
      (N := univ) univ_mem
    obtain ⟨r, hc, he', ht'⟩ := ((hcompact a b).and (he.and ht)).exists
    obtain ⟨_,_,_,q,hq⟩ := he'
    have hfull := hq univ univ (subset_univ _) (subset_univ _)
    rw [(ht'.2.2.2.2 univ (subset_univ _)).1] at hfull
    exact hfull.2.2.1 hc.isClosed
  change z ∈ Submodule.span ℝ ({a,b} : Set E)
  exact Submodule.mem_span_pair.mpr ⟨c.x z,c.y z,(by simpa [hz] using (hplane z).symm)⟩

omit [FiniteDimensional ℝ E] [CompleteSpace E] [ProperSpace E] in
/-- Transfer plane preservation back from an exponential chart, whose
derivative at the center is the identity. -/
theorem preserves_planes_at_normal_center {Γ Λ : Symbols E} {p : E}
    (q : PartialHomeomorph E E) (hq₀ : 0 ∈ q.source) (hqp : q 0 = p)
    (hq : ∀ x ∈ q.source, ContDiffAt ℝ 4 q x)
    (hi : ∀ y ∈ q.target, ContDiffAt ℝ 4 q.symm y)
    (hI : HasFDerivAt q (ContinuousLinearMap.id ℝ E) 0)
    (hΓ : DifferentiableAt ℝ Γ p) (hΛ : DifferentiableAt ℝ Λ 0)
    (hconn : ∀ x ∈ q.source, ∀ a b, Λ x a b = fderiv ℝ q.symm (q x)
      (fderiv ℝ (fderiv ℝ q) x a b + Γ (q x) (fderiv ℝ q x a) (fderiv ℝ q x b))) :
    PreservesPlanes Λ 0 → PreservesPlanes Γ p := by
  have haff : ∀ᶠ x in 𝓝 (0:E), ConnectionLaw Γ Λ q x := by
    filter_upwards [q.open_source.mem_nhds hq₀] with x hx
    exact connection_law_of_pullback q hx ((hq x hx).differentiableAt (by decide))
      ((hi _ (q.map_source hx)).differentiableAt (by decide)) (hconn x hx)
  have hn (a b c : E) : riemann Γ p a b c = riemann Λ 0 a b c := by
    have hdΓ : DifferentiableAt ℝ Γ (q 0) := hqp.symm ▸ hΓ
    simpa only [hqp,hI.fderiv,ContinuousLinearMap.id_apply] using
      CubicHullCurvatureOverlap.riemann_coordinate_change ((hq 0 hq₀).of_le (by decide))
        hΛ hdΓ haff a b c
  intro hp a b
  rw [hn]
  exact hp a b

/-- Local compactness of the ordinary hulls of all anchored triples in an
original chart forces the projective Weyl tensor of that chart to vanish. -/
theorem weyl_zero_of_locally_compact_hulls {Γ : Symbols E} {p : E}
    (g : ShortExponential (christoffelAcceleration Γ) p)
    (hd : 2 < Module.finrank ℝ E)
    (hΓ : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ Γ x)
    (hs : ∀ᶠ x in 𝓝 p, ∀ a b, Γ x a b = Γ x b a)
    (hcompact : ∀ᶠ ab : E × E in 𝓝 (p,p),
      IsCompact (shortHull g ({p,ab.1,ab.2} : Set E))) :
    weyl (curvature Γ p) = 0 := by
  obtain ⟨_,q,Λ,hq₀,hqp,_,hq,hi,hI,hconn,hΛ,hzero,hsym,hrad⟩ :=
    CurvedNormalChart.exists_normal_affine_coordinates hΓ hs
  obtain ⟨g₀⟩ := exists_christoffel_shortExponential (hΛ.of_le (by decide))
  have hΓ₁ : ContDiffAt ℝ 1 Γ p := hΓ.self_of_nhds.of_le (by simp)
  have haff : ∀ᶠ x in 𝓝 (0:E), ConnectionLaw Γ Λ q x := by
    filter_upwards [q.open_source.mem_nhds hq₀] with x hx
    exact connection_law_of_pullback q hx ((hq x hx).differentiableAt (by decide))
      ((hi _ (q.map_source hx)).differentiableAt (by decide)) (hconn x hx)
  have hnear := eventually_segment_coordinate_change g₀ g hqp
    ((hq 0 hq₀).of_le (by decide)) (hqp.symm ▸ hΓ₁) haff
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp hnear
  let N := A ∩ B ∩ q.source
  have hN : N ∈ 𝓝 (0:E) := inter_mem (inter_mem hA hB) (q.open_source.mem_nhds hq₀)
  have hnormal : ∀ a b : E, ∀ᶠ r : ℝ in 𝓝[>] 0,
      IsCompact (shortHull g₀ (radialGenerators r a b)) := by
    intro a b
    have hc (v : E) : ContinuousAt (fun r : ℝ => q (r • v)) 0 := by
      have hv : ContinuousAt (fun r : ℝ => r • v) 0 := by fun_prop
      have hqv : ContinuousAt (q : E → E) ((fun r : ℝ => r • v) 0) := by
        simpa using hI.continuousAt
      exact hqv.comp (f := fun r : ℝ => r • v) hv
    have hc₁ := hc a
    have hc₂ := hc b
    have ht : Tendsto (fun r : ℝ => (q (r • a),q (r • b))) (𝓝 0) (𝓝 (p,p)) := by
      simpa [hqp] using (hc₁.prodMk hc₂).tendsto
    filter_upwards [(ht.eventually hcompact).filter_mono nhdsWithin_le_nhds,
      eventually_radial_affine_hulls g₀ g₀ (hΛ.of_le (by decide)) a b hN] with r hc hr
    let G := radialGenerators r a b
    let H := shortHull g₀ G
    obtain ⟨hDN,_,hGD,htrap,_⟩ := hr
    have hclosed := compact_closed_shortHull (ContinuousLinearEquiv.refl ℝ E) g₀ hGD
      (fun ab ha hb => ⟨(htrap ab ha hb).1,fun t ht => ((htrap ab ha hb).2.2 t ht).1⟩)
    have hHN : H ⊆ N := subset_closure.trans (hclosed.1.trans hDN)
    have himage : q '' H = shortHull g ({p,q (r • a),q (r • b)} : Set E) := by
      have he := shortHull_image_of_segment_map (q : E → E) g₀ g G (by
        intro x hx y hy
        have hh := hAB (show (x,y) ∈ A ×ˢ B from ⟨(hHN hx).1.1,(hHN hy).1.2⟩)
        exact ⟨hh.1,hh.2.1,fun t ht => (hh.2.2 ht).symm⟩)
      simpa only [G,H,radialGenerators,Set.image_insert_eq,Set.image_singleton,hqp] using he
    have hT : q '' H ⊆ q.target := by
      rintro y ⟨x,hx,rfl⟩
      exact q.map_source (hHN hx).2
    have hc' : IsCompact (q '' H) := himage.symm ▸ hc
    have hback := hc'.image_of_continuousOn (q.continuousOn_symm.mono hT)
    rw [Set.image_image,Set.image_congr (fun x hx => q.left_inv (hHN hx).2)] at hback
    simpa using hback
  have hp := preserves_planes_of_normal_compact_hulls g₀ hΛ hzero hsym hrad hnormal
  have hΓp := hΓ₁.differentiableAt (by decide)
  apply (weyl_zero_iff_preserves_planes hd hΓp hs).2
  exact preserves_planes_at_normal_center q hq₀ hqp hq hi hI hΓp
    (hΛ.differentiableAt (by decide)) hconn hp

omit [FiniteDimensional ℝ E] [ProperSpace E] [CompleteSpace E] in
/-- A straight-path chart carries the Euclidean hull onto the short-chord hull. -/
theorem shortHull_eq_image_convexHull {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {A : F × F → F} {p : F}
    (g : ShortExponential A p) {f : E → F} {V G : Set E}
    (hV : Convex ℝ V) (hG : G ⊆ V)
    (htrace : ∀ x ∈ V, ∀ y ∈ V, (f x,f y) ∈ g.segmentDomain ∧
      g.segment (f x,f y) '' Icc (0:ℝ) 1 = f '' segment ℝ x y) :
    shortHull g (f '' G) = f '' convexHull ℝ G := by
  classical
  let C := convexHull ℝ G
  let H := shortHull g (f '' G)
  have hC : C ⊆ V := convexHull_min hG hV
  change H = f '' C
  apply Subset.antisymm
  · apply HullStageDescent.hull_minimal _ _ (image_mono (subset_convexHull ℝ G))
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ t
    obtain ⟨hdom,ht⟩ := htrace x (hC hx) y (hC hy)
    have hm := mem_image_of_mem (g.segment (f x,f y)) t.2
    rw [ht] at hm
    simpa only [if_pos hdom] using image_mono ((convex_convexHull ℝ G).segment_subset hx hy) hm
  · have hv : Convex ℝ (V ∩ f ⁻¹' H) := by
      apply convex_iff_segment_subset.mpr
      intro x hx y hy z hz
      refine ⟨hV.segment_subset hx.1 hy.1 hz,?_⟩
      obtain ⟨hdom,ht⟩ := htrace x hx.1 y hy.1
      have hm := mem_image_of_mem f hz
      rw [← ht] at hm
      obtain ⟨t,ht,hz'⟩ := hm
      change f z ∈ H
      rw [← hz']
      exact shortHull_segmentClosed g _ (f x,f y) hdom hx.2 hy.2 t ht
    have hg : G ⊆ V ∩ f ⁻¹' H := fun x hx =>
      ⟨hG hx,subset_shortHull g _ (mem_image_of_mem f hx)⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (convexHull_min hg hv hx).2

omit [FiniteDimensional ℝ E] [ProperSpace E] [CompleteSpace E] in
/-- In a chart identifying the short chord traces with straight segments,
ordinary hulls of finite sets are compact images of their Euclidean hulls. -/
theorem compact_hull_in_straight_chart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {A : F × F → F} {p : F}
    (g : ShortExponential A p) {f : E → F} {V G : Set E}
    (hV : Convex ℝ V) (hG : G ⊆ V) (hfin : G.Finite) (hf : ContinuousOn f V)
    (htrace : ∀ x ∈ V, ∀ y ∈ V, (f x,f y) ∈ g.segmentDomain ∧
      g.segment (f x,f y) '' Icc (0:ℝ) 1 = f '' segment ℝ x y) :
    IsCompact (shortHull g (f '' G)) := by
  rw [shortHull_eq_image_convexHull g hV hG htrace]
  exact hfin.isCompact_convexHull.image_of_continuousOn (hf.mono (convexHull_min hG hV))

end
end KKM.AffineProjectiveRigidity

#print axioms KKM.CubicHullCurvatureOverlap.riemann_coordinate_change
#print axioms KKM.AffineCoordinateChange.eventually_segment_coordinate_change
#print axioms KKM.AffineProjectiveRigidity.weyl_zero_iff_preserves_planes
#print axioms KKM.AffineProjectiveRigidity.weyl_zero_of_locally_compact_hulls

#print axioms KKM.AffineProjectiveRigidity.compact_hull_in_straight_chart
