import EinsteinPolarPointwise
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.Tuple.Basic

open Set Filter
open scoped Topology ContDiff InnerProductSpace BigOperators

namespace KKM.SmoothMetricFrames

open GaussLemma

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A smooth metric has a smoothly varying orthonormal frame extending
any specified orthonormal frame at the marked point. The construction
preserves the frame at the center. -/
theorem exists_smooth_frame (m : MetricConnection E) (p : E)
    (hd : m.domain ∈ 𝓝 p) (hg : ContDiffAt ℝ ∞ m.g p)
    (h0 : ∀ u v, m.g p u v = ⟪u,v⟫_ℝ)
    (n : ℕ) (b : Fin n → E)
    (hb : ∀ i j, ⟪b i,b j⟫_ℝ = if i = j then 1 else 0) :
    ∃ f : E → Fin n → E, (∀ i, f p i = b i) ∧
      (∀ i, ContDiffAt ℝ ∞ (fun x => f x i) p) ∧
      ∀ᶠ x in 𝓝 p, ∀ i j, m.g x (f x i) (f x j) = if i = j then 1 else 0 := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _ i => Fin.elim0 i,fun i => i.elim0,fun i => i.elim0,?_⟩
    exact Filter.Eventually.of_forall fun _ i => i.elim0
  | succ n ih =>
    let c : Fin n → E := fun i => b i.castSucc
    let w := b (Fin.last n)
    obtain ⟨f,hcenter,hf,hortho⟩ := ih c (fun i j => by simpa [c] using hb i.castSucc j.castSucc)
    let a (x : E) := w - ∑ i : Fin n, m.g x (f x i) w • f x i
    have ha₀ : a p = w := by
      have h (i : Fin n) : m.g p (f p i) w = 0 := by
        rw [h0,hcenter]
        exact (hb i.castSucc (Fin.last n)).trans (if_neg (Fin.castSucc_ne_last i))
      simp [a,h]
    have hpair₀ : m.g p (a p) (a p) = 1 := by rw [ha₀,h0]; simp [w,hb]
    have ha : ContDiffAt ℝ ∞ a p := by
      apply contDiffAt_const.sub
      exact ContDiffAt.sum fun i _ => ((hg.clm_apply (hf i)).clm_apply contDiffAt_const).smul (hf i)
    let q (x : E) := m.g x (a x) (a x)
    have hq : ContDiffAt ℝ ∞ q p := (hg.clm_apply ha).clm_apply ha
    have hq₀ : q p = 1 := hpair₀
    have hqpos : ∀ᶠ x in 𝓝 p, 0 < q x :=
      hq.continuousAt.eventually (Ioi_mem_nhds (by rw [hq₀]; norm_num))
    let z (x : E) := (Real.sqrt (q x))⁻¹ • a x
    have hz₀ : z p = w := by simp [z,hq₀,ha₀]
    have hz : ContDiffAt ℝ ∞ z p :=
      ((hq.sqrt (by rw [hq₀]; norm_num)).inv (by rw [hq₀,Real.sqrt_one]; norm_num)).smul ha
    let out (x : E) := Fin.snoc (α := fun _ => E) (f x) (z x)
    refine ⟨out,?_,?_,?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => simpa [out] using hz₀
      | cast i => simpa [out,c] using hcenter i
    · intro i
      cases i using Fin.lastCases with
      | last => simpa [out] using hz
      | cast i => simpa [out] using hf i
    · filter_upwards [hortho,hqpos,hd] with x horth hq' hdom
      have horth' (i : Fin n) : m.g x (f x i) (a x) = 0 := by
        have hsum :
            (∑ j : Fin n, m.g x (f x j) w * m.g x (f x i) (f x j)) =
              m.g x (f x i) w := by
          simp [horth]
        simp only [a, map_sub,map_sum,map_smul,smul_eq_mul,hsum,sub_self]
      have hcross (i : Fin n) : m.g x (f x i) (z x) = 0 := by
        simp [z,horth' i]
      have hnorm : m.g x (z x) (z x) = 1 := by
        simp only [z,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
        change (Real.sqrt (q x))⁻¹ * ((Real.sqrt (q x))⁻¹ * q x) = 1
        rw [← Real.sq_sqrt hq'.le,pow_two]
        field_simp [(Real.sqrt_pos.mpr hq').ne']
      intro i j
      cases i using Fin.lastCases with
      | last =>
        cases j using Fin.lastCases with
        | last => simpa [out] using hnorm
        | cast j =>
          simp only [out,Fin.snoc_last,Fin.snoc_castSucc,if_neg (Ne.symm (Fin.castSucc_ne_last j))]
          exact (m.symmetric x hdom _ _).trans (hcross j)
      | cast i =>
        cases j using Fin.lastCases with
        | last => simpa [out,Fin.castSucc_ne_last] using hcross i
        | cast j => simpa [out] using horth i j

open EinsteinWeylFrameDerivative EinsteinRepeatedJacobi CoordinateCurvature
open AffineProjectiveRigidity (curvature ricci)

variable [FiniteDimensional ℝ E]


omit [FiniteDimensional ℝ E] in
theorem exists_metric_basis (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hd : Module.finrank ℝ E = 4) {e : I4 → E}
    (hortho : ∀ i j, g (e i) (e j) = if i = j then 1 else 0) :
    ∃ B : Basis I4 ℝ E, (∀ i, B i = e i) ∧
      ∀ v i, B.repr v i = g (e i) v := by
  classical
  have hind : LinearIndependent ℝ e := by
    rw [linearIndependent_iff_injective_fintypeLinearCombination]
    intro u v heq
    ext j
    have h := congrArg (fun w => g (e j) w) heq
    simp [Fintype.linearCombination_apply,map_sum,map_smul,hortho,smul_eq_mul] at h
    exact h
  let B := basisOfLinearIndependentOfCardEqFinrank hind (by simpa [I4] using hd.symm)
  have hB (i : I4) : B i = e i := coe_basisOfLinearIndependentOfCardEqFinrank hind _ ▸ rfl
  have hcoeff (v : E) (i : I4) : B.repr v i = g (e i) v := by
    have h := congrArg (fun w => g (e i) w) (Basis.sum_repr B v)
    simpa [hB,map_sum,map_smul,hortho,smul_eq_mul] using h
  exact ⟨B,hB,hcoeff⟩

omit [FiniteDimensional ℝ E] in
/-- An orthonormal four-frame for the metric satisfies the full collected
Einstein frame data when the Ricci tensor equals κ times the metric. -/
theorem einstein_frame_of_pairings (m : MetricConnection E) (hd : Module.finrank ℝ E = 4)
    {p : E} {κ : ℝ} {e : I4 → E} (hdom : m.domain ∈ 𝓝 p) (hg : ContDiffAt ℝ 2 m.g p)
    (hΓ : DifferentiableAt ℝ m.Γ p) (hpos : ∀ v ≠ 0, 0 < m.g p v v)
    (hortho : ∀ i j, m.g p (e i) (e j) = if i = j then 1 else 0)
    (he : ∀ u v, ricci (curvature m.Γ p) u v = κ * m.g p u v) : EinsteinFrameAt m κ p e := by
  classical
  have hp := mem_of_mem_nhds hdom
  obtain ⟨B,hB,hcoeff⟩ := exists_metric_basis (m.g p) hd hortho
  have hexpand (v : E) : ∑ i, m.g p (e i) v • e i = v := by
    simpa only [hcoeff,hB] using Basis.sum_repr B v
  refine ⟨hdom,hg,hΓ,⟨fun i => by simp [hortho],hexpand⟩,hortho,?_⟩
  ext v
  let d := WeylJacobiCompression.ricci m.Γ p e v - κ • v
  have hzero (u : E) : m.g p u d = 0 := by
    have htrace : ricci (curvature m.Γ p) u v =
        ∑ j, m.g p (e j) (riemann m.Γ p (e j) u v) := by
      rw [ricci, LinearMap.trace_eq_matrix_trace ℝ B]
      unfold Matrix.trace
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
      change B.repr (riemann m.Γ p (B j) u v) j = _
      rw [hB,hcoeff]
    have hsum : m.g p u (WeylJacobiCompression.ricci m.Γ p e v) =
        ∑ j, m.g p (e j) (riemann m.Γ p (e j) u v) := by
      simp only [WeylJacobiCompression.ricci, ContinuousLinearMap.sum_apply,map_sum]
      apply Finset.sum_congr rfl
      intro j _
      change m.g p u (riemann m.Γ p v (e j) (e j)) = _
      rw [← riemann_jacobi_self_adjoint m hdom hg hΓ (e j) u v]
      have hskew := riemann_metric_skew m hdom hg hΓ (e j) u v (e j)
      rw [riemann_swap m.Γ p (e j) u (e j),map_neg] at hskew
      linarith only [hskew,m.symmetric p hp (riemann m.Γ p (e j) u v) (e j),
        m.symmetric p hp (riemann m.Γ p u (e j) (e j)) v]
    simp only [d,map_sub,map_smul,smul_eq_mul,hsum,←htrace,he,sub_self]
  apply sub_eq_zero.mp
  exact Classical.not_not.mp (fun hd => (ne_of_gt (hpos _ hd)) (hzero d))

/-- The smooth Einstein equation and positive metric supply a smooth frame
on a neighborhood in normalized coordinates. No frame is needed as input. -/
theorem exists_smooth_einstein_frame (m : MetricConnection E)
    (hdim : Module.finrank ℝ E = 4) (p : E) (κ : ℝ)
    (hdom : IsOpen m.domain) (hp : p ∈ m.domain)
    (hg : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ m.g x)
    (hΓ : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ m.Γ x)
    (hpos : ∀ x ∈ m.domain, ∀ v ≠ 0, 0 < m.g x v v)
    (h0 : ∀ u v, m.g p u v = ⟪u,v⟫_ℝ)
    (he : ∀ᶠ x in 𝓝 p, ∀ u v, ricci (curvature m.Γ x) u v = κ * m.g x u v) :
    ∃ f : E → I4 → E, (∀ i, ContDiffAt ℝ ∞ (fun x => f x i) p) ∧
      ∀ᶠ x in 𝓝 p, EinsteinFrameAt m κ x (f x) := by
  let b := (stdOrthonormalBasis ℝ E).reindex (finCongr hdim)
  obtain ⟨f,_,hf,ho⟩ := exists_smooth_frame m p (hdom.mem_nhds hp) hg.self_of_nhds h0
    4 b (orthonormal_iff_ite.mp b.orthonormal)
  refine ⟨f,hf,?_⟩
  have hm : ∀ᶠ x in 𝓝 p, x ∈ m.domain := hdom.mem_nhds hp
  filter_upwards [hm,hg,hΓ,he,ho] with x hx hg' hΓ' he' ho'
  exact einstein_frame_of_pairings m hdim (hdom.mem_nhds hx)
    (hg'.of_le (WithTop.coe_le_coe.mpr le_top)) hΓ' (hpos x hx) ho' he'

#print axioms exists_smooth_frame
#print axioms einstein_frame_of_pairings
#print axioms exists_smooth_einstein_frame

end KKM.SmoothMetricFrames
