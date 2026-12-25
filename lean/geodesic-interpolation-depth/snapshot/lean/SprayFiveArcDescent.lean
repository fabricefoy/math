import HullStageDescent
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic

/-! The scalar contact equation, uniqueness on a root interval, and the
finite-stage and fiber arguments used in the three-dimensional spray theorem. -/

namespace KKM.SprayFiveArcDescent

open Set
open scoped unitInterval Topology
open KKM.HullStageDescent

section Contact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def contactResidual (P : E → ℝ) (U V : E) : ℝ :=
  fderiv ℝ P U V - fderiv ℝ P V U

theorem contactResidual_swap (P : E → ℝ) (U V : E) :
    contactResidual P V U = -contactResidual P U V := by
  unfold contactResidual
  ring

private theorem fderiv_smul_of_homogeneous {P : E → ℝ}
    (hP : ∀ (c : ℝ) (v : E), P (c • v) = c^2 * P v)
    {c : ℝ} (hc : c ≠ 0) {v : E} (hd : DifferentiableAt ℝ P v) :
    fderiv ℝ P (c • v) = c • fderiv ℝ P v := by
  let A : E →L[ℝ] E := c⁻¹ • ContinuousLinearMap.id ℝ E
  have hv : A (c • v) = v := by simp [A, smul_smul, hc]
  have he (y : E) : P y = c^2 • P (A y) := by
    change P y = c^2 * P (c⁻¹ • y)
    rw [← hP, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have h₁ : HasFDerivAt P (fderiv ℝ P v) (A (c • v)) := by
    rw [hv]
    exact hd.hasFDerivAt
  have h₂ := (h₁.comp (c • v) A.hasFDerivAt).const_smul (c^2)
  have h₃ : HasFDerivAt P ((c^2) • (fderiv ℝ P v).comp A) (c • v) := by
    convert h₂ using 1
    exact funext he
  rw [h₃.fderiv]
  ext y
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, A,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  field_simp [hc]
  ring

theorem contactResidual_rescale {P : E → ℝ}
    (hP : ∀ (c : ℝ) (v : E), P (c • v) = c^2 * P v)
    {U V : E} (hU : DifferentiableAt ℝ P U) (hV : DifferentiableAt ℝ P V)
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    contactResidual P (a • U) (b • V) = a*b*contactResidual P U V := by
  simp [contactResidual, fderiv_smul_of_homogeneous hP ha hU,
    fderiv_smul_of_homogeneous hP hb hV, map_smul, smul_eq_mul]
  ring

/-- Swapping the base and apex directions at the moving foot preserves the
zero, including when the vertex logarithms have different affine speeds. -/
theorem contactResidual_zero_at_reversed_foot {P : E → ℝ}
    (hP : ∀ (c : ℝ) (v : E), P (c • v) = c^2 * P v)
    {U V : E} (hU : DifferentiableAt ℝ P U) (hV : DifferentiableAt ℝ P V)
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (h : contactResidual P U V = 0) :
    contactResidual P (a • V) (b • U) = 0 := by
  rw [contactResidual_rescale hP hV hU ha hb, contactResidual_swap, h, neg_zero, mul_zero]

/-- The signed test in the affine family U - lV supplies the full quadratic
majorant in the basis (U,V). -/
theorem signed_test_on_span {P : E → ℝ} {U V : E} {d : ℝ}
    (hP : ∀ (c : ℝ) (v : E), P (c • v) = c^2 * P v)
    (h : ∀ l : ℝ, P (U - l • V) ≤ P U - l*d + l^2*P V)
    (a b : ℝ) :
    P (a • U + b • V) ≤ a^2*P U + a*b*d + b^2*P V := by
  by_cases ha : a = 0
  · simp [ha, hP]
  have he : a • U + b • V = a • (U - (-b/a) • V) := by
    rw [smul_sub, smul_smul, div_eq_mul_inv]
    have hcoeff : a * (-b * a⁻¹) = -b := by
      field_simp
      ring
    rw [hcoeff, neg_smul, sub_neg_eq_add]
  rw [he, hP]
  have hh := mul_le_mul_of_nonneg_left (h (-b/a)) (sq_nonneg a)
  convert hh using 1
  field_simp [ha]
  ring

/-- Subtract the logarithm to the known crossing before dividing by the
signed displacement on the second arc. The error remains bounded from either side. -/
theorem centered_join_direction {f f' : ℝ → E} {v : E} {s ε : ℝ} (hs : s ≠ 0)
    (hd : ∀ t ∈ uIcc 0 s, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ uIcc 0 s, ‖f' t - v‖ ≤ ε) :
    ‖s⁻¹ • (f s - f 0) - v‖ ≤ ε := by
  let g (t : ℝ) := f t - t • v
  have hg (t : ℝ) (ht : t ∈ uIcc 0 s) :
      HasDerivWithinAt g (f' t - v) (uIcc 0 s) t := by
    have h := ((hd t ht).sub ((hasDerivAt_id t).smul_const v))
    simpa [g] using h.hasDerivWithinAt (s := uIcc 0 s)
  have h := (convex_uIcc (𝕜 := ℝ) 0 s).norm_image_sub_le_of_norm_hasDerivWithin_le
    hg hb (left_mem_uIcc) (right_mem_uIcc)
  change ‖(f s - s • v) - (f 0 - (0 : ℝ) • v)‖ ≤ ε * ‖s - 0‖ at h
  have he : (f s - s • v) - (f 0 - (0 : ℝ) • v) =
      s • (s⁻¹ • (f s - f 0) - v) := by
    simp [smul_sub, smul_smul, hs]
    abel
  simp only [he, norm_smul, sub_zero, Real.norm_eq_abs] at h
  exact le_of_mul_le_mul_left (by simpa [mul_comm] using h : |s| * ‖_‖ ≤ |s| * ε)
    (abs_pos.mpr hs)

end Contact

/-- Two zeros in a closed interval would force a stationary point between them.
This certifies uniqueness both for the initial and for the reversed foot equation. -/
theorem unique_zero_on_interval {f f' : ℝ → ℝ} {a b s t : ℝ}
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hne : ∀ x ∈ Ioo a b, f' x ≠ 0)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hfs : f s = 0) (hft : f t = 0) : s = t := by
  have hnolt (u v : ℝ) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
      (he : f u = f v) (hlt : u < v) : False := by
    have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
    have hsub' : Ioo u v ⊆ Ioo a b := Ioo_subset_Ioo hu.1 hv.2
    obtain ⟨c, hc', hf⟩ := exists_hasDerivAt_eq_zero hlt (hc.mono hsub) he
      (fun x hx => hd x (hsub' hx))
    exact hne c (hsub' hc') hf
  rcases lt_trichotomy s t with h | h | h
  · exact (hnolt s t hs ht (hfs.trans hft.symm) h).elim
  · exact h
  · exact (hnolt t s ht hs (hft.trans hfs.symm) h).elim

/-- A strict bracket and a nonvanishing derivative select one interior foot. -/
theorem exists_unique_bracketed_foot {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hne : ∀ x ∈ Ioo a b, f' x ≠ 0)
    (ha : f a < 0) (hb : 0 < f b) :
    ∃! t, t ∈ Ioo a b ∧ f t = 0 := by
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc hab.le hc
    (show 0 ∈ Icc (f a) (f b) from ⟨ha.le, hb.le⟩)
  have ht' : t ∈ Ioo a b := by
    constructor
    · exact lt_of_le_of_ne ht.1 (fun he => ha.ne (he ▸ hzero))
    · exact lt_of_le_of_ne ht.2 (fun he => hb.ne' (he ▸ hzero))
  refine ⟨t, ⟨ht', hzero⟩, fun s hs => ?_⟩
  exact unique_zero_on_interval hc hd hne ⟨hs.1.1.le, hs.1.2.le⟩ ht hs.2 hzero

/-- A nonhorizontal pencil direction meets the flat base in a unique interior foot
as soon as the triangle height obeys the stated thinness bound. -/
theorem unique_flat_foot {b u v : ℝ} (hv : v ≠ 0) (hthin : |b*u/v| < 1/2) :
    ∃! x : ℝ, x ∈ Ioo 0 1 ∧ (x - 1/2)*v + b*u = 0 := by
  let x : ℝ := 1/2-b*u/v
  have hx : x ∈ Ioo 0 1 := by
    have hh := abs_lt.mp hthin
    dsimp [x]
    exact ⟨by linarith [hh.2],by linarith [hh.1]⟩
  have hzero : (x-1/2)*v+b*u = 0 := by
    dsimp [x]
    field_simp [hv]
    ring
  refine ⟨x,⟨hx,hzero⟩,fun y hy => ?_⟩
  have hY : (y-1/2)*v+b*u = 0 := hy.2
  have he : (y-x)*v = 0 := by
    calc
      (y-x)*v = ((y-1/2)*v+b*u)-((x-1/2)*v+b*u) := by ring
      _ = 0 := by rw [hY,hzero,sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hv)

/-- With the fan based on the segment from (0,0) to (1,0), its affine limiting
Jacobian is nonsingular at every pair of interior interpolation fractions. -/
theorem flat_fan_parameters {b x y : ℝ} (hb : 0 < b)
    (hy₀ : 0 < y) (hy₁ : y < b) (hx₀ : y/(2*b) < x) (hx₁ : x < 1-y/(2*b)) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∃ l ∈ Ioo (0 : ℝ) 1,
      (1-l)*t+l/2 = x ∧ l*b = y ∧ (1-l)*b ≠ 0 := by
  let l := y/b
  have hl : l ∈ Ioo (0 : ℝ) 1 := by
    exact ⟨div_pos hy₀ hb, (div_lt_one hb).mpr hy₁⟩
  have hden := sub_pos.mpr hl.2
  let t := (x-l/2)/(1-l)
  have hhalf : l/2 = y/(2*b) := by simp [l, div_div, mul_comm]
  have ht : t ∈ Ioo (0 : ℝ) 1 := by
    change 0 < (x-l/2)/(1-l) ∧ (x-l/2)/(1-l) < 1
    refine ⟨div_pos (by linarith [hx₀,hhalf]) hden,(div_lt_one hden).mpr ?_⟩
    linarith [hx₁,hhalf]
  refine ⟨t,ht,l,hl,?_,?_,mul_ne_zero hden.ne' hb.ne'⟩
  · dsimp [t]
    field_simp [hden.ne']
    ring
  · exact div_mul_cancel₀ y hb.ne'

section Stages

variable {X : Type*} {interp : X → X → I → X} {generators K S : Set X}

/-- If supports pull back to the parents and every tested join of listed parents
is retained, the finite-stage argument needs no boundary regularity. -/
theorem supported_hull_subset
    (hz : ∀ a b, interp a b 0 = a) (ho : ∀ a b, interp a b 1 = b)
    (hgen : generators ∩ S ⊆ K)
    (hparents : ∀ a b (t : I), 0 < (t : ℝ) → (t : ℝ) < 1 →
      interp a b t ∈ S → a ∈ S ∧ b ∈ S)
    (hjoins : ∀ a ∈ K, ∀ b ∈ K, ∀ t : I, interp a b t ∈ S → interp a b t ∈ K) :
    hull interp generators ∩ S ⊆ K := by
  have hstage (n : ℕ) : stage interp generators n ∩ S ⊆ K := by
    induction n with
    | zero => exact hgen
    | succ n ih =>
      intro x hx
      by_cases hp : x ∈ stage interp generators n
      · exact ih ⟨hp,hx.2⟩
      · obtain ⟨a,ha,b,hb,t,ht₀,ht₁,rfl⟩ :=
          openChord_of_mem_succ interp generators hz ho hx.1 hp
        obtain ⟨hs₁,hs₂⟩ := hparents a b t ht₀ ht₁ hx.2
        exact hjoins a (ih ⟨ha,hs₁⟩) b (ih ⟨hb,hs₂⟩) t hx.2
  rintro x ⟨hx,hs⟩
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  exact hstage n ⟨hn,hs⟩

end Stages

/-- Any nonempty open box contains a point outside a finite family of affine lines. -/
theorem box_avoids_finite_lines {ι : Type*} [Finite ι] (a b c : ι → ℝ)
    (hn : ∀ i, a i ≠ 0 ∨ b i ≠ 0) {x₀ x₁ y₀ y₁ : ℝ}
    (hx : x₀ < x₁) (hy : y₀ < y₁) :
    ∃ x ∈ Ioo x₀ x₁, ∃ y ∈ Ioo y₀ y₁, ∀ i, a i*x+b i*y ≠ c i := by
  obtain ⟨x,hx'⟩ := ((Ioo_infinite hx).diff (finite_range (fun i => c i / a i))).nonempty
  obtain ⟨y,hy'⟩ := ((Ioo_infinite hy).diff
    (finite_range (fun i => (c i-a i*x)/b i))).nonempty
  refine ⟨x,hx'.1,y,hy'.1,fun i hi => ?_⟩
  by_cases hbi : b i = 0
  · have hai := (hn i).resolve_right (fun h => h hbi)
    apply hx'.2
    refine ⟨i, (div_eq_iff hai).mpr ?_⟩
    rw [hbi, zero_mul, add_zero] at hi
    linarith
  · apply hy'.2
    refine ⟨i, (div_eq_iff hbi).mpr ?_⟩
    linarith

section Fiber

variable {L : Type*} [TopologicalSpace L] [T2Space L]

/-- The top of a nonempty compact vertical fiber is an ambient boundary point. -/
theorem exists_frontier_at_projection {Q : Set (L × ℝ)} (hQ : IsCompact Q)
    {z : L} (hz : z ∈ Prod.fst '' Q) :
    ∃ q ∈ frontier Q, q.1 = z := by
  let T := Q ∩ Prod.fst ⁻¹' ({z} : Set L)
  have hT : IsCompact T := hQ.inter_right (isClosed_singleton.preimage continuous_fst)
  have hnon : T.Nonempty := by
    obtain ⟨q,hq,rfl⟩ := hz
    exact ⟨q,hq,rfl⟩
  obtain ⟨q,hq,hmax⟩ := hT.exists_isMaxOn hnon continuous_snd.continuousOn
  have hproj : q.1 = z := hq.2
  refine ⟨q,⟨subset_closure hq.1,?_⟩,hproj⟩
  intro hi
  have hc : Continuous (fun s : ℝ => (q.1,s)) := continuous_const.prodMk continuous_id
  have hm : (fun s : ℝ => (q.1,s)) ⁻¹' interior Q ∈ nhds q.2 :=
    hc.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hi)
  obtain ⟨v,hvg,hv⟩ := Filter.Eventually.exists_gt hm
  have hvQ : (q.1,v) ∈ Q := interior_subset hv
  have hle := hmax (show (q.1,v) ∈ T from ⟨hvQ,hproj⟩)
  exact (not_lt_of_ge hle) hvg

/-- A projected fiber avoiding the attained boundary arcs witnesses nonclosedness. -/
theorem not_isClosed_hull_of_missing_projection {H K : Set (L × ℝ)} {z : L}
    (hQ : IsCompact (closure H)) (hz : z ∈ Prod.fst '' closure H)
    (hK : H ∩ frontier (closure H) ⊆ K)
    (hmissing : z ∉ Prod.fst '' K) :
    ¬ IsClosed H := by
  obtain ⟨q,hq,hproj⟩ := exists_frontier_at_projection hQ hz
  intro h
  have hm : q ∈ H := by
    have hm := frontier_subset_closure hq
    simpa only [closure_closure, h.closure_eq] using hm
  exact hmissing ⟨q,hK ⟨hm,hq⟩,hproj⟩

/-- General five-arc assembly once the supported-join exclusions are available. -/
theorem not_isClosed_hull_of_supported_joins
    {interp : (L × ℝ) → (L × ℝ) → I → (L × ℝ)} {generators K S : Set (L × ℝ)}
    (hz : ∀ a b, interp a b 0 = a) (ho : ∀ a b, interp a b 1 = b)
    (hgen : generators ∩ S ⊆ K)
    (hparents : ∀ a b (t : I), 0 < (t : ℝ) → (t : ℝ) < 1 →
      interp a b t ∈ S → a ∈ S ∧ b ∈ S)
    (hjoins : ∀ a ∈ K, ∀ b ∈ K, ∀ t : I, interp a b t ∈ S → interp a b t ∈ K)
    (hQ : IsCompact (closure (hull interp generators)))
    (hsupport : frontier (closure (hull interp generators)) ⊆ S)
    {z : L} (hproject : z ∈ Prod.fst '' closure (hull interp generators))
    (hmissing : z ∉ Prod.fst '' K) :
    ¬ IsClosed (hull interp generators) := by
  apply not_isClosed_hull_of_missing_projection hQ hproject _ hmissing
  exact fun _ hx => supported_hull_subset hz ho hgen hparents hjoins ⟨hx.1,hsupport hx.2⟩

end Fiber

end KKM.SprayFiveArcDescent
