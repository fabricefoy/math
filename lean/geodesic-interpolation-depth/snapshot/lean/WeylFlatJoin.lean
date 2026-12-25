import ShortChordCones
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! The signed curvature condition at a join and its Weyl-flat specialization. -/

open Filter Set
open scoped Topology RealInnerProductSpace

namespace KKM.WeylFlatJoin

open ShortGeodesicChart CovariantJacobi ParallelJacobi ShortChordCones TangentChord
open AffineSubchord VariationalFlow

variable {E : Type*} [NormedAddCommGroup E]

section Normed

variable [NormedSpace ℝ E]

private theorem mem_tangentCone_of_right_derivative {Q : Set E} {f : ℝ → E} {v : E}
    (hd : HasDerivWithinAt f v (Ici 0) 0)
    (hf : ∀ᶠ s in 𝓝[>] (0 : ℝ), f s ∈ Q) : v ∈ tangentCone Q (f 0) := by
  let k := fun s : ℝ => f 0 + s • v
  let F := fun s : ℝ => if 0 ≤ s then f s else k s
  have hF₀ : F 0 = f 0 := by simp [F]
  have hr : HasDerivWithinAt F v (Ici 0) 0 :=
    hd.congr (fun s hs => if_pos hs) hF₀
  have hk : HasDerivAt k v 0 := by
    simpa only [k, one_smul, id_eq] using
      (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (f 0))
  have hl : HasDerivWithinAt F v (Iic 0) 0 := by
    apply hk.hasDerivWithinAt.congr _ (by simp [hF₀, k])
    intro s hs
    rcases (show s ≤ 0 from hs).lt_or_eq with hs' | rfl
    · exact if_neg (not_le.mpr hs')
    · simp [F, k]
  have hall := hr.union hl
  rw [union_comm, Iic_union_Ici] at hall
  refine subset_closure ⟨F, hF₀, hasDerivWithinAt_univ.mp hall, ?_⟩
  filter_upwards [hf, self_mem_nhdsWithin] with s hs hs'
  simpa only [F, if_pos (le_of_lt (show 0 < s from hs'))] using hs

/-- The backward velocity at an arrival endpoint belongs to the actual
cone at that endpoint. -/
theorem neg_terminal_velocity_mem {B : E × E → E} {p : E}
    (g : ShortExponential B p) {z : E × E} (hz : z ∈ g.source)
    {Q : Set E} (hQ : ∀ t ∈ Icc 0 (1 : ℝ), (g.path z t).1 ∈ Q) :
    -(g.path z 1).2 ∈ tangentCone Q (g.path z 1).1 := by
  let f := fun s : ℝ => (g.path z (1 - s)).1
  have h0 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have htime : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) :=
    fun _ hs => ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
  have hD : HasDerivAt (fun s : ℝ => 1 - s) (-1) 0 := by
    simpa only [id_eq, zero_sub] using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)
  have hpos : HasDerivWithinAt (fun t => (g.path z t).1) (g.path z 1).2 (Icc 0 1) 1 :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt 1 (g.follows z hz 1 h0)
  have hD' : HasDerivWithinAt f (-(g.path z 1).2) (Icc 0 1) 0 := by
    simpa only [f, Function.comp_apply, neg_one_smul]
      using hpos.scomp_of_eq 0 hD.hasDerivWithinAt htime (by norm_num : (1 : ℝ) = 1 - 0)
  have hf : ∀ᶠ s in 𝓝[>] (0 : ℝ), f s ∈ Q :=
    Filter.eventually_of_mem (Icc_mem_nhdsGT zero_lt_one) fun s hs => hQ _ (htime hs)
  simpa only [f, sub_zero] using
    mem_tangentCone_of_right_derivative (hD'.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)) hf

/-- Both velocities at an open chord point belong to the tangent cone. -/
theorem interior_velocity_lineality {B : E × E → E} {p : E}
    (g : ShortExponential B p) {z : E × E} (hz : z ∈ g.source)
    {Q : Set E} (hQ : ∀ t ∈ Icc 0 (1 : ℝ), (g.path z t).1 ∈ Q)
    {a : ℝ} (ha : a ∈ Ioo 0 1) :
    (g.path z a).2 ∈ lineality (tangentCone Q (g.path z a).1) := by
  have hpos := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt a
    (g.follows z hz a (Ioo_subset_Icc_self ha))
  have hd : HasDerivAt (fun t => (g.path z t).1) (g.path z a).2 a :=
    hpos.hasDerivAt (Icc_mem_nhds ha.1 ha.2)
  have harc (c : ℝ) : c • (g.path z a).2 ∈ tangentCone Q (g.path z a).1 := by
    have htime : HasDerivAt (fun s : ℝ => a + c * s) c 0 := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add a
    have he : a = a + c * 0 := by simp
    have hc := hd.scomp_of_eq 0 htime he
    have hn : ∀ᶠ s in 𝓝 (0 : ℝ), a + c * s ∈ Icc 0 1 := by
      have hlim := htime.continuousAt.tendsto
      rw [← he] at hlim
      exact hlim.eventually (Icc_mem_nhds ha.1 ha.2)
    refine subset_closure ⟨fun s => (g.path z (a + c * s)).1, by simp, hc, ?_⟩
    exact (hn.filter_mono nhdsWithin_le_nhds).mono fun s hs => hQ _ hs
  exact ⟨by simpa only [one_smul] using harc 1, by simpa only [neg_one_smul] using harc (-1)⟩

end Normed

section InnerProduct

variable [InnerProductSpace ℝ E]

/-- Reject the component in the direction of a unit vector. -/
def reject (T v : E) : E := v - ⟪T, v⟫ • T

/-- The two Weyl-flat compressions turn the vanishing incoming
pairing and the signed outgoing pairing into a squared transverse norm. -/
theorem collinear_of_weyl_flat_compression
    {Ric : E →L[ℝ] E} {ν U T Jin Jout : E} {n k₁ k₂ : ℝ}
    (hn : 2 < n) (hc : 0 < ⟪ν, Ric U⟫)
    (hU : ‖U‖ = 1) (hT : ‖T‖ = 1)
    (hνU : ⟪ν, U⟫ = 0) (hνT : ⟪ν, T⟫ = 0)
    (hJin : Jin = (n - 2)⁻¹ • reject U (Ric (reject U T)) + k₁ • reject U T)
    (hJout : Jout = (n - 2)⁻¹ • reject T (Ric (reject T (-U))) + k₂ • reject T (-U))
    (hzero : ⟪ν, Jin⟫ = 0) (hsigned : 0 ≤ ⟪ν, Jout⟫) : T = U ∨ T = -U := by
  have hUU : ⟪U, U⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hU]; norm_num
  have hTT : ⟪T, T⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hT]; norm_num
  let q := ⟪U, T⟫
  let c := ⟪ν, Ric U⟫
  have hn' : (n - 2)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hn.ne')
  have hreject (V X : E) (hνV : ⟪ν, V⟫ = 0) : ⟪ν, reject V X⟫ = ⟪ν, X⟫ := by
    simp only [reject, inner_sub_right, real_inner_smul_right, hνV, mul_zero, sub_zero]
  have hRicT : ⟪ν, Ric T⟫ = q * c := by
    rw [hJin, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hreject U _ hνU, hreject U T hνU, hνT, mul_zero, add_zero] at hzero
    have h := (mul_eq_zero.mp hzero).resolve_left hn'
    rw [reject, map_sub, map_smul, inner_sub_right, real_inner_smul_right] at h
    exact sub_eq_zero.mp h
  have hpair : ⟪ν, Jout⟫ = (n - 2)⁻¹ * (-c * (1 - q ^ 2)) := by
    rw [hJout, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hreject T _ hνT, hreject T (-U) hνT, inner_neg_right, hνU, neg_zero, mul_zero, add_zero]
    rw [reject, map_sub, map_smul, map_neg, inner_sub_right, real_inner_smul_right,
      inner_neg_right, inner_neg_right, hRicT, show ⟪T, U⟫ = q from real_inner_comm U T]
    change (n - 2)⁻¹ * (-c - -q * (q * c)) = _
    ring
  have hgap : ‖T - q • U‖ ^ 2 = 1 - q ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hUU, hTT]
    rw [show ⟪T, U⟫ = q from real_inner_comm U T]
    dsimp [q]
    ring
  have hcoeff : 0 < (n - 2)⁻¹ * c := mul_pos (inv_pos.mpr (sub_pos.mpr hn)) hc
  have hnonpos : ¬ 0 < ‖T - q • U‖ ^ 2 := by
    intro hp
    rw [hpair, ← hgap, show (n - 2)⁻¹ * (-c * ‖T - q • U‖ ^ 2) =
      -((n - 2)⁻¹ * c * ‖T - q • U‖ ^ 2) by ring] at hsigned
    exact (not_lt_of_ge hsigned) (neg_neg_of_pos (mul_pos hcoeff hp))
  have hz : ‖T - q • U‖ ^ 2 = 0 := le_antisymm (le_of_not_gt hnonpos) (sq_nonneg _)
  have heq : T = q • U := sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero hz))
  have hq : q ^ 2 = 1 := by linarith [hgap]
  rcases (sq_eq_sq_iff_eq_or_eq_neg).mp (hq.trans (one_pow 2).symm) with he | he
  · exact Or.inl (by simpa only [he, one_smul] using heq)
  · exact Or.inr (by simpa only [he, neg_one_smul] using heq)

end InnerProduct

section Normed

variable [NormedSpace ℝ E]

/-- Matching the terminal and interior tangent lines makes the two
backward phase paths coincide after affine reparametrization. -/
private theorem backward_overlap {F : E × E → ℝ → E × E} {γ σ : ℝ → E × E}
    (hγ : ∀ x ∈ Icc 0 (1 : ℝ), ∀ y ∈ Icc 0 (1 : ℝ),
      EqOn (F (affinePhase γ x y 0)) (affinePhase γ x y) (Icc 0 1))
    (hσ : ∀ x ∈ Icc 0 (1 : ℝ), ∀ y ∈ Icc 0 (1 : ℝ),
      EqOn (F (affinePhase σ x y 0)) (affinePhase σ x y) (Icc 0 1))
    {a r s : ℝ} {U T : E} (ha : a ∈ Ioo 0 1) (hr : 0 < r) (hs : 0 < s)
    (hmatch : (σ a).1 = (γ 1).1) (hγv : (γ 1).2 = s • U) (hσv : (σ a).2 = r • T)
    (hcol : T = U ∨ T = -U) :
    ∃ δ > 0, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ e • T = U ∧
      1 - r * δ ∈ Ioo 0 1 ∧ a - e * s * δ ∈ Ioo 0 1 ∧ a + e * s * δ ∈ Ioo 0 1 ∧
      EqOn (affinePhase γ 1 (1 - r * δ)) (affinePhase σ a (a - e * s * δ)) (Icc 0 1) := by
  obtain ⟨e, he, heT⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ e • T = U := by
    rcases hcol with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, one_smul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h, neg_one_smul, neg_neg]⟩
  let δ := min (1 / (2 * r)) (min a (1 - a) / (2 * s))
  have ha₀ : 0 < a := ha.1
  have ha₁ : a < 1 := ha.2
  have hδ : 0 < δ := lt_min (by positivity)
    (div_pos (lt_min ha₀ (sub_pos.mpr ha₁)) (by positivity))
  have hrδ : δ * (2 * r) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hsδ : δ * (2 * s) ≤ min a (1 - a) :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have heAbs : |e| = 1 := by rcases he with h | h <;> rw [h] <;> norm_num
  have hm : |e * s * δ| ≤ min a (1 - a) / 2 := by
    rw [abs_mul, abs_mul, heAbs, abs_of_pos hs, abs_of_pos hδ, one_mul]
    linarith only [hsδ]
  have hm₁ := (abs_le.mp hm).1
  have hm₂ := (abs_le.mp hm).2
  have hx : 1 - r * δ ∈ Ioo 0 1 :=
    ⟨by linarith only [hrδ], sub_lt_self _ (mul_pos hr hδ)⟩
  have hy : a - e * s * δ ∈ Ioo 0 1 := by
    exact ⟨by linarith only [hm₂, min_le_left a (1 - a), ha₀],
      by linarith only [hm₁, min_le_right a (1 - a), ha₁]⟩
  have hy' : a + e * s * δ ∈ Ioo 0 1 := by
    exact ⟨by linarith only [hm₁, min_le_left a (1 - a), ha₀],
      by linarith only [hm₂, min_le_right a (1 - a), ha₁]⟩
  have hstart : affinePhase γ 1 (1 - r * δ) 0 = affinePhase σ a (a - e * s * δ) 0 := by
    simp only [affinePhase, mul_zero, add_zero, hmatch, hγv, hσv, Prod.mk.injEq, true_and]
    rw [← heT, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  refine ⟨δ, hδ, e, he, heT, hx, hy, hy', ?_⟩
  have hhγ := hγ 1 ⟨zero_le_one, le_rfl⟩ _ (Ioo_subset_Icc_self hx)
  have hhσ := hσ _ (Ioo_subset_Icc_self ha) _ (Ioo_subset_Icc_self hy)
  rw [hstart] at hhγ
  exact hhγ.symm.trans hhσ

/-- The join pairings and transported support depend on the inward
covector. A collinear tangent line gives a genuine backward overlap. -/
theorem short_chord_join_data [CompleteSpace E] [FiniteDimensional ℝ E]
    {Γ : Symbols E} {p : E} (g : ShortExponential (christoffelAcceleration Γ) p)
    (hΓ : ContDiffAt ℝ 2 Γ p) (hsym : ∀ᶠ x in 𝓝 p, ∀ u v, Γ x u v = Γ x v u) :
    ∃ V ∈ 𝓝 (p, (0 : E)), ∀ z ∈ V, ∀ Q : Set E,
      (∀ ab ∈ g.segmentDomain, ab.1 ∈ Q → ab.2 ∈ Q →
        ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Q) →
      (∀ t ∈ Icc 0 (1 : ℝ), (g.path z t).1 ∈ Q) →
      ∃ P : ParallelFrame (fun t => Γ (g.path z t).1 (g.path z t).2),
        ∀ w ∈ V, ∀ a ∈ Ioo 0 (1 : ℝ),
          (∀ t ∈ Icc 0 (1 : ℝ), (g.path w t).1 ∈ Q) →
          (g.path w a).1 = (g.path z 1).1 →
          ∀ (L : E →L[ℝ] ℝ) (U T : E) (s r : ℝ), 0 < s → 0 < r →
            (g.path z 1).2 = s • U → (g.path w a).2 = r • T →
            (∀ v ∈ tangentCone Q (g.path z (1 / 2)).1,
              0 ≤ L (P.P 1 (P.Q (1 / 2) v))) →
            let Jin := curvatureOperator Γ (g.path z 1).1 U T
            let Jout := curvatureOperator Γ (g.path w a).1 T (-U)
            L U = 0 ∧ L T = 0 ∧ L Jin = 0 ∧ 0 ≤ L Jout ∧
              (∃ R : ParallelFrame (fun t => Γ (g.path w t).1 (g.path w t).2),
                ∀ t ∈ Ioo 0 (1 : ℝ), ∀ v ∈ tangentCone Q (g.path w t).1,
                  0 ≤ L (R.P a (R.Q t v))) ∧
              ((T = U ∨ T = -U) →
                  ∃ δ > 0, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ e • T = U ∧
                    1 - r * δ ∈ Ioo 0 1 ∧ a - e * s * δ ∈ Ioo 0 1 ∧ a + e * s * δ ∈ Ioo 0 1 ∧
                    EqOn (affinePhase (g.path z) 1 (1 - r * δ))
                      (affinePhase (g.path w) a (a - e * s * δ)) (Icc 0 1)) := by
  have hquad (x v : E) (a : ℝ) :
      christoffelAcceleration Γ (x, a • v) = a ^ 2 • christoffelAcceleration Γ (x, v) := by
    simp only [christoffelAcceleration, map_smul, ContinuousLinearMap.smul_apply,
      smul_smul, ← smul_neg, pow_two]
  have haff := short_geodesic_affine_data g hquad
    ((christoffel_spray_contDiffAt hΓ).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).exists_lipschitzOnWith
  obtain ⟨V, hV, hlocal⟩ := Filter.eventually_iff_exists_mem.mp
    ((short_chord_cone_geometry g hΓ hsym).and haff)
  have hgeo (z : E × E) (hz : z ∈ V) := (hlocal z hz).1
  refine ⟨V, hV, ?_⟩
  intro z hz Q hQseg hzQ
  obtain ⟨P, htr, _, hend, _, hInvEnd⟩ := (hgeo z hz).2 Q hQseg hzQ
  refine ⟨P, ?_⟩
  intro w hw a ha hwQ hmatch L U T s r hs hr hvelz hvelw hν
  obtain ⟨R, htrw, _, _, hJac, _⟩ := (hgeo w hw).2 Q hQseg hwQ
  let γ := g.path z
  let y := (γ 1).1
  let K := fun t => (P.P t) ⁻¹' tangentCone Q (γ t).1
  have h0 : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hsupport (v : E) (hv : v ∈ K (1 / 2)) : 0 ≤ L (P.P 1 v) := by
    have hh := hν (P.P (1 / 2) v) hv
    simpa only [P.QP _ (Ioo_subset_Icc_self h0)] using hh
  have hy (v : E) (hv : v ∈ tangentCone Q y) : 0 ≤ L v := by
    have hv' : P.Q 1 v ∈ K 1 := by
      change P.P 1 (P.Q 1 v) ∈ tangentCone Q y
      rwa [P.PQ _ h1]
    have hh := hsupport _ (hend _ h0 hv')
    rwa [P.PQ _ h1] at hh
  have hyLine (u : E) (hu : u ∈ lineality (tangentCone Q y)) : L u = 0 := by
    have hplus := hy u hu.1
    have hminus := hy (-u) hu.2
    rw [map_neg] at hminus
    linarith
  have hback := neg_terminal_velocity_mem g (hgeo z hz).1 hzQ
  have hbackU : -U ∈ tangentCone Q y := by
    rw [hvelz, ← smul_neg] at hback
    simpa only [smul_smul, inv_mul_cancel₀ hs.ne', one_smul] using
      smul_mem_tangentCone (hzQ 1 h1) (inv_nonneg.mpr hs.le) hback
  have hνU : L U = 0 := by
    let f : ℝ → ℝ := fun t => L (P.P 1 (P.Q t (γ t).2))
    have hf : ContinuousOn f (Icc 0 1) := by
      have hq : ContinuousOn P.Q (Icc 0 1) := fun t ht => (P.Qderiv t ht).continuousWithinAt
      have hγ : ContinuousOn γ (Icc 0 1) := fun t ht =>
        (g.follows z (hgeo z hz).1 t ht).continuousWithinAt
      have hv : ContinuousOn (fun t => (γ t).2) (Icc 0 1) :=
        continuous_snd.comp_continuousOn hγ
      exact (L.comp (P.P 1)).continuous.comp_continuousOn (hq.clm_apply hv)
    have hvanish : ∀ t ∈ Ioo 0 (1 : ℝ), f t = 0 := by
      intro t ht
      have hline := interior_velocity_lineality g (hgeo z hz).1 hzQ ht
      have hqt (v : E) (hv : v ∈ tangentCone Q (γ t).1) : P.Q t v ∈ K (1 / 2) := by
        have he : K (1 / 2) = K t := htr _ h0 _ ht
        rw [he]
        change P.P t (P.Q t v) ∈ tangentCone Q (γ t).1
        rwa [P.PQ _ (Ioo_subset_Icc_self ht)]
      have hplus := hsupport _ (hqt _ hline.1)
      have hminus := hsupport _ (hqt _ hline.2)
      simp only [map_neg] at hminus
      exact le_antisymm (neg_nonneg.mp hminus) hplus
    have hl := ((hf 1 h1).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT zero_lt_one)).tendsto
    have hlim : Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one)
        (fun t ht => (hvanish t ht).symm))
    have hz0 := tendsto_nhds_unique hl hlim
    change L (P.P 1 (P.Q 1 (g.path z 1).2)) = 0 at hz0
    rw [P.PQ _ h1, hvelz, map_smul, smul_eq_mul] at hz0
    exact (mul_eq_zero.mp hz0).resolve_left hs.ne'
  have hTline : T ∈ lineality (tangentCone Q y) := by
    have hline := interior_velocity_lineality g (hgeo w hw).1 hwQ ha
    rw [hmatch, hvelw] at hline
    obtain ⟨hpos, hneg⟩ := hline
    rw [← smul_neg] at hneg
    have hscale (v : E) (hv : r • v ∈ tangentCone Q y) : v ∈ tangentCone Q y := by
      simpa only [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] using
        smul_mem_tangentCone (hzQ 1 h1) (inv_nonneg.mpr hr.le) hv
    exact ⟨hscale _ hpos, hscale _ hneg⟩
  have hνT := hyLine _ hTline
  have hzero : L (curvatureOperator Γ y U T) = 0 := by
    have hK (v : E) (hv : v ∈ tangentCone Q y) : P.Q 1 v ∈ K (1 / 2) := by
      apply hend _ h0
      change P.P 1 (P.Q 1 v) ∈ tangentCone Q y
      rwa [P.PQ _ h1]
    have hQT : P.Q 1 T ∈ lineality (K (1 / 2)) :=
      ⟨hK _ hTline.1, by rw [← map_neg]; exact hK _ hTline.2⟩
    have hJ := hInvEnd _ h0 hQT
    let v := P.Q 1 (curvatureOperator Γ y (g.path z 1).2 T)
    have hv : v ∈ lineality (K (1 / 2)) := by
      simpa only [ContinuousLinearMap.comp_apply, P.PQ _ h1] using hJ
    have hpos := hsupport _ hv.1
    have hneg := hsupport _ hv.2
    rw [map_neg, map_neg] at hneg
    have he : L (P.P 1 v) = 0 := le_antisymm (neg_nonneg.mp hneg) hpos
    dsimp only [v] at he
    rw [P.PQ _ h1, hvelz, curvatureOperator_apply, curvature_smul, map_smul, smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hs.ne')
  have hsign := hJac a ha L (by simpa only [hmatch] using hy) (-U)
    (by simpa only [hmatch] using hbackU) (by rw [map_neg, hνU, neg_zero])
  rw [hvelw, curvatureOperator_apply, curvature_smul, map_smul, smul_eq_mul] at hsign
  have hsign' := nonneg_of_mul_nonneg_right hsign (sq_pos_of_pos hr)
  refine ⟨hνU, hνT, hzero, hsign', ?_, ?_⟩
  · refine ⟨R, ?_⟩
    intro t ht v hv
    have hmem : R.Q t v ∈ (R.P t) ⁻¹' tangentCone Q (g.path w t).1 := by
      change R.P t (R.Q t v) ∈ tangentCone Q (g.path w t).1
      rwa [R.PQ _ (Ioo_subset_Icc_self ht)]
    have he : (R.P t) ⁻¹' tangentCone Q (g.path w t).1 =
        (R.P a) ⁻¹' tangentCone Q (g.path w a).1 := htrw t ht a ha
    rw [he] at hmem
    apply hy
    simpa only [mem_preimage, hmatch] using hmem
  · intro hcol
    exact backward_overlap
      (fun x hx b hb => ((hlocal z hz).2.2 x hx b hb).2.2)
      (fun x hx b hb => ((hlocal w hw).2.2 x hx b hb).2.2)
      ha hr hs hmatch hvelz hvelw hcol

end Normed

/-- At an actual short-chord join, an inward support transported along
the arrival chord certifies the signed inequality. With the Weyl-flat
Ricci compressions and positive oriented Ricci pairing, the older chord
has the same tangent line. -/
theorem short_weyl_flat_join [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    {Γ : Symbols E} {p : E} (g : ShortExponential (christoffelAcceleration Γ) p)
    (hΓ : ContDiffAt ℝ 2 Γ p) (hsym : ∀ᶠ x in 𝓝 p, ∀ u v, Γ x u v = Γ x v u) :
    ∃ V ∈ 𝓝 (p, (0 : E)), ∀ z ∈ V, ∀ Q : Set E,
      (∀ ab ∈ g.segmentDomain, ab.1 ∈ Q → ab.2 ∈ Q →
        ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Q) →
      (∀ t ∈ Icc 0 (1 : ℝ), (g.path z t).1 ∈ Q) →
      ∃ P : ParallelFrame (fun t => Γ (g.path z t).1 (g.path z t).2),
        ∀ w ∈ V, ∀ a ∈ Ioo 0 (1 : ℝ),
          (∀ t ∈ Icc 0 (1 : ℝ), (g.path w t).1 ∈ Q) →
          (g.path w a).1 = (g.path z 1).1 →
          ∀ (ν U T : E) (s r : ℝ), 0 < s → 0 < r →
            ‖U‖ = 1 → ‖T‖ = 1 → (g.path z 1).2 = s • U → (g.path w a).2 = r • T →
            (∀ v ∈ tangentCone Q (g.path z (1 / 2)).1,
              0 ≤ ⟪ν, P.P 1 (P.Q (1 / 2) v)⟫) →
            let Jin := curvatureOperator Γ (g.path z 1).1 U T
            let Jout := curvatureOperator Γ (g.path w a).1 T (-U)
            ⟪ν, Jin⟫ = 0 ∧ 0 ≤ ⟪ν, Jout⟫ ∧
              (∃ R : ParallelFrame (fun t => Γ (g.path w t).1 (g.path w t).2),
                ∀ t ∈ Ioo 0 (1 : ℝ), ∀ v ∈ tangentCone Q (g.path w t).1,
                  0 ≤ ⟪ν, R.P a (R.Q t v)⟫) ∧
              ∀ (Ric : E →L[ℝ] E) (n k₁ k₂ : ℝ), 2 < n → 0 < ⟪ν, Ric U⟫ →
                Jin = (n - 2)⁻¹ • reject U (Ric (reject U T)) + k₁ • reject U T →
                Jout = (n - 2)⁻¹ • reject T (Ric (reject T (-U))) + k₂ • reject T (-U) →
                (T = U ∨ T = -U) ∧
                  ∃ δ > 0, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ e • T = U ∧
                    1 - r * δ ∈ Ioo 0 1 ∧ a - e * s * δ ∈ Ioo 0 1 ∧ a + e * s * δ ∈ Ioo 0 1 ∧
                    EqOn (affinePhase (g.path z) 1 (1 - r * δ))
                      (affinePhase (g.path w) a (a - e * s * δ)) (Icc 0 1) := by
  obtain ⟨V, hV, hjoin⟩ := short_chord_join_data g hΓ hsym
  refine ⟨V, hV, ?_⟩
  intro z hz Q hQ hzQ
  obtain ⟨P, hP⟩ := hjoin z hz Q hQ hzQ
  refine ⟨P, ?_⟩
  intro w hw a ha hwQ hmatch ν U T s r hs hr hU hT hvelz hvelw hν
  obtain ⟨hνU, hνT, hzero, hsign, hR, hoverlap⟩ :=
    hP w hw a ha hwQ hmatch (innerSL ℝ ν) U T s r hs hr hvelz hvelw hν
  refine ⟨hzero, hsign, hR, ?_⟩
  intro Ric n k₁ k₂ hn hc hJin hJout
  have hcol := collinear_of_weyl_flat_compression hn hc hU hT hνU hνT hJin hJout hzero hsign
  exact ⟨hcol, hoverlap hcol⟩

end KKM.WeylFlatJoin

#print axioms KKM.WeylFlatJoin.neg_terminal_velocity_mem
#print axioms KKM.WeylFlatJoin.interior_velocity_lineality
#print axioms KKM.WeylFlatJoin.collinear_of_weyl_flat_compression

#print axioms KKM.WeylFlatJoin.short_weyl_flat_join

#print axioms KKM.WeylFlatJoin.short_chord_join_data
