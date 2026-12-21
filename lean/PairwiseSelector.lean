import PairwiseContact

open Set Filter Metric
open scoped Topology InnerProductSpace
namespace PairwiseNormal.Data

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MetricSpace M] (N : PairwiseNormal.Data E M)

set_option maxHeartbeats 8000000 in
/-- Contact at a nearest frontier point in a single pairwise normal domain.
    No bound on the diameter of Q is used. -/
noncomputable def contact {Q : Set M} (hQ : IsCompact Q) (hQU : Q ⊆ N.U)
    (hconv : ∀ x ∈ Q, ∀ y ∈ Q, ∀ t ∈ Icc (0 : ℝ) 1, N.trace x y t ∈ Q)
    {q y : M} (hq : q ∈ frontier Q) (hy : y ∈ interior Q)
    (hn : dist y q = infDist y (frontier Q)) :
    KKM.RegularHullContact.InscribedContact E Q q := by
  classical
  have hqQ : q ∈ Q := hQ.isClosed.closure_eq ▸ hq.1
  have hqU := hQU hqQ
  have hyU := hQU (interior_subset hy)
  have hr : 0 < dist q y := dist_pos.mpr (by
    intro he
    exact hq.2 (he ▸ hy))
  let e := N.chart q
  let K := e '' Q
  have ht : K ⊆ e.target := by
    rintro _ ⟨x,hx,rfl⟩
    exact e.map_source ((N.source q hqU).symm ▸ hQU hx)
  have heq : e.symm '' K = Q := by
    ext x
    constructor
    · rintro ⟨v, ⟨z,hz,rfl⟩, rfl⟩
      simpa only [e.left_inv ((N.source q hqU).symm ▸ hQU hz)] using hz
    · intro hx
      exact ⟨e x, ⟨x,hx,rfl⟩, e.left_inv ((N.source q hqU).symm ▸ hQU hx)⟩
  have hK : IsCompact K :=
    hQ.image_of_continuousOn (e.continuousOn.mono ((N.source q hqU).symm ▸ hQU))
  have hfront : (0 : E) ∈ frontier K := by
    have h0 : (0 : E) ∈ K := ⟨q, hqQ, N.origin q hqU⟩
    refine ⟨subset_closure h0, ?_⟩
    intro hi
    have hs : q ∈ e.source := (N.source q hqU).symm ▸ hqU
    have hc : ContinuousAt e q := (e.continuousOn _ hs).continuousAt (e.open_source.mem_nhds hs)
    have he0 : e q = 0 := N.origin q hqU
    have hh : ∀ᶠ z in 𝓝 q, e z ∈ K := hc.tendsto.eventually
      (he0.symm ▸ mem_interior_iff_mem_nhds.mp hi)
    have hmem : Q ∈ 𝓝 q := by
      filter_upwards [hh, e.open_source.mem_nhds hs] with z hz hzs
      obtain ⟨w,hw,he⟩ := hz
      have hzw : z = w := e.injOn hzs ((N.source q hqU).symm ▸ hQU hw) he.symm
      exact hzw.symm ▸ hw
    exact hq.2 (mem_interior_iff_mem_nhds.mpr hmem)
  have hout : ∃ o, o ∉ Q := by
    by_contra! h
    have hu : Q = univ := eq_univ_of_forall h
    simp [hu] at hq
  let o := hout.choose
  have ho : o ∉ Q := hout.choose_spec
  let χ := MovingGatedFrame.chart e (Homeomorph.refl E) o
  have hpre : χ ⁻¹' Q = K := by
    rw [← heq]
    exact MovingGatedFrame.preimage_eq e (Homeomorph.refl E) o ht (heq.symm ▸ ho)
  have hχ (v : E) (hv : v ∈ K) : χ v = e.symm v := by
    exact if_pos (ht hv)
  have hχ0 : χ 0 = q := by
    rw [hχ 0 (hK.isClosed.closure_eq ▸ hfront.1)]
    exact N.symm_zero hqU
  have hχQ (p : E) (hp : p ∈ K) : χ p ∈ Q := by
    exact (show p ∈ χ ⁻¹' Q from hpre.symm ▸ hp)
  have hcoord (p : E) (hp : p ∈ K) : e (χ p) = p := by
    rw [hχ p hp, e.right_inv (ht hp)]
  let ℓ : E → E → E := fun p x => N.D (χ p) q (N.chart (χ p) (χ x))
  have hχev : χ =ᶠ[𝓝 (0 : E)] fun v => e.symm v := by
    exact MovingGatedFrame.eventually_eq e (Homeomorph.refl E) o
      (show (Homeomorph.refl E) 0 ∈ e.target from N.zero_target hqU)
  have hℓ0 : (fun x => ℓ 0 x) =ᶠ[𝓝 (0 : E)] id := by
    filter_upwards [hχev, e.open_target.mem_nhds (N.zero_target hqU)] with x hx hxt
    simp only [ℓ, hχ0, N.D_self hqU, ContinuousLinearMap.id_apply, hx,
      show N.chart q = e from rfl, e.right_inv hxt, id_eq]
  have hl : ℓ 0 0 = 0 := hℓ0.self_of_nhds
  have hl' : HasFDerivAt (ℓ 0) (ContinuousLinearMap.id ℝ E) 0 :=
    (hasFDerivAt_id (0 : E)).congr_of_eventuallyEq hℓ0
  have hχc : ContinuousAt χ 0 :=
    ((e.symm.continuousOn _ (N.zero_target hqU)).continuousAt
      (e.symm.open_source.mem_nhds (N.zero_target hqU))).congr_of_eventuallyEq hχev
  have hcont : ∀ x ∈ K, ContinuousAt (fun p => ℓ p x) 0 := by
    intro x hx
    have hχxU := hQU (hχQ x hx)
    exact (N.radial_cont q hqU _ hχxU).comp_of_eq hχc hχ0
  have harc : ∀ p ∈ K, ∀ x ∈ K, ℓ p x ∈ KKM.TangentChord.arcVelocities K p := by
    intro p hp x hx
    let a := χ p
    let b := χ x
    have ha : a ∈ N.U := hQU (hχQ p hp)
    have hb : b ∈ N.U := hQU (hχQ x hx)
    let γ : ℝ → E := fun t => e (N.trace a b t)
    have hm : MapsTo γ (Icc 0 1) K := fun t ht => ⟨_, hconv _ (hχQ p hp) _ (hχQ x hx) t ht, rfl⟩
    have he (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        γ t = e ((N.chart a).symm (t • N.chart a b)) := by
      rw [← N.straight a ha b hb t ht, (N.chart a).left_inv
        ((N.source a ha).symm ▸ N.trace_mem a ha b hb t ht)]
    have hd : HasDerivWithinAt γ (ℓ p x) (Icc 0 1) 0 := by
      have hv : HasDerivAt (fun t : ℝ => t • N.chart a b) (N.chart a b) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (N.chart a b)
      have ht : HasFDerivAt (fun v => e ((N.chart a).symm v)) (N.D a q) ( (0 : ℝ) • N.chart a b) := by
        simpa using N.transition a ha q hqU
      have h := (ht.comp_hasDerivAt 0 hv).hasDerivWithinAt (s := Icc 0 1)
      exact h.congr (fun t ht => he t ht) (he 0 (by simp))
    have hγ0 : γ 0 = p := by
      rw [he 0 (by simp), zero_smul, N.symm_zero ha]
      exact hcoord p hp
    have hv := MovingGeodesicArcs.velocity_mem_arc hd hm
    rwa [hγ0] at hv
  have hrad : ∀ x ∈ K, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → s • ℓ 0 x ∈ K := by
    intro x hx s hs hs'
    have hℓ : ℓ 0 x = x := by
      simp only [ℓ, hχ0, N.D_self hqU, ContinuousLinearMap.id_apply]
      exact hcoord x hx
    rw [hℓ]
    have hh := hconv q hqQ (χ x) (hχQ x hx) s ⟨hs,hs'⟩
    have he := N.straight q hqU (χ x) (hQU (hχQ x hx)) s ⟨hs,hs'⟩
    exact he ▸ (show N.chart q (N.trace q (χ x) s) ∈ K from ⟨_, hh, rfl⟩) |> fun h => by
      simpa only [show N.chart q = e from rfl, hcoord x hx] using h
  let r := dist q y
  let ν := r⁻¹ • e y
  have hν : ‖ν‖ = 1 := by
    rw [show ν = r⁻¹ • e y from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), ← N.distance q hqU y hyU]
    exact inv_mul_cancel₀ (ne_of_gt hr)
  have hF : HasFDerivAt (fun x => dist (χ x) y ^ 2) ((-2*r) • innerSL ℝ ν) 0 := by
    have hd := N.distance_derivative hqU hyU
    have he : ((-2*r) • innerSL ℝ ν) = (-2 : ℝ) • innerSL ℝ (N.chart q y) := by
      dsimp [ν, r]
      rw [map_smul, smul_smul]
      rw [show -2 * dist q y * (dist q y)⁻¹ = (-2 : ℝ) by
        field_simp]
    rw [he]
    exact hd.congr_of_eventuallyEq (hχev.mono (fun x hx => by simp only [hx]; rfl))
  have hin : ∀ᶠ x in 𝓝 (0 : E), χ x ∈ ball y r → χ x ∈ Q := by
    filter_upwards [hχc.tendsto.eventually (N.open_U.mem_nhds (hχ0.symm ▸ hqU))] with x hx hxb
    exact N.local_inside hQ.isClosed hy hyU hx hn (by
      change dist (χ x) y < r at hxb
      simpa only [r, dist_comm q y] using hxb)
  exact MovingContactConstruction.contactOfNormalChart χ hχ0 id ℓ rfl hl
    (hasFDerivAt_id _) hl' (by rw [hpre]; exact hK)
    (by rw [hpre]; exact hfront) (by rw [hpre]; exact hcont)
    (by rw [hpre]; exact harc) (by rw [hpre]; exact hrad)
    hr rfl hin hν hF

theorem contact_normal {Q : Set M} (hQ : IsCompact Q) (hQU : Q ⊆ N.U)
    (hconv : ∀ x ∈ Q, ∀ y ∈ Q, ∀ t ∈ Icc (0 : ℝ) 1, N.trace x y t ∈ Q)
    {q y : M} (hq : q ∈ frontier Q) (hy : y ∈ interior Q)
    (hn : dist y q = infDist y (frontier Q)) :
    (N.contact hQ hQU hconv hq hy hn).normal = (dist q y)⁻¹ • N.chart q y := rfl

theorem contact_center {Q : Set M} (hQ : IsCompact Q) (hQU : Q ⊆ N.U)
    (hconv : ∀ x ∈ Q, ∀ y ∈ Q, ∀ t ∈ Icc (0 : ℝ) 1, N.trace x y t ∈ Q)
    {q y : M} (hq : q ∈ frontier Q) (hy : y ∈ interior Q)
    (hn : dist y q = infDist y (frontier Q)) :
    (N.contact hQ hQU hconv hq hy hn).center = y := rfl

theorem contact_preimage {Q : Set M} (hQ : IsCompact Q) (hQU : Q ⊆ N.U)
    (hconv : ∀ x ∈ Q, ∀ y ∈ Q, ∀ t ∈ Icc (0 : ℝ) 1, N.trace x y t ∈ Q)
    {q y : M} (hq : q ∈ frontier Q) (hy : y ∈ interior Q)
    (hn : dist y q = infDist y (frontier Q)) :
    (N.contact hQ hQU hconv hq hy hn).chart ⁻¹' Q = N.chart q '' Q := by
  classical
  have hqQ : q ∈ Q := hQ.isClosed.closure_eq ▸ hq.1
  have ht : N.chart q '' Q ⊆ (N.chart q).target := by
    rintro _ ⟨x,hx,rfl⟩
    exact (N.chart q).map_source ((N.source q (hQU hqQ)).symm ▸ hQU hx)
  have heq : (N.chart q).symm '' (N.chart q '' Q) = Q := by
    ext x
    constructor
    · rintro ⟨v, ⟨z,hz,rfl⟩, rfl⟩
      simpa only [(N.chart q).left_inv ((N.source q (hQU hqQ)).symm ▸ hQU hz)] using hz
    · intro hx
      exact ⟨N.chart q x, ⟨x,hx,rfl⟩,
        (N.chart q).left_inv ((N.source q (hQU hqQ)).symm ▸ hQU hx)⟩
  have hout : ∃ o, o ∉ Q := by
    by_contra! h
    have hu : Q = univ := eq_univ_of_forall h
    simp [hu] at hq
  change (MovingGatedFrame.chart (N.chart q) (Homeomorph.refl E) hout.choose) ⁻¹' Q = _
  calc
    _ = (MovingGatedFrame.chart (N.chart q) (Homeomorph.refl E) hout.choose) ⁻¹'
        ((N.chart q).symm '' (N.chart q '' Q)) := by rw [heq]
    _ = _ := MovingGatedFrame.preimage_eq _ _ _ ht (heq.symm ▸ hout.choose_spec)

theorem contact_tangent {Q : Set M} (hQ : IsCompact Q) (hQU : Q ⊆ N.U)
    (hconv : ∀ x ∈ Q, ∀ y ∈ Q, ∀ t ∈ Icc (0 : ℝ) 1, N.trace x y t ∈ Q)
    {q y : M} (hq : q ∈ frontier Q) (hy : y ∈ interior Q)
    (hn : dist y q = infDist y (frontier Q)) :
    KKM.TangentChord.tangentCone (N.chart q '' Q) 0 =
      {v | 0 ≤ ⟪(dist q y)⁻¹ • N.chart q y, v⟫_ℝ} := by
  let c := N.contact hQ hQU hconv hq hy hn
  have hc := KKM.TangentChord.tangentCone_eq_positiveLogCone
    c.exp_origin c.log_origin c.exp_deriv c.log_deriv c.radial
  rw [← N.contact_preimage hQ hQU hconv hq hy hn]
  change KKM.TangentChord.tangentCone (c.chart ⁻¹' Q) 0 = _
  rw [hc]
  change c.cone = _
  rw [c.cone_eq_halfspace, N.contact_normal hQ hQU hconv hq hy hn]

end PairwiseNormal.Data

#print axioms PairwiseNormal.Data.contact
#print axioms PairwiseNormal.Data.contact_normal
#print axioms PairwiseNormal.Data.contact_center
#print axioms PairwiseNormal.Data.contact_preimage
#print axioms PairwiseNormal.Data.contact_tangent
