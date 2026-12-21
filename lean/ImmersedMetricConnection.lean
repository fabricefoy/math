import GaussLemma
import AnalyticDirectionalJets

open Filter Set
open scoped Topology
open KKM.GaussLemma KKM.AnalyticDirectionalJets

namespace KKM.ImmersedMetricConnection

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem pairing_directional (m : MetricConnection E) {q u w : F → E}
    {x : F} (hx : q x ∈ m.domain) (hq : DifferentiableAt ℝ q x)
    (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) (a : F) :
    d a (fun y => m.g (q y) (u y) (w y)) x =
      m.g (q x) (d a u x + m.Γ (q x) (d a q x) (u x)) (w x) +
      m.g (q x) (u x) (d a w x + m.Γ (q x) (d a q x) (w x)) := by
  have hq' : HasFDerivAt (m.g ∘ q) ((m.dg (q x)).comp (fderiv ℝ q x)) x :=
    HasFDerivAt.comp (F := E) (G := E →L[ℝ] E →L[ℝ] ℝ)
      x (m.deriv (q x) hx) hq.hasFDerivAt
  have hu' := hq'.clm_apply hu.hasFDerivAt
  have hd := hu'.clm_apply hw.hasFDerivAt
  have he := congrArg (fun L : F →L[ℝ] ℝ => L a) hd.fderiv
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply] at he
  change d a (fun y => m.g (q y) (u y) (w y)) x = _ at he
  rw [he]
  simp only [d, map_add, ContinuousLinearMap.add_apply, Function.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply]
  rw [m.compatible (q x) hx]
  ring


private theorem d_congr {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f g : F → G} {x : F} (h : f =ᶠ[𝓝 x] g) (a : F) :
    d a f x = d a g x :=
  congrArg (fun L : F →L[ℝ] G => L a) h.fderiv_eq

/-- An isometric immersion whose acceleration stays tangent transports the
Levi-Civita equation. Surjectivity is only needed onto the tangent subspace. -/
theorem connection_transport (m : MetricConnection E) (n : MetricConnection F) {q : F → E}
    {x : F} (hx : x ∈ n.domain) (hqx : q x ∈ m.domain) (hq : ContDiffAt ℝ 2 q x)
    (htangent : ∀ a b : F,
      fderiv ℝ (fderiv ℝ q) x a b + m.Γ (q x) (fderiv ℝ q x a) (fderiv ℝ q x b) ∈
        LinearMap.range (fderiv ℝ q x).toLinearMap)
    (hpos : ∀ v : E, v ≠ 0 → 0 < m.g (q x) v v)
    (hm : ∀ᶠ y in 𝓝 x, ∀ v w, n.g y v w =
      m.g (q y) (fderiv ℝ q y v) (fderiv ℝ q y w)) (a b : F) :
    fderiv ℝ (fderiv ℝ q) x a b + m.Γ (q x) (fderiv ℝ q x a) (fderiv ℝ q x b) =
      fderiv ℝ q x (n.Γ x a b) := by
  let J := fderiv ℝ q
  let U (a b : F) := fderiv ℝ J x a b + m.Γ (q x) (J x a) (J x b)
  let V (a b : F) := J x (n.Γ x a b)
  have hj (b : F) : DifferentiableAt ℝ (fun y => J y b) x :=
    (ContinuousLinearMap.apply ℝ E b).differentiableAt.comp x
      ((hq.fderiv_right (m := 1) (by decide)).differentiableAt (by decide))
  have he (a b : F) : d a (fun y => J y b) x = fderiv ℝ J x a b := by
    let L := ContinuousLinearMap.apply ℝ E b
    change fderiv ℝ (L ∘ J) x a = _
    rw [(L.hasFDerivAt.comp x ((hq.fderiv_right (m := 1) (by decide)).differentiableAt
      (by decide)).hasFDerivAt).fderiv]
    rfl
  have hU (a b : F) : U a b = U b a := by
    unfold U
    rw [m.torsion_free _ hqx (J x a) (J x b)]
    exact congrArg (fun z => z + m.Γ (q x) (J x b) (J x a))
      (((hq).isSymmSndFDerivAt (by simp)).eq a b)
  have hV (a b : F) : V a b = V b a := by unfold V; rw [n.torsion_free _ hx]
  have hder (a b c : F) :
      m.g (q x) (U a b) (J x c) + m.g (q x) (J x b) (U a c) =
      m.g (q x) (V a b) (J x c) + m.g (q x) (J x b) (V a c) := by
    have ht := pairing_directional m (q := q) (u := fun y => J y b) (w := fun y => J y c)
      hqx (hq.differentiableAt (by decide)) (hj b) (hj c) a
    have hs := pairing_directional n (q := id) (u := fun _ => b) (w := fun _ => c)
      hx differentiableAt_id (differentiableAt_const b) (differentiableAt_const c) a
    simp [d, fderiv_const] at hs
    change d a (fun y => n.g y b c) x = _ at hs
    rw [he a b,he a c] at ht
    have he := d_congr (hm.mono fun _ hy => hy b c) a
    change _ = m.g (q x) (U a b) (J x c) + m.g (q x) (J x b) (U a c) at ht
    rw [hs, ht, hm.self_of_nhds, hm.self_of_nhds] at he
    exact he.symm
  let P (a b c : F) := m.g (q x) (U a b - V a b) (J x c)
  have hsym (a b c : F) : P a b c = P b a c := by unfold P; rw [hU a b, hV a b]
  have hsk (a b c : F) : P a b c + P a c b = 0 := by
    have he := hder a b c
    rw [m.symmetric _ hqx (J x b) (U a c), m.symmetric _ hqx (J x b) (V a c)] at he
    unfold P
    simp only [map_sub, ContinuousLinearMap.sub_apply]
    linarith only [he]
  have hz (a b c : F) : P a b c = 0 :=
    by linarith only [hsk a b c, hsk b a c, hsk c a b, hsym a b c, hsym b c a, hsym c a b]
  change U a b = V a b
  apply sub_eq_zero.mp
  apply Classical.not_not.mp
  intro hne
  have hu : U a b ∈ LinearMap.range (J x).toLinearMap := htangent a b
  have hv : V a b ∈ LinearMap.range (J x).toLinearMap := ⟨n.Γ x a b,rfl⟩
  obtain ⟨c,hc⟩ := (LinearMap.range (J x).toLinearMap).sub_mem hu hv
  have he := hz a b c
  change m.g (q x) (U a b - V a b) (J x c) = 0 at he
  change J x c = U a b - V a b at hc
  rw [hc] at he
  exact (ne_of_gt (hpos _ hne)) he

#print axioms connection_transport

end KKM.ImmersedMetricConnection
