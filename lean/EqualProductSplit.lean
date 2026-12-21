import EqualProductMarked


open Set Filter
open scoped Topology ContDiff InnerProductSpace
noncomputable section
namespace KKM.EqualProductMarked
open GaussLemma CoordinateCurvature CovariantJacobi ParallelJacobi ProductHullContact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem koszul' {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (m : MetricConnection X) {x : X} (hx : x ∈ m.domain) (u v w : X) :
    m.g x (m.Γ x u v) w = (m.dg x u v w + m.dg x v u w - m.dg x w u v)/2 := by
  rw [m.compatible x hx u v w,m.compatible x hx v u w,m.compatible x hx w u v,
    m.torsion_free x hx v u,m.torsion_free x hx w u,m.torsion_free x hx w v,
    m.symmetric x hx (m.Γ x u w) v]
  ring

set_option maxHeartbeats 2000000

/-- Curvature in a marked linear product frame. Only a local split of
the actual metric is used; its connection is forced by Koszul. -/
theorem curvature_in_product_frame
    (m : MetricConnection E) (x : E) (L : V ≃ₗ[ℝ] E)
    (m₁ m₂ : MetricConnection (ℝ × ℝ))
    (hdom : ∀ᶠ t : V in 𝓝 0,
      x + L t ∈ m.domain ∧ t.1 ∈ m₁.domain ∧ t.2 ∈ m₂.domain)
    (hpos : ∀ z ∈ m.domain, ∀ v ≠ 0, 0 < m.g z v v)
    (hg : ∀ᶠ t : V in 𝓝 0, ∀ u v : V,
      m.g (x + L t) (L u) (L v) = m₁.g t.1 u.1 v.1 + m₂.g t.2 u.2 v.2)
    (hm : DifferentiableAt ℝ m.Γ x)
    (hm₁ : DifferentiableAt ℝ m₁.Γ 0) (hm₂ : DifferentiableAt ℝ m₂.Γ 0)
    {κ : ℝ}
    (hr₁ : ∀ u v w, riemann m₁.Γ 0 u v w =
      κ • (m₁.g 0 v w • u - m₁.g 0 u w • v))
    (hr₂ : ∀ u v w, riemann m₂.Γ 0 u v w =
      κ • (m₂.g 0 v w • u - m₂.g 0 u w • v))
    (hf₁ : ∀ u v : ℝ × ℝ, m₁.g 0 u v = u.1*v.1 + u.2*v.2)
    (hf₂ : ∀ u v : ℝ × ℝ, m₂.g 0 u v = u.1*v.1 + u.2*v.2) :
    ∀ u v : V, curvatureOperator m.Γ x (L u) (L v) = L (productJacobi κ u v) := by
  classical
  let C := L.toContinuousLinearEquiv
  have hq (t : V) : HasFDerivAt (fun t : V => x + L t) C.toContinuousLinearMap t :=
    C.toContinuousLinearMap.hasFDerivAt.const_add x
  have he : ∀ᶠ t : V in 𝓝 0, ∀ u v : V,
      m.g (x + L t) (L u) (L v) = m₁.g t.1 u.1 v.1 + m₂.g t.2 u.2 v.2 := hg
  have hD : ∀ᶠ t : V in 𝓝 0, ∀ a b c : V,
      m.dg (x + L t) (L a) (L b) (L c) =
        m₁.dg t.1 a.1 b.1 c.1 + m₂.dg t.2 a.2 b.2 c.2 := by
    filter_upwards [hdom, he.eventually_nhds] with t ht he
    intro a b c
    have hm' : HasFDerivAt (fun z : V => m.g (x + L z))
        ((m.dg (x + L t)).comp C.toContinuousLinearMap) t :=
      HasFDerivAt.comp (𝕜 := ℝ) (E := V) (F := E) (G := E →L[ℝ] E →L[ℝ] ℝ)
        t (m.deriv _ ht.1) (hq t)
    have hf₁ : HasFDerivAt (fun z : V => z.1)
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) t :=
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).hasFDerivAt
    have hf₂ : HasFDerivAt (fun z : V => z.2)
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)) t :=
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).hasFDerivAt
    have hm₁' : HasFDerivAt (fun z : V => m₁.g z.1)
        ((m₁.dg t.1).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))) t :=
      HasFDerivAt.comp (𝕜 := ℝ) (E := V) (F := ℝ × ℝ) (G := (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ)
        t (m₁.deriv _ ht.2.1) hf₁
    have hm₂' : HasFDerivAt (fun z : V => m₂.g z.2)
        ((m₂.dg t.2).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))) t :=
      HasFDerivAt.comp (𝕜 := ℝ) (E := V) (F := ℝ × ℝ) (G := (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ)
        t (m₂.deriv _ ht.2.2) hf₂
    have hleft := (hm'.clm_apply (hasFDerivAt_const (L b) t)).clm_apply (hasFDerivAt_const (L c) t)
    have hright₁ := (hm₁'.clm_apply (hasFDerivAt_const b.1 t)).clm_apply (hasFDerivAt_const c.1 t)
    have hright₂ := (hm₂'.clm_apply (hasFDerivAt_const b.2 t)).clm_apply (hasFDerivAt_const c.2 t)
    have hh := hleft.unique ((hright₁.add hright₂).congr_of_eventuallyEq
      (he.mono fun z hz => hz b c))
    have hh' := congrArg (fun T : V →L[ℝ] ℝ => T a) hh
    simpa using hh'
  have hΓ : ∀ᶠ t : V in 𝓝 0, ∀ a b : V,
      m.Γ (x + L t) (L a) (L b) = L (m₁.Γ t.1 a.1 b.1, m₂.Γ t.2 a.2 b.2) := by
    filter_upwards [hdom, he.eventually_nhds, hD] with t ht hgt hdt
    have hgt' := hgt.self_of_nhds
    intro a b
    let d := m.Γ (x + L t) (L a) (L b) - L (m₁.Γ t.1 a.1 b.1, m₂.Γ t.2 a.2 b.2)
    have hp (c : V) : m.g (x + L t) d (L c) = 0 := by
      dsimp only [d]
      rw [map_sub, ContinuousLinearMap.sub_apply, koszul' m ht.1,
        hdt a b c, hdt b a c, hdt c a b, hgt' _ _]
      change _ - (m₁.g t.1 (m₁.Γ t.1 a.1 b.1) c.1 +
        m₂.g t.2 (m₂.Γ t.2 a.2 b.2) c.2) = 0
      rw [koszul' m₁ ht.2.1, koszul' m₂ ht.2.2]
      ring
    have hd : m.g (x + L t) d d = 0 := by simpa using hp (L.symm d)
    apply Classical.byContradiction
    intro hn
    have hh := hpos _ ht.1 d (sub_ne_zero.mpr hn)
    exact (ne_of_gt hh) hd
  have hd (a b c : V) : fderiv ℝ m.Γ x (L a) (L b) (L c) =
      L (fderiv ℝ m₁.Γ 0 a.1 b.1 c.1, fderiv ℝ m₂.Γ 0 a.2 b.2 c.2) := by
    have hx : x + L (0 : V) = x := by simp
    have hm' : HasFDerivAt (fun t : V => m.Γ (x + L t))
        ((fderiv ℝ m.Γ x).comp C.toContinuousLinearMap) 0 := by
      have h : HasFDerivAt m.Γ (fderiv ℝ m.Γ x) (x + L (0 : V)) := by
        rw [hx]
        exact DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (E := E) (F := E →L[ℝ] E →L[ℝ] E) hm
      exact HasFDerivAt.comp (𝕜 := ℝ) (E := V) (F := E)
        (G := E →L[ℝ] E →L[ℝ] E) 0 h (hq 0)
    have hfst : HasFDerivAt (fun t : V => t.1)
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) 0 :=
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).hasFDerivAt
    have hsnd : HasFDerivAt (fun t : V => t.2)
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)) 0 :=
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).hasFDerivAt
    have hm₁' : HasFDerivAt (fun t : V => m₁.Γ t.1)
        ((fderiv ℝ m₁.Γ 0).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))) 0 :=
      HasFDerivAt.comp (𝕜 := ℝ) (E := V) (F := ℝ × ℝ)
        (G := (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0
        (DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (E := ℝ × ℝ)
          (F := (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) hm₁) hfst
    have hm₂' : HasFDerivAt (fun t : V => m₂.Γ t.2)
        ((fderiv ℝ m₂.Γ 0).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))) 0 :=
      HasFDerivAt.comp (𝕜 := ℝ) (E := V) (F := ℝ × ℝ)
        (G := (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0
        (DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (E := ℝ × ℝ)
          (F := (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) hm₂) hsnd
    have hleft := (hm'.clm_apply (hasFDerivAt_const (L b) 0)).clm_apply
      (hasFDerivAt_const (L c) 0)
    have h₁ := (hm₁'.clm_apply (hasFDerivAt_const b.1 0)).clm_apply
      (hasFDerivAt_const c.1 0)
    have h₂ := (hm₂'.clm_apply (hasFDerivAt_const b.2 0)).clm_apply
      (hasFDerivAt_const c.2 0)
    have hright := C.toContinuousLinearMap.hasFDerivAt.comp 0 (h₁.prodMk h₂)
    have heq : (fun t : V => m.Γ (x + L t) (L b) (L c)) =ᶠ[𝓝 0]
        (fun t => L (m₁.Γ t.1 b.1 c.1, m₂.Γ t.2 b.2 c.2)) :=
      hΓ.mono fun t ht => ht b c
    have hh := hleft.unique (hright.congr_of_eventuallyEq heq)
    have hh' := congrArg (fun T : V →L[ℝ] E => T a) hh
    simpa using hh'
  have hzero (a b : V) : m.Γ x (L a) (L b) =
      L (m₁.Γ 0 a.1 b.1, m₂.Γ 0 a.2 b.2) := by
    simpa using (hΓ.self_of_nhds a b)
  have hr (a b c : V) : riemann m.Γ x (L a) (L b) (L c) =
      L (riemann m₁.Γ 0 a.1 b.1 c.1, riemann m₂.Γ 0 a.2 b.2 c.2) := by
    unfold riemann
    simp only [hd, hzero]
    rw [← map_sub, ← map_add, ← map_sub]
    congr 1
  intro u v
  rw [← riemann_jacobi, hr, hr₁, hr₂, hf₁, hf₁, hf₂, hf₂]
  congr 1
  apply Prod.ext
  · change κ • ((_ : ℝ) • _ - _ • _) = _
    change κ • ((u.1.1*u.1.1 + u.1.2*u.1.2) • v.1 -
      (v.1.1*u.1.1 + v.1.2*u.1.2) • u.1) = _
    change _ = (-(κ * (u.1.1*v.1.2-u.1.2*v.1.1)) * u.1.2,
      κ * (u.1.1*v.1.2-u.1.2*v.1.1) * u.1.1)
    apply Prod.ext <;> dsimp <;> ring
  · change κ • ((u.2.1*u.2.1 + u.2.2*u.2.2) • v.2 -
      (v.2.1*u.2.1 + v.2.2*u.2.2) • u.2) = _
    change _ = (-(κ * (u.2.1*v.2.2-u.2.2*v.2.1)) * u.2.2,
      κ * (u.2.1*v.2.2-u.2.2*v.2.1) * u.2.1)
    apply Prod.ext <;> dsimp <;> ring

#print axioms curvature_in_product_frame
end KKM.EqualProductMarked
