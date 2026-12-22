import SprayGeneralThicknessSelection
import SprayGeneralThicknessContent

/-! A fixed anchored triangle with quartic second-stage content for a nonquadratic spray. -/
open Set Filter Metric
open scoped Topology ContDiff ENNReal
namespace KKM.SprayGeneralThickness
open ShortGeodesicChart SprayScaledEndpoints QuarticFinslerThickness
open SprayProjectiveReparametrization
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {A : E × E → E} {p : E}

private theorem lower_of_gap (g : ShortExponential A p)
    (hom : ∀ (x v : E) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hs : SmoothOffRest (fun z : E × E => A (z.1+p,z.2)))
    {U V : E} {π : E →L[ℝ] Plane} (hU : π U = (1,0)) (hV : π V = (0,1))
    (ν : E →L[ℝ] ℝ) (hu : ν U = 0) (hv : ν V = 0)
    {c : Plane} {l h : ℝ} (hlt : l ≤ h) (hgood : ∀ t ∈ Icc l h, Good (c,t))
    (hgap : let P := profile (fun z : E × E => A (z.1+p,z.2)) ν
            raw P U V (c,l) ≠ raw P U V (c,h)) :
    ∃ k > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), ENNReal.ofReal (k*r^4) ≤
      SprayContent3.content (shortStage g {p,r • U+p,r • V+p} 2) := by
  let S := fun r : ℝ => shortStage g {p,r • U+p,r • V+p} 2
  let P := profile (fun z : E × E => A (z.1+p,z.2)) ν
  change raw P U V (c,l) ≠ raw P U V (c,h) at hgap
  rcases lt_or_gt_of_ne hgap with hlt'|hgt'
  · have H (w : W) : raw (profile (fun z : E × E => A (z.1+p,z.2)) (-ν)) U V w =
        - raw P U V w := by
      simp only [P,raw,profile,ContinuousLinearMap.neg_apply]
      ring
    obtain ⟨ρ,hρ,d,u,hdu,hS⟩ := projected_prism g hom hs hU hV (-ν)
      (by simp [hu]) (by simp [hv]) hlt hgood (by dsimp only; rw [H,H]; exact neg_lt_neg hlt')
    exact content_of_prism (S := S) hρ hdu hS
  · obtain ⟨ρ,hρ,d,u,hdu,hS⟩ := projected_prism g hom hs hU hV ν hu hv hlt hgood hgt'
    exact content_of_prism (S := S) hρ hdu hS

/-- The ordered generators are fixed before choosing the radius. A linear
left inverse records their independence, including after common dilation. -/
theorem nonquadratic_spray_lower {G : E × E → E}
    (g : ShortExponential (fun z => (-2:ℝ) • G z) p)
    (hom : ∀ (x v : E) (r : ℝ), G (x,r • v) = r^2 • G (x,v))
    (hs : ∀ᶠ x in 𝓝 p, ∀ v ≠ 0, ContDiffAt ℝ ∞ G (x,v))
    (L : Plane →L[ℝ] E) (hL : Function.Injective L)
    (ν : E →L[ℝ] ℝ) (hν : ∀ z, ν (L z) = 0)
    (hn : ¬ ∃ a b c : ℝ, ∀ z : Plane, ν (G (p,L z)) = a*z.1^2 + b*z.1*z.2 + c*z.2^2) :
    ∃ U ∈ range L, ∃ V ∈ range L, ‖U‖ < 1 ∧ ‖V‖ < 1 ∧
      (∃ π : E →L[ℝ] Plane, π U = (1,0) ∧ π V = (0,1)) ∧
      ∃ k > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), ENNReal.ofReal (k*r^4) ≤
        SprayContent3.content (shortStage g {p,p+r • U,p+r • V} 2) := by
  let P := fun v : E => ν (G (p,v))
  have hh (s : ℝ) (v : E) : P (s • v) = s^2*P v := by
    simp only [P,hom,map_smul,smul_eq_mul]
  have hne : L (1,0) ≠ 0 := by
    intro h
    have he := hL (h.trans L.map_zero.symm)
    simpa using congrArg Prod.fst he
  have hd : DifferentiableAt ℝ P (L (1,0)) := by
    have H := ((hs.self_of_nhds) _ hne).differentiableAt (by simp)
    exact ν.differentiableAt.comp _ (H.comp (f := fun v : E => (p,v)) _
      (by fun_prop))
  obtain ⟨U,hU,V,hV,π,hx,hy,c,l,h,hlt,hgood,hgap⟩ := select_pair P L hL hh hd hn
  have hA : ∀ (x v : E) (r : ℝ), (-2:ℝ) • G (x,r • v) = r^2 • (-2:ℝ) • G (x,v) := by
    intro x v r; rw [hom,smul_comm]
  have hs' : SmoothOffRest (fun z : E × E => (-2:ℝ) • G (z.1+p,z.2)) := by
    obtain ⟨R,hR,hB⟩ := Metric.mem_nhds_iff.mp hs
    refine ⟨R,hR,?_⟩
    intro x v hxr hv
    have hx' : x+p ∈ ball p R := by simpa [mem_ball] using hxr
    have H := hB hx' v hv
    exact contDiffAt_const.smul (H.comp (f := fun z : E × E => (z.1+p,z.2))
      (x,v) (by fun_prop))
  have hP : profile (fun z : E × E => (-2:ℝ) • G (z.1+p,z.2)) ν = P := by
    funext v
    simp only [P,profile,zero_add,map_smul,smul_eq_mul]
    ring
  have hzero (v : E) (hv : v ∈ range L) : ν v = 0 := by
    obtain ⟨z,rfl⟩ := hv
    exact hν z
  obtain ⟨k,hk,hS⟩ := lower_of_gap g hA hs' hx hy ν (hzero U hU) (hzero V hV)
    hlt hgood (by dsimp only; rw [hP]; exact hgap)
  let M := ‖U‖ + ‖V‖ + 1
  have hM : 0 < M := by unfold M; positivity
  let δ := M⁻¹
  have hδ : 0 < δ := inv_pos.mpr hM
  have small (X : E) (h : ‖X‖ < M) : ‖δ • X‖ < 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    exact (inv_mul_lt_iff₀ hM).mpr (by simpa)
  have mem (X : E) (h : X ∈ range L) : δ • X ∈ range L := by
    obtain ⟨z,rfl⟩ := h
    exact ⟨δ • z,map_smul L δ z⟩
  refine ⟨_,mem U hU,_,mem V hV,small U (by unfold M; linarith [norm_nonneg V]),
    small V (by unfold M; linarith [norm_nonneg U]),⟨δ⁻¹ • π,?_,?_⟩,k*δ^4,by positivity,?_⟩
  · simp only [ContinuousLinearMap.smul_apply,map_smul,smul_inv_smul₀ hδ.ne',hx]
  · simp only [ContinuousLinearMap.smul_apply,map_smul,smul_inv_smul₀ hδ.ne',hy]
  · have ht : Tendsto (fun r : ℝ => r*δ) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨by simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).mul_const δ,
        by filter_upwards [self_mem_nhdsWithin] with r hr; exact mul_pos hr hδ⟩
    filter_upwards [ht.eventually hS] with r hr
    rw [smul_smul,smul_smul,add_comm p,add_comm p,show k*δ^4*r^4 = k*(r*δ)^4 by ring]
    exact hr

end
end KKM.SprayGeneralThickness
