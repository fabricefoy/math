import SprayGeneralThicknessLocal
import SprayDouglasSmooth

/-! From vanishing anchored second-stage content to the affine representative. -/
open Filter Set
open scoped Topology ContDiff ENNReal

namespace KKM.SprayContentDouglas

open ShortGeodesicChart SprayProjectiveReparametrization SprayDouglasSmooth SprayContent3
open QuarticFinslerThickness (Plane)

noncomputable section

variable {n : ℕ} {G : Space n × Space n → Space n} {U : Set (Space n)} {p : Space n}

/-- A nonquadratic restriction would supply a fixed pair giving positive
content at all sufficiently small positive radii in this very chart. -/
theorem quadratic_of_zero (g : ShortExponential (acceleration G) p)
    (hh : ∀ᶠ x in 𝓝 p, ∀ (r : ℝ) v, G (x,r • v) = r^2 • G (x,v))
    (hs : ∀ᶠ x in 𝓝 p, ∀ v ≠ 0, ContDiffAt ℝ ∞ G (x,v))
    (hz : ∀ᶠ ab : Space n × Space n in 𝓝 (p,p),
      content (shortStage g {p,ab.1,ab.2} 2) = 0) :
    QuadraticOnTwoPlanes (fun v => G (p,v)) := by
  intro ν L hdim hker
  let e : Plane ≃L[ℝ] L := ContinuousLinearEquiv.ofFinrankEq
    (by rw [hdim,Module.finrank_prod]; norm_num)
  let i : Plane →L[ℝ] Space n := L.subtypeL.comp e.toContinuousLinearMap
  have hi : Function.Injective i := Subtype.val_injective.comp e.injective
  have hν (w : Plane) : ν.toContinuousLinearMap (i w) = 0 := hker (e w).property
  have H : ∃ a b c : ℝ, ∀ z : Plane,
      ν.toContinuousLinearMap (G (p,i z)) = a*z.1^2 + b*z.1*z.2 + c*z.2^2 := by
    by_contra hn
    obtain ⟨u,_,v,_,_,_,_,k,hk,hl⟩ :=
      SprayGeneralThickness.local_nonquadratic_spray_lower (G := G) g
        (hh.mono fun _ h v r => h r v) hs i hi ν.toContinuousLinearMap hν hn
    have ht : Tendsto (fun r : ℝ => (p+r • u,p+r • v)) (𝓝[>] 0) (𝓝 (p,p)) := by
      have hc : Continuous (fun r : ℝ => (p+r • u,p+r • v)) := by fun_prop
      simpa using (hc.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨r,hr,hlo,he⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and
      (hl.and (ht.eventually hz))).exists
    have hr' : 0 < r := hr
    exact (ne_of_gt (ENNReal.ofReal_pos.mpr (show 0 < k*r^4 by positivity)))
      (le_antisymm (hlo.trans_eq he) bot_le)
  obtain ⟨a,b,c,h⟩ := H
  let x := (LinearMap.fst ℝ ℝ ℝ).comp e.symm.toLinearEquiv.toLinearMap
  let y := (LinearMap.snd ℝ ℝ ℝ).comp e.symm.toLinearEquiv.toLinearMap
  refine ⟨a • x.smulRight x + b • x.smulRight y + c • y.smulRight y,fun w => ?_⟩
  have he : i (e.symm w) = w := congrArg Subtype.val (e.apply_symm_apply w)
  have hw := h (e.symm w)
  rw [he] at hw
  change ν (G (p,w)) = a*(x w)^2 + b*x w*y w + c*(y w)^2 at hw
  rw [hw]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,smul_eq_mul]
  ring

/-- A common trap for the chosen spray and affine charts gives the same
stage sets for every sufficiently small anchored triple, at every depth. -/
theorem eventually_stage_eq (R : Representative G U) (hU : IsOpen U) (hp : p ∈ U)
    (g : ShortExponential (acceleration G) p)
    (g' : ShortExponential (christoffelAcceleration R.symbols) p) :
    ∀ᶠ ab : Space n × Space n in 𝓝 (p,p), ∀ k,
      shortStage g {p,ab.1,ab.2} k = shortStage g' {p,ab.1,ab.2} k := by
  obtain ⟨N,hN,_,_,htrap⟩ := R.common_trap hU hp g g'
  filter_upwards [prod_mem_nhds hN hN] with ab hab k
  have hS : ({p,ab.1,ab.2} : Set (Space n)) ⊆ N := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_of_mem_nhds hN,hab.1,hab.2⟩
  exact (shortStage_eq_of_imageTrap htrap hS k).1

/-- One smooth representative works throughout the open domain. At each
anchor one chosen spray chart suffices, and the conclusion holds for every
choice of the affine short chart. -/
theorem affine_zero_of_spray_zero (hU : IsOpen U)
    (hh : ∀ x ∈ U, ∀ (r : ℝ) v, G (x,r • v) = r^2 • G (x,v))
    (hs : ∀ x ∈ U, ∀ v ≠ 0, ContDiffAt ℝ ∞ G (x,v))
    (hz : ∀ p ∈ U, ∃ g : ShortExponential (acceleration G) p,
      ∀ᶠ ab : Space n × Space n in 𝓝 (p,p), content (shortStage g {p,ab.1,ab.2} 2) = 0) :
    ∃ R : Representative G U, ∀ p ∈ U,
      ∀ g' : ShortExponential (christoffelAcceleration R.symbols) p,
      ∀ᶠ ab : Space n × Space n in 𝓝 (p,p), content (shortStage g' {p,ab.1,ab.2} 2) = 0 := by
  have hQ (x : Space n) (hx : x ∈ U) : QuadraticOnTwoPlanes (fun v => G (x,v)) := by
    obtain ⟨g,hg⟩ := hz x hx
    exact quadratic_of_zero g (Filter.eventually_of_mem (hU.mem_nhds hx) hh)
      (Filter.eventually_of_mem (hU.mem_nhds hx) hs) hg
  obtain ⟨R⟩ := (smooth_douglas_iff hh hs).mp hQ
  refine ⟨R,fun x hx g' => ?_⟩
  obtain ⟨g,hg⟩ := hz x hx
  filter_upwards [hg,eventually_stage_eq R hU hx g g'] with ab hab he
  rw [← he 2,hab]

end
end KKM.SprayContentDouglas
