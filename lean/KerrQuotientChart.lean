import LocalKerrFull
import Mathlib.Topology.Instances.AddCircle

open Set Filter
open scoped Topology
open KKM KKM.Kerr KKM.CoordinateMetricJet

namespace KKM.KerrQuotient

/-- The regular-orbit part of the Euclidean Kerr identification has periods
\((\beta,-\omega\beta)\) and \((0,2\pi)\) in (t, φ). -/
noncomputable def rPlus : ℝ := 1 + Real.sqrt 5 / 2
noncomputable def boltQ : ℝ := rPlus ^ 2 - (1 / 2 : ℝ) ^ 2
noncomputable def period : ℝ := 2 * Real.pi * boltQ / (rPlus - 1)
noncomputable def twist : ℝ := (1 / 2 : ℝ) / boltQ

theorem rPlus_gt : 1 < rPlus := by
  unfold rPlus
  have : 0 < Real.sqrt (5 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  linarith

theorem boltQ_eq : boltQ = 2 * rPlus := by
  unfold boltQ rPlus
  have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  nlinarith

theorem period_pos : 0 < period := by
  unfold period
  rw [boltQ_eq]
  exact div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
    (mul_pos (by norm_num) (by linarith [rPlus_gt]))) (by linarith [rPlus_gt])

/-- A raw coordinate lift in the order (t,r,x=cos θ,φ). -/
abbrev Lift := Fin 4 → ℝ
abbrev Product := ℝ × (ℝ × (ℝ × ℝ))
abbrev Orbit (b d : ℝ) := AddCircle b × (ℝ × (ℝ × AddCircle d))

noncomputable def split : Lift ≃ₜ Product where
  toFun x := (x 0, (x 1, (x 2, x 3)))
  invFun x := ![x.1, x.2.1, x.2.2.1, x.2.2.2]
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨t,r,x,p⟩; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_fst.comp (continuous_snd.comp continuous_snd)
    · exact continuous_snd.comp (continuous_snd.comp continuous_snd)

noncomputable def shear (ω : ℝ) : Product ≃ₜ Product where
  toFun x := (x.1, (x.2.1, (x.2.2.1, x.2.2.2 + ω * x.1)))
  invFun x := (x.1, (x.2.1, (x.2.2.1, x.2.2.2 - ω * x.1)))
  left_inv x := by rcases x with ⟨t,r,x,p⟩; simp
  right_inv x := by rcases x with ⟨t,r,x,p⟩; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Quotient projection in the untwisted circle coordinates. -/
noncomputable def project (b d ω : ℝ) (x : Lift) : Orbit b d :=
  ((x 0 : AddCircle b), (x 1, (x 2, ((x 3 + ω * x 0 : ℝ) : AddCircle d))))

/-- A local lift of the quotient projection, centered at the regular orbit. -/
noncomputable def orbitPatch (b d ω : ℝ) [Fact (0 < b)] [Fact (0 < d)] :
    PartialHomeomorph Lift (Orbit b d) :=
  (split.trans (shear ω)).toPartialHomeomorph |>.trans
    ((AddCircle.partialHomeomorphCoe b (-b / 2)).prod
      ((PartialHomeomorph.refl ℝ).prod
        ((PartialHomeomorph.refl ℝ).prod (AddCircle.partialHomeomorphCoe d (-d / 2)))))

theorem orbitPatch_apply (b d ω : ℝ) [Fact (0 < b)] [Fact (0 < d)] (x : Lift) :
    orbitPatch b d ω x = project b d ω x := rfl

noncomputable def stationary (b d ω s : ℝ) (z : Orbit b d) : Orbit b d :=
  (z.1 + (s : AddCircle b), (z.2.1, (z.2.2.1, z.2.2.2 + ((ω*s : ℝ) : AddCircle d))))

theorem project_stationary (b d ω : ℝ) (x : Lift) (s : ℝ) :
    project b d ω (x + s • axis (0 : Fin 4)) = stationary b d ω s (project b d ω x) := by
  have h0 : (x + s • axis (0 : Fin 4)) 0 = x 0 + s := by simp [axis]
  have h1 : (x + s • axis (0 : Fin 4)) 1 = x 1 := by simp [axis]
  have h2 : (x + s • axis (0 : Fin 4)) 2 = x 2 := by simp [axis]
  have h3 : (x + s • axis (0 : Fin 4)) 3 = x 3 := by simp [axis]
  simp only [project, stationary, h0, h1, h2, h3]
  have h : x 3 + ω * (x 0 + s) = (x 3 + ω * x 0) + ω * s := by ring
  rw [h, AddCircle.coe_add, AddCircle.coe_add]

/-- In the patch, the stationary orbit has the actual coordinate velocity
\\(\partial_t\), including at points other than the marked orbit. -/
theorem stationary_local_lift (b d ω : ℝ) [Fact (0 < b)] [Fact (0 < d)]
    (x : Lift) (hx : x ∈ (orbitPatch b d ω).source) :
    (fun s => (orbitPatch b d ω).symm (stationary b d ω s (project b d ω x))) =ᶠ[𝓝 0]
      (fun s => x + s • axis (0 : Fin 4)) := by
  have hc : ContinuousAt (fun s : ℝ => x + s • axis (0 : Fin 4)) 0 := by fun_prop
  have he : ∀ᶠ s : ℝ in 𝓝 0, x + s • axis (0 : Fin 4) ∈ (orbitPatch b d ω).source := by
    exact hc.eventually ((orbitPatch b d ω).open_source.mem_nhds (by simpa using hx))
  filter_upwards [he] with s hs
  rw [← project_stationary, ← orbitPatch_apply]
  exact (orbitPatch b d ω).left_inv hs

theorem stationary_local_deriv (b d ω : ℝ) [Fact (0 < b)] [Fact (0 < d)]
    (x : Lift) (hx : x ∈ (orbitPatch b d ω).source) :
    HasDerivAt (fun s => (orbitPatch b d ω).symm (stationary b d ω s (project b d ω x)))
      (axis (0 : Fin 4)) 0 := by
  have hd : HasDerivAt (fun s : ℝ => x + s • axis (0 : Fin 4)) (axis (0 : Fin 4)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (axis (0 : Fin 4))).const_add x
  exact hd.congr_of_eventuallyEq (stationary_local_lift b d ω x hx)

#print axioms orbitPatch
#print axioms project_stationary
#print axioms stationary_local_deriv
end KKM.KerrQuotient
