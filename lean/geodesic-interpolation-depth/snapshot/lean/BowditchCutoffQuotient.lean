import BowditchAnderson

open Filter Real
open scoped Topology

namespace KKM.BowditchAnderson

/-- Derivatives of a quotient, expressed using the identity Q = H A. -/
theorem quotient_chord_jets {Q A : ℝ → ℝ} {t : ℝ} (hA : 0 < A t)
    (hq : ∀ᶠ s in 𝓝 t, HasDerivAt Q (deriv Q s) s)
    (ha : ∀ᶠ s in 𝓝 t, HasDerivAt A (deriv A s) s)
    (hqq : HasDerivAt (deriv Q) (deriv (deriv Q) t) t)
    (haa : HasDerivAt (deriv A) (deriv (deriv A) t) t) :
    let H (s : ℝ) := Q s/A s
    (∀ᶠ s in 𝓝 t, HasDerivAt H (deriv H s) s) ∧
    HasDerivAt (deriv H) (deriv (deriv H) t) t ∧
    deriv H t * A t = deriv Q t-H t*deriv A t ∧
    deriv (deriv H) t * A t =
      deriv (deriv Q) t - 2*deriv H t*deriv A t - H t*deriv (deriv A) t := by
  let H (s : ℝ) := Q s/A s
  have hpos : ∀ᶠ s in 𝓝 t, 0 < A s :=
    ha.self_of_nhds.continuousAt (lt_mem_nhds hA)
  have hd : ∀ᶠ s in 𝓝 t, HasDerivAt H (deriv H s) s := by
    filter_upwards [hpos,hq,ha] with s hp hq' ha'
    have hh := hq'.div ha' hp.ne'
    exact hh.deriv ▸ hh
  have hE : ∀ᶠ s in 𝓝 t, deriv H s = (deriv Q s-H s*deriv A s)/A s := by
    filter_upwards [hpos,hq,ha] with s hp hq' ha'
    rw [(hq'.div ha' hp.ne').deriv]
    dsimp [H]
    field_simp [hp.ne']
    left
    ring
  let U (s : ℝ) := deriv Q s-H s*deriv A s
  let u' := deriv (deriv Q) t - (deriv H t*deriv A t + H t*deriv (deriv A) t)
  have hU : HasDerivAt U u' t := by
    exact hqq.sub (hd.self_of_nhds.mul haa)
  have h₂ := (hU.div ha.self_of_nhds hA.ne').congr_of_eventuallyEq hE
  have hv : deriv H t * A t = deriv Q t-H t*deriv A t := by
    rw [hE.self_of_nhds,div_mul_cancel₀ _ hA.ne']
  refine ⟨hd,h₂.deriv ▸ h₂,hv,?_⟩
  rw [h₂.deriv]
  have he : U t = deriv H t*A t := hv.symm
  rw [he]
  change ((u' * A t - deriv H t * A t * deriv A t) / A t^2) * A t = _
  rw [div_mul_eq_mul_div]
  apply (div_eq_iff (pow_ne_zero _ hA.ne')).mpr
  dsimp only [u']
  ring

end KKM.BowditchAnderson
