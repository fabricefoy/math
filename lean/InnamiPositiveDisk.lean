import InnamiSeed
import InnamiInterpolation
import InnamiLocalPatch

open Set Filter
open scoped Topology

namespace Innami

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A positive interpolation seed has an open image in the maximal log
    span. All geometric assumptions are explicit: in particular the
    strict endpoint and normal-chart derivatives are supplied. -/
theorem positive_disk_in_span {d : ℕ} (hd : d ≠ 0)
    (V : Submodule ℝ E) (v : Fin d → V)
    (hv : LinearIndependent ℝ v) (hdim : Module.finrank ℝ V = d)
    (Q : Set E) (x : E) (hx : x ∈ Q) (exp log : E → E)
    (hexp0 : exp 0 = x)
    (hexp : HasStrictFDerivAt exp (ContinuousLinearMap.id ℝ E) 0)
    (hlog : HasStrictFDerivAt log (ContinuousLinearMap.id ℝ E) x)
    (L : E →L[ℝ] V) (hL : ∀ w : V, L (w : E) = w)
    (S : ℕ → E × E → E)
    (hS : ∀ n, HasStrictFDerivAt (S n)
      (((n : ℝ) / (n + 1 : ℝ)) • (ContinuousLinearMap.fst ℝ E E) +
        ((n + 1 : ℝ)⁻¹) • (ContinuousLinearMap.snd ℝ E E)) (x, x))
    (hS0 : ∀ n, S n (x, x) = x)
    (hSQ : ∀ n a b, a ∈ Q → b ∈ Q → S n (a, b) ∈ Q)
    {r : ℝ} (hr : 0 < r)
    (hvQ : ∀ i (t : ℝ), t ∈ Ioo 0 r → exp (t • (v i : E)) ∈ Q)
    (hlogQ : ∀ y ∈ Q, log y ∈ V ∧ exp (log y) = y) :
    ∃ p : Fin d → ℝ, p ∈ Set.univ.pi (fun _ => Ioo 0 r) ∧
      (↑(L (log (interpolate x S
        (fun i t => exp (t i • (v i : E))) (List.finRange d) p))) : E) ∈ log '' Q ∧
      ∀ᶠ w : V in 𝓝 (L (log (interpolate x S
        (fun i t => exp (t i • (v i : E))) (List.finRange d) p))),
        exp (w : E) ∈ Q := by
  classical
  let g (i : Fin d) (t : Fin d → ℝ) := exp (t i • (v i : E))
  let g' (i : Fin d) : (Fin d → ℝ) →L[ℝ] E :=
    (ContinuousLinearMap.proj i).smulRight (v i : E)
  have hg0 : ∀ i, g i 0 = x := by intro i; simpa [g] using hexp0
  have hg : ∀ i, HasStrictFDerivAt (g i) (g' i) 0 := by
    intro i
    have h : HasStrictFDerivAt exp (ContinuousLinearMap.id ℝ E)
        (g' i 0) := by simpa using hexp
    simpa [g, g', Function.comp_def] using h.comp 0 (g' i).hasStrictFDerivAt
  let F := interpolate x S g (List.finRange d)
  have hF0 : F 0 = x := interpolate_zero hS0 hg0 _
  have hF : HasStrictFDerivAt F ((d : ℝ)⁻¹ • ∑ i, g' i) 0 :=
    interpolate_fin_strict hS hS0 hg0 hg
  have hlog' : HasStrictFDerivAt log (ContinuousLinearMap.id ℝ E) (F 0) :=
    hF0 ▸ hlog
  have hproj := L.hasStrictFDerivAt.comp 0 (hlog'.comp 0 hF)
  have heq : L.comp ((ContinuousLinearMap.id ℝ E).comp
      ((d : ℝ)⁻¹ • ∑ i, g' i)) = seedLinear v := by
    ext t
    simp [seedLinear, g', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.sum_apply, map_smul, map_sum, hL]
  have hproj' : HasStrictFDerivAt (fun t => L (log (F t))) (seedLinear v) 0 :=
    hproj.congr_fderiv heq
  obtain ⟨hU, hcl⟩ := positive_cube d hr
  have hdata : ∀ t ∈ Set.univ.pi (fun _ : Fin d => Ioo 0 r),
      F t ∈ Q ∧ log (F t) ∈ V ∧ exp (log (F t)) = F t := by
    intro t ht
    have htQ : F t ∈ Q := interpolate_mem hx hSQ
      (fun i => hvQ i _ (ht i (mem_univ i))) _
    exact ⟨htQ, hlogQ _ htQ⟩
  have hinj : Function.Injective (seedLinear v) := seedLinear_injective hd hv
  have hsur : Function.Surjective (seedLinear v) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simpa using hdim.symm)).mp hinj
  let e := ContinuousLinearEquiv.ofBijective (seedLinear v)
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsur)
  have he : (e : (Fin d → ℝ) →L[ℝ] V) = seedLinear v := rfl
  have hp : HasStrictFDerivAt (fun t => L (log (F t))) (e : _ →L[ℝ] V) 0 :=
    he ▸ hproj'
  obtain ⟨p, hpU, hpopen⟩ :=
    exp_span_open_of_positive_seed V Q exp log F L hL e hp hU hcl hdata
  have hpQ := (hdata p hpU).1
  have hpV := (hdata p hpU).2.1
  have hpval : (L (log (F p)) : E) = log (F p) :=
    congrArg Subtype.val (hL ⟨log (F p), hpV⟩)
  exact ⟨p, hpU, ⟨F p, hpQ, hpval.symm⟩, hpopen⟩

end Innami
