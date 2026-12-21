import KerrFull

open Filter Set
open scoped Topology
open KKM KKM.ShortGeodesicChart

namespace KerrAmbient

section Germ
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {p : E} {Γ Δ : E → E →L[ℝ] E →L[ℝ] E}

/-- Restrict the source of a short exponential to where the two sprays agree. -/
noncomputable def restrictExponential
    (g : ShortExponential (christoffelAcceleration Γ) p)
    (h : ∀ᶠ x in 𝓝 p, Δ x = Γ x) :
    ShortExponential (christoffelAcceleration Δ) p := by
  classical
  let U : Set E := {x | Δ x = Γ x}
  have hU : U ∈ 𝓝 p := h
  have hn : {z : E × E | ∀ t ∈ Icc (0 : ℝ) 1, (g.path z t).1 ∈ U} ∈ 𝓝 (p, 0) :=
    g.stays_near U hU
  let T := interior {z : E × E | ∀ t ∈ Icc (0 : ℝ) 1, (g.path z t).1 ∈ U}
  have hpT : (p, (0 : E)) ∈ T := mem_interior_iff_mem_nhds.mpr hn
  refine { source := g.source ∩ T
           source_open := g.source_open.inter isOpen_interior
           rest_mem := ⟨g.rest_mem, hpT⟩
           path := g.path
           initial := fun z hz => g.initial z hz.1
           follows := ?_
           continuous_path := g.continuous_path.mono (fun _ hz => ⟨hz.1.1, hz.2⟩)
           stays_near := g.stays_near
           stationary := fun x hx => g.stationary x hx.1
           endpoint_strict := g.endpoint_strict }
  intro z hz t ht
  have he : Δ (g.path z t).1 = Γ (g.path z t).1 :=
    (interior_subset hz.2) t ht
  have hs : spray (christoffelAcceleration Γ) (g.path z t) =
      spray (christoffelAcceleration Δ) (g.path z t) := by
    simp only [spray, christoffelAcceleration, he]
  exact (g.follows z hz.1 t ht).congr_deriv hs

theorem restrictExponential_segment
    (g : ShortExponential (christoffelAcceleration Γ) p)
    (h : ∀ᶠ x in 𝓝 p, Δ x = Γ x) (ab : E × E) (t : ℝ) :
    (restrictExponential g h).segment ab t = g.segment ab t := rfl

end Germ
end KerrAmbient
