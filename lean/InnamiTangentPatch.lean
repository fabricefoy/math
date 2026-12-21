import InnamiEmbeddedPatch
import InnamiGeodesics

open Set Filter Metric
open scoped Topology ContDiff

namespace Innami

open KKM.ShortGeodesicChart KKM.ShortSegmentMinimization

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

omit [CompleteSpace E] in
private theorem deriv_mem {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (V : Submodule ℝ E) {f : P → E} {D : P →L[ℝ] E} {x : P}
    (hf : HasFDerivAt f D x) (hV : ∀ᶠ p in 𝓝 x, f p ∈ V) (v : P) : D v ∈ V := by
  let P := V.subtypeL.comp V.orthogonalProjection
  have he : P ∘ f =ᶠ[𝓝 x] f := hV.mono fun z hz =>
    congrArg Subtype.val (Submodule.orthogonalProjection_mem_subspace_eq_self ⟨f z,hz⟩)
  have hD := hf.unique ((P.hasFDerivAt.comp x hf).congr_of_eventuallyEq he.symm)
  rw [hD]
  exact (V.orthogonalProjection (D v)).property

omit [CompleteSpace E] in
/-- A velocity tangent to the linear slice in a straightening chart lies in
the span of the recentered logarithms. -/
theorem tangent_mem_logSpan (Q : Set E) (L : PartialHomeomorph E E)
    (W : Submodule ℝ E) {z : E} (hz : z ∈ L.source) (hzQ : z ∈ Q)
    (hL : DifferentiableAt ℝ L z) (hLi : DifferentiableAt ℝ L.symm (L z))
    (hs : ∀ q ∈ L.source, q ∈ Q ↔ L q ∈ W)
    (lg : E → E) (hlg : HasFDerivAt lg (ContinuousLinearMap.id ℝ E) z)
    (v : E) (hv : fderiv ℝ L z v ∈ W) :
    v ∈ Submodule.span ℝ (lg '' Q) := by
  let l : ℝ → E := fun t => L z + t • fderiv ℝ L z v
  have hl₀ : l 0 = L z := by simp [l]
  have hl : HasDerivAt l (fderiv ℝ L z v) 0 := by
    simpa [l] using (((hasDerivAt_id (0 : ℝ)).smul_const (fderiv ℝ L z v)).const_add (L z))
  let c : ℝ → E := L.symm ∘ l
  have hc₀ : c 0 = z := by simp [c,hl₀,L.left_inv hz]
  have hsrc : ∀ᶠ w in 𝓝 z, w ∈ L.source := L.open_source.mem_nhds hz
  have hcomp : (L.symm ∘ L) =ᶠ[𝓝 z] (id : E → E) :=
    hsrc.mono fun _ h => L.left_inv h
  have hident : fderiv ℝ L.symm (L z) (fderiv ℝ L z v) = v := by
    have h := (hLi.hasFDerivAt.comp z hL.hasFDerivAt).congr_of_eventuallyEq hcomp.symm
    exact DFunLike.congr_fun (h.unique (hasFDerivAt_id z)) v
  have hLi' : HasFDerivAt L.symm (fderiv ℝ L.symm (L z)) (l 0) := hl₀ ▸ hLi.hasFDerivAt
  have hcd : HasDerivAt c v 0 := by
    simpa only [Function.comp_def, hident, c] using hLi'.comp_hasDerivAt 0 hl
  have hlT : ∀ᶠ t in 𝓝 (0 : ℝ), l t ∈ L.target := hl.continuousAt
    (hl₀.symm ▸ L.open_target.mem_nhds (L.map_source hz))
  have hcQ : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ Q := hlT.mono fun t ht => by
    apply (hs _ (L.map_target ht)).mpr
    rw [L.right_inv ht]
    exact W.add_mem ((hs _ hz).mp hzQ) (W.smul_mem _ hv)
  have hf : HasDerivAt (lg ∘ c) v 0 := by
    have hlg' : HasFDerivAt lg (ContinuousLinearMap.id ℝ E) (c 0) := hc₀ ▸ hlg
    simpa using hlg'.comp_hasDerivAt 0 hcd
  have hspan : ∀ᶠ t in 𝓝 0, (lg ∘ c) t ∈ Submodule.span ℝ (lg '' Q) :=
    hcQ.mono fun _ ht => Submodule.subset_span (mem_image_of_mem lg ht)
  simpa using deriv_mem _ hf.hasFDerivAt hspan 1

/-- In the straightening chart, every tangent velocity at any nearby patch
point determines a short two-sided geodesic contained in the patch. -/
theorem patch_geodesically_invariant {A : E × E → E} {p : E}
    {U Q : Set E} (g : ShortExponential A p) (h : RegularNormal g U)
    (hQ : Q ⊆ U) (d : ℕ) (y : E)
    (hp : PatchCenter (fun z v => g.endpoint (z,v)) (pairLog g) Q d y)
    (hm : ∀ z ∈ Q, Module.finrank ℝ (Submodule.span ℝ (pairLog g z '' Q)) ≤ d)
    (L : PartialHomeomorph E E) (W : Submodule ℝ E) (hy : y ∈ L.source)
    (hs : ∀ z ∈ L.source, z ∈ Q ↔ L z ∈ W)
    (hL : ContDiffOn ℝ ∞ L L.source) (hLi : ContDiffOn ℝ ∞ L.symm L.target) :
    ∀ᶠ z in 𝓝 y, z ∈ Q ∩ L.source → ∀ v : E, fderiv ℝ L z v ∈ W →
      ∀ᶠ t : ℝ in 𝓝 0, g.endpoint (z, t • v) ∈ Q ∩ L.source := by
  filter_upwards [regular_patch_short_geodesics g h hQ d y hp hm (L.open_source.mem_nhds hy)]
    with z hrad
  intro hz v hv
  have hdiff := (hL.contDiffAt (L.open_source.mem_nhds hz.2)).differentiableAt (by simp)
  have hdiff' := (hLi.contDiffAt (L.open_target.mem_nhds (L.map_source hz.2))).differentiableAt (by simp)
  have hv' := tangent_mem_logSpan Q L W hz.2 hz.1 hdiff hdiff' hs (pairLog g z)
    (h.logRest z (hQ hz.1)).hasFDerivAt v hv
  exact hrad hz.1 ⟨v,hv'⟩

/-- Radial endpoint containment gives containment of the whole affine
geodesic for every sufficiently small signed tangent velocity. -/
theorem eventually_path_of_eventually_endpoint {A : E × E → E} {p : E}
    (g : ShortExponential A p) (hV : ContDiffAt ℝ 2 (spray A) (p, 0))
    (hq : ∀ x v : E, ∀ s : ℝ, A (x, s • v) = s^2 • A (x,v)) :
    ∃ N ∈ 𝓝 p, IsOpen N ∧ ∀ z ∈ N, ∀ v : E, ∀ K : Set E,
      (∀ᶠ t : ℝ in 𝓝 0, g.endpoint (z,t • v) ∈ K) →
      ∀ᶠ t : ℝ in 𝓝 0, (z,t • v) ∈ g.source ∧
        ∀ s ∈ Icc (0 : ℝ) 1, (g.path (z,t • v) s).1 ∈ K := by
  have hsrc : ∀ᶠ z in 𝓝 (p,(0 : E)), z ∈ g.source :=
    g.source_open.mem_nhds g.rest_mem
  obtain ⟨N₀,hN₀,B,hB,hprod⟩ := mem_nhds_prod_iff.mp
    (hsrc.and (eventually_endpoint_scale g hV hq))
  obtain ⟨N,hNN,hNo,hNp⟩ := _root_.mem_nhds_iff.mp hN₀
  refine ⟨N,hNo.mem_nhds hNp,hNo,?_⟩
  intro z hz v K hk
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hk
  have ht : ContinuousAt (fun t : ℝ => t • v) 0 := continuousAt_id.smul continuousAt_const
  have hb : ∀ᶠ t : ℝ in 𝓝 0, t • v ∈ B := ht (by simpa using hB)
  filter_upwards [hb,ball_mem_nhds (0 : ℝ) hε] with t ht' htε
  have h := hprod (show (z,t • v) ∈ N₀ ×ˢ B from ⟨hNN hz,ht'⟩)
  refine ⟨h.1,fun s hs => ?_⟩
  rw [← h.2 s hs,smul_smul]
  have hst : s * t ∈ ball (0 : ℝ) ε := by
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_mul,abs_of_nonneg hs.1]
    have ht₀ : |t| < ε := by simpa [mem_ball,dist_zero_right,Real.norm_eq_abs] using htε
    exact (mul_le_of_le_one_left (abs_nonneg t) hs.2).trans_lt ht₀
  exact he hst

#print axioms tangent_mem_logSpan
#print axioms patch_geodesically_invariant
#print axioms eventually_path_of_eventually_endpoint

end Innami
