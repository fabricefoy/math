import SpraySignedPartners
import CubicHullChordAsymptotic
import SpraySecondStageThicknessHeight

/-! Quadratic transverse expansion of actual chords with moving separated endpoints. -/
open Set Filter Metric
open scoped Topology ContDiff
namespace KKM.SprayGeneralThickness
open ShortGeodesicChart SprayScaledEndpoints SpraySignedPartners
open private height_interpolation_error from CubicHullChordAsymptotic
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {A : E × E → E}
abbrev I := Icc (0 : ℝ) 1

def profile (A : E × E → E) (ν : E →L[ℝ] ℝ) (v : E) := -ν (A (0,v)) / 2

private theorem uniform_acceleration [ProperSpace E] (g : ShortExponential A 0)
    (hom : ∀ (x v : E) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hs : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v)) (ν : E →L[ℝ] ℝ)
    {a b : E} (hne : b ≠ a) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z : ℝ × E × E in 𝓝 (0,a,b), ∀ t ∈ I, t ∈ I → z.1 ≠ 0 →
      let B := scaledBase g z.2.1 z.2.2 (z.1,t)
      |ν (A (z.1 • B.1,B.2)) - ν (A (0,b-a))| < ε := by
  apply (isCompact_Icc (a := (0:ℝ)) (b := 1)).eventually_forall_of_forall_eventually
  intro t ht
  let J : Set ((ℝ × E × E) × ℝ) := {p | p.2 ∈ I ∧ p.1.1 ≠ 0}
  let l := 𝓝[J] ((0,a,b),t)
  have hp : Tendsto id l (𝓝 ((0,a,b),t)) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hj : ∀ᶠ p in l, p.2 ∈ I ∧ p.1.1 ≠ 0 := self_mem_nhdsWithin
  have hB := scaledBase_tendsto g hom hs hp.fst_nhds.fst_nhds (hj.mono fun _ h => h.2)
    hp.fst_nhds.snd_nhds.fst_nhds hp.fst_nhds.snd_nhds.snd_nhds hp.snd_nhds (hj.mono fun _ h => h.1)
  have h := (hp.fst_nhds.fst_nhds.smul hB.fst_nhds).prodMk_nhds hB.snd_nhds
  rw [zero_smul] at h
  have H := ν.continuous.continuousAt.tendsto.comp
    ((hs (b-a) (sub_ne_zero.mpr hne)).continuousAt.tendsto.comp h)
  have hh := eventually_nhdsWithin_iff.mp ((Metric.tendsto_nhds.mp H) ε he)
  filter_upwards [hh] with p h ht hr
  simpa only [Function.comp_apply,id_eq,Real.dist_eq] using h ⟨ht,hr⟩

/-- A uniform bound on the normalized acceleration controls the projected
height error on the entire chord, also for moving endpoints. -/
private theorem projected_error (g : ShortExponential A 0)
    (hom : ∀ (x v : E) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (ν : E →L[ℝ] ℝ) {r : ℝ} (hr : r ≠ 0) {a b : E}
    (hd : (r • a,r • b) ∈ g.segmentDomain) {ε : ℝ} (he : 0 < ε) {v : E}
    (hb : ∀ t ∈ I, let B := scaledBase g a b (r,t)
      |ν (A (r • B.1,B.2)) - ν (A (0,v))| < ε) {t : ℝ} (ht : t ∈ I) :
    |r⁻¹ * ν (scaledBase g a b (r,t)).1 -
      ((1-t) * (r⁻¹ * ν a) + t * (r⁻¹ * ν b) + t*(1-t)*profile A ν v)| ≤ 2 * ε := by
  let z := g.path (g.endpointChart.symm (r • a,r • b))
  let L : E →L[ℝ] ℝ := (r^2)⁻¹ • ν
  have hf (s : ℝ) (hs : s ∈ I) :
      HasDerivWithinAt (fun u => L (z u).1) (L (z s).2) I s :=
    L.hasFDerivAt.comp_hasDerivWithinAt s (g.follows _ hd.1.2 s hs).fst
  have hv (s : ℝ) (hs : s ∈ I) :
      HasDerivWithinAt (fun u => L (z u).2) (L (A (z s))) I s :=
    L.hasFDerivAt.comp_hasDerivWithinAt s (g.follows _ hd.1.2 s hs).snd
  have ha (s : ℝ) (hs : s ∈ I) : |L (A (z s)) + -ν (A (0,v))| ≤ ε := by
    have h := hb s hs
    rw [scaledBase_of_domain g a b hr hd s] at h
    change |ν (A (r • r⁻¹ • (z s).1,r⁻¹ • (z s).2)) - ν (A (0,v))| < ε at h
    rw [smul_inv_smul₀ hr,hom,map_smul,inv_pow,Prod.mk.eta] at h
    simpa only [L,ContinuousLinearMap.smul_apply,sub_eq_add_neg] using h.le
  have h := height_interpolation_error he.le hf hv ha ht
  have h0 : (z 0).1 = r • a := g.segment_zero hd
  have h1 : (z 1).1 = r • b := g.segment_one hd
  rw [h0,h1] at h
  rw [scaledBase_of_domain g a b hr hd t]
  change |r⁻¹ * ν (r⁻¹ • (z t).1) - _| ≤ _
  simp only [L,ContinuousLinearMap.smul_apply,map_smul,smul_eq_mul,profile] at h ⊢
  convert h using 2
  field_simp
  ring

/-- Limit of the quadratic transverse coordinate when both endpoint heights
are known at the same scale. Only the limiting chord must be nonconstant. -/
theorem chord_height [ProperSpace E] {ι : Type*} {l : Filter ι}
    (g : ShortExponential A 0)
    (hom : ∀ (x v : E) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hs : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v)) (ν : E →L[ℝ] ℝ)
    {r : ι → ℝ} (hr : Tendsto r l (𝓝 0)) (hrn : ∀ᶠ i in l, r i ≠ 0)
    {a b : ι → E} {a₀ b₀ : E} (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀))
    (hne : b₀ ≠ a₀) {α β : ℝ}
    (hα : Tendsto (fun i => (r i)⁻¹ * ν (a i)) l (𝓝 α))
    (hβ : Tendsto (fun i => (r i)⁻¹ * ν (b i)) l (𝓝 β))
    {t : ι → ℝ} {t₀ : ℝ} (ht : Tendsto t l (𝓝 t₀)) (hti : ∀ᶠ i in l, t i ∈ I) :
    Tendsto (fun i => (r i)⁻¹ * ν (scaledBase g (a i) (b i) (r i,t i)).1) l
      (𝓝 ((1-t₀)*α + t₀*β + t₀*(1-t₀)*profile A ν (b₀-a₀))) := by
  have hd : Tendsto (fun i => (r i • a i,r i • b i)) l (𝓝 (0,0)) := by
    simpa only [zero_smul] using (hr.smul ha).prodMk_nhds (hr.smul hb)
  have H := (((tendsto_const_nhds (x := (1:ℝ))).sub ht).mul hα).add (ht.mul hβ)
  have H' := H.add ((ht.mul ((tendsto_const_nhds (x := (1:ℝ))).sub ht)).mul
    (tendsto_const_nhds (x := profile A ν (b₀-a₀))))
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hacc := (hr.prodMk_nhds (ha.prodMk_nhds hb)).eventually
    (uniform_acceleration g hom hs ν hne (show 0 < ε/4 by positivity))
  filter_upwards [hacc,hrn,hti,hd.eventually (g.segmentDomain_open.mem_nhds g.segmentDomain_base),
    Metric.tendsto_nhds.mp H' (ε/2) (by positivity)] with i hi hn hit hiD hi'
  have h := projected_error g hom ν hn hiD (show 0 < ε/4 by positivity)
    (v := b₀-a₀) (fun u hu => hi u hu hu hn) hit
  rw [← Real.dist_eq] at h
  exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add_of_le_of_lt h hi').trans_le (by linarith))

end
end KKM.SprayGeneralThickness
