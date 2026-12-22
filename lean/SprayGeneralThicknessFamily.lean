import SprayGeneralThicknessSmooth
import QuarticFinslerBox

/-! The two-edge family over a fixed horizontal coordinate. -/
open Set Filter Metric
open scoped Topology ContDiff
namespace KKM.SprayGeneralThickness
open ShortGeodesicChart SprayScaledEndpoints SpraySignedPartners QuarticFinslerThickness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {A : E × E → E}
abbrev W := Plane × ℝ

def left (w : W) := w.1.1 / (1-w.2)
def right (w : W) := w.1.2 / w.2
def Good (w : W) := w.2 ∈ Ioo (0:ℝ) 1 ∧ left w ∈ Ioo (0:ℝ) 1 ∧ right w ∈ Ioo (0:ℝ) 1

theorem good_near {w : W} (h : Good w) : ∀ᶠ y in 𝓝 w, Good y := by
  have hs : ContinuousAt left w := continuousAt_fst.fst.div
    (continuousAt_const.sub continuousAt_snd) (sub_ne_zero.mpr h.1.2.ne')
  have hu : ContinuousAt right w := continuousAt_fst.snd.div continuousAt_snd h.1.1.ne'
  exact (continuousAt_snd.eventually (isOpen_Ioo.mem_nhds h.1)).and
    ((hs.eventually (isOpen_Ioo.mem_nhds h.2.1)).and (hu.eventually (isOpen_Ioo.mem_nhds h.2.2)))

def edge (g : ShortExponential A 0) (U : E) (r t : ℝ) :=
  (scaledBase g 0 U (r,t)).1

def family (g : ShortExponential A 0) (U V : E) (r : ℝ) (w : W) :=
  (scaledBase g (edge g U r (left w)) (edge g V r (right w)) (r,w.2)).1

@[simp] theorem edge_zero (g : ShortExponential A 0) (U : E) (t : ℝ) :
    edge g U 0 t = t • U := by simp [edge]

variable {U V : E} {π : E →L[ℝ] Plane}

omit [CompleteSpace E] in
theorem nonzero_pair (hU : π U = (1,0)) (hV : π V = (0,1)) :
    U ≠ 0 ∧ V ≠ 0 := by
  constructor
  · rintro rfl; simpa using congrArg Prod.fst hU
  · rintro rfl; simpa using congrArg Prod.snd hV

omit [CompleteSpace E] in
theorem separated (hU : π U = (1,0)) (hV : π V = (0,1)) {w : W} (hw : Good w) :
    right w • V ≠ left w • U := by
  intro h
  have he := congrArg (fun v => (π v).1) h
  simp only [map_smul,hU,hV,Prod.smul_fst,smul_eq_mul,mul_zero,mul_one] at he
  exact hw.2.1.1.ne he

theorem flat (g : ShortExponential A 0) (hU : π U = (1,0)) (hV : π V = (0,1))
    {w : W} (hw : Good w) : π (family g U V 0 w) = w.1 := by
  have h1 := hw.1.1.ne'
  have h2 := sub_ne_zero.mpr hw.1.2.ne'
  simp only [family,edge_zero,scaledBase_zero,map_add,map_sub,map_smul,hU,hV]
  ext <;> simp [left,right] <;> field_simp
  ring

variable [FiniteDimensional ℝ E]

theorem family_smooth (g : ShortExponential A 0)
    (hom : ∀ (x v : E) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hs : SmoothOffRest A) (hU : π U = (1,0)) (hV : π V = (0,1))
    {w : W} (hw : Good w) :
    ContDiffAt ℝ 1 (fun q : ℝ × W => family g U V q.1 q.2) (0,w) := by
  obtain ⟨hu,hv⟩ := nonzero_pair hU hV
  have hL : ContDiffAt ℝ ∞ left w := contDiffAt_fst.fst.div
    (contDiffAt_const.sub contDiffAt_snd) (sub_ne_zero.mpr hw.1.2.ne')
  have hR : ContDiffAt ℝ ∞ right w := contDiffAt_fst.snd.div contDiffAt_snd hw.1.1.ne'
  have hx : ContDiffAt ℝ ∞ (fun q : ℝ × W => edge g U q.1 (left q.2)) (0,w) := by
    have H := (scaledBase_smooth g hom hs 0 U hu hw.2.1).fst.comp ((0:ℝ),w)
      (contDiffAt_fst.prodMk (hL.comp ((0:ℝ),w) contDiffAt_snd))
    exact H
  have hy : ContDiffAt ℝ ∞ (fun q : ℝ × W => edge g V q.1 (right q.2)) (0,w) := by
    have H := (scaledBase_smooth g hom hs 0 V hv hw.2.2).fst.comp ((0:ℝ),w)
      (contDiffAt_fst.prodMk (hR.comp ((0:ℝ),w) contDiffAt_snd))
    exact H
  have hne : edge g V 0 (right w) ≠ edge g U 0 (left w) := by
    rw [edge_zero,edge_zero]; exact separated hU hV hw
  have hj := join_smooth g hom hs _ _ hne hw.1
  exact (hj.comp ((0:ℝ),w) ((contDiffAt_fst.prodMk (hx.prodMk hy)).prodMk
    contDiffAt_snd.snd)).of_le (WithTop.coe_le_coe.mpr le_top)

def raw (P : E → ℝ) (U V : E) (w : W) : ℝ :=
  (1-w.2)*(left w*(1-left w)*P U) + w.2*(right w*(1-right w)*P V) +
    w.2*(1-w.2)*P (right w • V - left w • U)

/-- The height limit allows the horizontal argument to move while taking
the limit. Thus it also applies after the horizontal inverse. -/
theorem family_height (g : ShortExponential A 0)
    (hom : ∀ (x v : E) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hs : SmoothOffRest A) (hU : π U = (1,0)) (hV : π V = (0,1))
    (ν : E →L[ℝ] ℝ) (hu : ν U = 0) (hv : ν V = 0)
    {c : Plane} {t : ℝ} (hw : Good (c,t)) :
    Tendsto (fun q : ℝ × Plane => q.1⁻¹ * ν (family g U V q.1 (q.2,t)))
      (𝓝[>] 0 ×ˢ 𝓝 c) (𝓝 (raw (profile A ν) U V (c,t))) := by
  let l := 𝓝[>] (0:ℝ) ×ˢ 𝓝 c
  have hr : Tendsto (fun q : ℝ × Plane => q.1) l (𝓝 0) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hrn : ∀ᶠ q in l, q.1 ≠ 0 :=
    (tendsto_fst.eventually (self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0))).mono
      fun _ h => ne_of_gt h
  have hz : Tendsto (fun q : ℝ × Plane => q.2) l (𝓝 c) := tendsto_snd
  have hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v) := by
    obtain ⟨R,hR,h⟩ := hs
    exact fun v hn => (h 0 v (by simpa using hR) hn).of_le (WithTop.coe_le_coe.mpr le_top)
  have hh (X : E) (hn : X ≠ 0) (hν : ν X = 0) {s : ℝ × Plane → ℝ} {s₀ : ℝ}
      (h : Tendsto s l (𝓝 s₀)) (hi : s₀ ∈ Ioo (0:ℝ) 1) :
      Tendsto (fun q => edge g X q.1 (s q)) l (𝓝 (s₀ • X)) ∧
      Tendsto (fun q => q.1⁻¹ * ν (edge g X q.1 (s q))) l
        (𝓝 (s₀*(1-s₀)*profile A ν X)) := by
    have hI := (h.eventually (isOpen_Ioo.mem_nhds hi)).mono fun _ h => Ioo_subset_Icc_self h
    have hp := scaledBase_tendsto g hom hC hr hrn (tendsto_const_nhds (x := (0:E)))
      (tendsto_const_nhds (x := X)) h hI
    have H := chord_height g hom hC ν hr hrn (tendsto_const_nhds (x := (0:E)))
      (tendsto_const_nhds (x := X)) hn (α := 0) (β := 0)
      (by simp) (by simp [hν]) h hI
    exact ⟨by simpa only [edge,sub_zero,zero_add] using hp.fst_nhds,
      by simpa only [edge,sub_zero,mul_zero,zero_add] using H⟩
  obtain ⟨hU',hV'⟩ := nonzero_pair hU hV
  have hx := hh U hU' hu (hz.fst_nhds.div_const (1-t)) hw.2.1
  have hy := hh V hV' hv (hz.snd_nhds.div_const t) hw.2.2
  exact chord_height g hom hC ν hr hrn hx.1 hy.1 (separated hU hV hw) hx.2 hy.2
    (tendsto_const_nhds (x := t)) (Eventually.of_forall fun _ => Ioo_subset_Icc_self hw.1)

end
end KKM.SprayGeneralThickness
