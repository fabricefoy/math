import ChenTeoDiskGluing

open Set Filter
open ChenTeo.CollapsedOrbit
open scoped Topology ContDiff
namespace ChenTeo.DiskGluing
noncomputable section

theorem analytic_sqrt {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have h : AnalyticAt ℝ (fun y : ℝ => Real.exp (Real.log y / 2)) x :=
    analyticAt_rexp.comp ((analyticAt_log hx).div analyticAt_const (by norm_num))
  apply h.congr
  filter_upwards [Ioi_mem_nhds hx] with y hy
  rw [Real.exp_half, Real.exp_log hy]

theorem analytic_norm {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℝ (fun w : ℂ => ‖w‖) z := by
  have hn : 0 < z.re*z.re + z.im*z.im := by
    rw [← Complex.normSq_apply, Complex.normSq_pos]
    exact hz
  have h : AnalyticAt ℝ (fun w : ℂ => w.re*w.re + w.im*w.im) z :=
    ((Complex.reCLM.analyticAt z).mul (Complex.reCLM.analyticAt z)).add
      ((Complex.imCLM.analyticAt z).mul (Complex.imCLM.analyticAt z))
  have hh := (analytic_sqrt hn).comp (f := fun w : ℂ => w.re*w.re+w.im*w.im) h
  simpa only [Function.comp_def, Complex.norm_def, Complex.normSq_apply] using hh

theorem analytic_unit {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℝ unit z := by
  exact (analyticAt_id.div
    (Complex.ofRealCLM.analyticAt _ |>.comp (analytic_norm hz))
    (by exact_mod_cast (norm_ne_zero_iff.mpr hz)))

theorem analytic_unitInv {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℝ unitInv z := by
  exact ((Complex.ofRealCLM.analyticAt _).comp (analytic_norm hz)).div analyticAt_id hz

theorem analytic_flip {d : ℝ} {z : ℂ} (hz : z ≠ 0) (hd : ‖z‖^2 < d) :
    AnalyticAt ℝ (flip d) z := by
  have h : AnalyticAt ℝ (fun w : ℂ => d-‖w‖^2) z :=
    analyticAt_const.sub ((analytic_norm hz).pow 2)
  exact (((Complex.ofRealCLM.analyticAt _).comp ((analytic_sqrt (sub_pos.mpr hd)).comp
    (f := fun w : ℂ => d-‖w‖^2) h)).mul
    (analytic_unit hz))

theorem analytic_leftRight {p : ℂ × ℂ} (hz : p.1 ≠ 0) (hd : ‖p.1‖^2 < widthX) :
    AnalyticAt ℝ leftRight p := by
  unfold leftRight
  have hf : AnalyticAt ℝ (fun q : ℂ × ℂ => flip widthX q.1) p :=
    (analytic_flip hz hd).comp analyticAt_fst
  have hg : AnalyticAt ℝ (fun q : ℂ × ℂ => unit q.1*q.2) p :=
    ((analytic_unit hz).comp analyticAt_fst).mul analyticAt_snd
  exact hf.prod hg

theorem analytic_rightLeft {p : ℂ × ℂ} (hz : p.1 ≠ 0) (hd : ‖p.1‖^2 < widthX) :
    AnalyticAt ℝ rightLeft p := by
  unfold rightLeft
  have hf : AnalyticAt ℝ (fun q : ℂ × ℂ => flip widthX q.1) p :=
    (analytic_flip hz hd).comp analyticAt_fst
  have hg : AnalyticAt ℝ (fun q : ℂ × ℂ => unitInv q.1*q.2) p :=
    ((analytic_unitInv hz).comp analyticAt_fst).mul analyticAt_snd
  exact hf.prod hg

theorem analytic_rightUpper {p : ℂ × ℂ} (hz : p.2 ≠ 0) (hd : ‖p.2‖^2 < widthY) :
    AnalyticAt ℝ rightUpper p := by
  unfold rightUpper
  have hf : AnalyticAt ℝ (fun q : ℂ × ℂ => unitInv q.2*q.1) p :=
    ((analytic_unitInv hz).comp analyticAt_snd).mul analyticAt_fst
  have hg : AnalyticAt ℝ (fun q : ℂ × ℂ => flip widthY q.2) p :=
    (analytic_flip hz hd).comp analyticAt_snd
  exact hf.prod hg

theorem analytic_upperRight {p : ℂ × ℂ} (hz : p.2 ≠ 0) (hd : ‖p.2‖^2 < widthY) :
    AnalyticAt ℝ upperRight p := by
  unfold upperRight
  have hf : AnalyticAt ℝ (fun q : ℂ × ℂ => unit q.2*q.1) p :=
    ((analytic_unit hz).comp analyticAt_snd).mul analyticAt_fst
  have hg : AnalyticAt ℝ (fun q : ℂ × ℂ => flip widthY q.2) p :=
    (analytic_flip hz hd).comp analyticAt_snd
  exact hf.prod hg

#print axioms analytic_leftRight
#print axioms analytic_rightLeft
#print axioms analytic_rightUpper
#print axioms analytic_upperRight
end
end ChenTeo.DiskGluing
