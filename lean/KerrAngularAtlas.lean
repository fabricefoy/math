import KerrSphereMiddle

open Set Filter
open scoped Topology ContDiff
namespace KKM.KerrBolt

abbrev PoleSign := {ε : ℝ // ε*ε=1}

noncomputable def spherePolePairChart (e : PoleSign) :
    PartialHomeomorph AngularSphere (ℝ × ℝ) :=
  (spherePoleChart e.val e.property).trans
    Complex.equivRealProdCLM.toHomeomorph.toPartialHomeomorph

abbrev AngularIndex := PoleSign ⊕ ℝ

noncomputable def angularChart : AngularIndex → PartialHomeomorph AngularSphere (ℝ × ℝ)
  | .inl e => spherePolePairChart e
  | .inr ψ => sphereMiddleChart ψ

theorem angularChart_covers (p : AngularSphere) : ∃ i, p ∈ (angularChart i).source := by
  rcases sphereCharts_cover p with ⟨e,he,hp⟩ | ⟨ψ,hp⟩
  · refine ⟨.inl ⟨e,he⟩, ?_⟩
    simpa [angularChart, spherePolePairChart, PartialHomeomorph.trans_source] using hp
  · exact ⟨.inr ψ,hp⟩

theorem polePairChart_read (e : PoleSign) (p : AngularSphere) :
    spherePolePairChart e p = sphereXY p := rfl

theorem polePairChart_target (e : PoleSign) (z : ℝ × ℝ) :
    z ∈ (spherePolePairChart e).target ↔ z.1^2+z.2^2 < 1 := by
  simp only [spherePolePairChart, PartialHomeomorph.trans_target]
  change (True ∧ ‖Complex.equivRealProdCLM.symm z‖ < 1) ↔ _
  simp only [true_and]
  have h : ‖Complex.equivRealProdCLM.symm z‖^2 = z.1^2+z.2^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change z.1*z.1 + z.2*z.2 = _
    ring
  constructor <;> intro hz
  · nlinarith [norm_nonneg (Complex.equivRealProdCLM.symm z)]
  · nlinarith [norm_nonneg (Complex.equivRealProdCLM.symm z)]

theorem polePairChart_inverse (e : PoleSign) (z : ℝ × ℝ)
    (hz : z.1^2+z.2^2 < 1) :
    ((spherePolePairChart e).symm z).val =
      (Complex.mk z.1 z.2, e.val*Real.sqrt (1-z.1^2-z.2^2)) := by
  have ht := (polePairChart_target e z).2 hz
  change (poleInverse e.val e.property (Complex.equivRealProdCLM.symm z)).val = _
  have hn : ‖Complex.equivRealProdCLM.symm z‖ < 1 := by
    exact (show True ∧ ‖Complex.equivRealProdCLM.symm z‖ < 1 from ht).2
  rw [poleInverse_val _ _ _ hn]
  have hh : ‖Complex.equivRealProdCLM.symm z‖^2 = z.1^2+z.2^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change z.1*z.1 + z.2*z.2 = _
    ring
  rw [hh]
  congr 2
  ring

theorem middle_to_pole_formula (e : PoleSign) (ψ : ℝ) (y : ℝ × ℝ)
    (hy : y.1*y.1 < 1) :
    spherePolePairChart e ( (sphereMiddleChart ψ).symm y) = diskFromMiddle y.1 y.2 := by
  change sphereXY (middleWrite y) = _
  simp [sphereXY, middleWrite_val _ hy]

theorem pole_to_middle_formula (e : PoleSign) (ψ : ℝ) (z : ℝ × ℝ)
    (hz : z.1^2+z.2^2 < 1) :
    sphereMiddleChart ψ ((spherePolePairChart e).symm z) = middleFromDisk e.val ψ z := by
  have h := polePairChart_inverse e z hz
  change middleRead ψ ((spherePolePairChart e).symm z) = _
  have hxy : sphereXY ((spherePolePairChart e).symm z) = z := by
    change ( ((spherePolePairChart e).symm z).val.1.re,
      ((spherePolePairChart e).symm z).val.1.im) = z
    rw [h]
  unfold middleRead middleFromDisk
  rw [hxy,h]
  congr 2
  congr 1
  ring

theorem angularChart_transition_smooth (i j : AngularIndex) (z : ℝ × ℝ)
    (hz : z ∈ (angularChart i).target)
    (hj : (angularChart i).symm z ∈ (angularChart j).source) :
    ContDiffAt ℝ ⊤ ((angularChart j) ∘ (angularChart i).symm) z := by
  cases i with
  | inl e =>
    cases j with
    | inl d =>
      have he : ((angularChart (.inl d)) ∘ (angularChart (.inl e)).symm) =ᶠ[𝓝 z] id := by
        filter_upwards [(angularChart (.inl e)).open_target.mem_nhds hz] with w hw
        change spherePolePairChart d ((spherePolePairChart e).symm w) = w
        rw [polePairChart_read, ← polePairChart_read e]
        exact (spherePolePairChart e).right_inv hw
      exact contDiffAt_id.congr_of_eventuallyEq he
    | inr ψ =>
      have hz' := (polePairChart_target e z).1 hz
      have hxy : sphereXY ((spherePolePairChart e).symm z) = z :=
        (polePairChart_read e _).symm.trans ((spherePolePairChart e).right_inv hz)
      have hd : 0 < diskDot ψ z := by
        change 0 < diskDot ψ (sphereXY ((spherePolePairChart e).symm z)) at hj
        rwa [hxy] at hj
      have he : ((angularChart (.inr ψ)) ∘ (angularChart (.inl e)).symm) =ᶠ[𝓝 z]
          middleFromDisk e.val ψ := by
        filter_upwards [(spherePolePairChart e).open_target.mem_nhds hz] with w hw
        exact pole_to_middle_formula e ψ w ((polePairChart_target e w).1 hw)
      exact (middleFromDisk_smooth e.val ψ z hz' hd).congr_of_eventuallyEq he
  | inr ψ =>
    have hz' : z.1*z.1 < 1 := hz.1
    cases j with
    | inl e =>
      have he : ((angularChart (.inl e)) ∘ (angularChart (.inr ψ)).symm) =ᶠ[𝓝 z]
          (fun w => diskFromMiddle w.1 w.2) := by
        filter_upwards [(sphereMiddleChart ψ).open_target.mem_nhds hz] with w hw
        exact middle_to_pole_formula e ψ w hw.1
      exact (diskFromMiddle_smooth z.1 z.2 hz').congr_of_eventuallyEq he
    | inr φ =>
      have hd : 0 < diskDot φ (diskFromMiddle z.1 z.2) := by
        change 0 < diskDot φ (sphereXY (middleWrite z)) at hj
        simpa [sphereXY, middleWrite_val _ hz'] using hj
      let f : (ℝ × ℝ) → ℝ × ℝ := fun w =>
        (w.1, φ + Real.arctan (diskCross φ (diskFromMiddle w.1 w.2) /
          diskDot φ (diskFromMiddle w.1 w.2)))
      have he : ((angularChart (.inr φ)) ∘ (angularChart (.inr ψ)).symm) =ᶠ[𝓝 z] f := by
        filter_upwards [(sphereMiddleChart ψ).open_target.mem_nhds hz] with w hw
        change middleRead φ (middleWrite w) = f w
        simp [middleRead, f, sphereXY, middleWrite_val _ hw.1]
      have hs : ContDiffAt ℝ ⊤ (fun w : ℝ × ℝ => diskFromMiddle w.1 w.2) z :=
        diskFromMiddle_smooth z.1 z.2 hz'
      have hdot : ContDiffAt ℝ ⊤ (diskDot φ) (diskFromMiddle z.1 z.2) :=
        (contDiffAt_const.mul contDiffAt_fst).add (contDiffAt_const.mul contDiffAt_snd)
      have hcross : ContDiffAt ℝ ⊤ (diskCross φ) (diskFromMiddle z.1 z.2) :=
        (contDiffAt_const.mul contDiffAt_fst).add (contDiffAt_const.mul contDiffAt_snd)
      have hdot' : ContDiffAt ℝ ⊤ (fun w => diskDot φ (diskFromMiddle w.1 w.2)) z :=
        hdot.comp (f := fun w : ℝ × ℝ => diskFromMiddle w.1 w.2) z hs
      have hcross' : ContDiffAt ℝ ⊤ (fun w => diskCross φ (diskFromMiddle w.1 w.2)) z :=
        hcross.comp (f := fun w : ℝ × ℝ => diskFromMiddle w.1 w.2) z hs
      have hf : ContDiffAt ℝ ⊤ f z :=
        contDiffAt_fst.prodMk (contDiffAt_const.add
          (Real.contDiff_arctan.contDiffAt.comp z
            (hcross'.div hdot' hd.ne')))
      exact hf.congr_of_eventuallyEq he

#print axioms angularChart_covers
#print axioms angularChart_transition_smooth

end KKM.KerrBolt
