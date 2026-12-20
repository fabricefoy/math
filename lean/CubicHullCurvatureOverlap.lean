import ManifoldAffineChord
import CoordinateCurvature

/-! Smooth curvature transport and the differential Bianchi identity at a
normal-coordinate center, for the metric atlases used by the hull theorems. -/

open Filter Set
open scoped Topology

namespace KKM.CubicHullCurvatureOverlap

open CoordinateCurvature CovariantJacobi ManifoldLength

noncomputable section

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev d (a : E) (f : E → F) (x : E) : F := fderiv ℝ f x a

private theorem d_eval {x : E} {u : E → F →L[ℝ] G} {v : E → F}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (a : E) :
    d a (fun y => u y (v y)) x = u x (d a v x) + d a u x (v x) :=
  congrArg (fun L : E →L[ℝ] G => L a) (hu.hasFDerivAt.clm_apply hv.hasFDerivAt).fderiv

private theorem d_add {x : E} {f g : E → F} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (a : E) :
    d a (fun y => f y + g y) x = d a f x + d a g x :=
  congrArg (fun L : E →L[ℝ] F => L a) (fderiv_add hf hg)

private theorem d_sub {x : E} {f g : E → F} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (a : E) :
    d a (fun y => f y - g y) x = d a f x - d a g x :=
  congrArg (fun L : E →L[ℝ] F => L a) (fderiv_sub hf hg)

private theorem d_comp {q : E → E} {f : E → F} {x : E}
    (hq : DifferentiableAt ℝ q x) (hf : DifferentiableAt ℝ f (q x)) (a : E) :
    d a (f ∘ q) x = d (d a q x) f (q x) :=
  congrArg (fun T : E →L[ℝ] F => T a) (hf.hasFDerivAt.comp x hq.hasFDerivAt).fderiv

private theorem d_regular {x : E} {f : E → F} (h : ContDiffAt ℝ 2 f x) (a : E) :
    DifferentiableAt ℝ (d a f) x :=
  (ContinuousLinearMap.apply ℝ F a).differentiableAt.comp x
    ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))

private theorem d_swap {x : E} {f : E → F} (h : ContDiffAt ℝ 2 f x) (a b : E) :
    d a (d b f) x = d b (d a f) x := by
  have hD := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he (a b : E) : d a (d b f) x = fderiv ℝ (fderiv ℝ f) x a b := by
    rw [d_eval hD (differentiableAt_const b)]
    simp [d,fderiv_const]
  rw [he,he]
  exact (h.isSymmSndFDerivAt (by simp)).eq a b

private def along (Γ : Symbols E) (q : E → E) (a : E) (Y : E → E) (x : E) : E :=
  d a Y x + Γ (q x) (d a q x) (Y x)

private theorem along_term {Γ : Symbols E} {q Y : E → E} {x : E}
    (hΓ : DifferentiableAt ℝ Γ (q x)) (hq : ContDiffAt ℝ 2 q x)
    (hY : DifferentiableAt ℝ Y x) (a b : E) :
    d a (fun y => Γ (q y) (d b q y) (Y y)) x =
       Γ (q x) (d b q x) (d a Y x) +
       Γ (q x) (d a (d b q) x) (Y x) +
       fderiv ℝ Γ (q x) (d a q x) (d b q x) (Y x) := by
  have hq' := hq.differentiableAt (by norm_num)
  have hΓq : DifferentiableAt ℝ (Γ ∘ q) x :=
    DifferentiableAt.comp (g := Γ) (f := q) x hΓ hq'
  have hb := d_regular hq b
  change d a (fun y => (Γ ∘ q) y (d b q y) (Y y)) x = _
  rw [d_eval (hΓq.clm_apply hb) hY,d_eval hΓq hb,d_comp hq' hΓ]
  simp only [Function.comp_apply,ContinuousLinearMap.add_apply]
  abel

private theorem along_commutator {Γ : Symbols E} {q Y : E → E} {x : E}
    (hΓ : DifferentiableAt ℝ Γ (q x)) (hq : ContDiffAt ℝ 2 q x)
    (hY : ContDiffAt ℝ 2 Y x) (a b : E) :
    along Γ q a (along Γ q b Y) x - along Γ q b (along Γ q a Y) x =
      riemann Γ (q x) (d a q x) (d b q x) (Y x) := by
  have hterm (c : E) : DifferentiableAt ℝ (fun y => Γ (q y) (d c q y) (Y y)) x :=
    ((DifferentiableAt.comp (g := Γ) (f := q) x hΓ
      (hq.differentiableAt (by norm_num))).clm_apply (d_regular hq c)).clm_apply
      (hY.differentiableAt (by norm_num))
  have hD (u v : E) : d u (along Γ q v Y) x =
      d u (d v Y) x + d u (fun y => Γ (q y) (d v q y) (Y y)) x :=
    d_add (d_regular hY v) (hterm v) u
  change d a (along Γ q b Y) x + Γ (q x) (d a q x) (along Γ q b Y x) -
    (d b (along Γ q a Y) x + Γ (q x) (d b q x) (along Γ q a Y x)) = _
  rw [hD a b,hD b a,along_term hΓ hq (hY.differentiableAt (by norm_num)),
    along_term hΓ hq (hY.differentiableAt (by norm_num)),d_swap hY a b,d_swap hq a b]
  simp only [along,map_add,riemann]
  abel

private theorem along_transport {Γ Λ : Symbols E} {q Y : E → E} {x : E}
    (hq : ContDiffAt ℝ 2 q x)
    (hconn : ∀ a b, fderiv ℝ (fderiv ℝ q) x a b +
      Γ (q x) (fderiv ℝ q x a) (fderiv ℝ q x b) = fderiv ℝ q x (Λ x a b))
    (hY : DifferentiableAt ℝ Y x) (a : E) :
    along Γ q a (fun y => fderiv ℝ q y (Y y)) x =
      fderiv ℝ q x (along Λ id a Y x) := by
  have hJ := (hq.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold along
  rw [d_eval hJ hY]
  have ha : d a id x = a := by simp [d]
  rw [ha,id_eq,map_add,← hconn]
  simp only [d,add_assoc]

/-- Curvature is natural for the nonlinear coordinate transformation law
of an affine connection. The commutator cancels the Hessian terms. -/
theorem riemann_coordinate_change {Γ Λ : Symbols E} {q : E → E} {x : E}
    (hq : ContDiffAt ℝ 3 q x)
    (hn : DifferentiableAt ℝ Λ x) (hm : DifferentiableAt ℝ Γ (q x))
    (hconn : ∀ᶠ y in 𝓝 x, ∀ a b, fderiv ℝ (fderiv ℝ q) y a b +
      Γ (q y) (fderiv ℝ q y a) (fderiv ℝ q y b) = fderiv ℝ q y (Λ y a b))
    (a b c : E) :
    let J := fderiv ℝ q x
    riemann Γ (q x) (J a) (J b) (J c) = J (riemann Λ x a b c) := by
  let Y : E → E := fun _ => c
  let Z : E → E := fun y => fderiv ℝ q y c
  have hq2 : ContDiffAt ℝ 2 q x := hq.of_le (by decide)
  have hZ : ContDiffAt ℝ 2 Z x :=
    (ContinuousLinearMap.apply ℝ E c).contDiff.contDiffAt.comp x (hq.fderiv_right (by norm_num))
  have hfirst (u : E) : along Γ q u Z =ᶠ[𝓝 x] fun y => fderiv ℝ q y (along Λ id u Y y) := by
    filter_upwards [hconn,hq2.eventually (by norm_num)] with y hy hyq
    exact along_transport hyq hy
      (differentiableAt_const c) u
  have hnext (u v : E) : along Γ q u (along Γ q v Z) x =
      fderiv ℝ q x (along Λ id u (along Λ id v Y) x) := by
    have he := hfirst v
    have hEq : along Γ q u (along Γ q v Z) x =
        along Γ q u (fun y => fderiv ℝ q y (along Λ id v Y y)) x := by
      have hde : d u (along Γ q v Z) x = d u (fun y => fderiv ℝ q y (along Λ id v Y y)) x :=
        congrArg (fun T : E →L[ℝ] E => T u) he.fderiv_eq
      change d u (along Γ q v Z) x + Γ (q x) (d u q x) (along Γ q v Z x) =
        d u (fun y => fderiv ℝ q y (along Λ id v Y y)) x +
          Γ (q x) (d u q x) (fderiv ℝ q x (along Λ id v Y x))
      rw [hde,he.self_of_nhds]
    rw [hEq]
    apply along_transport hq2 hconn.self_of_nhds
    have hh : along Λ id v Y = fun y => Λ y v c := by
      funext y
      simp [along,d,Y]
    rw [hh]
    exact (hn.clm_apply (differentiableAt_const v)).clm_apply (differentiableAt_const c)
  have hout := along_commutator hm hq2 hZ a b
  have hin := along_commutator (q := id) (Y := Y) (by simpa using hn)
    contDiffAt_id contDiffAt_const a b
  simp only [d,fderiv_id,ContinuousLinearMap.id_apply,id_eq,Y] at hin
  change _ = fderiv ℝ q x (riemann Λ x a b c)
  rw [← hin,map_sub,← hnext a b,← hnext b a]
  exact hout.symm

/-- Curvature transforms tensorially for the metric atlas. Three derivatives
of the overlap suffice for the connection commutator proof. -/
theorem riemann_overlap {V M ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [TopologicalSpace M]
    (A : MetricAtlas ι V M) {i j : ι} {x : V}
    (hx : x ∈ (A.chart i).target) (hy : (A.chart i).symm x ∈ (A.chart j).source)
    (hq : ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x)
    (hn : DifferentiableAt ℝ (A.metric i).Γ x)
    (hm : DifferentiableAt ℝ (A.metric j).Γ (A.chart j ((A.chart i).symm x)))
    (a b c : V) :
    let q := A.chart j ∘ (A.chart i).symm
    let J := fderiv ℝ q x
    riemann (A.metric j).Γ (q x) (J a) (J b) (J c) = J (riemann (A.metric i).Γ x a b c) := by
  let q := A.chart j ∘ (A.chart i).symm
  let Γ := (A.metric j).Γ
  let Λ := (A.metric i).Γ
  have ht : ∀ᶠ y in 𝓝 x, y ∈ (A.chart i).target := (A.chart i).open_target.mem_nhds hx
  have hs : ∀ᶠ y in 𝓝 x, (A.chart i).symm y ∈ (A.chart j).source :=
    ((A.chart i).continuousOn_symm x hx).continuousAt ht |>.eventually
      ((A.chart j).open_source.mem_nhds hy)
  apply riemann_coordinate_change hq hn hm
  filter_upwards [ht,hs] with y hyi hyj
  exact connection_overlap (A := A) hyi hyj

/-- At a normal center the covariant differential Bianchi identity uses
ordinary directional derivatives of the coordinate curvature. -/
theorem differential_bianchi_at_normal {Γ : Symbols E} {x : E}
    (hΓ : ContDiffAt ℝ 2 Γ x) (hzero : Γ x = 0) (a b c e : E) :
    d a (fun y => riemann Γ y b c e) x + d b (fun y => riemann Γ y c a e) x +
      d c (fun y => riemann Γ y a b e) x = 0 := by
  have hg := hΓ.differentiableAt (by norm_num)
  have h₂ (u : E) : ContDiffAt ℝ 2 (fun y => Γ y u) x :=
    hΓ.clm_apply contDiffAt_const
  have hd (m i j : E) : d m (fun y => riemann Γ y i j e) x =
      d m (d i (fun y => Γ y j)) x e - d m (d j (fun y => Γ y i)) x e := by
    have hterm (u v : E) :
        DifferentiableAt ℝ (fun y => Γ y u (Γ y v e)) x :=
      (hg.clm_apply (differentiableAt_const u)).clm_apply
        ((hg.clm_apply (differentiableAt_const v)).clm_apply (differentiableAt_const e))
    have hzeroTerm (u v : E) : d m (fun y => Γ y u (Γ y v e)) x = 0 := by
      rw [d_eval (hg.clm_apply (differentiableAt_const u))
        ((hg.clm_apply (differentiableAt_const v)).clm_apply (differentiableAt_const e))]
      simp [hzero]
    have hdiff (u v : E) : DifferentiableAt ℝ (fun y => d u (fun z => Γ z v) y e) x :=
      (d_regular (h₂ v) u).clm_apply (differentiableAt_const e)
    have he : (fun y => riemann Γ y i j e) =ᶠ[𝓝 x] fun y =>
        d i (fun z => Γ z j) y e - d j (fun z => Γ z i) y e +
          Γ y i (Γ y j e) - Γ y j (Γ y i e) := by
      filter_upwards [hΓ.eventually (by norm_num)] with y hy
      have h (u v : E) : d u (fun z => Γ z v) y = fderiv ℝ Γ y u v := by
        rw [d_eval (hy.differentiableAt (by norm_num)) (differentiableAt_const v)]
        simp [d,fderiv_const]
      rw [riemann,h,h]
    have hDer : d m (fun y => riemann Γ y i j e) x =
        d m (fun y => d i (fun z => Γ z j) y e - d j (fun z => Γ z i) y e +
          Γ y i (Γ y j e) - Γ y j (Γ y i e)) x :=
      congrArg (fun T : E →L[ℝ] E => T m) he.fderiv_eq
    rw [hDer]
    rw [d_sub (((hdiff i j).sub (hdiff j i)).add (hterm i j)) (hterm j i),
      d_add ((hdiff i j).sub (hdiff j i)) (hterm i j),d_sub (hdiff i j) (hdiff j i),
      hzeroTerm,hzeroTerm,d_eval (d_regular (h₂ j) i) (differentiableAt_const e),
      d_eval (d_regular (h₂ i) j) (differentiableAt_const e)]
    simp [d,fderiv_const]
  rw [hd a b c,hd b c a,hd c a b,d_swap (h₂ c) a b,d_swap (h₂ b) a c,d_swap (h₂ a) b c]
  abel

end
end KKM.CubicHullCurvatureOverlap
