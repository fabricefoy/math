import KleinAffineChords
import Mathlib.Analysis.InnerProductSpace.ProdL2

open Set
open scoped Topology

namespace KKM.KleinProductModel

open GaussLemma NormalChartLength ManifoldLength
open ContinuousLinearMap

set_option maxSynthPendingDepth 12
set_option synthInstance.maxSize 512

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

abbrev Model (H : Type*) := WithLp 2 (H × ℝ)

noncomputable def coords : Model H ≃L[ℝ] H × ℝ := WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ
noncomputable def base : Model H →L[ℝ] H := (fst ℝ H ℝ).comp coords.toContinuousLinearMap
noncomputable def height : Model H →L[ℝ] ℝ := (snd ℝ H ℝ).comp coords.toContinuousLinearMap
noncomputable def baseIncl : H →L[ℝ] Model H := coords.symm.toContinuousLinearMap.comp (inl ℝ H ℝ)

@[simp] theorem base_apply (x : Model H) : base x = x.1 := rfl
@[simp] theorem height_apply (x : Model H) : height x = x.2 := rfl
@[simp] theorem baseIncl_apply (x : H) : baseIncl x = (x,0) := rfl

private noncomputable def liftPair :
    (H →L[ℝ] H →L[ℝ] ℝ) →L[ℝ] Model H →L[ℝ] Model H →L[ℝ] ℝ :=
  ((compL ℝ (Model H) H (Model H →L[ℝ] ℝ)).flip base).comp
    (compL ℝ H (H →L[ℝ] ℝ) (Model H →L[ℝ] ℝ)
      ((compL ℝ (Model H) H ℝ).flip base))

private noncomputable def linePair : Model H →L[ℝ] Model H →L[ℝ] ℝ :=
  height.smulRight height

private noncomputable def symLift (Γ : H →L[ℝ] H →L[ℝ] H) :
    Model H →L[ℝ] Model H →L[ℝ] Model H :=
  (((compL ℝ (Model H) H (Model H)).flip base).comp
    ((compL ℝ H H (Model H)) baseIncl)).comp (Γ.comp base)

theorem symLift_apply (Γ : H →L[ℝ] H →L[ℝ] H) (u v : Model H) :
    symLift Γ u v = (Γ u.1 v.1,0) := rfl

/-- The direct product of the Klein connection and the Euclidean line. -/
noncomputable def connection (k : ℝ) : MetricConnection (Model H) := by
  let m : MetricConnection H := RealSpaceFormChart.model k
  let h (x : Model H) := liftPair (m.g (base x)) + linePair
  let dh (x : Model H) := liftPair.comp ((m.dg (base x)).comp base)
  let Γ (x : Model H) := symLift (m.Γ (base x))
  have hpair (x u v : Model H) : h x u v = m.g x.1 u.1 v.1 + u.2*v.2 := rfl
  have hdiff (x u v w : Model H) : dh x u v w = m.dg x.1 u.1 v.1 w.1 := rfl
  refine ⟨base ⁻¹' m.domain,h,Γ,dh,?_,?_,?_,?_⟩
  · intro x hx
    have hbase : HasFDerivAt base (base : Model H →L[ℝ] H) x := (base (H := H)).hasFDerivAt
    have hb := (m.deriv (base x) hx).comp x hbase
    have hl : HasFDerivAt liftPair
        (liftPair : (H →L[ℝ] H →L[ℝ] ℝ) →L[ℝ] Model H →L[ℝ] Model H →L[ℝ] ℝ)
        (m.g (base x)) := (liftPair (H := H)).hasFDerivAt
    exact (hl.comp x hb).add_const linePair
  · intro x hx u v
    rw [hpair,hpair,m.symmetric _ (show x.1 ∈ m.domain from hx) u.1 v.1,mul_comm u.2 v.2]
  · intro x hx u v
    dsimp only [Γ]
    rw [symLift_apply,symLift_apply,m.torsion_free _ hx]
  · intro x hx u v w
    rw [hdiff,hpair,hpair]
    simp [Γ,symLift_apply,m.compatible x.1 hx u.1 v.1 w.1]

@[simp] theorem domain_iff (k : ℝ) (x : Model H) :
    x ∈ (connection k).domain ↔ x.1 ∈ RealSpaceFormChart.domain k := Iff.rfl

theorem pairing (k : ℝ) (x u v : Model H) :
    (connection k).g x u v = (RealSpaceFormChart.model k).g x.1 u.1 v.1 + u.2*v.2 := rfl

theorem symbols (k : ℝ) (x u v : Model H) :
    (connection k).Γ x u v = ((RealSpaceFormChart.model k).Γ x.1 u.1 v.1,0) := rfl

theorem exists_affine_chord (k : ℝ) (hk : k < 0)
    {a b : Model H} (ha : a ∈ (connection k).domain) (hb : b ∈ (connection k).domain) :
    ∃ C : ChartCurve (connection k).domain a b, IsAffine (connection k) C := by
  obtain ⟨γ,hγ⟩ := KleinAffineChords.exists_affine_chord k hk ((domain_iff k a).mp ha) ((domain_iff k b).mp hb)
  let l := b.2-a.2
  let line (t : ℝ) := a.2 + t*l
  let pos (t : ℝ) : Model H := (γ.pos t,line t)
  let vel (t : ℝ) : Model H := (γ.vel t,l)
  have hl (t : ℝ) : HasDerivAt line l t := by
    simpa [line] using ((hasDerivAt_id t).mul_const l).const_add a.2
  have hd (t : ℝ) (ht : t ∈ times) : HasDerivWithinAt pos (vel t) times t :=
    coords.symm.hasFDerivAt.comp_hasDerivWithinAt t ((γ.deriv t ht).prodMk (hl t).hasDerivWithinAt)
  have hv (t : ℝ) (ht : t ∈ times) :
      HasDerivWithinAt vel (-((connection k).Γ (pos t) (vel t) (vel t))) times t := by
    have hl := hasDerivWithinAt_const t times l
    have hh := coords.symm.hasFDerivAt.comp_hasDerivWithinAt t ((hγ t ht).prodMk hl)
    rw [symbols]
    change HasDerivWithinAt vel (-((RealSpaceFormChart.model k).Γ (γ.pos t) (γ.vel t) (γ.vel t), (0:ℝ)) : Model H) times t
    simpa only [Prod.neg_mk,neg_zero] using hh
  refine ⟨⟨pos,vel,?_,?_,fun t ht => (domain_iff k _).mpr (γ.mem ht),hd,
    fun t ht => (hv t ht).continuousWithinAt⟩,hv⟩
  · change (γ.pos 0,line 0) = a
    simp [γ.start,line]
  · change (γ.pos 1,line 1) = b
    simp [γ.finish,line,l]

#print axioms connection
#print axioms exists_affine_chord

end KKM.KleinProductModel
