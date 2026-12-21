import ImmersedAffineChords
import NormalAtlasAffineMinimizing

open Set
open scoped ContDiff Topology unitInterval

namespace KKM.ImmersedNormalDistance

open GaussLemma NormalChartLength ManifoldLength AmbientChartDistance
open InterpolationRauch InterpolationTreeClipping NormalAtlasAffineMinimizing
open ImmersedAffineChords

variable {E F M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MetricSpace M]
  [CompleteSpace E] [FiniteDimensional ℝ E] {A : MetricAtlas ι E M}

/-- Length-compatible affine immersions into a global normal chart identify
the model path-length distance with the actual ambient distance. They
also match all ambient minimizing traces to the model affine segment. -/
theorem distance_and_minimizing_trace
    (i : M → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hc : ∀ p, (A.chart (i p)).symm 0 = p) (hsec : NormalAtlasNonpositive A i)
    (p : M) (n : MetricConnection F) (q : F → E)
    (hq : ∀ x ∈ n.domain, ContDiffAt ℝ 2 q x)
    (hconn : ∀ x ∈ n.domain, ∀ a b : F,
      fderiv ℝ (fderiv ℝ q) x a b + (A.metric (i p)).Γ (q x) (fderiv ℝ q x a) (fderiv ℝ q x b) =
        fderiv ℝ q x (n.Γ x a b))
    (hmetric : ∀ x ∈ n.domain, ∀ u v : F,
      (A.metric (i p)).g (q x) (fderiv ℝ q x u) (fderiv ℝ q x v) = n.g x u v)
    {a b : F} (γ : ChartCurve n.domain a b)
    (hγ : IsAffine n γ) :
    let f := (A.chart (i p)).symm ∘ q
    dist (f a) (f b) = piecewiseLengthDistance n.g n.domain a b ∧
      ∀ D : AffineChord A (f a) (f b), D.Minimizing → EqOn D.pos (f ∘ γ.pos) times := by
  let j := i p
  let e := A.chart j
  let m := A.metric j
  let f := e.symm ∘ q
  have hqdom : MapsTo q n.domain m.domain := by
    intro x hx
    change q x ∈ (A.metric j).domain
    rw [A.domain j,show (A.chart j).target = univ from (hi p).target]
    trivial
  have hs (x : M) : x ∈ e.source := by
    rw [show e.source = univ from (hi p).source]; trivial
  have he (x : F) : e (f x) = q x :=
    e.right_inv (by rw [show e.target = univ from (hi p).target]; trivial)
  let toChart {a b : F} (C : ChartCurve m.domain (q a) (q b)) :
      ChartCurve e.target (e (f a)) (e (f b)) :=
    ⟨C.pos,C.vel,C.start.trans (he a).symm,C.finish.trans (he b).symm,
      fun t ht => A.domain j ▸ C.mem ht,C.deriv,C.vel_cont⟩
  obtain ⟨C,hC,hCL,hCpos,_⟩ := map_affine_with_length m n hq hqdom hconn hmetric γ hγ
  let D : AffineChord A (f a) (f b) := AffineChord.ofChart (hs _) (hs _) (toChart C) hC
  have hDlen : D.length = γ.length n.g := hCL
  have hdist : D.length = dist (f a) (f b) := affineChord_length_eq_dist (A := A) i hi hc D
  have hmin : D.Minimizing := affineChord_minimizing (A := A) i hi hc D
  refine ⟨le_antisymm ?_ ?_,?_⟩
  · apply le_csInf
    · obtain ⟨Q,h⟩ := PiecewiseCurve.exists_one_piece γ n.g
      exact ⟨_,Q,h⟩
    · rintro l ⟨P,rfl⟩
      have hpieces (i : Fin P.n) : ∃ C : ChartCurve m.domain (q (P.point i)) (q (P.point (i.val+1))),
          C.length m.g = (P.piece i).length n.g :=
        map_curve_with_length m n hq hqdom hmetric (P.piece i)
      choose C₁ hC₁ using hpieces
      let W : PiecewisePath A (f a) (f b) :=
        ⟨P.n,f ∘ P.point,congrArg f P.start,congrArg f P.finish,
          fun i => ⟨j,hs _,hs _,toChart (C₁ i)⟩⟩
      have hW : W.length = P.length n.g := Finset.sum_congr rfl fun i _ => hC₁ i
      rw [← hdist,← hW]
      exact hmin W
  · rw [← hdist,hDlen]
    apply csInf_le
    · refine ⟨0,?_⟩
      rintro l ⟨P,rfl⟩
      exact Finset.sum_nonneg fun i _ => intervalIntegral.integral_nonneg zero_le_one
        (fun _ _ => Real.sqrt_nonneg _)
    · exact PiecewiseCurve.exists_one_piece γ n.g
  · intro W hW t ht
    have H₁ := global_normal_atlas_minimizing_chord_eq A i hi hc hsec D hmin ⟨t,ht⟩
    have H₂ := global_normal_atlas_minimizing_chord_eq A i hi hc hsec W hW ⟨t,ht⟩
    have heq : W.pos t = D.pos t := H₂.symm.trans H₁
    have ht' : D.pos t = e.symm (C.pos t) := rfl
    rw [heq,ht',hCpos]
    rfl

#print axioms distance_and_minimizing_trace

end KKM.ImmersedNormalDistance
