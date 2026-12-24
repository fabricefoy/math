import KKMSubhullSimplex
import Mathlib.Algebra.BigOperators.Field

/-! Compatible simplex maps built from continuous interpolation in the hulls. -/

open Set
open scoped BigOperators Topology unitInterval

namespace KKM.Subhull

noncomputable section

private def cone {n : ℕ} (z : I × stdSimplex ℝ (Fin (n+1))) :
    stdSimplex ℝ (Fin (n+2)) :=
  ⟨Fin.cons z.1.1 (fun i => (1-z.1.1) * z.2.1 i), by
    constructor
    · intro i
      refine Fin.cases z.1.2.1 (fun j => ?_) i
      exact mul_nonneg (sub_nonneg.mpr z.1.2.2) (z.2.2.1 j)
    · rw [Fin.sum_univ_succ,Fin.cons_zero]
      simp only [Fin.cons_succ,← Finset.mul_sum,z.2.2.2,mul_one]
      ring⟩

private theorem continuous_cone {n : ℕ} : Continuous (@cone n) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_subtype_val.comp continuous_fst
  · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))

private theorem cone_surj {n : ℕ} : Function.Surjective (@cone n) := by
  intro p
  have hs : ∑ i : Fin (n+1), p.1 i.succ = 1 - p.1 0 := by
    have h := p.2.2
    rw [Fin.sum_univ_succ] at h
    linarith
  have hle : p.1 0 ≤ 1 := by
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => p.2.1 (Fin.succ i))
    linarith
  let t : I := ⟨p.1 0,p.2.1 0,hle⟩
  by_cases ht : p.1 0 = 1
  · let q : stdSimplex ℝ (Fin (n+1)) := ⟨Pi.single 0 1,fun i => by
      by_cases hi : i = 0 <;> simp [hi,Pi.single_apply],by simp⟩
    refine ⟨(t,q),Subtype.ext (funext fun i => Fin.cases rfl (fun j => ?_) i)⟩
    have hzero : p.1 j.succ = 0 := by
      have h := Finset.single_le_sum (f := fun i : Fin (n+1) => p.1 i.succ)
        (fun i _ => p.2.1 i.succ) (Finset.mem_univ j)
      rw [hs,ht,sub_self] at h
      exact le_antisymm h (p.2.1 j.succ)
    change (1-p.1 0) * q.1 j = p.1 j.succ
    simp [ht,hzero]
  · have hd : 0 < 1-p.1 0 := sub_pos.mpr (lt_of_le_of_ne hle ht)
    let q : stdSimplex ℝ (Fin (n+1)) :=
      ⟨fun i => p.1 i.succ / (1-p.1 0),fun i => div_nonneg (p.2.1 _) hd.le,by
        rw [← Finset.sum_div,hs,div_self hd.ne']⟩
    refine ⟨(t,q),Subtype.ext (funext fun i => Fin.cases rfl (fun j => ?_) i)⟩
    change (1-p.1 0) * (p.1 j.succ/(1-p.1 0)) = p.1 j.succ
    field_simp

private theorem cone_same_height {n : ℕ} {z w : I × stdSimplex ℝ (Fin (n+1))}
    (h : cone z = cone w) : z.1 = w.1 :=
  Subtype.ext (congrArg (fun p : stdSimplex ℝ (Fin (n+2)) => p.1 0) h)

private theorem cone_same_base {n : ℕ} {z w : I × stdSimplex ℝ (Fin (n+1))}
    (h : cone z = cone w) (ht : z.1.1 ≠ 1) : z.2 = w.2 := by
  apply Subtype.ext
  funext i
  have h' := congrArg (fun p : stdSimplex ℝ (Fin (n+2)) => p.1 i.succ) h
  change (1-z.1.1)*z.2.1 i = (1-w.1.1)*w.2.1 i at h'
  rw [← cone_same_height h] at h'
  exact mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm ht)) h'

variable {E : Type*} [TopologicalSpace E]

/-- A continuous interpolation compatible with a family of convex sets. -/
structure HullInterpolation (H : Finset E → Set E) where
  join : E × E × I → E
  continuous_join : Continuous join
  zero : ∀ x y, join (x,y,0) = x
  one : ∀ x y, join (x,y,1) = y
  mono : Monotone H
  label_mem : ∀ {A : Finset E} {x}, x ∈ A → x ∈ H A
  join_mem : ∀ {A : Finset E} {x y}, x ∈ H A → y ∈ H A → ∀ t, join (x,y,t) ∈ H A

/-- The map on each face lands in the hull of the labels of that face. -/
theorem HullInterpolation.exists_face_map {H : Finset E → Set E} (J : HullInterpolation H)
    (n : ℕ) (v : Fin (n+1) → E) [DecidableEq E] :
    ∃ e : stdSimplex ℝ (Fin (n+1)) → E, Continuous e ∧
      ∀ p A, p ∈ Face A → e p ∈ H (A.image v) := by
  induction n with
  | zero =>
    refine ⟨fun _ => v 0,continuous_const,fun p A hp => J.label_mem ?_⟩
    apply Finset.mem_image_of_mem
    by_contra ha
    have he := p.2.2
    simpa [hp 0 ha] using he
  | succ n ih =>
    obtain ⟨f,hf,hm⟩ := ih (v ∘ Fin.succ)
    let g (z : I × stdSimplex ℝ (Fin (n+1))) : E := J.join (f z.2,v 0,z.1)
    have hg : Continuous g :=
      J.continuous_join.comp ((hf.comp continuous_snd).prodMk
        (continuous_const.prodMk continuous_fst))
    let e (p : stdSimplex ℝ (Fin (n+2))) := g (Classical.choose (cone_surj p))
    have he (z : I × stdSimplex ℝ (Fin (n+1))) : e (cone z) = g z := by
      let w := Classical.choose (cone_surj (cone z))
      have hw : cone w = cone z := Classical.choose_spec (cone_surj (cone z))
      have ht := cone_same_height hw
      change J.join (f w.2,v 0,w.1) = J.join (f z.2,v 0,z.1)
      by_cases hz : z.1.1 = 1
      · have h1 : z.1 = (1 : I) := Subtype.ext hz
        rw [ht,h1,J.one,J.one]
      · rw [ht,cone_same_base hw.symm hz]
    have hq := (continuous_cone (n := n)).isClosedMap.isQuotientMap
      continuous_cone cone_surj
    refine ⟨e,hq.continuous_iff.mpr (by convert hg using 1; exact funext he),?_⟩
    intro p A hp
    obtain ⟨z,rfl⟩ := cone_surj p
    rw [he]
    change J.join (f z.2,v 0,z.1) ∈ H (A.image v)
    by_cases hz1 : z.1.1 = 1
    · rw [show z.1 = (1 : I) from Subtype.ext hz1,J.one]
      apply J.label_mem (Finset.mem_image_of_mem _ _)
      by_contra ha
      have hh := hp 0 ha
      change z.1.1 = 0 at hh
      linarith
    · let B : Finset (Fin (n+1)) := Finset.univ.filter fun i => i.succ ∈ A
      have hb : z.2 ∈ Face B := by
        intro i hi
        have ha : i.succ ∉ A := by simpa [B] using hi
        have hh := hp i.succ ha
        change (1-z.1.1)*z.2.1 i = 0 at hh
        exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (Ne.symm hz1))
      have hsub : B.image (v ∘ Fin.succ) ⊆ A.image v := by
        intro x hx
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_image_of_mem v ((Finset.mem_filter.mp hi).2)
      have hfA : f z.2 ∈ H (A.image v) := J.mono hsub (hm z.2 B hb)
      by_cases hz0 : z.1.1 = 0
      · rw [show z.1 = (0 : I) from Subtype.ext hz0,J.zero]
        exact hfA
      · apply J.join_mem hfA (J.label_mem (Finset.mem_image_of_mem _ _))
        by_contra ha
        exact hz0 (hp 0 ha)

end

end KKM.Subhull
