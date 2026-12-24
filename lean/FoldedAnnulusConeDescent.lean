import FoldedAnnulusHopf
import FoldedAnnulusHeightBoundary
import FoldedAnnulusDisjointLoops

/-! Descend a coned nullhomotopy through the actual folded product quotient. -/

open Set Metric
open scoped unitInterval Topology Topology.Homotopy

namespace KKM.FoldedAnnulus.HeightBoundary

open DisjointLoops

noncomputable section

variable {ι : Type} [Fintype ι] [Nonempty ι]

def radialHeight (r : I) (y : Boundary ι) (i : ι) : I :=
  ⟨(1 + (r:ℝ)*y.1 i)/2, by
    have hy := abs_le.mp (abs_coordinate_le y i)
    have hl := mul_le_mul_of_nonneg_left hy.1 r.2.1
    have hu := mul_le_mul_of_nonneg_left hy.2 r.2.1
    constructor <;> linarith only [hl, hu, r.2.2]⟩

def foldedConeMap (a b : ι → ℕ) (r : I) (y : Boundary ι) (u : I^ι) : ProductSpace a b :=
  fun i => squareMap (a i) (b i) (u i) (radialHeight r y i)

private abbrev ConeProduct (ι : Type) [Fintype ι] := I × Boundary ι × I^ι

private def projection (a b : ι → ℕ) (q : ConeProduct ι) : ProductSpace a b :=
  foldedConeMap a b q.1 q.2.1 q.2.2

set_option maxHeartbeats 1000000 in
private theorem continuous_projection (a b : ι → ℕ) : Continuous (projection a b) := by
  apply continuous_pi
  intro i
  have hu : Continuous fun q : ConeProduct ι => q.2.2 i :=
    (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  have ht : Continuous fun q : ConeProduct ι => radialHeight q.1 q.2.1 i := by
    apply Continuous.subtype_mk
    change Continuous fun q : ConeProduct ι => (1+(q.1:ℝ)*q.2.1.1 i)/2
    have hr : Continuous (fun q : ConeProduct ι => (q.1:ℝ)) := continuous_subtype_val.comp continuous_fst
    have hy : Continuous (fun q : ConeProduct ι => q.2.1.1 i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
    exact (continuous_const.add (hr.mul hy)).div_const _
  have hm := (continuous_squareMap (a i) (b i)).comp (hu.prodMk ht)
  exact hm

private theorem projection_surjective (a b : ι → ℕ) : Function.Surjective (projection a b) := by
  intro x
  choose s hs using fun i => squareMap_surjective (a i) (b i) (x i)
  let v (i : ι) : ℝ := 2*(s i).2.1-1
  have hv : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
    rw [Real.norm_eq_abs, abs_le]
    dsimp [v]
    constructor <;> linarith only [(s i).2.2.1,(s i).2.2.2]
  obtain ⟨y,hy⟩ : ∃ y : Boundary ι, ‖v‖ • y.1 = v := by
    by_cases hz : v = 0
    · have hnorm : ‖(fun _ : ι => (1:ℝ))‖ = 1 := by simp
      refine ⟨⟨fun _ => 1, mem_sphere_zero_iff_norm.mpr hnorm⟩, ?_⟩
      simp [hz]
    · have hn := norm_pos_iff.mpr hz
      let w : ι → ℝ := ‖v‖⁻¹ • v
      have hw : ‖w‖ = 1 := by
        rw [show w = ‖v‖⁻¹ • v from rfl, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne']
      refine ⟨⟨w, mem_sphere_zero_iff_norm.mpr hw⟩, ?_⟩
      change ‖v‖ • (‖v‖⁻¹ • v) = v
      rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  refine ⟨(⟨‖v‖, norm_nonneg v, hv⟩, y, fun i => (s i).1), ?_⟩
  funext i
  have ht : radialHeight ⟨‖v‖, norm_nonneg v, hv⟩ y i = (s i).2 := by
    apply Subtype.ext
    have him := congrFun hy i
    change ‖v‖ * y.1 i = 2*(s i).2.1-1 at him
    change (1+‖v‖ * y.1 i)/2 = (s i).2.1
    linarith only [him]
  change squareMap (a i) (b i) (s i).1
    (radialHeight ⟨‖v‖, norm_nonneg v, hv⟩ y i) = x i
  rw [ht]
  exact hs i

theorem exists_boundary_lift (a b : ι → ℕ) {x : ProductSpace a b}
    (htop : ∃ i, x i ∈ top (a i) (b i)) :
    ∃ (y : Boundary ι) (u : I^ι), foldedConeMap a b 1 y u = x := by
  obtain ⟨⟨r,y,u⟩,hx⟩ := projection_surjective a b x
  obtain ⟨i,hi⟩ := htop
  rw [← hx] at hi
  change (1 + (r:ℝ)*y.1 i)/2 = 1 at hi
  have h := mul_le_mul_of_nonneg_left (abs_le.mp (abs_coordinate_le y i)).2 r.2.1
  have hr : r = 1 := Subtype.ext (show (r:ℝ) = 1 by linarith only [hi,h,r.2.2])
  subst r
  exact ⟨y,u,hx⟩

private theorem angle_eq_or_endpoints {u v : I}
    (h : Circle.exp ((2*Real.pi)*(u:ℝ)) = Circle.exp ((2*Real.pi)*(v:ℝ))) :
    u = v ∨ ((u = 0 ∨ u = 1) ∧ (v = 0 ∨ v = 1)) := by
  obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp h
  have hp : (2*Real.pi) ≠ 0 := by positivity
  have huv : (u:ℝ) = (v:ℝ) + (k:ℝ) := by
    apply mul_left_cancel₀ hp
    rw [hk]
    ring
  have hlo : (-1:ℤ) ≤ k := by exact_mod_cast (by linarith only [huv,u.2.1,v.2.2] : (-1:ℝ) ≤ k)
  have hhi : k ≤ (1:ℤ) := by exact_mod_cast (by linarith only [huv,u.2.2,v.2.1] : (k:ℝ) ≤ 1)
  have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases hcases with h | h | h <;> subst k <;> norm_num at huv
  · exact Or.inr ⟨Or.inl (Subtype.ext (show (u:ℝ) = 0 by linarith only [huv,u.2.1,v.2.2])),
      Or.inr (Subtype.ext (show (v:ℝ) = 1 by linarith only [huv,u.2.1,v.2.2]))⟩
  · exact Or.inl (Subtype.ext huv)
  · exact Or.inr ⟨Or.inr (Subtype.ext (show (u:ℝ) = 1 by linarith only [huv,u.2.2,v.2.1])),
      Or.inl (Subtype.ext (show (v:ℝ) = 0 by linarith only [huv,u.2.2,v.2.1]))⟩

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {p : Punctured E}

/-- A nullhomotopy of a boundary family fills the actual quotient if its
last-time values respect the folded identifications. -/
theorem extend_by_cone (a b : ι → ℕ) (L : MapLoop ι (Boundary ι) E p)
    (hL : GenLoop.Homotopic (GenLoop.const : MapLoop ι (Boundary ι) E p) L)
    (hfold : ∀ (y : Boundary ι) (u v : I^ι),
      foldedConeMap a b 1 y u = foldedConeMap a b 1 y v → L u y = L v y) :
    ∃ V : C(ProductSpace a b, Punctured E),
      ∀ (y : Boundary ι) (u : I^ι), V (foldedConeMap a b 1 y u) = L u y := by
  obtain ⟨H⟩ := hL
  let P := projection a b
  let eval (q : ConeProduct ι) := H (q.1,q.2.2) q.2.1
  have hc : Continuous eval :=
    continuous_eval.comp ((H.continuous.comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).prodMk
        (continuous_fst.comp continuous_snd))
  have hzero (y : Boundary ι) (u : I^ι) : eval (0,y,u) = p := by
    change H (0,u) y = _
    rw [H.apply_zero]
    rfl
  have hone (y : Boundary ι) (u : I^ι) : eval (1,y,u) = L u y := by
    change H (1,u) y = _
    rw [H.apply_one]
    rfl
  have hbound (r : I) (y : Boundary ι) (u : I^ι) (hu : u ∈ Cube.boundary ι) :
      eval (r,y,u) = p := by
    change H (r,u) y = _
    rw [H.eq_fst _ hu]
    rfl
  have hfiber {x y : ConeProduct ι} (h : P x = P y) : eval x = eval y := by
    obtain ⟨r,w,u⟩ := x
    obtain ⟨t,z,v⟩ := y
    have hrad (i : ι) := (project_eq_iff (a i) (b i) _ _).mp (congrFun h i)
    have ht (i : ι) : radialHeight r w i = radialHeight t z i := (hrad i).1
    have hv : (r:ℝ) • w.1 = (t:ℝ) • z.1 := by
      funext i
      have he := congrArg Subtype.val (ht i)
      change (1+(r:ℝ)*w.1 i)/2 = (1+(t:ℝ)*z.1 i)/2 at he
      change (r:ℝ)*w.1 i = (t:ℝ)*z.1 i
      linarith only [he]
    have hrt : r = t := by
      apply Subtype.ext
      have hh := congrArg norm hv
      simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg r.2.1,
        abs_of_nonneg t.2.1, norm_boundary] using hh
    subst t
    by_cases hz : r = 0
    · subst r
      rw [hzero,hzero]
    have hwz : w = z := Subtype.ext ((smul_right_injective (ι → ℝ)
      (fun h => hz (Subtype.ext h))) hv)
    subst z
    by_cases ht1 : r = 1
    · subst r
      rw [hone,hone]
      exact hfold _ _ _ h
    by_cases huv : u = v
    · subst v
      rfl
    obtain ⟨i, hi⟩ := Function.ne_iff.mp huv
    have hmem : (radialHeight r w i : ℝ) ∈ Ioo 0 1 := by
      have hr : (r:ℝ) < 1 := lt_of_le_of_ne r.2.2 (fun he => ht1 (Subtype.ext he))
      have hw := abs_le.mp (abs_coordinate_le w i)
      have h₁ := mul_le_mul_of_nonneg_left hw.1 r.2.1
      have h₂ := mul_le_mul_of_nonneg_left hw.2 r.2.1
      change 0 < (1+(r:ℝ)*w.1 i)/2 ∧ (1+(r:ℝ)*w.1 i)/2 < 1
      constructor <;> linarith only [hr,h₁,h₂]
    have he := (hrad i).2
    simp only [if_neg hmem.1.ne', if_neg hmem.2.ne] at he
    have hend := (angle_eq_or_endpoints he).resolve_left hi
    rw [hbound _ _ _ ⟨i,hend.1⟩, hbound _ _ _ ⟨i,hend.2⟩]
  have hs := projection_surjective a b
  have hp := continuous_projection a b
  have hq := hp.isClosedMap.isQuotientMap hp hs
  let f (x : ProductSpace a b) := eval ((hs x).choose)
  have hf (q : ConeProduct ι) : f (P q) = eval q := hfiber (hs (P q)).choose_spec
  have hfc : Continuous f := hq.continuous_iff.mpr (by
    change Continuous (f ∘ P)
    rw [show f ∘ P = eval from funext hf]
    exact hc)
  exact ⟨⟨f,hfc⟩, fun y u => (hf (1,y,u)).trans (hone y u)⟩

end

end KKM.FoldedAnnulus.HeightBoundary
