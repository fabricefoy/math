import ComplexHyperbolicPlaneTransfer
import FubiniStudyTrap

/-! Intrinsic complex projective planes and their ambient trapping balls. -/

open Complex Set
open scoped ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization unitInterval

namespace KKM.FubiniStudy

open HullStageDescent ComplexHullBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable local instance {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    MetricSpace (ℙ ℂ F) := metricSpace

section Inclusion

variable (P : Submodule ℂ E)

/-- The inclusion of the projectivization of a complex subspace. -/
def includeRay : (ℙ ℂ P) → ℙ ℂ E :=
  Projectivization.map P.subtype P.subtype_injective

private def includeUnit (u : UnitLift P) : UnitLift E := ⟨(u.val : E),u.property⟩

@[simp] theorem includeRay_ray (u : UnitLift P) :
    includeRay P (ray u) = ray (includeUnit P u) := rfl

theorem fsDist_includeRay (a b : ℙ ℂ P) :
    fsDist (includeRay P a) (includeRay P b) = fsDist a b := by
  conv_lhs => rw [← ray_unitRep a,← ray_unitRep b]
  rw [includeRay_ray,includeRay_ray,fsDist_ray]
  have h := fsDist_ray (unitRep a) (unitRep b)
  rw [ray_unitRep,ray_unitRep] at h
  exact h.symm

theorem isometry_includeRay : Isometry (includeRay P) := by
  intro a b
  rw [edist_dist,edist_dist]
  exact congrArg ENNReal.ofReal (fsDist_includeRay P a b)

/-- The same distance fraction defines the short minimizing chord in the
subspace and the ambient projective space. -/
theorem includeRay_chordInterp {a b : ℙ ℂ P} (h : fsDist a b < Real.pi/2) (t : I) :
    includeRay P (chordInterp a b t) = chordInterp (includeRay P a) (includeRay P b) t := by
  have h' : fsDist (includeRay P a) (includeRay P b) < Real.pi/2 := by
    rwa [fsDist_includeRay]
  apply ((chordInterp_eq_iff_distances h' t).mpr ?_).symm
  simpa only [fsDist_includeRay] using (chordInterp_eq_iff_distances h t).mp rfl

theorem mem_range_includeRay_of_unitRep {x : ℙ ℂ E} (hx : (unitRep x : E) ∈ P) :
    x ∈ range (includeRay P) := by
  let u : UnitLift P := ⟨⟨unitRep x,hx⟩,(unitRep x).property⟩
  exact ⟨ray u,(includeRay_ray P u).trans (ray_unitRep x)⟩

theorem shortConvex_preimage_includeRay {S : Set (ℙ ℂ E)} (hS : ShortConvex S) :
    ShortConvex (includeRay P ⁻¹' S) := by
  intro a u ho L hL hs ha hb t ht
  let b := ray (circleLift a u ho L)
  let s : I := ⟨t/L, div_nonneg ht.1 hL.le, (div_le_one hL).mpr ht.2⟩
  have hd : fsDist (ray a) b = L := fsDist_circle_zero _ _ ho hL.le hs.le
  have h := chordInterp_mem_shortConvex hS
    (show includeRay P (ray a) ∈ S from ha) (show includeRay P b ∈ S from hb)
    (by rwa [fsDist_includeRay,hd]) s
  rw [← includeRay_chordInterp P (by rwa [hd]) s,
    chordInterp_of_circle a u ho hL hs] at h
  have he : (s : ℝ)*L = t := div_mul_cancel₀ t hL.ne'
  rwa [he] at h

end Inclusion

private theorem fsDist_le_iff_cos {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (u v : UnitLift F) {r : ℝ} (hr₀ : 0 ≤ r) (hrπ : r ≤ Real.pi) :
    fsDist (ray u) (ray v) ≤ r ↔ Real.cos r ≤ ‖⟪(u : F),(v : F)⟫_ℂ‖ := by
  rw [← cos_fsDist_ray]
  constructor
  · exact fun h => Real.cos_le_cos_of_nonneg_of_le_pi (fsDist_nonneg _ _) hrπ h
  · intro h
    by_contra! he
    exact (not_lt_of_ge h)
      (Real.cos_lt_cos_of_nonneg_of_le_pi hr₀
        ((fsDist_le_half_pi _ _).trans (by linarith [Real.pi_pos])) he)

section ProjectedCenter

variable [FiniteDimensional ℂ E]

/-- The intrinsic section of a nonempty ambient ball is exactly a ball about
the normalized orthogonal projection of its center, with an adjusted radius. -/
theorem preimage_ball_includeRay (P : Submodule ℂ E) (O : UnitLift E)
    {r : ℝ} (hr : r < Real.pi/2) {x : ℙ ℂ P} (hx : fsDist (ray O) (includeRay P x) ≤ r) :
    ∃ hU : P.orthogonalProjection (O : E) ≠ 0,
      let A := normalizeLift (P.orthogonalProjection (O : E)) hU
      let ρ := Real.arccos (Real.cos r / ‖P.orthogonalProjection (O : E)‖)
      0 ≤ ρ ∧ ρ ≤ r ∧ ((O : E) ∉ P → ρ < r) ∧
        includeRay P ⁻¹' {p | fsDist (ray O) p ≤ r} = {p | fsDist (ray A) p ≤ ρ} := by
  let U := P.orthogonalProjection (O : E)
  let u := ‖U‖
  have hr₀ := (fsDist_nonneg _ _).trans hx
  have hrπ : r ≤ Real.pi := by linarith [Real.pi_pos]
  have hcos : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hr⟩
  have hp (v : P) : ⟪U,v⟫_ℂ = ⟪(O : E),(v : E)⟫_ℂ :=
    P.inner_orthogonalProjection_eq_of_mem_right v O
  have hx' : fsDist (ray O) (ray (includeUnit P (unitRep x))) ≤ r := by
    simpa only [← includeRay_ray,ray_unitRep] using hx
  have hlow : Real.cos r ≤ u := calc
    Real.cos r ≤ ‖⟪(O : E),(includeUnit P (unitRep x) : E)⟫_ℂ‖ :=
      (fsDist_le_iff_cos _ _ hr₀ hrπ).mp hx'
    _ ≤ u := by
      change ‖⟪(O : E),((unitRep x).val : E)⟫_ℂ‖ ≤ _
      rw [← hp]
      simpa only [(unitRep x).property,mul_one] using norm_inner_le_norm (𝕜 := ℂ) U (unitRep x).val
  have hu : 0 < u := hcos.trans_le hlow
  have hu₁ : u ≤ 1 := calc
    u ≤ ‖P.orthogonalProjection‖ * ‖(O : E)‖ := P.orthogonalProjection.le_opNorm _
    _ ≤ 1 := by rw [O.property,mul_one]; exact P.orthogonalProjection_norm_le
  have hU : U ≠ 0 := norm_ne_zero_iff.mp hu.ne'
  let A := normalizeLift U hU
  let ρ := Real.arccos (Real.cos r/u)
  have hd : 0 ≤ Real.cos r/u := div_nonneg hcos.le hu.le
  have hd' : Real.cos r/u ≤ 1 := (div_le_one hu).mpr hlow
  have hρ : ρ ≤ r := by
    rw [← Real.arccos_cos hr₀ hrπ]
    exact Real.arccos_le_arccos ((le_div_iff₀ hu).mpr (by nlinarith))
  have hstrict (hO : (O : E) ∉ P) : ρ < r := by
    have he : (O : E) - (U : E) ≠ 0 :=
      sub_ne_zero.mpr (fun e => hO (e.symm ▸ U.property))
    have hp := P.orthogonalProjectionFn_norm_sq (O : E)
    rw [Submodule.orthogonalProjectionFn_eq,O.property,one_mul] at hp
    change 1 = ‖(O : E) - (U : E)‖ * ‖(O : E) - (U : E)‖ + u*u at hp
    have hu_lt : u < 1 := by
      have hn := norm_pos_iff.mpr he
      by_contra! h
      nlinarith [mul_pos hn hn]
    rw [← Real.arccos_cos hr₀ hrπ]
    apply Real.arccos_lt_arccos (by linarith) _ hd'
    apply (lt_div_iff₀ hu).mpr
    simpa only [mul_one] using mul_lt_mul_of_pos_left hu_lt hcos
  refine ⟨hU,Real.arccos_nonneg _,hρ,hstrict,?_⟩
  ext p
  rw [← ray_unitRep p]
  change fsDist (ray O) (includeRay P (ray (unitRep p))) ≤ r ↔
    fsDist (ray A) (ray (unitRep p)) ≤ ρ
  rw [includeRay_ray,fsDist_le_iff_cos _ _ hr₀ hrπ,
    fsDist_le_iff_cos _ _ (Real.arccos_nonneg _) (hρ.trans hrπ)]
  have hA : (A : P) = (↑u⁻¹ : ℂ) • U := rfl
  rw [hA,inner_smul_left,conj_ofReal,norm_mul,norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hu.le),hp,
    show Real.cos ρ = Real.cos r/u from Real.cos_arccos (by linarith) hd']
  simp only [div_eq_inv_mul]
  exact ⟨fun h => mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hu.le),
    fun h => le_of_mul_le_mul_left h (inv_pos.mpr hu)⟩

end ProjectedCenter

/-- With all generators trapped below the projective cut radius, every
ambient stage is the image of the corresponding intrinsic stage. -/
theorem image_stage_includeRay (P : Submodule ℂ E) (G : Set (ℙ ℂ P))
    (o : ℙ ℂ E) {r : ℝ} (hr : r < Real.pi/4)
    (hball : ShortConvex {p | fsDist o p ≤ r})
    (hG : includeRay P '' G ⊆ {p | fsDist o p ≤ r}) (n : ℕ) :
    includeRay P '' stage chordInterp G n = stage chordInterp (includeRay P '' G) n := by
  let f := includeRay P
  have htrap : ∀ n, stage chordInterp (f '' G) n ⊆ {p | fsDist o p ≤ r} :=
    fun n => (subset_iUnion _ n).trans (chordHull_subset hball (by linarith) (fun _ h => h) hG)
  have hshort {a b : ℙ ℂ P} (ha : fsDist o (f a) ≤ r)
      (hb : fsDist o (f b) ≤ r) : fsDist a b < Real.pi/2 := by
    have h := fsDist_triangle (f a) o (f b)
    rw [fsDist_comm (f a) o,fsDist_includeRay] at h
    linarith
  change f '' stage chordInterp G n = stage chordInterp (f '' G) n
  induction n with
  | zero => rfl
  | succ n ih =>
    have hm (p : ℙ ℂ P) (hp : p ∈ stage chordInterp G n) : f p ∈ stage chordInterp (f '' G) n :=
      ih ▸ ⟨p,hp,rfl⟩
    have hc (a b : ℙ ℂ P) (ha : a ∈ stage chordInterp G n)
        (hb : b ∈ stage chordInterp G n) (s : I) :
        f (chordInterp a b s) = chordInterp (f a) (f b) s :=
      includeRay_chordInterp P (hshort (htrap n (hm a ha)) (htrap n (hm b hb))) s
    ext x
    constructor
    · rintro ⟨w,hw,rfl⟩
      rcases hw with hw | ⟨a,ha,b,hb,s,rfl⟩
      · exact Or.inl (hm w hw)
      · exact Or.inr ⟨f a,hm a ha,f b,hm b hb,s,(hc a b ha hb s).symm⟩
    · rintro (hx | ⟨a,ha,b,hb,s,rfl⟩)
      · obtain ⟨w,hw,rfl⟩ := ih.symm ▸ hx
        exact ⟨w,Or.inl hw,rfl⟩
      · obtain ⟨a',ha',rfl⟩ := ih.symm ▸ ha
        obtain ⟨b',hb',rfl⟩ := ih.symm ▸ hb
        exact ⟨chordInterp a' b' s,Or.inr ⟨a',ha',b',hb',s,rfl⟩,hc a' b' ha' hb' s⟩

theorem image_hull_includeRay (P : Submodule ℂ E) (G : Set (ℙ ℂ P))
    (o : ℙ ℂ E) {r : ℝ} (hr : r < Real.pi/4)
    (hball : ShortConvex {p | fsDist o p ≤ r})
    (hG : includeRay P '' G ⊆ {p | fsDist o p ≤ r}) :
    includeRay P '' hull chordInterp G = hull chordInterp (includeRay P '' G) := by
  simp only [hull,image_iUnion,image_stage_includeRay P G o hr hball hG]

theorem isCompact_hull_includeRay_iff (P : Submodule ℂ E) (G : Set (ℙ ℂ P))
    (o : ℙ ℂ E) {r : ℝ} (hr : r < Real.pi/4)
    (hball : ShortConvex {p | fsDist o p ≤ r})
    (hG : includeRay P '' G ⊆ {p | fsDist o p ≤ r}) :
    IsCompact (hull chordInterp (includeRay P '' G)) ↔ IsCompact (hull chordInterp G) := by
  rw [← image_hull_includeRay P G o hr hball hG]
  exact (isometry_includeRay P).isEmbedding.isInducing.isCompact_iff.symm

/-- A complex two-plane containing an arbitrary triple, including degenerate triples. -/
theorem exists_complexPlane [FiniteDimensional ℂ E] (hd : 3 ≤ Module.finrank ℂ E)
    (x y z : ℙ ℂ E) :
    ∃ (P : Submodule ℂ E), Module.finrank ℂ P = 3 ∧
      ∃ a b c : ℙ ℂ P, includeRay P a = x ∧ includeRay P b = y ∧ includeRay P c = z := by
  classical
  let s : Finset E := {((unitRep x : E)),((unitRep y : E)),((unitRep z : E))}
  let D := Submodule.span ℂ (s : Set E)
  have hcard : s.card ≤ 3 := calc
    s.card ≤ ({(unitRep y : E),(unitRep z : E)} : Finset E).card + 1 := Finset.card_insert_le _ _
    _ ≤ (({(unitRep z : E)} : Finset E).card + 1) + 1 :=
      Nat.add_le_add_right (Finset.card_insert_le _ _) _
    _ = 3 := by simp
  obtain ⟨P,hDP,hP⟩ := extendSubspace D 3 ((finrank_span_finset_le_card s).trans hcard) hd
  have hx : (unitRep x : E) ∈ P := hDP (Submodule.subset_span (by simp [s]))
  have hy : (unitRep y : E) ∈ P := hDP (Submodule.subset_span (by simp [s]))
  have hz : (unitRep z : E) ∈ P := hDP (Submodule.subset_span (by simp [s]))
  obtain ⟨a,ha⟩ := mem_range_includeRay_of_unitRep P hx
  obtain ⟨b,hb⟩ := mem_range_includeRay_of_unitRep P hy
  obtain ⟨c,hc⟩ := mem_range_includeRay_of_unitRep P hz
  exact ⟨P,hP,a,b,c,ha,hb,hc⟩

private theorem exists_projected_trap [FiniteDimensional ℂ E] (P : Submodule ℂ E)
    (o : ℙ ℂ E) {r : ℝ} (hr : r < Real.pi/4)
    (hball : ShortConvex {p | fsDist o p ≤ r}) (G : Set (ℙ ℂ P)) (hG₀ : G.Nonempty)
    (hG : includeRay P '' G ⊆ {p | fsDist o p ≤ r}) :
    ∃ (q : ℙ ℂ P) (ρ : ℝ), ρ < Real.pi/4 ∧
      ShortConvex {p | fsDist q p ≤ ρ} ∧ G ⊆ {p | fsDist q p ≤ ρ} := by
  obtain ⟨x,hx⟩ := hG₀
  have hhalf : r < Real.pi/2 := by linarith [Real.pi_pos]
  have hx' : fsDist o (includeRay P x) ≤ r := hG ⟨x,hx,rfl⟩
  obtain ⟨hU,h⟩ := preimage_ball_includeRay P (unitRep o)
    (x := x) hhalf (by simpa only [ray_unitRep] using hx')
  obtain ⟨_,hρ,_,h⟩ := h
  rw [ray_unitRep] at h
  refine ⟨ray (normalizeLift (P.orthogonalProjection (unitRep o : E)) hU),
    _,hρ.trans_lt hr,?_,?_⟩
  · rw [← h]
    exact shortConvex_preimage_includeRay P hball
  · rw [← h]
    exact fun p hp => hG ⟨p,hp,rfl⟩

/-- A totally real projective two-plane, with its real form taken inside
its own three-dimensional complex span. -/
def InTotallyRealProjectivePlane (S : Set E) : Prop :=
  ∃ W : Submodule ℝ E, Module.finrank ℝ W = 3 ∧
    Module.finrank ℂ (Submodule.span ℂ (W : Set E)) = 3 ∧
    (∀ u ∈ W, ∀ v ∈ W, (firstSlotForm u v).im = 0) ∧
    ∀ u ∈ S, ∃ k : ℂ, k ≠ 0 ∧ k • u ∈ W

private theorem unitRep_includeRay (P : Submodule ℂ E) (a : ℙ ℂ P) :
    ∃ k : ℂ, k ≠ 0 ∧ (unitRep (includeRay P a) : E) = k • ((unitRep a).val : E) := by
  have h : ray (unitRep (includeRay P a)) = ray (includeUnit P (unitRep a)) := by
    rw [ray_unitRep,← includeRay_ray,ray_unitRep]
  obtain ⟨k,hk,_,e⟩ := unit_lifts_same_ray _ _ h
  exact ⟨k,hk,e⟩

private theorem gramCycle_includeRay_real_iff (P : Submodule ℂ E) (a b c : ℙ ℂ P) :
    (gramCycle firstSlotForm (unitRep (includeRay P a) : E)
      (unitRep (includeRay P b) : E) (unitRep (includeRay P c) : E)).im = 0 ↔
    (gramCycle firstSlotForm (unitRep a : P) (unitRep b : P) (unitRep c : P)).im = 0 := by
  obtain ⟨k,hk,ea⟩ := unitRep_includeRay P a
  obtain ⟨l,hl,eb⟩ := unitRep_includeRay P b
  obtain ⟨m,hm,ec⟩ := unitRep_includeRay P c
  rw [ea,eb,ec,gramCycle_phase,im_ofReal_mul,mul_eq_zero]
  exact or_iff_right (mul_ne_zero
    (mul_ne_zero (normSq_pos.mpr hk).ne' (normSq_pos.mpr hl).ne')
    (normSq_pos.mpr hm).ne')

private theorem real_plane_gram {a b c : E} (h : InTotallyRealProjectivePlane {a,b,c}) :
    (gramCycle firstSlotForm a b c).im = 0 := by
  obtain ⟨W,_,_,hW,hS⟩ := h
  obtain ⟨k,hk,ha⟩ := hS a (by simp)
  obtain ⟨l,hl,hb⟩ := hS b (by simp)
  obtain ⟨m,hm,hc⟩ := hS c (by simp)
  have e : (gramCycle firstSlotForm (k • a) (l • b) (m • c)).im = 0 := by
    rw [gramCycle,mul_im,mul_im,hW _ ha _ hb,hW _ hb _ hc,hW _ hc _ ha]
    ring
  rw [gramCycle_phase,im_ofReal_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero
    (mul_ne_zero (normSq_pos.mpr hk).ne' (normSq_pos.mpr hl).ne')
    (normSq_pos.mpr hm).ne')

private theorem geometric_planes_includeRay (P : Submodule ℂ E) (hP : Module.finrank ℂ P = 3)
    (a b c : ℙ ℂ P)
    (h : InComplexLine ({(unitRep a : P),(unitRep b : P),(unitRep c : P)} : Set P) ∨
      InTotallyRealPlane firstSlotForm ({(unitRep a : P),(unitRep b : P),(unitRep c : P)} : Set P)) :
    InComplexLine ({(unitRep (includeRay P a) : E),(unitRep (includeRay P b) : E),
      (unitRep (includeRay P c) : E)} : Set E) ∨
    InTotallyRealProjectivePlane ({(unitRep (includeRay P a) : E),(unitRep (includeRay P b) : E),
      (unitRep (includeRay P c) : E)} : Set E) := by
  let f := includeRay P
  let L := P.subtype
  have hi : Function.Injective L := P.subtype_injective
  rcases h with ⟨W,hW,hS⟩ | ⟨W,hW,hspan,hreal,hS⟩
  · left
    refine ⟨W.map L,((W.equivMapOfInjective L hi).finrank_eq).symm.trans hW,?_⟩
    have hm (d : ℙ ℂ P) (hd : (unitRep d : P) ∈ W) : (unitRep (f d) : E) ∈ W.map L := by
      obtain ⟨k,_,e⟩ := unitRep_includeRay P d
      change (unitRep (f d) : E) = k • L (unitRep d : P) at e
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem hd)
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hm a (hS (by simp)),hm b (hS (by simp)),hm c (hS (by simp))⟩
  · right
    let R := L.restrictScalars ℝ
    have hRank := ((Submodule.span ℂ (W : Set P)).equivMapOfInjective L hi).finrank_eq
    have he : Module.finrank ℂ (Submodule.span ℂ (W.map R : Set E)) = 3 := by
      rw [Submodule.map_coe]
      change Module.finrank ℂ (Submodule.span ℂ (L '' (W : Set P))) = 3
      rw [Submodule.span_image,← hRank,hspan,finrank_top,hP]
    refine ⟨W.map R,((W.equivMapOfInjective R hi).finrank_eq).symm.trans hW,he,?_,?_⟩
    · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
      exact hreal u hu v hv
    · have hm (d : ℙ ℂ P) (h : ∃ l : ℂ, l ≠ 0 ∧ l • (unitRep d : P) ∈ W) :
          ∃ q : ℂ, q ≠ 0 ∧ q • (unitRep (f d) : E) ∈ W.map R := by
        obtain ⟨k,hk,e⟩ := unitRep_includeRay P d
        change (unitRep (f d) : E) = k • L (unitRep d : P) at e
        obtain ⟨l,hl,hw⟩ := h
        refine ⟨l*k⁻¹,mul_ne_zero hl (inv_ne_zero hk),?_⟩
        rw [e,smul_smul,mul_assoc,inv_mul_cancel₀ hk,mul_one,← map_smul]
        exact Submodule.mem_map_of_mem (f := R) hw
      intro u hu
      rcases (show u = (unitRep (f a) : E) ∨ u = (unitRep (f b) : E) ∨
          u = (unitRep (f c) : E) from by simpa only [f,mem_insert_iff,mem_singleton_iff] using hu)
        with rfl | rfl | rfl
      · exact hm a (hS _ (by simp))
      · exact hm b (hS _ (by simp))
      · exact hm c (hS _ (by simp))

private theorem compact_intrinsic_of_realCycle [FiniteDimensional ℂ E]
    (hd : Module.finrank ℂ E = 3) (a b c o : ℙ ℂ E) {r : ℝ}
    (hr : r < Real.pi/4) (hball : ShortConvex {p | fsDist o p ≤ r})
    (hG : ({a,b,c} : Set (ℙ ℂ E)) ⊆ {p | fsDist o p ≤ r})
    (h : (gramCycle firstSlotForm (unitRep a : E) (unitRep b : E) (unitRep c : E)).im = 0) :
    IsCompact (hull chordInterp {a,b,c}) := by
  let S : Set E := {(unitRep a : E),(unitRep b : E),(unitRep c : E)}
  have hl : InComplexLine S ↔ Submodule.span ℂ S ≠ ⊤ :=
    inComplexLine_iff_span_ne_top hd ⟨(unitRep a : E),by simp [S],lift_ne_zero _⟩
  apply (three_point_hull_isCompact_iff hd a b c o hr hball hG).mpr
  by_cases hs : Submodule.span ℂ S = ⊤
  · have hshort (p : ℙ ℂ E) (hp : p ∈ ({a,b,c} : Set (ℙ ℂ E))) : fsDist a p < Real.pi/2 := by
      have ea : fsDist o a ≤ r := hG (by simp)
      have ep : fsDist o p ≤ r := hG hp
      have et := fsDist_triangle a o p
      rw [fsDist_comm a o] at et
      linarith
    exact Or.inr (realPlane_of_gramCycle_real (V := E) firstSlotForm form_hermitian hd
      (s := 1) (a := (unitRep a : E)) (b := (unitRep b : E)) (c := (unitRep c : E)) (by norm_num)
      (short_inner_ne_zero (hshort b (by simp))) (short_inner_ne_zero (hshort c (by simp))) hs h)
  · exact Or.inl (hl.mpr hs)

set_option maxHeartbeats 1200000 in
/-- Ambient CPⁿ compactness classification for a short-convex trapping
ball. Its center can be outside the projective span of the triple. -/
theorem three_point_hull_isCompact_iff_ambient [FiniteDimensional ℂ E]
    (hd : 3 ≤ Module.finrank ℂ E) (x y z o : ℙ ℂ E) {r : ℝ}
    (hr : r < Real.pi/4) (hball : ShortConvex {p | fsDist o p ≤ r})
    (hG : ({x,y,z} : Set (ℙ ℂ E)) ⊆ {p | fsDist o p ≤ r}) :
    IsCompact (hull chordInterp {x,y,z}) ↔
      InComplexLine ({(unitRep x : E),(unitRep y : E),(unitRep z : E)} : Set E) ∨
      InTotallyRealProjectivePlane ({(unitRep x : E),(unitRep y : E),(unitRep z : E)} : Set E) := by
  obtain ⟨P,hP,a,b,c,ha,hb,hc⟩ := exists_complexPlane hd x y z
  let G : Set (ℙ ℂ P) := {a,b,c}
  have hI : includeRay P '' G = {x,y,z} := by
    simp only [G,image_insert_eq,image_singleton,ha,hb,hc]
  have hG' : includeRay P '' G ⊆ {p | fsDist o p ≤ r} := hI.symm ▸ hG
  have hK : IsCompact (hull chordInterp ({x,y,z} : Set (ℙ ℂ E))) ↔
      IsCompact (hull chordInterp G) := by
    rw [← hI]
    exact isCompact_hull_includeRay_iff P G o hr hball hG'
  obtain ⟨q,ρ,hρ,hB,hGP⟩ := exists_projected_trap P o hr hball G ⟨a,by simp [G]⟩ hG'
  constructor
  · intro h
    have h₀ := (three_point_hull_isCompact_iff hP a b c q hρ hB hGP).mp (hK.mp h)
    simpa only [ha,hb,hc] using geometric_planes_includeRay P hP a b c h₀
  · rintro (⟨W,hW,hSW⟩ | hW)
    · have hm : ∀ p ∈ ({x,y,z} : Set (ℙ ℂ E)), (unitRep p : E) ∈ W := by
        intro p hp
        apply hSW
        rcases (show p = x ∨ p = y ∨ p = z from
          by simpa only [mem_insert_iff,mem_singleton_iff] using hp) with rfl | rfl | rfl <;> simp
      exact complex_line_hull_isCompact_in_ambient_ball W hW x y z (unitRep o) hr
        (by simpa only [ray_unitRep] using hball) (by simpa only [ray_unitRep] using hG) hm
    · apply hK.mpr
      apply compact_intrinsic_of_realCycle hP a b c q hρ hB hGP
      apply (gramCycle_includeRay_real_iff P a b c).mp
      rw [ha,hb,hc]
      exact real_plane_gram hW

/-- The ambient closedness and compactness criteria agree. -/
theorem three_point_hull_isClosed_iff_ambient [FiniteDimensional ℂ E]
    (hd : 3 ≤ Module.finrank ℂ E) (x y z o : ℙ ℂ E) {r : ℝ}
    (hr : r < Real.pi/4) (hball : ShortConvex {p | fsDist o p ≤ r})
    (hG : ({x,y,z} : Set (ℙ ℂ E)) ⊆ {p | fsDist o p ≤ r}) :
    IsClosed (hull chordInterp {x,y,z}) ↔
      InComplexLine ({(unitRep x : E),(unitRep y : E),(unitRep z : E)} : Set E) ∨
      InTotallyRealProjectivePlane ({(unitRep x : E),(unitRep y : E),(unitRep z : E)} : Set E) := by
  rw [← three_point_hull_isCompact_iff_ambient hd x y z o hr hball hG]
  haveI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  exact ⟨fun h => projective_isCompact.of_isClosed_subset h (subset_univ _),IsCompact.isClosed⟩

set_option maxHeartbeats 1200000 in
/-- At any stage from the second onward, attaining the ambient hull is
equivalent to the same two planar exceptions. -/
theorem stage_eq_hull_iff_ambient [FiniteDimensional ℂ E]
    (hd : 3 ≤ Module.finrank ℂ E) (x y z o : ℙ ℂ E) {r : ℝ}
    (hr : r < Real.pi/4) (hball : ShortConvex {p | fsDist o p ≤ r})
    (hG : ({x,y,z} : Set (ℙ ℂ E)) ⊆ {p | fsDist o p ≤ r}) (n : ℕ) (hn : 2 ≤ n) :
    stage chordInterp {x,y,z} n = hull chordInterp {x,y,z} ↔
      InComplexLine ({(unitRep x : E),(unitRep y : E),(unitRep z : E)} : Set E) ∨
      InTotallyRealProjectivePlane ({(unitRep x : E),(unitRep y : E),(unitRep z : E)} : Set E) := by
  rw [← three_point_hull_isCompact_iff_ambient hd x y z o hr hball hG]
  constructor
  · intro eq
    rw [← eq]
    exact isCompact_stage (by simp) o hr hball hG n
  · intro h
    obtain ⟨P,hP,a,b,c,ha,hb,hc⟩ := exists_complexPlane hd x y z
    let G : Set (ℙ ℂ P) := {a,b,c}
    have hI : includeRay P '' G = {x,y,z} := by
      simp only [G,image_insert_eq,image_singleton,ha,hb,hc]
    have hG' : includeRay P '' G ⊆ {p | fsDist o p ≤ r} := hI.symm ▸ hG
    obtain ⟨q,ρ,hρ,hB,hGP⟩ := exists_projected_trap P o hr hball G ⟨a,by simp [G]⟩ hG'
    have hK := (isCompact_hull_includeRay_iff P G o hr hball hG').mp (hI.symm ▸ h)
    have h₀ := (three_point_hull_isCompact_iff hP a b c q hρ hB hGP).mp hK
    have hs : stage chordInterp G n = hull chordInterp G :=
      (stage_eq_ordinaryHull_iff hP a b c q hρ hB hGP n hn).mpr h₀
    rw [← hI,← image_stage_includeRay P G o hr hball hG',
      ← image_hull_includeRay P G o hr hball hG',hs]

#print axioms includeRay_chordInterp
#print axioms preimage_ball_includeRay
#print axioms three_point_hull_isCompact_iff_ambient
#print axioms three_point_hull_isClosed_iff_ambient
#print axioms stage_eq_hull_iff_ambient

end KKM.FubiniStudy
