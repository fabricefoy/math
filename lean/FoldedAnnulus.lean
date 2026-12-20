import BallUniversality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The folded annulus and its map to the disk -/

open Set

namespace KKM.FoldedAnnulus

noncomputable section

abbrev Annulus := Circle × Set.Icc (0 : ℝ) 1

/-- The height, interior circle coordinate, and the two folded boundary coordinates. -/
def coordinates (a b : ℕ) (x : Annulus) : ℝ × ℂ × ℂ × ℂ :=
  let t := (x.2 : ℝ)
  let z := (x.1 : ℂ)
  (t, (t * (1 - t)) • z, (1 - t) • z ^ a, t • z ^ b)

theorem continuous_coordinates (a b : ℕ) : Continuous (coordinates a b) := by
  have ht : Continuous fun x : Annulus => (x.2 : ℝ) := continuous_subtype_val.comp continuous_snd
  have hz : Continuous fun x : Annulus => (x.1 : ℂ) := continuous_subtype_val.comp continuous_fst
  unfold coordinates
  fun_prop

/-- The coordinate image identifies precisely the boundary power-map fibers. -/
theorem coordinates_eq_iff (a b : ℕ) (x y : Annulus) :
    coordinates a b x = coordinates a b y ↔
      x.2 = y.2 ∧
        (if (x.2 : ℝ) = 0 then x.1 ^ a = y.1 ^ a
         else if (x.2 : ℝ) = 1 then x.1 ^ b = y.1 ^ b else x.1 = y.1) := by
  rcases x with ⟨z, t⟩
  rcases y with ⟨w, s⟩
  have ha (u : Circle) : ((u ^ a : Circle) : ℂ) = (u : ℂ) ^ a := map_pow Circle.coeHom u a
  have hb (u : Circle) : ((u ^ b : Circle) : ℂ) = (u : ℂ) ^ b := map_pow Circle.coeHom u b
  constructor
  · intro h
    have ht : t = s := Subtype.ext (congrArg Prod.fst h)
    subst s
    refine ⟨rfl, ?_⟩
    by_cases h0 : (t : ℝ) = 0
    · have hc := congrArg (fun v : ℝ × ℂ × ℂ × ℂ => v.2.2.1) h
      have hp : (z : ℂ) ^ a = (w : ℂ) ^ a := by simpa [coordinates, h0] using hc
      simpa only [if_pos h0] using Circle.coe_injective ((ha z).trans (hp.trans (ha w).symm))
    by_cases h1 : (t : ℝ) = 1
    · have hc := congrArg (fun v : ℝ × ℂ × ℂ × ℂ => v.2.2.2) h
      have hp : (z : ℂ) ^ b = (w : ℂ) ^ b := by simpa [coordinates, h1] using hc
      simpa only [if_neg h0, if_pos h1] using
        Circle.coe_injective ((hb z).trans (hp.trans (hb w).symm))
    · have hc := congrArg (fun v : ℝ × ℂ × ℂ × ℂ => v.2.1) h
      change ((t : ℝ) * (1 - (t : ℝ))) • (z : ℂ) =
        ((t : ℝ) * (1 - (t : ℝ))) • (w : ℂ) at hc
      have hn : (t : ℝ) * (1 - (t : ℝ)) ≠ 0 := mul_ne_zero h0 (sub_ne_zero.mpr (Ne.symm h1))
      have hw : (z : ℂ) = (w : ℂ) := (smul_right_injective ℂ hn) hc
      simpa only [if_neg h0, if_neg h1] using Circle.coe_injective hw
  · rintro ⟨rfl, h⟩
    by_cases h0 : (t : ℝ) = 0
    · simp only [if_pos h0] at h
      have hp : (z : ℂ) ^ a = (w : ℂ) ^ a := by
        simpa only [ha] using congrArg ((↑) : Circle → ℂ) h
      simp [coordinates, h0, hp]
    by_cases h1 : (t : ℝ) = 1
    · simp only [if_neg h0, if_pos h1] at h
      have hp : (z : ℂ) ^ b = (w : ℂ) ^ b := by
        simpa only [hb] using congrArg ((↑) : Circle → ℂ) h
      simp [coordinates, h1, hp]
    · simp only [if_neg h0, if_neg h1] at h
      subst w
      rfl

/-- A compact metric realization of the folded quotient. -/
abbrev Space (a b : ℕ) := Set.range (coordinates a b)

def project (a b : ℕ) (x : Annulus) : Space a b := ⟨coordinates a b x, ⟨x, rfl⟩⟩

theorem continuous_project (a b : ℕ) : Continuous (project a b) :=
  (continuous_coordinates a b).subtype_mk _

theorem project_surjective (a b : ℕ) : Function.Surjective (project a b) := by
  rintro ⟨_, ⟨x, rfl⟩⟩
  exact ⟨x, rfl⟩

instance (a b : ℕ) : CompactSpace (Space a b) :=
  isCompact_iff_compactSpace.mp (isCompact_range (continuous_coordinates a b))

/-- The equality relation in this model is precisely the folded-annulus relation. -/
theorem project_eq_iff (a b : ℕ) (x y : Annulus) :
    project a b x = project a b y ↔
      x.2 = y.2 ∧
        (if (x.2 : ℝ) = 0 then x.1 ^ a = y.1 ^ a
         else if (x.2 : ℝ) = 1 then x.1 ^ b = y.1 ^ b else x.1 = y.1) :=
  Subtype.ext_iff.trans (coordinates_eq_iff a b x y)

/-- The projection has the quotient topology, since the annulus is compact. -/
theorem isQuotientMap_project (a b : ℕ) : Topology.IsQuotientMap (project a b) :=
  ((continuous_project a b).isClosedMap).isQuotientMap (continuous_project a b)
    (project_surjective a b)

def height {a b : ℕ} (x : Space a b) : ℝ := x.1.1

def top (a b : ℕ) : Set (Space a b) := {x | height x = 1}

def bottom (a b : ℕ) : Set (Space a b) := {x | height x = 0}

private def bottomHeight : Set.Icc (0 : ℝ) 1 := ⟨0, by simp⟩
private def topHeight : Set.Icc (0 : ℝ) 1 := ⟨1, by simp⟩

abbrev Disk := {z : ℂ // ‖z‖ ≤ 1}

/-- The map induced by `(z,t) ↦ t • z^b`. -/
def toDisk {a b : ℕ} (x : Space a b) : Disk :=
  ⟨x.1.2.2.2, by
    obtain ⟨y, rfl⟩ := project_surjective a b x
    change ‖(y.2 : ℝ) • (y.1 : ℂ) ^ b‖ ≤ 1
    simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg y.2.property.1, norm_pow, Circle.norm_coe]
      using y.2.property.2⟩

theorem continuous_toDisk (a b : ℕ) : Continuous (@toDisk a b) := by
  exact (continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp continuous_subtype_val))).subtype_mk _

theorem norm_toDisk {a b : ℕ} (x : Space a b) : ‖(toDisk x : ℂ)‖ = height x := by
  obtain ⟨y, rfl⟩ := project_surjective a b x
  change ‖(y.2 : ℝ) • (y.1 : ℂ) ^ b‖ = (y.2 : ℝ)
  simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg y.2.property.1, norm_pow, Circle.norm_coe]

theorem toDisk_boundary_preimage (a b : ℕ) :
    (@toDisk a b) ⁻¹' {z : Disk | ‖(z : ℂ)‖ = 1} = top a b := by
  ext x
  exact iff_of_eq (congrArg (· = 1) (norm_toDisk x))

theorem exp_nat_mul (n : ℕ) (u : ℝ) : Circle.exp ((n : ℝ) * u) = Circle.exp u ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Circle.exp_add, ih, pow_succ]

theorem circle_pow_surjective {n : ℕ} (hn : 0 < n) :
    Function.Surjective (fun z : Circle => z ^ n) := by
  intro z
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨Circle.exp (Complex.arg z / n), ?_⟩
  change Circle.exp (Complex.arg z / n) ^ n = z
  rw [← exp_nat_mul, ← mul_div_assoc, mul_div_cancel_left₀ _ hn', Circle.exp_arg]

theorem toDisk_surjective (a b : ℕ) (hb : 0 < b) : Function.Surjective (@toDisk a b) := by
  intro z
  by_cases hz : (z : ℂ) = 0
  · refine ⟨project a b (1, bottomHeight), Subtype.ext ?_⟩
    change (0 : ℝ) • (1 : ℂ) ^ b = (z : ℂ)
    simp [hz]
  have hn : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr hz
  let u : Circle := ⟨‖(z : ℂ)‖⁻¹ • (z : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le),
      inv_mul_cancel₀ hn.ne'])⟩
  obtain ⟨w, hw⟩ := circle_pow_surjective hb u
  let t : Set.Icc (0 : ℝ) 1 := ⟨‖(z : ℂ)‖, hn.le, z.property⟩
  refine ⟨project a b (w, t), Subtype.ext ?_⟩
  have hpow : (w : ℂ) ^ b = ‖(z : ℂ)‖⁻¹ • (z : ℂ) := by
    simpa only [map_pow] using congrArg Circle.coeHom hw
  change ‖(z : ℂ)‖ • (w : ℂ) ^ b = (z : ℂ)
  rw [hpow, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]

/-- The top edge of the folded space carries the disk's boundary parametrization. -/
def topCircleMap {a b : ℕ} (x : top a b) : Circle :=
  ⟨(toDisk x.1 : ℂ), mem_sphere_zero_iff_norm.mpr ((norm_toDisk x.1).trans x.2)⟩

theorem continuous_topCircleMap (a b : ℕ) : Continuous (@topCircleMap a b) :=
  (continuous_subtype_val.comp ((continuous_toDisk a b).comp continuous_subtype_val)).subtype_mk _

theorem topCircleMap_bijective (a b : ℕ) (hb : 0 < b) :
    Function.Bijective (@topCircleMap a b) := by
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ he
    obtain ⟨⟨z, t⟩, rfl⟩ := project_surjective a b x
    obtain ⟨⟨w, s⟩, rfl⟩ := project_surjective a b y
    have ht : t = topHeight := Subtype.ext hx
    have hs : s = topHeight := Subtype.ext hy
    subst t
    subst s
    have hp : z ^ b = w ^ b := by
      have hval := congrArg ((↑) : Circle → ℂ) he
      apply Circle.coe_injective
      change Circle.coeHom (z ^ b) = Circle.coeHom (w ^ b)
      rw [map_pow, map_pow]
      simpa only [topCircleMap, toDisk, project, coordinates, topHeight, one_smul]
        using hval
    exact Subtype.ext ((project_eq_iff a b _ _).2 ⟨rfl, by simpa [topHeight] using hp⟩)
  · intro z
    obtain ⟨w, hw⟩ := circle_pow_surjective hb z
    refine ⟨⟨project a b (w, topHeight), rfl⟩, Circle.coe_injective ?_⟩
    have hc := congrArg Circle.coeHom hw
    rw [map_pow] at hc
    simpa [topCircleMap, toDisk, project, coordinates, topHeight] using hc

/-- Restricting the disk map to the folded top circle gives a homeomorphism. -/
def topCircleHomeomorph (a b : ℕ) (hb : 0 < b) : top a b ≃ₜ Circle := by
  have hh : Continuous (@height a b) := continuous_fst.comp continuous_subtype_val
  letI : CompactSpace (top a b) :=
    isCompact_iff_compactSpace.mp ((isClosed_eq hh continuous_const).isCompact)
  let e := Equiv.ofBijective _ (topCircleMap_bijective a b hb)
  exact e.toHomeomorphOfContinuousClosed (continuous_topCircleMap a b)
    (continuous_topCircleMap a b).isClosedMap

/-- The annulus cut open at its radial segment, parametrized by a square. -/
def squareMap (a b : ℕ) (u t : Set.Icc (0 : ℝ) 1) : Space a b :=
  project a b (Circle.exp ((2 * Real.pi) * (u : ℝ)), t)

theorem continuous_squareMap (a b : ℕ) :
    Continuous (fun v : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 => squareMap a b v.1 v.2) :=
  (continuous_project a b).comp
    ((Circle.exp.continuous.comp (continuous_const.mul
      (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd)

theorem squareMap_surjective (a b : ℕ) :
    Function.Surjective
      (fun v : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 => squareMap a b v.1 v.2) := by
  intro x
  obtain ⟨⟨z, t⟩, rfl⟩ := project_surjective a b x
  have hperiod : 0 < (2 * Real.pi) := by positivity
  let θ := toIcoMod hperiod 0 (Complex.arg z)
  have hθ : θ ∈ Set.Ico 0 (2 * Real.pi) := toIcoMod_mem_Ico' hperiod _
  have hu : θ / (2 * Real.pi) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hθ.1 hperiod.le, (div_le_one hperiod).2 hθ.2.le⟩
  have hangle : Circle.exp θ = z := by
    rw [← Circle.exp_arg z, Circle.exp_eq_exp]
    obtain ⟨k, hk⟩ := ((toIcoMod_eq_iff hperiod).1 (show toIcoMod hperiod 0 _ = θ from rfl)).2
    refine ⟨-k, ?_⟩
    rw [zsmul_eq_mul] at hk
    rw [Int.cast_neg, hk]
    ring
  refine ⟨(⟨θ / (2 * Real.pi), hu⟩, t), ?_⟩
  simp only [squareMap, ← mul_div_assoc, mul_div_cancel_left₀ _ hperiod.ne', hangle]

private abbrev Square := Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1

private def openSquare : Set Square :=
  {v | (v.1 : ℝ) ∈ Set.Ioo 0 1 ∧ (v.2 : ℝ) ∈ Set.Ioo 0 1}

private theorem squareMap_eq_of_interior (a b : ℕ) {x y : Square}
    (hx : x ∈ openSquare) (he : squareMap a b x.1 x.2 = squareMap a b y.1 y.2) : x = y := by
  obtain ⟨u, t⟩ := x
  obtain ⟨v, s⟩ := y
  change (u : ℝ) ∈ Set.Ioo 0 1 ∧ (t : ℝ) ∈ Set.Ioo 0 1 at hx
  obtain ⟨ht, hangles⟩ := (project_eq_iff a b _ _).mp he
  simp only [if_neg hx.2.1.ne', if_neg hx.2.2.ne] at hangles
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp hangles
  have hp : 2 * Real.pi ≠ 0 := by positivity
  have h₁ : (u : ℝ) = (v : ℝ) + (k : ℝ) := by
    apply mul_left_cancel₀ hp
    rw [hk]
    ring
  have hlt : (k : ℝ) < 1 := by linarith [hx.1.2, v.property.1]
  have hgt : (-1 : ℝ) < (k : ℝ) := by linarith [hx.1.1, v.property.2]
  have hklt : k < 1 := by exact_mod_cast hlt
  have hkgt : -1 < k := by exact_mod_cast hgt
  have hz : k = 0 := by omega
  have huv : u = v := Subtype.ext (by simpa [hz] using h₁)
  exact Prod.ext huv ht

/-- The characteristic square has the quotient topology on its image. -/
theorem isQuotientMap_squareMap (a b : ℕ) :
    Topology.IsQuotientMap (fun v : Square => squareMap a b v.1 v.2) :=
  (continuous_squareMap a b).isClosedMap.isQuotientMap
    (continuous_squareMap a b) (squareMap_surjective a b)

/-- The characteristic map identifies the open square homeomorphically with the open cell. -/
def squareInteriorHomeomorph (a b : ℕ) :
    openSquare ≃ₜ ((fun v : Square => squareMap a b v.1 v.2) '' openSquare) := by
  let f (v : Square) := squareMap a b v.1 v.2
  have hpre : f ⁻¹' (f '' openSquare) = openSquare := by
    ext x
    constructor
    · rintro ⟨y, hy, h⟩
      exact squareMap_eq_of_interior a b hy h ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hopen : IsOpen openSquare :=
    (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_fst)).inter
      (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd))
  have hq := isQuotientMap_squareMap a b
  have himage : IsOpen (f '' openSquare) := hq.isOpen_preimage.mp (by rw [hpre]; exact hopen)
  have hrestrict := hq.restrictPreimage_isOpen himage
  let g := (f '' openSquare).restrictPreimage f
  have hbij : Function.Bijective g := by
    refine ⟨?_, hrestrict.surjective⟩
    intro x y h
    have hx : x.1 ∈ openSquare := (Set.ext_iff.mp hpre x.1).mp x.2
    exact Subtype.ext (squareMap_eq_of_interior a b hx (congrArg Subtype.val h))
  let e := Equiv.ofBijective g hbij
  exact (Homeomorph.setCongr hpre.symm).trans
    (e.toHomeomorph fun _ => hrestrict.isOpen_preimage)

theorem squareMap_vertical_sides (a b : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    squareMap a b bottomHeight t = squareMap a b topHeight t := by
  simp [squareMap, bottomHeight, topHeight]

theorem squareMap_top_edge (a b : ℕ) (u : Set.Icc (0 : ℝ) 1) :
    topCircleMap (a := a) (b := b) ⟨squareMap a b u topHeight, rfl⟩ =
      Circle.exp ((b : ℝ) * ((2 * Real.pi) * (u : ℝ))) := by
  apply Circle.coe_injective
  rw [exp_nat_mul]
  change (1 : ℝ) • ((Circle.exp ((2 * Real.pi) * (u : ℝ)) : Circle) : ℂ) ^ b = _
  rw [one_smul]
  exact (map_pow Circle.coeHom (Circle.exp _) b).symm

/-- The folded bottom coordinate runs around the bottom circle with the stated angle lift. -/
theorem squareMap_bottom_edge (a b : ℕ) (u : Set.Icc (0 : ℝ) 1) :
    (squareMap a b u bottomHeight).1.2.2.1 =
      (Circle.exp ((a : ℝ) * ((2 * Real.pi) * (u : ℝ))) : ℂ) := by
  rw [exp_nat_mul]
  change ((1 : ℝ) - 0) • ((Circle.exp ((2 * Real.pi) * (u : ℝ)) : Circle) : ℂ) ^ a = _
  rw [sub_zero, one_smul]
  exact (map_pow Circle.coeHom (Circle.exp _) a).symm

section Products

variable {ι : Type*} [Fintype ι]

/-- Give the ambient complex product its Euclidean inner product. -/
abbrev ComplexProduct (ι : Type*) := PiLp 2 (fun _ : ι => ℂ)

private def productCoordinates : ComplexProduct ι ≃L[ℝ] (ι → ℂ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℂ)

/-- The coordinate disks use the supremum norm, inside the Euclidean ambient space. -/
def productDisk (ι : Type*) [Fintype ι] : Set (ComplexProduct ι) :=
  productCoordinates ⁻¹' Metric.closedBall 0 1

/-- The product of the folded maps, with codomain the product of disks. -/
def toProductDisk (a b : ι → ℕ) (x : ∀ i, Space (a i) (b i)) : productDisk ι :=
  ⟨productCoordinates.symm (fun i => (toDisk (x i) : ℂ)), by
    change productCoordinates (productCoordinates.symm _) ∈ Metric.closedBall 0 1
    rw [ContinuousLinearEquiv.apply_symm_apply, Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => (toDisk (x i)).property)⟩

theorem continuous_toProductDisk (a b : ι → ℕ) : Continuous (toProductDisk a b) := by
  apply Continuous.subtype_mk
  exact productCoordinates.symm.continuous.comp (continuous_pi fun i =>
    continuous_subtype_val.comp ((continuous_toDisk (a i) (b i)).comp (continuous_apply i)))

theorem toProductDisk_surjective (a b : ι → ℕ) (hb : ∀ i, 0 < b i) :
    Function.Surjective (toProductDisk a b) := by
  intro z
  let y : ι → ℂ := productCoordinates (z : ComplexProduct ι)
  have hy : y ∈ Metric.closedBall 0 1 := z.property
  have hle : ∀ i, ‖y i‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).1
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy)
  choose x hx using fun i => toDisk_surjective (a i) (b i) (hb i) ⟨y i, hle i⟩
  refine ⟨x, Subtype.ext (productCoordinates.injective ?_)⟩
  change productCoordinates (productCoordinates.symm _) = y
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact funext (fun i => congrArg Subtype.val (hx i))

/-- The product map meets the frontier exactly when a coordinate lies on its top circle. -/
theorem toProductDisk_mem_frontier_iff (a b : ι → ℕ) (x : ∀ i, Space (a i) (b i)) :
    (toProductDisk a b x : ComplexProduct ι) ∈ frontier (productDisk ι) ↔
      ∃ i, x i ∈ top (a i) (b i) := by
  change _ ∈ frontier (productCoordinates.toHomeomorph ⁻¹' Metric.closedBall 0 1) ↔ _
  rw [← productCoordinates.toHomeomorph.preimage_frontier, frontier_closedBall 0 one_ne_zero]
  let y : ι → ℂ := fun i => toDisk (x i)
  change productCoordinates (productCoordinates.symm y) ∈ Metric.sphere 0 1 ↔ _
  rw [ContinuousLinearEquiv.apply_symm_apply, Metric.mem_sphere, dist_zero_right]
  have hnorm (i : ι) : ‖y i‖ = height (x i) := norm_toDisk (x i)
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    have hlt (i : ι) : ‖y i‖ < 1 :=
      lt_of_le_of_ne (toDisk (x i)).property (fun he => hn i ((hnorm i).symm.trans he))
    exact (ne_of_lt ((pi_norm_lt_iff zero_lt_one).2 hlt)) h
  · rintro ⟨i, hi⟩
    apply le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2
      (fun j => (toDisk (x j)).property))
    exact (le_of_eq ((hnorm i).trans hi).symm).trans (norm_le_pi_norm y i)

/-- Universality of the actual folded-annulus product is failure of extension to its frontier. -/
theorem toProductDisk_universal_iff (a b : ι → ℕ) :
    KKM.Ball.IsUniversal (toProductDisk a b) ↔
      ¬ KKM.Ball.HasFrontierExtension (toProductDisk a b) := by
  apply KKM.Ball.isUniversal_iff_no_frontierExtension
  · exact (convex_closedBall (0 : ι → ℂ) 1).linear_preimage productCoordinates.toLinearMap
  · exact Metric.isClosed_closedBall.preimage productCoordinates.continuous
  · exact (productCoordinates.toHomeomorph.isCompact_preimage.2
      (isCompact_closedBall (0 : ι → ℂ) 1)).isBounded
  · refine ⟨0, ?_⟩
    change (0 : ComplexProduct ι) ∈
      interior (productCoordinates.toHomeomorph ⁻¹' Metric.closedBall 0 1)
    rw [← productCoordinates.toHomeomorph.preimage_interior, interior_closedBall _ one_ne_zero]
    change productCoordinates 0 ∈ Metric.ball 0 1
    simp
  · exact continuous_toProductDisk a b

#print axioms toProductDisk_mem_frontier_iff
#print axioms toProductDisk_surjective
#print axioms toProductDisk_universal_iff

end Products

#print axioms project_eq_iff
#print axioms isQuotientMap_project
#print axioms toDisk_boundary_preimage
#print axioms toDisk_surjective
#print axioms topCircleHomeomorph
#print axioms squareMap_surjective
#print axioms squareInteriorHomeomorph
#print axioms squareMap_vertical_sides
#print axioms squareMap_top_edge
#print axioms squareMap_bottom_edge

end

end KKM.FoldedAnnulus
