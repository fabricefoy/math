import QuarticFinslerActualFiveArcsFlat
import QuarticFinslerACModel
import QuarticFinslerRotation

/-! Contact and exclusion tests in the physical π/8 frame. -/

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff Matrix

namespace KKM.QuarticFinslerActualFiveArcs

open SprayScaledEndpoints SprayMovingPlanes SprayFlatContactSelection SpraySignedPartners
open SprayFiveArcJoins QuarticFinslerFiveArcs QuarticFinslerACModel
open QuarticFinslerThickness (rotateQuartic quarticRatio_rotate_horizontal quarticSpray_origin_horizontal)
open private FlatPair FlatPair.simple FlatPair.rescale FlatPair.unique FlatPair.diagonal FlatPair.swap
  profile_smooth profile_hom minor_ne_nonzero_left minor_ne_nonzero_right
  hor_smul_of_minor_zero minor_swap from SprayFiveArcTriangle
open private c s rotation_coefficients from QuarticFinslerRotation
open private spray_zero from QuarticFinslerACModel

/-- Horizontal coordinates in the rotated frame. -/
def xy : Coord3 →L[ℝ] Plane :=
  let X : Coord3 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let Y : Coord3 →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  (c • X + s • Y).prod (c • Y - s • X)

def lift (z : Plane) : Coord3 := rotateQuartic ![z.1,z.2,0]

@[simp] theorem lift_hor (z : Plane) : lift z 2 = 0 := rfl

theorem xy_det (x y : Coord3) : det (xy x) (xy y) = minor x y := by
  change (c*x 0+s*x 1)*(c*y 1-s*y 0)-(c*x 1-s*x 0)*(c*y 0+s*y 1) = _
  unfold minor
  linear_combination (x 0*y 1 - x 1*y 0) * rotation_coefficients.1

@[simp] theorem xy_lift (z : Plane) : xy (lift z) = z := by
  ext
  · change c*(c*z.1-s*z.2)+s*(s*z.1+c*z.2) = z.1
    linear_combination z.1 * rotation_coefficients.1
  · change c*(s*z.1+c*z.2)-s*(c*z.1-s*z.2) = z.2
    linear_combination z.2 * rotation_coefficients.1

theorem lift_xy {z : Coord3} (hz : z 2 = 0) : lift (xy z) = z := by
  funext i
  fin_cases i
  · change c*(c*z 0+s*z 1)-s*(c*z 1-s*z 0) = z 0
    linear_combination z 0 * rotation_coefficients.1
  · change s*(c*z 0+s*z 1)+c*(c*z 1-s*z 0) = z 1
    linear_combination z 1 * rotation_coefficients.1
  · exact hz.symm

abbrev phys (a k : ℝ) := signedProfile (acceleration a) 0 (k • vertical) 1

theorem accel_smooth (a : ℝ) : SmoothOffRest (acceleration a) := by
  obtain ⟨R,hR,_,S,_⟩ := exists_ac_model a
  exact ⟨R,hR,fun x v hx => S.smooth x (by simpa using hx) v⟩

theorem accel_hom (a : ℝ) (x v : Coord3) (r : ℝ) :
    acceleration a (x,r • v) = r^2 • acceleration a (x,v) := by
  obtain ⟨_,_,_,S,_⟩ := exists_ac_model a
  exact S.homogeneous x v r

theorem phys_smooth (a k : ℝ) {u : Coord3} (hu : u ≠ 0) :
    ContDiffAt ℝ 2 (phys a k) u :=
  (profile_smooth (accel_smooth a) k hu).of_le (WithTop.coe_le_coe.mpr le_top)

theorem phys_eq (a k : ℝ) (u : Coord3) (hu : u 2 = 0) :
    phys a k u = k*a*profile (xy u) := by
  by_cases hn : u = 0
  · simp [phys,signedProfile,acceleration,hn,spray_zero,profile,QuarticFinslerFiveArcs.sq]
  have hr : QuarticFinslerThickness.quarticRatio u = profile (xy u) := by
    conv_lhs => rw [← lift_xy hu]
    exact quarticRatio_rotate_horizontal (v := ![(xy u).1,(xy u).2,0]) rfl
  change (-1/2 : ℝ) * (k * (-2 * QuarticFinslerThickness.quarticSpray a 0 u 2)) = _
  rw [quarticSpray_origin_horizontal a hn hu, if_pos rfl, hr]
  ring

def mate (σ : ℝ) (u : Coord3) : Coord3 := lift (partner σ (xy u))

@[simp] theorem mate_hor (σ : ℝ) (u : Coord3) : mate σ u 2 = 0 := rfl
@[simp] theorem xy_mate (σ : ℝ) (u : Coord3) : xy (mate σ u) = partner σ (xy u) :=
  xy_lift _

variable {a k σ : ℝ} {u v : Coord3}

theorem mate_pair (ha : 0 < a) (hs : σ = 1 ∨ σ = -1) (hk : 0 < k*σ)
    (hu : u 2 = 0) (hd : minor u (mate σ u) ≠ 0) :
    Nonempty (FlatPair (phys a k) u (mate σ u)) := by
  apply strict_quartic_pair xy xy_det hs (mul_pos hk ha) _ hu (mate_hor _ _)
    (xy_mate _ _) hd (phys_smooth a k (minor_ne_nonzero_left hd))
    (phys_smooth a k (minor_ne_nonzero_right hd))
  intro z hz
  rw [phys_eq a k z hz]
  rcases hs with rfl|rfl <;> ring

theorem contact_forces_mate (ha : 0 < a) (hs : σ = 1 ∨ σ = -1) (hk : 0 < k*σ)
    (hu : u 2 = 0) (hv : v 2 = 0) (hd : minor u (mate σ u) ≠ 0) (he : minor u v ≠ 0)
    (ht : TouchingPair (phys a k) u v) : det (partner σ (xy u)) (xy v) = 0 := by
  obtain ⟨G⟩ := mate_pair ha hs hk hu hd
  rw [← xy_mate, xy_det]
  exact FlatPair.unique G hu (mate_hor _ _) hv hd he
    ((phys_smooth a k (minor_ne_nonzero_left hd)).differentiableAt (by norm_num)) ht

theorem simple_of_mate (ha : 0 < a) (hs : σ = 1 ∨ σ = -1) (hu : u 2 = 0) (hv : v 2 = 0)
    (hd : minor u (mate σ u) ≠ 0) (he : minor u v ≠ 0)
    (ht : det (partner σ (xy u)) (xy v) = 0) :
    SimpleFlatFoot (phys a σ) v u := by
  have hn := minor_ne_nonzero_left hd
  have hm := minor_ne_nonzero_right hd
  obtain ⟨G⟩ := mate_pair ha hs (show 0 < σ*σ by rcases hs with rfl|rfl <;> norm_num) hu hd
  rw [← xy_mate, xy_det] at ht
  obtain ⟨r,hr⟩ := hor_smul_of_minor_zero (mate_hor _ _) hv hm ht
  have hr₀ : r ≠ 0 := fun h => minor_ne_nonzero_right he (by rw [hr,h,zero_smul])
  have H := FlatPair.rescale G (profile_hom (accel_hom a) σ)
    (phys_smooth a σ hn) (phys_smooth a σ hm) one_ne_zero hr₀
  rw [one_smul,← hr] at H
  exact FlatPair.simple (FlatPair.swap H) hv hu hn (by rw [minor_swap]; exact neg_ne_zero.mpr he)
    (phys_smooth a σ (minor_ne_nonzero_right he)) ((phys_smooth a σ hn).differentiableAt (by norm_num))

end KKM.QuarticFinslerActualFiveArcs
