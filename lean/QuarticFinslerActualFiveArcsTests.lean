import QuarticFinslerActualFiveArcsContacts

/-! The five fixed directions of the physical quartic triangle. -/

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff Matrix

namespace KKM.QuarticFinslerActualFiveArcs

open SprayScaledEndpoints SprayMovingPlanes SprayFlatContactSelection SpraySignedPartners
open SprayFiveArcJoins SprayFiveArcCompletion QuarticFinslerFiveArcs QuarticFinslerACModel
open private FlatPair FlatPair.diagonal minor_ne_nonzero_left minor_ne_nonzero_right
  hor_smul_of_minor_zero minor_common_line flatProfile_eq touch_of_positive_mul
  moving_pencil_minor from SprayFiveArcTriangle

set_option maxHeartbeats 1400000

def leftPt := lift (-1,0)
def rightPt := lift (1,0)
def apex := lift (0,1/4)
def foot (t : ℝ) := leftPt + t • (rightPt-leftPt)
def arc := fiveFlatEndpoints leftPt rightPt apex (3/8) (5/8)
def vec (i : Fin 5) := (arc i).2 - (arc i).1
def vx (d : Fin 2) := (![leftPt,rightPt] : Fin 2 → Coord3) d

theorem area : minor (rightPt-leftPt) (apex-leftPt) = 1/2 := by
  rw [← xy_det]
  norm_num [leftPt,rightPt,apex,det]

theorem base_minor (t : ℝ) : minor (rightPt-leftPt) (apex-foot t) ≠ 0 := by
  rw [foot,moving_pencil_minor,area]
  norm_num

theorem base_separated {σ : ℝ} (hs : σ = 1 ∨ σ = -1) :
    minor (rightPt-leftPt) (mate σ (rightPt-leftPt)) ≠ 0 := by
  rw [← xy_det]
  rcases hs with rfl|rfl <;> norm_num [leftPt,rightPt,det,partner]

theorem arc_hor (i : Fin 5) : (arc i).1 2 = 0 ∧ (arc i).2 2 = 0 := by
  fin_cases i <;> simp [arc,fiveFlatEndpoints,leftPt,rightPt,apex]

theorem vec_hor (i : Fin 5) : vec i 2 = 0 := by simp [vec,(arc_hor i).1,(arc_hor i).2]

theorem independent (i j : Fin 5) (hij : i ≠ j) : minor (vec i) (vec j) ≠ 0 := by
  rw [← xy_det]
  fin_cases i <;> fin_cases j <;>
    norm_num [vec,arc,fiveFlatEndpoints,leftPt,rightPt,apex,det] at hij ⊢

theorem separate (i : Fin 5) {σ : ℝ} (hs : σ = 1 ∨ σ = -1) :
    minor (vec i) (mate σ (vec i)) ≠ 0 := by
  rw [← xy_det]
  rcases hs with rfl|rfl <;> fin_cases i <;>
    norm_num [vec,arc,fiveFlatEndpoints,leftPt,rightPt,apex,det,partner]

variable {a σ k : ℝ}

theorem base_simple (ha : 0 < a) (hs : σ = 1 ∨ σ = -1) :
    SimpleFlatFoot (flatProfile (acceleration a) leftPt rightPt apex σ)
      (apex-foot (1/2-σ/8)) (rightPt-leftPt) := by
  have hdet := base_minor (1/2-σ/8)
  have hf := simple_of_mate ha hs (u := rightPt-leftPt) (v := apex-foot (1/2-σ/8))
    (by simp [leftPt,rightPt]) (by simp [apex,foot,leftPt,rightPt]) (base_separated hs) hdet
    (by rcases hs with rfl|rfl <;> norm_num [leftPt,rightPt,apex,foot,det,partner])
  rw [flatProfile_eq (acceleration a) (x := leftPt) (y := rightPt) (z := apex) rfl rfl rfl,
    area]
  exact simpleFlatFoot_mul (phys_smooth a σ (minor_ne_nonzero_right hdet))
    ((phys_smooth a σ (minor_ne_nonzero_left hdet)).differentiableAt (by norm_num)) hf (by norm_num)

theorem base_unique (ha : 0 < a) (hs : σ = 1 ∨ σ = -1) {t : ℝ}
    (ht : TouchingPair (flatProfile (acceleration a) leftPt rightPt apex σ)
      (apex-foot t) (rightPt-leftPt)) : t = 1/2-σ/8 := by
  have hdet := base_minor t
  rw [flatProfile_eq (acceleration a) (x := leftPt) (y := rightPt) (z := apex) rfl rfl rfl,
    area] at ht
  have h := touchingPair_swap (touch_of_positive_mul
    ((phys_smooth a σ (minor_ne_nonzero_right hdet)).differentiableAt (by norm_num))
    ((phys_smooth a σ (minor_ne_nonzero_left hdet)).differentiableAt (by norm_num))
    (by norm_num : (0 : ℝ) < 1/2) ht)
  have he := contact_forces_mate ha hs (show 0 < σ*σ by rcases hs with rfl|rfl <;> norm_num)
    (by simp [leftPt,rightPt]) (by simp [apex,foot,leftPt,rightPt]) (base_separated hs) hdet h
  rcases hs with rfl|rfl <;> norm_num [det,partner,apex,foot,leftPt,rightPt] at he ⊢ <;> linarith

private theorem choose_sign (hk : k ≠ 0) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < k*σ := by
  rcases lt_or_gt_of_ne hk with h|h
  · exact ⟨-1,.inr rfl,by linarith⟩
  · exact ⟨1,.inl rfl,by linarith⟩

theorem diagonal (ha : 0 < a) (i j : Fin 5) (hij : i ≠ j) (hk : k ≠ 0) :
    DiagonalGap (acceleration a) (k • vertical) (vec i) (vec j) := by
  obtain ⟨σ,hs,hk'⟩ := choose_sign hk
  obtain ⟨G⟩ := mate_pair ha hs hk' (vec_hor i) (separate i hs)
  exact FlatPair.diagonal G (accel_hom a) (accel_smooth a) (vec_hor i) (mate_hor _ _)
    (vec_hor j) (minor_ne_nonzero_left (separate i hs)) (independent i j hij) (separate i hs)

theorem no_crossing (ha : 0 < a) (i j : Fin 5) (hij : i ≠ j) (hk : k ≠ 0)
    (U : Coord3) (hn : U ≠ 0) (hu : U 2 = 0)
    (hi : ∀ q : ℝ, U ≠ q • vec i) (hj : ∀ q : ℝ, U ≠ q • vec j)
    (ht : TouchingPair (phys a k) (vec i) U) (ht' : TouchingPair (phys a k) (vec j) U) : False := by
  obtain ⟨σ,hs,hk'⟩ := choose_sign hk
  have h (l : Fin 5) (hl : ∀ q : ℝ, U ≠ q • vec l)
      (htl : TouchingPair (phys a k) (vec l) U) : minor (mate σ (vec l)) U = 0 := by
    have hd : minor (vec l) U ≠ 0 := by
      intro e
      obtain ⟨q,hq⟩ := hor_smul_of_minor_zero (vec_hor l) hu (minor_ne_nonzero_left (separate l hs)) e
      exact hl q hq
    rw [← xy_det,xy_mate]
    exact contact_forces_mate ha hs hk' (vec_hor l) hu (separate l hs) hd htl
  have he := minor_common_line (mate_hor _ _) (mate_hor _ _) hu hn (h i hi ht) (h j hj ht')
  have hf : minor (mate σ (vec i)) (mate σ (vec j)) = -2*minor (vec i) (vec j) := by
    rw [← xy_det,← xy_det (vec i),xy_mate,xy_mate]
    rcases hs with rfl|rfl <;> unfold partner det <;> ring
  rw [hf] at he
  exact mul_ne_zero (by norm_num) (independent i j hij) he

def IncidentTest (d : Fin 2) (i : Fin 5) : Prop :=
  i = (if d = 0 then 2 else 1) ∨ i = 3 ∨ i = 4

theorem vertex_det (d : Fin 2) (i : Fin 5) (hi : IncidentTest d i) :
    minor (vec i) (vx d - (arc i).1) ≠ 0 := by
  rw [← xy_det]
  fin_cases d <;> fin_cases i <;> simp [IncidentTest] at hi <;>
    norm_num [vec,vx,arc,fiveFlatEndpoints,leftPt,rightPt,apex,det]

theorem vertex_simple (ha : 0 < a) (d : Fin 2) (i : Fin 5) (hi : i = 3 ∨ i = 4) :
    SimpleFlatFoot (flatProfile (acceleration a) (arc i).1 (arc i).2 (vx d) 1)
      (vx d - (arc i).1) (vec i) := by
  let σ : ℝ := if i = 3 then 1 else -1
  have hs : σ = 1 ∨ σ = -1 := by unfold σ; split <;> simp
  have hn : σ ≠ 0 := by rcases hs with h|h <;> rw [h] <;> norm_num
  have hv : vx d 2 = 0 := by fin_cases d <;> rfl
  have hd := vertex_det d i (.inr hi)
  have hm : det (partner σ (xy (vec i))) (xy (vx d - (arc i).1)) = 0 := by
    unfold σ
    fin_cases d <;> fin_cases i <;> simp at hi <;> split_ifs <;> first | contradiction |
      norm_num [det,partner,vec,vx,arc,fiveFlatEndpoints,leftPt,rightPt,apex]
  have h := simple_of_mate ha hs (vec_hor i) (by simp [hv,(arc_hor i).1]) (separate i hs) hd hm
  have he : flatProfile (acceleration a) (arc i).1 (arc i).2 (vx d) 1 =
      fun z => (minor (vec i) (vx d - (arc i).1) / σ) * phys a σ z := by
    rw [flatProfile_eq _ (arc_hor i).1 (arc_hor i).2 hv]
    funext z
    simp only [vec,phys,signedProfile,ContinuousLinearMap.smul_apply,smul_eq_mul]
    field_simp
    ring
  rw [he]
  exact simpleFlatFoot_mul (phys_smooth a σ (minor_ne_nonzero_right hd))
    ((phys_smooth a σ (minor_ne_nonzero_left hd)).differentiableAt (by norm_num))
    h (div_ne_zero hd hn)

theorem vertex_test (ha : 0 < a) (d : Fin 2) (i : Fin 5) (hi : IncidentTest d i)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hk : k ≠ 0)
    (h : TouchingPair (phys a k) (vec i) (vx d - ((arc i).1 + t • vec i))) :
    if i = 3 ∨ i = 4 then t = 0 else False := by
  obtain ⟨σ,hs,hk'⟩ := choose_sign hk
  have hv : vx d 2 = 0 := by fin_cases d <;> rfl
  have hd : minor (vec i) (vx d - ((arc i).1 + t • vec i)) ≠ 0 := by
    rw [moving_pencil_minor]
    exact vertex_det d i hi
  have he := contact_forces_mate ha hs hk' (vec_hor i)
    (by simp [hv,(arc_hor i).1,vec_hor]) (separate i hs) hd h
  split_ifs with hcase <;> fin_cases d <;> fin_cases i <;> simp [IncidentTest] at hi <;>
    (try solve | exact (hcase (by decide)).elim | exact (absurd hcase (by decide))) <;>
    rcases hs with rfl|rfl <;>
    norm_num [det,partner,vec,vx,arc,fiveFlatEndpoints,leftPt,rightPt,apex] at he ⊢ <;>
    (first | exact he | linarith only [ht.1,ht.2,he])

open ShortGeodesicChart HullStageDescent

theorem selected_physical (ha : 0 < a) :
    ∃ (g : ShortExponential (acceleration a) 0) (f₁ f₂ : ℝ → ℝ),
      Tendsto f₁ (𝓝[>] 0) (𝓝 (3/8)) ∧ Tendsto f₂ (𝓝[>] 0) (𝓝 (5/8)) ∧
      (∀ᶠ r in 𝓝[>] (0 : ℝ), apexFootEquation g leftPt rightPt apex 1 (r,f₁ r) = 0 ∧
        apexFootEquation g leftPt rightPt apex (-1) (r,f₂ r) = 0) ∧
      ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀,
        f₁ r ∈ Ioo 0 1 ∧ f₂ r ∈ Ioo 0 1 ∧ f₁ r ≠ f₂ r ∧
        SupportedFiveArcHull g (hull (interpolation g) (fiveVertices leftPt rightPt apex r))
          (arcUnion g r (fiveArcEndpoints g leftPt rightPt apex f₁ f₂ r)) := by
  have hne (t : ℝ) : apex ≠ foot t := sub_ne_zero.mp (minor_ne_nonzero_right (base_minor t))
  have h₁ : (1/2:ℝ) - 1/8 = 3/8 := by norm_num
  have h₂ : (1/2:ℝ) - (-1)/8 = 5/8 := by norm_num
  exact selected_flat_contacts_give_supported_hulls_with_roots (accel_hom a) (accel_smooth a)
    leftPt rightPt apex rfl rfl rfl (by rw [area]; norm_num)
    (by norm_num : (3/8:ℝ) ∈ Ioo 0 1) (by norm_num : (5/8:ℝ) ∈ Ioo 0 1) (by norm_num)
    (hne _) (hne _) (by simpa only [h₁] using base_simple ha (.inl rfl))
    (by simpa only [h₂] using base_simple ha (.inr rfl))
    (fun _ _ ht => (base_unique ha (.inl rfl) ht).trans h₁)
    (fun _ _ ht => (base_unique ha (.inr rfl) ht).trans h₂)
    independent (fun i j hij _ hk _ _ => diagonal ha i j hij hk)
    (fun i j hij _ hk _ _ => no_crossing ha i j hij hk)
    vertex_det (vertex_simple ha)
    (fun d i hi _ ht _ hk _ => vertex_test ha d i hi ht hk)

end KKM.QuarticFinslerActualFiveArcs
