import FinslerShortMinimization
import SprayProjectiveRigidity

/-! The canonical Finsler spray and its minimizing hulls. -/

open Filter Set Metric ContinuousLinearMap
open scoped Topology ContDiff Matrix

namespace KKM.FinslerMinimizingRigidity

open KKM.FinslerEnergyComparison KKM.FinslerShortMinimization
open KKM.SprayProjectiveRigidity KKM.SprayScaledEndpoints
open KKM.SprayProjectiveReparametrization KKM.ShortGeodesicChart
open KKM.HullInterpolation KKM.FinslerAction
open KKM.QuarticFinslerThickness (time)

noncomputable section

private abbrev X (n : ℕ) := Fin n → ℝ

private def basisVector {n : ℕ} (i : Fin n) : X n := Pi.single i 1

private theorem basis_sum {n : ℕ} (v : X n) : ∑ i, v i • basisVector i = v := by
  classical
  ext j
  simp [basisVector,Pi.single_apply,Finset.sum_apply]

private def fundamental {n : ℕ} (L : Energy (X n)) (z : X n × X n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => H L z.1 z.2 (0,basisVector j) (0,basisVector i)

private def force {n : ℕ} (L : Energy (X n)) (z : X n × X n) : X n :=
  fun i => D L z.1 z.2 (basisVector i,0) - H L z.1 z.2 (z.2,0) (0,basisVector i)

/-- Invert the fundamental tensor in the Euler–Lagrange equation. At the
zero section and outside the chart the acceleration is set to zero. -/
def acceleration {n : ℕ} (L : Energy (X n)) (U : Set (X n)) (z : X n × X n) : X n := by
  classical
  exact if z.1 ∈ U ∧ z.2 ≠ 0 then (fundamental L z)⁻¹.mulVec (force L z) else 0

private theorem linear_basis {n : ℕ} (F : (X n × X n) →L[ℝ] ℝ) (v : X n) :
    F (0,v) = ∑ i, v i * F (0,basisVector i) := by
  let J : X n →L[ℝ] X n × X n := (0 : X n →L[ℝ] X n).prod (ContinuousLinearMap.id ℝ (X n))
  let C := F.comp J
  have h : C (∑ i, v i • basisVector i) = ∑ i, v i * C (basisVector i) := by simp
  rw [basis_sum] at h
  exact h

private theorem fundamental_apply {n : ℕ} (L : Energy (X n)) (z : X n × X n) (v : X n) (i : Fin n) :
    (fundamental L z).mulVec v i = H L z.1 z.2 (0,v) (0,basisVector i) := by
  let B := (apply ℝ ℝ ((0 : X n),basisVector i)).comp (H L z.1 z.2)
  have H := linear_basis B v
  simp only [B,comp_apply,apply_apply] at H
  rw [H]
  simp [fundamental,Matrix.mulVec,dotProduct,mul_comm]

private theorem fundamental_unit {n : ℕ} {L : Energy (X n)} {U : Set (X n)}
    (F : FinslerEnergy L U) {z : X n × X n} (hx : z.1 ∈ U) (hv : z.2 ≠ 0) :
    IsUnit (fundamental L z).det := by
  apply (fundamental L z).isUnit_iff_isUnit_det.mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro a b hab
  by_contra hn
  have hz : a-b ≠ 0 := sub_ne_zero.mpr hn
  have h (i : Fin n) : H L z.1 z.2 (0,a-b) (0,basisVector i) = 0 := by
    rw [← fundamental_apply L z (a-b),Matrix.mulVec_sub,hab,sub_self]
    rfl
  have hh := linear_basis (H L z.1 z.2 (0,a-b)) (a-b)
  simp only [h,mul_zero,Finset.sum_const_zero] at hh
  exact (ne_of_gt (F.strong _ hx _ hv _ hz)) hh

private theorem acceleration_law {n : ℕ} {L : Energy (X n)} {U : Set (X n)}
    (F : FinslerEnergy L U) {z : X n × X n} (hx : z.1 ∈ U) (hv : z.2 ≠ 0) (k : X n) :
    H L z.1 z.2 (z.2,acceleration L U z) (0,k) = D L z.1 z.2 (k,0) := by
  have hacc : (fundamental L z).mulVec (acceleration L U z) = force L z := by
    rw [acceleration,if_pos ⟨hx,hv⟩,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (fundamental_unit F hx hv),Matrix.one_mulVec]
  let B := H L z.1 z.2 (z.2,acceleration L U z)
  let M : (X n × X n) →L[ℝ] ℝ := (D L z.1 z.2).comp ((snd ℝ (X n) (X n)).prod 0)
  have h (i : Fin n) : B (0,basisVector i) = M (0,basisVector i) := by
    have h₁ := congrFun hacc i
    rw [fundamental_apply] at h₁
    change _ = D L z.1 z.2 (basisVector i,0)-H L z.1 z.2 (z.2,0) (0,basisVector i) at h₁
    change H L z.1 z.2 (z.2,acceleration L U z) (0,basisVector i) = D L z.1 z.2 (basisVector i,0)
    rw [show (z.2,acceleration L U z) = (z.2,0)+(0,acceleration L U z) by simp]
    simp only [map_add,add_apply]
    linarith
  change B (0,k) = M (0,k)
  rw [linear_basis B,linear_basis M]
  simp only [h]

private theorem law_unique {n : ℕ} {L : Energy (X n)} {U : Set (X n)}
    (F : FinslerEnergy L U) {z : X n × X n} (hx : z.1 ∈ U) (hv : z.2 ≠ 0)
    {a b : X n} (ha : ∀ k, H L z.1 z.2 (z.2,a) (0,k) = D L z.1 z.2 (k,0))
    (hb : ∀ k, H L z.1 z.2 (z.2,b) (0,k) = D L z.1 z.2 (k,0)) : a = b := by
  by_contra hn
  have h := F.strong _ hx _ hv _ (sub_ne_zero.mpr hn)
  have he : ((0 : X n),a-b) = (z.2,a)-(z.2,b) := by simp
  have hh := congrArg (fun B : (X n × X n) →L[ℝ] ℝ => B (0,a-b))
    ((H L z.1 z.2).map_sub (z.2,a) (z.2,b))
  simp only [sub_apply,ha (a-b),hb (a-b),sub_self] at hh
  rw [← he] at hh
  rw [hh] at h
  exact (lt_irrefl _ h)

private theorem acceleration_homogeneous {n : ℕ} {L : Energy (X n)} {U : Set (X n)}
    (F : FinslerEnergy L U) (x v : X n) (s : ℝ) :
    acceleration L U (x,s • v) = s^2 • acceleration L U (x,v) := by
  classical
  by_cases hx : x ∈ U
  · by_cases hv : v = 0
    · simp [acceleration,hv]
    by_cases hs : s = 0
    · simp [acceleration,hs]
    have hsv : s • v ≠ 0 := smul_ne_zero hs hv
    apply law_unique F (z := (x,s • v)) hx hsv (acceleration_law F hx hsv)
    intro k
    have ha : H L x v (v,acceleration L U (x,v)) (0,k) = D L x v (k,0) :=
      acceleration_law F (z := (x,v)) hx hv k
    rw [D_scale F hx hv hs (k,0),H_scale F hx hv hs (s • v,s^2 • acceleration L U (x,v)) (0,k)]
    simp only [KKM.CoupledQuarticSpray.velocityDilation_apply,smul_zero]
    have H₁ : s⁻¹ • (s^2 • acceleration L U (x,v)) = s • acceleration L U (x,v) := by
      rw [smul_smul, show s⁻¹*s^2 = s by field_simp; ring]
    have H₂ : (s • v,s • acceleration L U (x,v)) = s • (v,acceleration L U (x,v)) := rfl
    rw [H₁,H₂,show ((0 : X n),s⁻¹ • k) = s⁻¹ • ((0 : X n),k) by simp]
    simp only [map_smul, smul_apply,smul_eq_mul, ha]
    field_simp
  · simp [acceleration,hx]

private theorem acceleration_smooth {n : ℕ} {L : Energy (X n)} {U : Set (X n)}
    (F : FinslerEnergy L U) (hU : IsOpen U) {x v : X n} (hx : x ∈ U) (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (acceleration L U) (x,v) := by
  classical
  have hnear : ∀ᶠ z : X n × X n in 𝓝 (x,v), z.1 ∈ U ∧ z.2 ≠ 0 :=
    (continuous_fst.continuousAt (x := (x,v))).tendsto.eventually (hU.mem_nhds hx) |>.and
      ((continuous_snd.continuousAt (x := (x,v))).tendsto.eventually
        (isOpen_ne.mem_nhds (show v ∈ {w : X n | w ≠ 0} from hv)))
  have he : acceleration L U =ᶠ[𝓝 (x,v)] fun z =>
      (fundamental L z)⁻¹.mulVec (force L z) :=
    hnear.mono fun z hz => by simp [acceleration,hz]
  have hB := H_smooth F hx hv
  have hD : ContDiffAt ℝ ∞ (fun z : X n × X n => D L z.1 z.2) (x,v) :=
    (F.smooth x hx v hv).fderiv_right (by simp : ∞+1 ≤ (∞ : WithTop ℕ∞))
  have hM (i j : Fin n) : ContDiffAt ℝ ∞ (fun z => fundamental L z i j) (x,v) :=
    (hB.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hF (i : Fin n) : ContDiffAt ℝ ∞ (fun z => force L z i) (x,v) :=
    (hD.clm_apply contDiffAt_const).sub
      ((hB.clm_apply (contDiffAt_snd.prodMk contDiffAt_const)).clm_apply contDiffAt_const)
  have hdet (M : (X n × X n) → Matrix (Fin n) (Fin n) ℝ)
      (hm : ∀ i j, ContDiffAt ℝ ∞ (fun z => M z i j) (x,v)) :
      ContDiffAt ℝ ∞ (fun z => (M z).det) (x,v) := by
    simp only [Matrix.det_apply']
    exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hm (σ i) i)
  have hInv (i j : Fin n) : ContDiffAt ℝ ∞ (fun z => (fundamental L z)⁻¹ i j) (x,v) := by
    have hadj : ContDiffAt ℝ ∞ (fun z => (fundamental L z).adjugate i j) (x,v) := by
      simp only [Matrix.adjugate_apply]
      apply hdet
      intro k l
      simp only [Matrix.updateRow_apply]
      split
      · exact contDiffAt_const
      · exact hM k l
    simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
    exact ((hdet (fundamental L) hM).inv (isUnit_iff_ne_zero.mp (fundamental_unit F hx hv))).mul hadj
  apply ContDiffAt.congr_of_eventuallyEq _ he
  rw [contDiffAt_pi]
  intro i
  simpa only [Matrix.mulVec,dotProduct] using
    (ContDiffAt.sum (s := Finset.univ) fun j _ => (hInv i j).mul (hF j))

/-- The acceleration constructed from the fundamental tensor is the
smooth, reversible Euler–Lagrange spray on the slit domain. -/
theorem canonical_energySpray {n : ℕ} {L : Energy (X n)} {U : Set (X n)}
    (F : FinslerEnergy L U) (hU : IsOpen U) : EnergySpray L U (acceleration L U) :=
  ⟨acceleration_homogeneous F,fun _ hx _ hv => acceleration_smooth F hU hx hv,
    fun x hx v hv k => acceleration_law F (z := (x,v)) hx hv k⟩

section Hull

open KKM.ShortHullTrapping KKM.GaussLemma KKM.AffineHullTrapping
open private homogeneous_bounds from CoupledQuarticRegularity
open private convexOn_sq_norm_of_acceleration_le from ShortHullTrapping
open private pairs_near_of_coordinateBall from EinsteinRankOneDescent

private abbrev I := Icc (0 : ℝ) 1
private abbrev V := Coord3
private abbrev e := euclideanCoordinates

private theorem eventual_quadratic_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V] {A : V × V → V} {p : V}
    (hA : ∀ x v (s : ℝ), A (x,s • v) = s^2 • A (x,v))
    (hS : ∀ v ≠ 0, ContDiffAt ℝ ∞ A (p,v)) :
    ∃ C ≥ (1 : ℝ), ∀ᶠ z in 𝓝 (p,(0 : V)), ‖A z‖ ≤ C*‖z.2‖^2 := by
  let T (z : V × V) := (p+z.1,z.2)
  let T' (z : V × V) := (z.1-p,z.2)
  have hc : Continuous T' := (continuous_fst.sub continuous_const).prodMk continuous_snd
  obtain ⟨r,hr,C,hC,hB⟩ := homogeneous_bounds
    (F := A ∘ T) (fun x v s => hA (p+x) v s) (fun v hv => by
      have h : ContDiffAt ℝ 2 A (T (0,v)) := by
        simpa [T] using (hS v hv).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
      exact h.comp (0,v) ((contDiffAt_const.add contDiffAt_fst).prodMk contDiffAt_snd))
  refine ⟨C,hC,?_⟩
  have ht : Tendsto T' (𝓝 (p,0)) (𝓝 (0,0)) := by
    simpa [T'] using (hc.continuousAt (x := (p,0))).tendsto
  have hN : ∀ᶠ z in 𝓝 ((0 : V), (0 : V)), z ∈ ball (0,0) r := ball_mem_nhds _ hr
  filter_upwards [ht.eventually hN] with z hz
  simpa [T,T',Function.comp_def,Prod.eta] using (hB (T' z) hz).1

private theorem coordinate_trap_of_equiv {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [ProperSpace V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : V ≃L[ℝ] E)
    {A : V × V → V} {p : V} (g : ShortExponential A p)
    (hA : ∀ x v (s : ℝ), A (x,s • v) = s^2 • A (x,v))
    (hS : ∀ v ≠ 0, ContDiffAt ℝ ∞ A (p,v)) :
    ∃ R > (0 : ℝ), ∀ r ≤ R, ∀ x ∈ coordinateBall e p r, ∀ y ∈ coordinateBall e p r,
      (x,y) ∈ g.segmentDomain ∧ ∀ t ∈ I, g.segment (x,y) t ∈ coordinateBall e p r := by
  obtain ⟨C,hC,hB⟩ := eventual_quadratic_bound hA hS
  let K := ‖(e : V →L[ℝ] E)‖*C*‖(e.symm : E →L[ℝ] V)‖^2
  have hcut : ∀ᶠ z : V × V in 𝓝 (p,(0 : V)), ‖e (z.1-p)‖*K < 1 := by
    have h : Continuous (fun z : V × V => ‖e (z.1-p)‖*K) :=
      ((e.continuous.comp (continuous_fst.sub continuous_const)).norm).mul continuous_const
    have H := h.continuousAt (x := (p,(0 : V))).tendsto
    simp only [sub_self,map_zero,norm_zero,zero_mul] at H
    exact H.eventually (Iio_mem_nhds zero_lt_one)
  have hn := (inverse_tendsto_rest g).eventually (shortExponential_phase_stays_near g (hB.and hcut))
  obtain ⟨R,hR,hN⟩ := pairs_near_of_coordinateBall e
    ((show ∀ᶠ ab in 𝓝 (p,p), ab ∈ g.segmentDomain from
      g.segmentDomain_open.mem_nhds g.segmentDomain_base).and hn)
  refine ⟨R,hR,fun r hr x hx y hy => ?_⟩
  obtain ⟨hab,hphase⟩ := hN x (hx.trans hr) y (hy.trans hr)
  let z := g.endpointChart.symm (x,y)
  let X (t : ℝ) := e ((g.path z t).1-p)
  let Vt (t : ℝ) := e (g.path z t).2
  let At (t : ℝ) := e (A (g.path z t))
  have hX (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt X (Vt t) I t := by
    have H : HasDerivWithinAt (fun s => (g.path z s).1) (g.path z t).2 I t :=
      (g.follows z hab.1.2 t ht).fst
    exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (H.sub_const p)
  have hV (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt Vt (At t) I t := by
    have H : HasDerivWithinAt (fun s => (g.path z s).2) (A (g.path z t)) I t :=
      (g.follows z hab.1.2 t ht).snd
    exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t H
  have hacc (t : ℝ) (ht : t ∈ I) : ‖X t‖*‖At t‖ ≤ ‖Vt t‖^2 := by
    have hw : ‖(g.path z t).2‖ ≤ ‖(e.symm : E →L[ℝ] V)‖*‖Vt t‖ := by
      simpa [Vt] using (e.symm : E →L[ℝ] V).le_opNorm (Vt t)
    have hb : ‖At t‖ ≤ K*‖Vt t‖^2 := by
      calc
        _ ≤ ‖(e : V →L[ℝ] E)‖*‖A (g.path z t)‖ := (e : V →L[ℝ] E).le_opNorm _
        _ ≤ _ := by
          have H := (hphase t ht).1.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hw 2) (zero_le_one.trans hC))
          convert mul_le_mul_of_nonneg_left H (norm_nonneg (e : V →L[ℝ] E)) using 1
          dsimp [K]
          ring
    have ht' : ‖X t‖*K ≤ 1 := (hphase t ht).2.le
    calc
      _ ≤ ‖X t‖*(K*‖Vt t‖^2) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_of_le_one_left (sq_nonneg _) ht'
  have hconv := convexOn_sq_norm_of_acceleration_le hX hV hacc
  refine ⟨hab,fun t ht => ?_⟩
  have h₀ : ‖X 0‖ ≤ r := by
    change ‖e (g.segment (x,y) 0-p)‖ ≤ r
    rw [g.segment_zero hab,map_sub,← dist_eq_norm]
    exact hx
  have h₁ : ‖X 1‖ ≤ r := by
    change ‖e (g.segment (x,y) 1-p)‖ ≤ r
    rw [g.segment_one hab,map_sub,← dist_eq_norm]
    exact hy
  have hr₀ := (norm_nonneg _).trans h₀
  have h := hconv.2 (show (0 : ℝ) ∈ I by norm_num) (show (1 : ℝ) ∈ I by norm_num)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add] at h
  have hle : ‖X t‖^2 ≤ r^2 := h.trans (calc
    _ ≤ (1-t)*r^2+t*r^2 := add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₀ 2) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) ht.1)
    _ = _ := by ring)
  change dist (e (g.segment (x,y) t)) (e p) ≤ r
  rw [dist_eq_norm,← map_sub]
  exact (sq_le_sq₀ (norm_nonneg _) hr₀).mp hle

private theorem coordinate_trap {A : V × V → V} {p : V} (g : ShortExponential A p)
    (hA : ∀ x v (s : ℝ), A (x,s • v) = s^2 • A (x,v))
    (hS : ∀ v ≠ 0, ContDiffAt ℝ ∞ A (p,v)) :
    ∃ R > (0 : ℝ), ∀ r ≤ R, ∀ x ∈ coordinateBall e p r, ∀ y ∈ coordinateBall e p r,
      (x,y) ∈ g.segmentDomain ∧ ∀ t ∈ I, g.segment (x,y) t ∈ coordinateBall e p r :=
  coordinate_trap_of_equiv e g hA hS

/-- One interpolation step uses all absolutely continuous minimizing images in
the coordinate domain. -/
def minimizingStage {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (L : Energy V) (U G : Set V) : ℕ → Set V
  | 0 => G
  | n+1 =>
    let H := minimizingStage L U G n
    H ∪ {w | ∃ x ∈ H, ∃ y ∈ H, ∃ c : ACCurve x y, MinimizingIn L U c ∧ w ∈ range c.position}

def minimizingHull {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (L : Energy V) (U G : Set V) : Set V := ⋃ n, minimizingStage L U G n

private theorem stage_eq_on_trap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {A : V × V → V} {p : V} (g : ShortExponential A p)
    {L : Energy V} {U G N : Set V} (hG : G ⊆ N)
    (h : ∀ x ∈ N, ∀ y ∈ N,
      (x,y) ∈ g.segmentDomain ∧ MapsTo (g.segment (x,y)) I N ∧
      ∃ c : ACCurve x y, MinimizingIn L U c ∧ range c.position = g.segment (x,y) '' I ∧
        ∀ d : ACCurve x y, MinimizingIn L U d → range d.position = range c.position) :
    ∀ n, minimizingStage L U G n = shortStage g G n ∧ shortStage g G n ⊆ N := by
  classical
  intro n
  induction n with
  | zero => exact ⟨rfl,hG⟩
  | succ n ih =>
    obtain ⟨he,hn⟩ := ih
    refine ⟨?_,?_⟩
    · ext w
      simp only [minimizingStage,shortStage,KKM.HullStageDescent.stage,mem_union,mem_setOf_eq,he]
      refine or_congr Iff.rfl ⟨?_,?_⟩
      · rintro ⟨x,hx,y,hy,d,hd,hw⟩
        obtain ⟨hab,_,c,_,hc,hu⟩ := h x (hn hx) y (hn hy)
        rw [hu d hd,hc] at hw
        obtain ⟨t,ht,hwt⟩ := hw
        exact ⟨x,hx,y,hy,⟨t,ht⟩,by simpa only [hab,if_pos] using hwt⟩
      · rintro ⟨x,hx,y,hy,t,hw⟩
        obtain ⟨hab,_,c,hc,he, _⟩ := h x (hn hx) y (hn hy)
        refine ⟨x,hx,y,hy,c,hc,?_⟩
        rw [he]
        exact ⟨t,t.property,by simpa only [hab,if_pos] using hw⟩
    · rintro w (hw | ⟨x,hx,y,hy,t,hw⟩)
      · exact hn hw
      · obtain ⟨hab,hm,_⟩ := h x (hn hx) y (hn hy)
        have he' : g.segment (x,y) t = w := by simpa only [hab,if_pos] using hw
        exact he' ▸ hm t.property

/-- A common coordinate trap identifies all finite stages with those obtained
using every absolutely continuous minimizer in the open comparison domain. -/
theorem all_minimizing_stages_eq_in_neighborhood {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [ProperSpace V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : V ≃L[ℝ] E)
    {L : Energy V} {U : Set V} {A : V × V → V}
    (F : FinslerEnergy L U) (S : EnergySpray L U A) (hU : IsOpen U) {p : V} (hp : p ∈ U)
    (g : ShortExponential A p) :
    ∃ N ∈ 𝓝 p, ∀ G ⊆ N, ∀ n,
      minimizingStage L U G n = shortStage g G n ∧ shortStage g G n ⊆ N := by
  obtain ⟨R,hR,htrap⟩ := coordinate_trap_of_equiv e g S.homogeneous (S.smooth p hp)
  obtain ⟨δ,hδ,hmin⟩ := pairs_near_of_coordinateBall e (eventually_unique_minimizing hU F S hp g)
  let r := min R δ
  have hr : 0 < r := lt_min hR hδ
  let N := coordinateBall e p r
  have hN : N ∈ 𝓝 p := e.continuous.continuousAt.tendsto (closedBall_mem_nhds _ hr)
  refine ⟨N,hN, fun G hG => stage_eq_on_trap g hG ?_⟩
  intro x hx y hy
  have ht := htrap r (min_le_left _ _) x hx y hy
  exact ⟨ht.1, fun t ht' => ht.2 t ht', (hmin x (show dist (e x) (e p) ≤ δ from
    le_trans hx (min_le_right _ _)) y (show dist (e y) (e p) ≤ δ from
    le_trans hy (min_le_right _ _))).2⟩

theorem eventually_minimizing_stage_eq {L : Energy V} {U : Set V} {A : V × V → V}
    (F : FinslerEnergy L U) (S : EnergySpray L U A) (hU : IsOpen U) {p : V} (hp : p ∈ U)
    (g : ShortExponential A p) :
    ∀ᶠ ab in 𝓝 (p,p),
      (∀ n, minimizingStage L U ({p,ab.1,ab.2} : Set V) n = shortStage g {p,ab.1,ab.2} n) ∧
      minimizingHull L U ({p,ab.1,ab.2} : Set V) = shortHull g {p,ab.1,ab.2} := by
  obtain ⟨N,hN,hstages⟩ := all_minimizing_stages_eq_in_neighborhood e F S hU hp g
  have hpN := mem_of_mem_nhds hN
  filter_upwards [prod_mem_nhds hN hN] with ab hab
  have hG : ({p,ab.1,ab.2} : Set V) ⊆ N := by
    intro w hw
    simp only [mem_insert_iff,mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · exact hpN
    · exact hab.1
    · exact hab.2
  have he := hstages _ hG
  exact ⟨fun n => (he n).1,iUnion_congr fun n => (he n).1⟩

/-- Local compactness of ordinary minimizing hulls of anchored triples in
dimension three characterizes projective flatness of the canonical spray. -/
theorem compact_minimizing_hulls_iff_straightPathCharts {L : Energy V} {U : Set V}
    (hU : IsOpen U) (F : FinslerEnergy L U) :
    (∀ p ∈ U, ∀ᶠ ab : V × V in 𝓝 (p,p),
      IsCompact (minimizingHull L U ({p,ab.1,ab.2} : Set V))) ↔
    (∀ p ∈ U, ∃ g : ShortExponential (acceleration L U) p, Nonempty (StraightPathChart g)) := by
  have S := canonical_energySpray F hU
  have hshort := compact_anchored_hulls_iff_straightPathCharts hU S.homogeneous S.smooth
  rw [← hshort]
  constructor
  · intro h p hp
    obtain ⟨g⟩ := (S.short_chart_and_lipschitz hp).1
    refine ⟨g,?_⟩
    filter_upwards [h p hp,eventually_minimizing_stage_eq F S hU hp g] with ab hc he
    rwa [← he.2]
  · intro h p hp
    obtain ⟨g,hc⟩ := h p hp
    filter_upwards [hc,eventually_minimizing_stage_eq F S hU hp g] with ab hc he
    rwa [he.2]

private theorem length_eq_on_domain {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {L K : Energy V} {U : Set V} {x y : V}
    (h : ∀ v ∈ U, ∀ w, L v w = K v w) (c : ACCurve x y)
    (hc : range c.position ⊆ U) : c.length L = c.length K := by
  apply intervalIntegral.integral_congr
  intro t _
  simp only [h _ (hc (mem_range_self (time t))) (c.velocity t)]

private theorem minimizingIn_congr {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {L K : Energy V} {U : Set V}
    (h : ∀ v ∈ U, ∀ w, L v w = K v w) {x y : V} (c : ACCurve x y) :
    MinimizingIn L U c ↔ MinimizingIn K U c := by
  unfold MinimizingIn
  apply and_congr_right
  intro hc
  simp_rw [length_eq_on_domain h c hc]
  constructor <;> intro hm d hd
  · rw [← length_eq_on_domain h d hd]
    exact hm d hd
  · rw [length_eq_on_domain h d hd]
    exact hm d hd

/-- Equal energies throughout the comparison domain have the same ordinary
minimizing stages there. -/
theorem minimizingStage_congr {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {L K : Energy V} {U G : Set V}
    (h : ∀ v ∈ U, ∀ w, L v w = K v w) :
    ∀ n, minimizingStage L U G n = minimizingStage K U G n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [minimizingStage,ih,minimizingIn_congr h]

private theorem minimizingHull_congr {L K : Energy V} {U G : Set V}
    (h : ∀ v ∈ U, ∀ w, L v w = K v w) :
    minimizingHull L U G = minimizingHull K U G :=
  iUnion_congr (minimizingStage_congr h)

/-- The local characterization for an energy given only on the coordinate
domain. The continuous extension used for the action argument agrees
with the original energy at every point of the smaller chart. -/
theorem exists_local_minimizing_rigidity {L : Energy V} {U : Set V} (hU : IsOpen U)
    (hcont : ContinuousOn (onPhase L) (U ×ˢ (univ : Set V)))
    (hHom : ∀ x ∈ U, ∀ v (s : ℝ), L x (s • v) = s^2 * L x v)
    (hS : ∀ x ∈ U, ∀ v ≠ (0 : V), ContDiffAt ℝ ∞ (onPhase L) (x,v))
    (hP : ∀ x ∈ U, ∀ v ≠ (0 : V), ∀ w ≠ (0 : V), 0 < H L x v (0,w) (0,w))
    {p : V} (hp : p ∈ U) :
    ∃ r > (0 : ℝ), ball p r ⊆ U ∧ ∃ K : Energy V,
      (∀ x ∈ ball p r, ∀ v, K x v = L x v) ∧
      ((∀ x ∈ ball p r, ∀ᶠ ab : V × V in 𝓝 (x,x),
        IsCompact (minimizingHull L (ball p r) ({x,ab.1,ab.2} : Set V))) ↔
        (∀ x ∈ ball p r, ∃ g : ShortExponential (acceleration K (ball p r)) x,
          Nonempty (StraightPathChart g))) := by
  obtain ⟨R,hR,hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
  have hsub : closedBall p (R/2) ⊆ U := (closedBall_subset_ball (half_lt_self hR)).trans hRU
  obtain ⟨K,F,he⟩ := localize_energy (half_pos hR) hsub hcont hHom hS hP
  refine ⟨R/2,half_pos hR,ball_subset_closedBall.trans hsub,K,he,?_⟩
  simpa only [minimizingHull_congr he] using
    (compact_minimizing_hulls_iff_straightPathCharts isOpen_ball F)

end Hull

#print axioms canonical_energySpray
#print axioms eventually_minimizing_stage_eq
#print axioms all_minimizing_stages_eq_in_neighborhood
#print axioms compact_minimizing_hulls_iff_straightPathCharts
#print axioms exists_local_minimizing_rigidity

end
end KKM.FinslerMinimizingRigidity
