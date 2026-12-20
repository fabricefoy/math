import EinsteinStationaryTransportLifts
import EinsteinQuarticArithmetic

/-! Exact finite certificate for solvability of the quartic trace equation. -/

open scoped BigOperators Matrix

namespace KKM.EinsteinQuarticRange
open CoordinateMetricJet EinsteinStationarySecondJet EinsteinStationaryJetSection
open EinsteinQuarticArithmetic (flat applyFlat pack readPacked PackedJet lowerFast qtable
  pairChecked pairsChecked)

set_option maxRecDepth 4096
set_option synthInstance.maxSize 256
set_option maxHeartbeats 2500000

private abbrev Tensor (K : Type) := I → I → I → I → K
private def pairId (i j : I) : Fin 10 :=
  ![![0,1,2,3], ![1,4,5,6], ![2,5,7,8], ![3,6,8,9]] i j
private def pairRep (k : Fin 10) : I × I :=
  ![(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)] k
private def key (m n b d : I) : Fin 100 :=
  ⟨10 * (pairId m n).val + (pairId b d).val, by omega⟩
private def obs {K : Type} (A : Tensor K) (i : Fin 100) : K :=
  let p := pairRep ⟨i.val / 10, by omega⟩
  let q := pairRep ⟨i.val % 10, by omega⟩
  A p.1 p.2 q.1 q.2

private theorem applyFlat_flat {K : Type} (A : Tensor K) (m n b d : I) :
    applyFlat A (flat m n b d) = A m n b d := by
  have h : ∀ m n b d : I,
      (Fin.ofNat' 4 ((flat m n b d).val / 64), Fin.ofNat' 4 ((flat m n b d).val / 16),
        Fin.ofNat' 4 ((flat m n b d).val / 4), Fin.ofNat' 4 (flat m n b d).val) = (m,n,b,d) := by
    decide
  simpa [applyFlat] using congrArg (fun p : I × I × I × I => A p.1 p.2.1 p.2.2.1 p.2.2.2) (h m n b d)

private theorem rep_key (m n b d : I) :
    (pairRep ⟨(key m n b d).val / 10, by have := (key m n b d).isLt; omega⟩,
      pairRep ⟨(key m n b d).val % 10, by omega⟩) = ((min m n,max m n),(min b d,max b d)) := by
  revert m n b d
  decide

private theorem obs_key {A : SecondPart} (hA : SymmetricSecond A) (m n b d : I) :
    obs A (key m n b d) = A m n b d := by
  have h := congrArg (fun p : (I × I) × (I × I) => A p.1.1 p.1.2 p.2.1 p.2.2)
    (rep_key m n b d)
  change obs A (key m n b d) = _ at h
  rw [h]
  rcases le_total m n with hmn | hnm <;> rcases le_total b d with hbd | hdb
  · simp [min_eq_left hmn,max_eq_right hmn,min_eq_left hbd,max_eq_right hbd]
  · simpa [min_eq_left hmn,max_eq_right hmn,min_eq_right hdb,max_eq_left hdb] using
      (hA m n b d).2.symm
  · simpa [min_eq_right hnm,max_eq_left hnm,min_eq_left hbd,max_eq_right hbd] using
      (hA m n b d).1.symm
  · simpa [min_eq_right hnm,max_eq_left hnm,min_eq_right hdb,max_eq_left hdb] using
      ((hA m n b d).1.trans (hA n m b d).2).symm

private def basisEntry {K : Type} [CommRing K] (l : Fin 100) : Tensor K :=
  fun m n b d => if l = key m n b d then 1 else 0

private theorem basisExpansion {A : SecondPart} (hA : SymmetricSecond A) :
    (∑ l, obs A l • basisEntry l) = A := by
  funext m n b d
  simp [Finset.sum_apply, Pi.smul_apply, basisEntry, mul_ite, obs_key hA]

private def entry {K : Type} [CommRing K] (m n b d : I) : Tensor K →ₗ[K] K where
  toFun A := A m n b d
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def c2 {K : Type} [CommRing K] (r c i j : I) : Tensor K →ₗ[K] K :=
  entry r i j c + entry r j i c - entry r c i j

private def r2 {K : Type} [CommRing K] (a b c d : I) : Tensor K →ₗ[K] K :=
  entry a d b c - entry b d a c - entry a c b d + entry b c a d

private def ric2 {K : Type} [CommRing K] (b d : I) : Tensor K →ₗ[K] K :=
  ∑ a, r2 a b a d

private def delta {K : Type} [CommRing K] (i j : I) : K := if i = j then 1 else 0

private def project8 {K : Type} [CommRing K] : Tensor K →ₗ[K] Tensor K :=
  LinearMap.pi fun r => LinearMap.pi fun s => LinearMap.pi fun i => LinearMap.pi fun j =>
    (8 : K) • entry r s i j + delta (K := K) r s • ((4 : K) • ric2 i j - delta (K := K) i j • ∑ b, ric2 b b)

private theorem ric2_real (A : SecondPart) (b d : I) :
    ric2 b d A = 2 * lowerRicci A b d := by
  change (∑ a, r2 a b a d) A = 2 * ∑ a, curvatureFromSecond A a b a d
  simp only [LinearMap.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp [r2, entry, curvatureFromSecond]
  ring

private theorem project8_eq {A : SecondPart} {κ : ℝ}
    (hRic : lowerRicci A = fun b d => κ * (1 : Matrix I I ℝ) b d) :
    project8 A = (8 : ℝ) • A := by
  funext r s i j
  simp only [project8, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, entry, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.smul_apply, smul_eq_mul]
  simp only [ric2_real, hRic, Matrix.one_apply, delta]
  by_cases h : i = j <;> simp [h, Fin.sum_univ_four]

private def prodForm {K : Type} [CommRing K] (f g : Tensor K →ₗ[K] K) :
    Tensor K →ₗ[K] Tensor K →ₗ[K] K :=
  LinearMap.mk₂ K (fun A B => f A * g B)
    (by intros; simp [add_mul]) (by intros; simp [mul_assoc])
    (by intros; simp [mul_add]) (by intros; simp [mul_left_comm])

private def side4 {K : Type} [CommRing K] (m n a b c d k : I) :
    Tensor K →ₗ[K] Tensor K →ₗ[K] K :=
  prodForm (c2 n c a k - (2 : K) • entry n a c k) (c2 m k b d) +
    prodForm (c2 m c a k - (2 : K) • entry m a c k) (c2 n k b d)

private def correction {K : Type} [CommRing K] (m n a b c d k : I) :
    Tensor K →ₗ[K] Tensor K →ₗ[K] K :=
  prodForm (c2 m k n a) (r2 k b c d) + prodForm (c2 m k n b) (r2 a k c d) +
    prodForm (c2 m k n c) (r2 a b k d) + prodForm (c2 m k n d) (r2 a b c k)

private def lower4 {K : Type} [CommRing K] (m n b d : I) :
    Tensor K →ₗ[K] Tensor K →ₗ[K] K :=
  ∑ a, ((∑ k, side4 m n a b a d k) - (∑ k, side4 m n b a a d k) -
    ∑ k, correction m n a b a d k)

private def lowerBilinear {K : Type} [CommRing K] :
    Tensor K →ₗ[K] Tensor K →ₗ[K] Tensor K :=
  LinearMap.mk₂ K (fun A B m n b d => lower4 m n b d A B)
    (by intros; funext m n b d; simp)
    (by intros; funext m n b d; simp)
    (by intros; funext m n b d; simp)
    (by intros; funext m n b d; simp)

private theorem c2_real (A : SecondPart) (r c i j : I) :
    c2 r c i j A = 2 * symbolFromSecond A r c i j := by
  simp [c2, entry, symbolFromSecond]
  ring

private theorem r2_real (A : SecondPart) (a b c d : I) :
    r2 a b c d A = 2 * curvatureFromSecond A a b c d := by
  simp [r2, entry, curvatureFromSecond]
  ring

private theorem lowerBilinear_diag (A : SecondPart) :
    lowerBilinear A A = (4 : ℝ) • lowerTrace A := by
  funext m n b d
  change lower4 m n b d A A = 4 * ∑ a, secondCurvatureLower A m n a b a d
  simp only [lower4, LinearMap.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hs (a b c d : I) :
      (∑ k, side4 m n a b c d k) A A =
        4 * ∑ k, ((symbolFromSecond A n c a k - A n a c k) * symbolFromSecond A m k b d +
          (symbolFromSecond A m c a k - A m a c k) * symbolFromSecond A n k b d) := by
    simp only [LinearMap.sum_apply, side4, LinearMap.add_apply, LinearMap.mk₂_apply,
      prodForm, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      entry, LinearMap.coe_mk, AddHom.coe_mk, c2_real, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hc :
      (∑ k, correction m n a b a d k) A A =
        4 * ∑ k, (symbolFromSecond A m k n a * curvatureFromSecond A k b a d +
          symbolFromSecond A m k n b * curvatureFromSecond A a k a d +
          symbolFromSecond A m k n a * curvatureFromSecond A a b k d +
          symbolFromSecond A m k n d * curvatureFromSecond A a b a k) := by
    simp only [LinearMap.sum_apply, correction, LinearMap.add_apply, prodForm, LinearMap.mk₂_apply,
      c2_real, r2_real, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp only [LinearMap.sub_apply]
  rw [hs, hs, hc]
  change _ = 4 * ((∑ k, _) - (∑ k, _) - ∑ k, _)
  ring


/- The tables specify an integer-valued solver for twice the quartic
symbol, on residuals for which the prediction returns twice the input.
Every identity used from the tables is checked below. -/
private def seeds : Array (List I × (I × I)) := #[
  ([0,0,0,0], (1,1)),
  ([0,0,0,0], (1,2)),
  ([0,0,0,0], (1,3)),
  ([0,0,0,0], (2,2)),
  ([0,0,0,0], (2,3)),
  ([0,0,0,0], (3,3)),
  ([0,0,0,1], (1,1)),
  ([0,0,0,1], (1,2)),
  ([0,0,0,1], (1,3)),
  ([0,0,0,1], (2,2)),
  ([0,0,0,1], (2,3)),
  ([0,0,0,1], (3,3)),
  ([0,0,0,2], (1,1)),
  ([0,0,0,2], (1,2)),
  ([0,0,0,2], (1,3)),
  ([0,0,0,2], (2,2)),
  ([0,0,0,2], (2,3)),
  ([0,0,0,2], (3,3)),
  ([0,0,0,3], (1,1)),
  ([0,0,0,3], (1,2)),
  ([0,0,0,3], (1,3)),
  ([0,0,0,3], (2,2)),
  ([0,0,0,3], (2,3)),
  ([0,0,0,3], (3,3)),
  ([0,0,1,1], (1,1)),
  ([0,0,1,1], (1,2)),
  ([0,0,1,1], (1,3)),
  ([0,0,1,1], (2,2)),
  ([0,0,1,1], (2,3)),
  ([0,0,1,1], (3,3)),
  ([0,0,1,2], (1,1)),
  ([0,0,1,2], (1,2)),
  ([0,0,1,2], (1,3)),
  ([0,0,1,2], (2,2)),
  ([0,0,1,2], (2,3)),
  ([0,0,1,2], (3,3)),
  ([0,0,1,3], (1,1)),
  ([0,0,1,3], (1,2)),
  ([0,0,1,3], (1,3)),
  ([0,0,1,3], (2,2)),
  ([0,0,1,3], (2,3)),
  ([0,0,1,3], (3,3)),
  ([0,0,2,2], (1,1)),
  ([0,0,2,2], (1,2)),
  ([0,0,2,2], (1,3)),
  ([0,0,2,2], (2,2)),
  ([0,0,2,2], (2,3)),
  ([0,0,2,2], (3,3)),
  ([0,0,2,3], (1,1)),
  ([0,0,2,3], (1,2)),
  ([0,0,2,3], (1,3)),
  ([0,0,2,3], (2,2)),
  ([0,0,2,3], (2,3)),
  ([0,0,2,3], (3,3)),
  ([0,0,3,3], (1,1)),
  ([0,0,3,3], (1,2)),
  ([0,0,3,3], (1,3)),
  ([0,0,3,3], (2,2)),
  ([0,0,3,3], (2,3)),
  ([0,0,3,3], (3,3)),
  ([0,1,1,1], (1,2)),
  ([0,1,1,1], (1,3)),
  ([0,1,1,1], (2,2)),
  ([0,1,1,2], (1,2)),
  ([0,1,1,2], (1,3)),
  ([0,1,1,2], (2,2)),
  ([0,1,1,3], (1,2)),
  ([0,1,1,3], (1,3)),
  ([0,1,1,3], (2,2)),
  ([0,1,2,2], (1,2)),
  ([0,1,2,2], (1,3)),
  ([0,1,2,2], (2,2)),
  ([0,1,2,3], (1,2)),
  ([0,1,2,3], (1,3)),
  ([0,1,2,3], (2,2)),
  ([0,1,3,3], (1,2)),
  ([0,1,3,3], (1,3)),
  ([0,1,3,3], (2,2)),
  ([1,1,1,1], (2,2)),
  ([1,1,1,2], (2,2)),
  ([1,1,1,3], (2,2)),
  ([1,1,2,2], (2,2)),
  ([1,1,2,3], (2,2)),
  ([1,1,3,3], (2,2))
]
private def weights : Array (List (Fin 100 × Int)) := #[
  [(4,-2),(11,4),(40,-1),(44,1),(47,-1),(49,-1),(70,1),(74,1),(77,-1),(79,-1),(94,2)],
  [(5,-2),(12,2),(21,2),(45,2),(50,-2),(75,2),(95,2)],
  [(6,-2),(13,2),(46,2),(64,-2),(76,2),(85,-2)],
  [(0,-1),(4,1),(7,-1),(9,1),(11,-4),(40,2),(44,-2),(47,2),(55,-4),(94,-2)],
  [(8,-2),(48,2),(56,-2),(65,-2),(84,2)],
  [(0,-1),(4,1),(7,1),(9,-1),(40,-1),(44,1),(47,-1),(49,1),(55,4),(70,-1),(74,-1),(77,1),(79,1)],
  [(10,-1),(14,-1),(17,1),(19,1),(91,-2)],
  [(15,-2),(20,-1),(24,1),(27,1),(29,1),(51,-2),(72,-2),(92,-2)],
  [(3,2),(28,2),(34,-2),(37,-2),(61,4),(73,-2),(82,2)],
  [(10,-1),(14,1),(17,-1),(19,1),(63,-4),(91,4)],
  [(18,-2),(53,2),(62,2),(81,-2)],
  [(19,-2),(63,4),(91,-2)],
  [(20,-1),(24,-1),(27,1),(29,1)],
  [(25,-2)],
  [(26,-2),(81,2)],
  [(20,1),(24,-1),(27,-3),(29,-1),(51,4),(72,4)],
  [(28,-2),(73,2),(82,2)],
  [(20,-2),(24,2),(27,2),(51,-4),(72,-4)],
  [(3,-2),(16,-2),(28,-2),(37,2)],
  [(35,-2)],
  [(1,2),(10,-1),(14,1),(17,-1),(19,-1),(25,2),(91,2)],
  [(3,2),(16,2),(28,2),(34,-2),(37,-4),(61,4),(82,4)],
  [(2,2),(15,2),(20,-2),(27,2),(51,-2),(72,-2),(92,2)],
  [(30,-2),(34,2),(37,2),(61,-4),(82,-4)],
  [(0,1),(4,-1),(7,-1),(9,-1),(33,4),(44,-2),(47,2),(49,2),(55,-4),(70,1),(74,1),(77,-1),(79,1),(94,-2),(97,-2)],
  [(45,-2)],
  [(13,-2),(46,-4),(58,-2),(64,2),(67,2)],
  [(40,-1),(44,1),(47,-1),(49,1)],
  [(48,-2)],
  [(0,-1),(4,1),(7,1),(9,1),(33,-4),(40,-1),(44,1),(47,-1),(49,-3),(55,4),(70,-1),(74,-1),(77,1),(79,-1),(94,2),(97,2)],
  [(12,2),(45,2),(50,-2),(54,-2),(57,2),(68,2)],
  [(55,-2)],
  [(23,-2),(56,-4),(78,-2),(84,2),(87,2)],
  [(12,2),(45,2),(50,-2),(68,2)],
  [(58,-2)],
  [(12,-4),(45,-4),(50,2),(54,2),(57,-2),(68,-4)],
  [(13,-2),(46,-2),(58,-2),(67,2)],
  [(65,-2)],
  [(0,-1),(4,1),(7,1),(9,1),(11,2),(33,-4),(40,-2),(44,2),(47,-2),(49,-2),(55,6),(70,-1),(74,-1),(77,1),(79,-1),(94,2),(97,2)],
  [(13,-2),(46,-2),(58,-2),(64,2)],
  [(68,-2)],
  [(13,4),(46,4),(58,4),(60,-2),(64,-2),(67,-2)],
  [(70,-1),(74,-1),(77,1),(79,1)],
  [(75,-2)],
  [(76,-2)],
  [(70,-1),(74,1),(77,-1),(79,1)],
  [(78,-2)],
  [(79,-2)],
  [(23,-2),(56,-2),(78,-2),(87,2)],
  [(85,-2)],
  [(12,-2),(21,2),(45,-2),(54,2),(57,-2),(68,-2),(75,2)],
  [(23,-2),(56,-2),(78,-2),(84,2)],
  [(0,-1),(4,1),(7,1),(9,1),(11,-2),(33,-2),(55,2),(70,-1),(74,-1),(77,1),(79,-1)],
  [(23,4),(56,4),(78,4),(80,-2),(84,-2),(87,-2)],
  [(0,-1),(4,1),(7,1),(9,1),(33,-4),(40,-1),(44,1),(47,-1),(49,-1),(55,4),(70,-1),(74,-1),(77,1),(79,-1),(97,2)],
  [(95,-2)],
  [(13,2),(31,2),(46,2),(58,2),(60,-2),(67,-2),(85,2)],
  [(0,-1),(4,1),(7,1),(9,1),(33,-4),(40,-1),(44,1),(47,-1),(49,-1),(55,4),(70,-1),(74,-1),(77,1),(79,-1),(94,2)],
  [(23,2),(32,2),(56,2),(65,2),(78,2),(80,-2),(84,-2)],
  [(0,2),(4,-2),(7,-2),(9,-2),(33,8),(40,2),(44,-2),(47,2),(49,2),(55,-8),(70,2),(74,2),(77,-2),(79,2),(90,-2),(94,-2),(97,-2)],
  [(42,2)],
  [(3,-2),(16,-2),(28,-2),(34,2),(37,2),(43,2),(61,-4)],
  [(10,-1),(14,1),(17,1),(19,1),(41,-4),(91,-2)],
  [(10,-1),(14,1),(17,1),(19,1),(41,-2),(63,-2)],
  [(53,2),(81,-2)],
  [(20,-1),(24,1),(27,1),(29,1),(51,-4)],
  [(62,2)],
  [(63,2),(91,-2)],
  [(3,-2),(16,-2),(28,-2),(34,2),(37,2),(61,-4)],
  [(72,2)],
  [(73,2)],
  [(71,-2)],
  [(82,2)],
  [(20,-1),(24,1),(27,1),(29,1),(51,-2),(72,-2)],
  [(81,-2)],
  [(92,2)],
  [(3,-2),(16,-2),(28,-2),(34,2),(37,2),(61,-2),(82,-2)],
  [(91,-2)],
  [(0,-1),(4,1),(7,1),(9,1),(33,-4),(47,-2),(49,-2),(55,4),(70,-1),(74,-1),(77,1),(79,-1),(94,2),(97,2)],
  [(12,-2),(45,-2),(50,2),(57,-2),(68,-2)],
  [(13,2),(46,2),(58,2),(64,-2),(67,-2)],
  [(70,1),(74,-1),(77,-1),(79,-1)],
  [(23,2),(56,2),(78,2),(84,-2),(87,-2)],
  [(0,1),(4,-1),(7,-1),(9,-1),(33,4),(40,1),(44,-1),(47,1),(49,1),(55,-4),(70,1),(74,1),(77,-1),(79,1),(94,-2),(97,-2)]
]
private def prediction : Array (List (Fin 100 × Int)) := #[
  [(0,2)],
  [(1,2)],
  [(2,2)],
  [(3,2)],
  [(1,2)],
  [(4,2)],
  [(5,2)],
  [(6,2)],
  [(2,2)],
  [(5,2)],
  [(7,2)],
  [(8,2)],
  [(3,2)],
  [(6,2)],
  [(8,2)],
  [(9,2)],
  [(10,2)],
  [(11,2)],
  [(12,2)],
  [(13,2)],
  [(11,2)],
  [(14,2)],
  [(15,2)],
  [(16,2)],
  [(12,2)],
  [(15,2)],
  [(17,2)],
  [(18,2)],
  [(13,2)],
  [(16,2)],
  [(18,2)],
  [(19,2)],
  [(20,2)],
  [(21,2)],
  [(0,-1),(4,1),(7,1),(9,1),(11,-2),(33,-2)],
  [(23,2)],
  [(21,2)],
  [(24,2)],
  [(25,2)],
  [(26,2)],
  [(0,-1),(4,1),(7,1),(9,1),(11,-2),(33,-2)],
  [(25,2)],
  [(27,2)],
  [(28,2)],
  [(23,2)],
  [(26,2)],
  [(28,2)],
  [(29,2)],
  [(30,2)],
  [(31,2)],
  [(32,2)],
  [(33,2)],
  [(31,2)],
  [(34,2)],
  [(35,2)],
  [(1,-2),(10,1),(14,-1),(17,1),(19,1),(25,-2)],
  [(32,2)],
  [(35,2)],
  [(37,2)],
  [(2,-2),(15,-2),(20,1),(24,1),(27,-1),(29,1)],
  [(33,2)],
  [(1,-2),(10,1),(14,-1),(17,1),(19,1),(25,-2)],
  [(2,-2),(15,-2),(20,1),(24,1),(27,-1),(29,1)],
  [(3,-4),(16,-4),(28,-4),(30,2),(34,2),(37,2)],
  [(10,2)],
  [(11,2)],
  [(12,2)],
  [(13,2)],
  [(11,2)],
  [(14,2)],
  [(15,2)],
  [(16,2)],
  [(12,2)],
  [(15,2)],
  [(17,2)],
  [(18,2)],
  [(13,2)],
  [(16,2)],
  [(18,2)],
  [(19,2)],
  [(40,2)],
  [(41,2)],
  [(42,2)],
  [(43,2)],
  [(41,2)],
  [(44,2)],
  [(45,2)],
  [(46,2)],
  [(42,2)],
  [(45,2)],
  [(47,2)],
  [(48,2)],
  [(43,2)],
  [(46,2)],
  [(48,2)],
  [(49,2)],
  [(50,2)],
  [(51,2)],
  [(10,-1),(14,1),(17,1),(19,1),(41,-2),(63,-2)],
  [(53,2)],
  [(51,2)],
  [(54,2)],
  [(55,2)],
  [(56,2)],
  [(10,-1),(14,1),(17,1),(19,1),(41,-2),(63,-2)],
  [(55,2)],
  [(57,2)],
  [(58,2)],
  [(53,2)],
  [(56,2)],
  [(58,2)],
  [(12,4),(45,4),(50,-2),(54,-2),(57,2),(68,4)],
  [(60,2)],
  [(61,2)],
  [(62,2)],
  [(63,2)],
  [(61,2)],
  [(64,2)],
  [(65,2)],
  [(11,-2),(40,1),(44,-1),(47,1),(49,1),(55,-2)],
  [(62,2)],
  [(65,2)],
  [(67,2)],
  [(68,2)],
  [(63,2)],
  [(11,-2),(40,1),(44,-1),(47,1),(49,1),(55,-2)],
  [(68,2)],
  [(13,-4),(46,-4),(58,-4),(60,2),(64,2),(67,2)],
  [(20,2)],
  [(21,2)],
  [(0,-1),(4,1),(7,1),(9,1),(11,-2),(33,-2)],
  [(23,2)],
  [(21,2)],
  [(24,2)],
  [(25,2)],
  [(26,2)],
  [(0,-1),(4,1),(7,1),(9,1),(11,-2),(33,-2)],
  [(25,2)],
  [(27,2)],
  [(28,2)],
  [(23,2)],
  [(26,2)],
  [(28,2)],
  [(29,2)],
  [(50,2)],
  [(51,2)],
  [(10,-1),(14,1),(17,1),(19,1),(41,-2),(63,-2)],
  [(53,2)],
  [(51,2)],
  [(54,2)],
  [(55,2)],
  [(56,2)],
  [(10,-1),(14,1),(17,1),(19,1),(41,-2),(63,-2)],
  [(55,2)],
  [(57,2)],
  [(58,2)],
  [(53,2)],
  [(56,2)],
  [(58,2)],
  [(12,4),(45,4),(50,-2),(54,-2),(57,2),(68,4)],
  [(70,2)],
  [(71,2)],
  [(72,2)],
  [(73,2)],
  [(71,2)],
  [(74,2)],
  [(75,2)],
  [(76,2)],
  [(72,2)],
  [(75,2)],
  [(77,2)],
  [(78,2)],
  [(73,2)],
  [(76,2)],
  [(78,2)],
  [(79,2)],
  [(80,2)],
  [(81,2)],
  [(82,2)],
  [(20,-1),(24,1),(27,1),(29,1),(51,-2),(72,-2)],
  [(81,2)],
  [(84,2)],
  [(85,2)],
  [(12,2),(21,-2),(45,2),(54,-2),(57,2),(68,2),(75,-2)],
  [(82,2)],
  [(85,2)],
  [(87,2)],
  [(0,1),(4,-1),(7,-1),(9,-1),(11,2),(33,2),(55,-2),(70,1),(74,1),(77,-1),(79,1)],
  [(20,-1),(24,1),(27,1),(29,1),(51,-2),(72,-2)],
  [(12,2),(21,-2),(45,2),(54,-2),(57,2),(68,2),(75,-2)],
  [(0,1),(4,-1),(7,-1),(9,-1),(11,2),(33,2),(55,-2),(70,1),(74,1),(77,-1),(79,1)],
  [(23,-4),(56,-4),(78,-4),(80,2),(84,2),(87,2)],
  [(30,2)],
  [(31,2)],
  [(32,2)],
  [(33,2)],
  [(31,2)],
  [(34,2)],
  [(35,2)],
  [(1,-2),(10,1),(14,-1),(17,1),(19,1),(25,-2)],
  [(32,2)],
  [(35,2)],
  [(37,2)],
  [(2,-2),(15,-2),(20,1),(24,1),(27,-1),(29,1)],
  [(33,2)],
  [(1,-2),(10,1),(14,-1),(17,1),(19,1),(25,-2)],
  [(2,-2),(15,-2),(20,1),(24,1),(27,-1),(29,1)],
  [(3,-4),(16,-4),(28,-4),(30,2),(34,2),(37,2)],
  [(60,2)],
  [(61,2)],
  [(62,2)],
  [(63,2)],
  [(61,2)],
  [(64,2)],
  [(65,2)],
  [(11,-2),(40,1),(44,-1),(47,1),(49,1),(55,-2)],
  [(62,2)],
  [(65,2)],
  [(67,2)],
  [(68,2)],
  [(63,2)],
  [(11,-2),(40,1),(44,-1),(47,1),(49,1),(55,-2)],
  [(68,2)],
  [(13,-4),(46,-4),(58,-4),(60,2),(64,2),(67,2)],
  [(80,2)],
  [(81,2)],
  [(82,2)],
  [(20,-1),(24,1),(27,1),(29,1),(51,-2),(72,-2)],
  [(81,2)],
  [(84,2)],
  [(85,2)],
  [(12,2),(21,-2),(45,2),(54,-2),(57,2),(68,2),(75,-2)],
  [(82,2)],
  [(85,2)],
  [(87,2)],
  [(0,1),(4,-1),(7,-1),(9,-1),(11,2),(33,2),(55,-2),(70,1),(74,1),(77,-1),(79,1)],
  [(20,-1),(24,1),(27,1),(29,1),(51,-2),(72,-2)],
  [(12,2),(21,-2),(45,2),(54,-2),(57,2),(68,2),(75,-2)],
  [(0,1),(4,-1),(7,-1),(9,-1),(11,2),(33,2),(55,-2),(70,1),(74,1),(77,-1),(79,1)],
  [(23,-4),(56,-4),(78,-4),(80,2),(84,2),(87,2)],
  [(90,2)],
  [(91,2)],
  [(92,2)],
  [(3,-2),(16,-2),(28,-2),(34,2),(37,2),(61,-2),(82,-2)],
  [(91,2)],
  [(94,2)],
  [(95,2)],
  [(13,-2),(31,-2),(46,-2),(58,-2),(60,2),(67,2),(85,-2)],
  [(92,2)],
  [(95,2)],
  [(97,2)],
  [(23,-2),(32,-2),(56,-2),(65,-2),(78,-2),(80,2),(84,2)],
  [(3,-2),(16,-2),(28,-2),(34,2),(37,2),(61,-2),(82,-2)],
  [(13,-2),(31,-2),(46,-2),(58,-2),(60,2),(67,2),(85,-2)],
  [(23,-2),(32,-2),(56,-2),(65,-2),(78,-2),(80,2),(84,2)],
  [(0,-2),(4,2),(7,2),(9,2),(33,-8),(40,-2),(44,2),(47,-2),(49,-2),(55,8),(70,-2),(74,-2),(77,2),(79,-2),(90,2),(94,2),(97,2)]
]

private abbrev SparseRow := List (Fin 100 × Int)

private def weighted {K : Type} [CommRing K] (xs : SparseRow) (y : Fin 100 → K) : K :=
  (xs.map fun p => (p.2 : K) * y p.1).sum

private def coeff (xs : SparseRow) (j : Fin 100) : Int :=
  (xs.map fun p => if p.1 = j then p.2 else 0).sum

private theorem weighted_eq_sum (xs : SparseRow) (y : Fin 100 → ℝ) :
    weighted xs y = ∑ j, (coeff xs j : ℝ) * y j := by
  induction xs with
  | nil => simp [weighted, coeff]
  | cons p xs ih =>
    simp only [weighted, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [coeff, List.map_cons, List.sum_cons, Int.cast_add, add_mul,
      Finset.sum_add_distrib, Int.cast_ite, Int.cast_zero, ite_mul, zero_mul]
    simp

private theorem weighted_cast (xs : SparseRow) (y : Fin 100 → Int) :
    weighted xs (fun j => (y j : ℝ)) = ((weighted (K := Int) xs y : Int) : ℝ) := by
  induction xs with
  | nil => simp [weighted]
  | cons p xs ih =>
    simp only [weighted, List.map_cons, List.sum_cons] at ih ⊢
    simp only [Int.cast_add, Int.cast_mul, Int.cast_id, ih]

private def seedInt (i : Fin 84) : FourthMetricJet Int := fun m n r s a b =>
  let p := seeds[i.val]!
  if List.mergeSort [m,n,r,s] = p.1 ∧ pairId a b = pairId p.2.1 p.2.2 then 1 else 0

private theorem seedInt_symmetric : ∀ i, SymmetricFourth (seedInt i) := by
  unfold SymmetricFourth
  native_decide

private noncomputable def seedReal (i : Fin 84) : symmetricFourthSpace :=
  ⟨fun m n r s a b => (seedInt i m n r s a b : ℝ), by
    intro m n r s a b
    obtain ⟨h₁,h₂,h₃,h₄⟩ := seedInt_symmetric i m n r s a b
    exact ⟨congrArg Int.cast h₁, congrArg Int.cast h₂, congrArg Int.cast h₃, congrArg Int.cast h₄⟩⟩

private def trace4 (B : FourthMetricJet Int) : Tensor Int := fun m n b d =>
  ∑ a, (B m n a d b a - B m n b d a a - B m n a a b d + B m n b a a d)

private theorem seedReal_trace (i : Fin 84) (m n b d : I) :
    2 * quarticSymbol (seedReal i) m n b d = (trace4 (seedInt i) m n b d : ℝ) := by
  change 2 * ricciHessian (seedReal i).val m n b d = _
  simp only [ricciHessian, trace4, Finset.mul_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [curvatureHessian, seedReal, Int.cast_add, Int.cast_sub]
  ring

-- Cache the small matrices so the decision procedure scans scalar entries.
private def symbolColumns : Array (Array Int) :=
  Array.ofFn fun i : Fin 84 => Array.ofFn fun r : Fin 256 => applyFlat (trace4 (seedInt i)) r

private def weightMatrix : Array (Array Int) :=
  Array.ofFn fun i : Fin 84 => Array.ofFn fun j : Fin 100 => coeff weights[i.val]! j

private def columnAt (i : Fin 84) (r : Fin 256) : Int := (symbolColumns[i.val]!)[r.val]!
private def weightAt (i : Fin 84) (j : Fin 100) : Int := (weightMatrix[i.val]!)[j.val]!

private theorem columnAt_eq (i : Fin 84) (r : Fin 256) :
    columnAt i r = applyFlat (trace4 (seedInt i)) r := by
  simp [columnAt, symbolColumns, getElem!_pos, i.isLt, r.isLt]

private theorem weightAt_eq (i : Fin 84) (j : Fin 100) :
    weightAt i j = coeff weights[i.val]! j := by
  simp [weightAt, weightMatrix, getElem!_pos, i.isLt, j.isLt]

private theorem prediction_checked :
    ∀ (r : Fin 256) (j : Fin 100), coeff prediction[r.val]! j =
      ∑ i : Fin 84, columnAt i r * weightAt i j := by
  native_decide

private theorem prediction_real (m n b d : I) (j : Fin 100) :
    (coeff prediction[(flat m n b d).val]! j : ℝ) =
      ∑ i : Fin 84, (trace4 (seedInt i) m n b d : ℝ) * (coeff weights[i.val]! j : ℝ) := by
  have h := prediction_checked (flat m n b d) j
  simp only [columnAt_eq, weightAt_eq, applyFlat_flat] at h
  exact_mod_cast h

private noncomputable def solve (Y : Defect) : symmetricFourthSpace :=
  ∑ i : Fin 84, weighted weights[i.val]! (obs Y) • seedReal i

private theorem solve_eq (Y : Defect) (h : ∀ m n b d,
    2 * Y m n b d = weighted prediction[(flat m n b d).val]! (obs Y)) :
    quarticSymbol (solve Y) = Y := by
  funext m n b d
  have hp : 2 * quarticSymbol (solve Y) m n b d =
      weighted prediction[(flat m n b d).val]! (obs Y) := by
    simp only [solve, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    simp_rw [show ∀ s (i : Fin 84), (2 : ℝ) * (s * quarticSymbol (seedReal i) m n b d) =
      (trace4 (seedInt i) m n b d : ℝ) * s from fun s i => by rw [← seedReal_trace]; ring]
    simp_rw [weighted_eq_sum, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul, ← prediction_real]
  linarith [h m n b d]

private def castTensor (A : Tensor Int) : SecondPart := fun m n b d => (A m n b d : ℝ)

private theorem project8_cast (A : Tensor Int) :
    project8 (castTensor A) = castTensor (project8 A) := by
  funext r s i j
  change project8 (castTensor A) r s i j = (project8 A r s i j : ℝ)
  simp only [project8, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, ric2, r2, entry, LinearMap.coe_mk, AddHom.coe_mk,
    smul_eq_mul, castTensor, delta, apply_ite, Int.cast_one, Int.cast_zero]
  push_cast
  rfl

private theorem lowerBilinear_cast (A B : Tensor Int) :
    lowerBilinear (castTensor A) (castTensor B) = castTensor (lowerBilinear A B) := by
  funext m n b d
  change lower4 m n b d (castTensor A) (castTensor B) = (lower4 m n b d A B : ℝ)
  simp only [lower4, side4, correction, prodForm, LinearMap.mk₂_apply, LinearMap.sum_apply,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, c2, r2, entry,
    LinearMap.coe_mk, AddHom.coe_mk, castTensor, smul_eq_mul]
  push_cast
  rfl

private def basisInt (l : Fin 100) : Tensor Int := project8 (basisEntry l)

private theorem basisReal_eq (l : Fin 100) :
    project8 (basisEntry l : SecondPart) = castTensor (basisInt l) := by
  rw [basisInt, ← project8_cast]
  congr
  funext m n b d
  simp [castTensor, basisEntry, apply_ite]

private theorem readPacked_pack (A : Tensor Int) : readPacked (pack A) = A := by
  funext m n b d
  simp [readPacked, pack, getElem!_pos, (flat m n b d).isLt, applyFlat_flat]

private def packJet (A : Tensor Int) : PackedJet :=
  let data := pack A
  let a := readPacked data
  { metric := data
    connection := pack fun r c i j => a r i j c + a r j i c - a r c i j
    curvature := pack fun i j k l => a i l j k - a j l i k - a i k j l + a j k i l }

private theorem packJet_connection (A : Tensor Int) :
    (packJet A).connection = pack (fun m n b d => c2 m n b d A) := by
  simp [packJet, readPacked_pack, c2, entry]

private theorem packJet_curvature (A : Tensor Int) :
    (packJet A).curvature = pack (fun m n b d => r2 m n b d A) := by
  simp [packJet, readPacked_pack, r2, entry]

private theorem packJet_metric (A : Tensor Int) : (packJet A).metric = pack A := rfl

private theorem lowerFast_eq (A B : Tensor Int) :
    lowerFast (packJet A) (packJet B) = lowerBilinear A B := by
  funext m n b d
  simp only [lowerFast, packJet_metric, packJet_connection, packJet_curvature,
    readPacked_pack, lowerBilinear, LinearMap.mk₂_apply,
    lower4, side4, correction, prodForm, LinearMap.sum_apply, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, entry, LinearMap.coe_mk,
    AddHom.coe_mk, Fin.sum_univ_four]

private def rowRef (j : Fin 100) : Fin 256 :=
  obs (fun m n b d => flat m n b d) j

private theorem rowRef_entry {K : Type} (A : Tensor K) (j : Fin 100) :
    applyFlat A (rowRef j) = obs A j := by
  simp [rowRef, obs, applyFlat_flat]

private def projectInt (A : Tensor Int) : Tensor Int :=
  let ric (b d : I) := ∑ a, (A a d b a - A b d a a - A a a b d + A b a a d)
  fun r s b d => if r = s then
    8 * A r s b d + 4 * ric b d - (if b = d then ∑ i, ric i i else 0)
  else 8 * A r s b d

private theorem projectInt_eq (A : Tensor Int) : projectInt A = project8 A := by
  funext r s b d
  simp only [projectInt, project8, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, ric2, r2, entry, LinearMap.coe_mk, AddHom.coe_mk,
    smul_eq_mul, delta]
  by_cases hrs : r = s <;> by_cases hbd : b = d <;> simp [hrs, hbd]
  ring

private def packedBasis : Array PackedJet :=
  Array.ofFn fun i : Fin 100 => packJet (projectInt (basisEntry i))

private theorem packedBasis_eq (i : Fin 100) : packedBasis[i.val]! = packJet (basisInt i) := by
  simp [packedBasis, getElem!_pos, i.isLt, projectInt_eq, basisInt]

private def rows : Array Nat := Array.ofFn fun j : Fin 100 => (rowRef j).val

private theorem rows_eq (j : Fin 100) : rows[j.val]! = (rowRef j).val := by
  simp [rows, getElem!_pos, j.isLt]

private theorem pairs_checked : pairsChecked prediction rows packedBasis = true := by
  native_decide

private theorem pair_entry (i j : Fin 100) (m n b d : I) :
    let Q := lowerBilinear (basisInt i) (basisInt j) + lowerBilinear (basisInt j) (basisInt i)
    2 * Q m n b d = weighted prediction[(flat m n b d).val]! (obs Q) := by
  have hall := pairs_checked
  unfold pairsChecked at hall
  have h₁ := List.all_eq_true.mp hall i (List.mem_finRange _)
  have h₂ := List.all_eq_true.mp h₁ j (List.mem_finRange _)
  have h₃ := List.all_eq_true.mp h₂ (flat m n b d) (List.mem_finRange _)
  simp only [pairChecked, packedBasis_eq, rows_eq, beq_iff_eq, qtable, pack, getElem!_pos, Array.size_ofFn,
    Fin.isLt, Array.getElem_ofFn, lowerFast_eq] at h₃
  let Q := lowerBilinear (basisInt i) (basisInt j) + lowerBilinear (basisInt j) (basisInt i)
  change 2 * applyFlat Q (flat m n b d) =
    weighted prediction[(flat m n b d).val]! (fun l => applyFlat Q (rowRef l)) at h₃
  simpa only [applyFlat_flat, rowRef_entry] using h₃

private theorem pair_mem (i j : Fin 100) :
    lowerBilinear (K := ℝ) (project8 (basisEntry i)) (project8 (basisEntry j)) +
    lowerBilinear (project8 (basisEntry j)) (project8 (basisEntry i)) ∈
      LinearMap.range quarticSymbol := by
  let Q : Defect := lowerBilinear (project8 (basisEntry i)) (project8 (basisEntry j)) +
    lowerBilinear (project8 (basisEntry j)) (project8 (basisEntry i))
  let Z := lowerBilinear (basisInt i) (basisInt j) + lowerBilinear (basisInt j) (basisInt i)
  have hcast : Q = castTensor Z := by
    unfold Q Z
    rw [basisReal_eq, basisReal_eq, lowerBilinear_cast, lowerBilinear_cast]
    funext m n b d
    simp [castTensor]
  refine ⟨solve Q, solve_eq Q fun m n b d => ?_⟩
  have h := congrArg (Int.cast : Int → ℝ) (pair_entry i j m n b d)
  change ((2 * Z m n b d : Int) : ℝ) = _ at h
  rw [Int.cast_mul, Int.cast_ofNat, ← weighted_cast] at h
  rw [hcast]
  exact h

/-- Every normalized symmetric quadratic metric part with scalar Ricci
admits symmetric quartic partials cancelling its second trace defect. -/
theorem neg_lowerTrace_mem_range {A : SecondPart} {κ : ℝ}
    (hA : SymmetricSecond A)
    (hRic : lowerRicci A = fun b d => κ * (1 : Matrix I I ℝ) b d) :
    -lowerTrace A ∈ LinearMap.range quarticSymbol := by
  let P := LinearMap.range quarticSymbol
  have hexp : project8 A = ∑ i, obs A i • project8 (basisEntry i) := by
    conv_lhs => rw [← basisExpansion hA]
    simp only [map_sum, map_smul]
  have hp : lowerBilinear (project8 A) (project8 A) +
      lowerBilinear (project8 A) (project8 A) ∈ P := by
    classical
    let E (i : Fin 100) := project8 (basisEntry i : SecondPart)
    let t := obs A
    have hexp' : project8 A = ∑ i, t i • E i := hexp
    have hdouble :
        lowerBilinear (project8 A) (project8 A) =
          ∑ i, ∑ j, (t i * t j) • lowerBilinear (E i) (E j) := by
      rw [hexp']
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
        mul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_smul, mul_comm, mul_smul]
    have hswap : (∑ i, ∑ j, (t i * t j) • lowerBilinear (E i) (E j)) =
        ∑ i, ∑ j, (t i * t j) • lowerBilinear (E j) (E i) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_comm]
    nth_rw 1 [hdouble]
    rw [hdouble]
    nth_rw 2 [hswap]
    simp only [← Finset.sum_add_distrib, ← smul_add]
    exact P.sum_mem fun i _ => P.sum_mem fun j _ => P.smul_mem _ (pair_mem i j)
  simp only [project8_eq hRic, map_smul, LinearMap.smul_apply, lowerBilinear_diag] at hp
  have heq : (- (1 / 512 : ℝ)) •
      ((8 : ℝ) • ((8 : ℝ) • ((4 : ℝ) • lowerTrace A)) +
        (8 : ℝ) • ((8 : ℝ) • ((4 : ℝ) • lowerTrace A))) = - lowerTrace A := by
    funext m n b d
    simp [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.neg_apply]
    ring
  rw [← heq]
  exact P.smul_mem _ hp

theorem hasTraceSolvability {A : SecondPart} {κ : ℝ}
    (hA : SymmetricSecond A)
    (hRic : lowerRicci A = fun b d => κ * (1 : Matrix I I ℝ) b d) :
    HasTraceSolvability A := by
  intro x
  apply neg_lowerTrace_mem_range (κ := κ)
  · intro r s i j
    exact ⟨congrArg₂ (· + ·) (hA r s i j).1 (x.property.1 r s i j).1,
      congrArg₂ (· + ·) (hA r s i j).2 (x.property.1 r s i j).2⟩
  · rw [map_add, x.property.2, add_zero, hRic]

/-- At fixed Einstein constant the stationary trace slice has a
relatively open dense set on which the two Jacobi tests have no common zero. -/
theorem stationary_exclusion_open_dense {A : SecondPart} {κ : ℝ}
    (hA : SymmetricSecond A)
    (hRic : lowerRicci A = fun b d => κ * (1 : Matrix I I ℝ) b d) :
    let good := {p : TraceSlice A | ∀ t : EinsteinStationaryTestCharts.TestPairs,
      EinsteinStationaryMetricResidual.jetTestsOnPair p.val.1 p.val.2.val t ≠ 0}
    IsOpen good ∧ Dense good :=
  EinsteinStationaryTransportLifts.stationary_exclusion_open_dense_on_traceSlice A hA
    (hasTraceSolvability hA hRic)

end KKM.EinsteinQuarticRange
