import SignedWindowQuadratics
import SeparatedPairedApplication
import NonquadraticReferenceContacts
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

open Set Filter
open scoped Topology ContDiff
open KKM.ProfileChartPersistence KKM.ProjectiveCirclePersistence KKM.ProjectiveQuadraticContacts
open KKM.SprayContactBranchSmooth KKM.SprayContactSelectionSmooth KKM.SprayContactPersistence
open KKM.SignedProjectivePersistence KKM.SignedWindowApplication KKM.StrongContactPersistence
open KKM.SignedQuadraticPair KKM.SignedWindowQuadratics KKM.PairedReferenceApplication
open KKM.NonquadraticReferenceContacts KKM.SeparatedPairedApplication KKM.ProfileDirectionContinuity

namespace KKM.QuadraticContactWindow
noncomputable section

/-- The partner functions in the two slope charts. Separation is stated
for every pair of base slopes using the determinants of the representatives. -/
structure Branches (P : ℝ × ℝ → ℝ) (a b τ ε : ℝ) where
  plus : ℝ → ℝ
  minus : ℝ → ℝ
  plus_inj : InjOn plus (Icc a b)
  minus_inj : InjOn minus (Icc a b)
  plus_open : IsOpen (plus '' Ioo a b)
  minus_open : IsOpen (minus '' Ioo a b)
  plus_interval : OrdConnected (plus '' Ioo a b)
  minus_interval : OrdConnected (minus '' Ioo a b)
  plus_smooth : ∀ s ∈ Icc a b, ContDiffAt ℝ ∞ plus s
  minus_smooth : ∀ s ∈ Icc a b, ContDiffAt ℝ ∞ minus s
  plus_regular : ∀ s ∈ Icc a b, deriv plus s ≠ 0
  minus_regular : ∀ s ∈ Icc a b, deriv minus s ≠ 0
  plus_separated : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, τ ≤ |1-s*plus t|
  minus_separated : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, τ ≤ |1-s*minus t|
  partner_separated : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, τ ≤ |plus s-minus t|
  plus_contact : ∀ s ∈ Icc a b, Nonempty (Pair P 1 s (plus s) ε)
  minus_contact : ∀ s ∈ Icc a b, Nonempty (Pair P (-1) s (minus s) ε)

theorem Branches.disjoint_directions {P : ℝ × ℝ → ℝ} {a b τ ε : ℝ}
    (B : Branches P a b τ ε) (hτ : 0 < τ) :
    Disjoint (finiteDirection '' Ioo a b) (chart '' (B.plus '' Ioo a b)) ∧
    Disjoint (finiteDirection '' Ioo a b) (chart '' (B.minus '' Ioo a b)) ∧
    Disjoint (chart '' (B.plus '' Ioo a b)) (chart '' (B.minus '' Ioo a b)) := by
  have hne {w : ℝ} (h : τ ≤ |w|) : w ≠ 0 := abs_pos.mp (hτ.trans_le h)
  refine ⟨Set.disjoint_left.mpr ?_,Set.disjoint_left.mpr ?_,Set.disjoint_left.mpr ?_⟩
  · rintro _ ⟨s,hs,rfl⟩ ⟨_,⟨t,ht,rfl⟩,he⟩
    exact finite_ne_reciprocal (hne (B.plus_separated s (Ioo_subset_Icc_self hs)
      t (Ioo_subset_Icc_self ht))) he.symm
  · rintro _ ⟨s,hs,rfl⟩ ⟨_,⟨t,ht,rfl⟩,he⟩
    exact finite_ne_reciprocal (hne (B.minus_separated s (Ioo_subset_Icc_self hs)
      t (Ioo_subset_Icc_self ht))) he.symm
  · rintro _ ⟨_,⟨s,hs,rfl⟩,rfl⟩ ⟨_,⟨t,ht,rfl⟩,he⟩
    exact hne (B.partner_separated s (Ioo_subset_Icc_self hs)
      t (Ioo_subset_Icc_self ht)) (sub_eq_zero.mpr (chart_injective he).symm)

private theorem open_image_branch {a b : ℝ} {f : ℝ → ℝ}
    (hf : ∀ s ∈ Ioo a b, ContDiffAt ℝ ∞ f s ∧ deriv f s ≠ 0) :
    IsOpen (f '' Ioo a b) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨s,hs,rfl⟩
  rw [← ((hf s hs).1.hasStrictDerivAt (by simp)).map_nhds_eq (hf s hs).2]
  exact image_mem_map (isOpen_Ioo.mem_nhds hs)

private theorem partner_margin {l r l' r' : ℝ} (hl : l ≤ r) (hl' : l' ≤ r')
    (hd : Disjoint (Icc l r) (Icc l' r')) :
    ∃ τ > 0, ∀ x ∈ Icc l r, ∀ y ∈ Icc l' r', τ ≤ |x-y| := by
  have hc : IsCompact (Icc l r ×ˢ Icc l' r') := isCompact_Icc.prod isCompact_Icc
  obtain ⟨z,hz,hm⟩ := hc.exists_isMinOn (show (Icc l r ×ˢ Icc l' r' : Set (ℝ × ℝ)).Nonempty
    from ⟨(l,l'),⟨le_rfl,hl⟩,⟨le_rfl,hl'⟩⟩)
    (show ContinuousOn (fun w : ℝ × ℝ => |w.1-w.2|) _ by fun_prop)
  have hn : z.1 ≠ z.2 := fun h => Set.disjoint_left.mp hd hz.1 (h ▸ hz.2)
  exact ⟨_,abs_pos.mpr (sub_ne_zero.mpr hn),fun x hx y hy =>
    hm (show (x,y) ∈ Icc l r ×ˢ Icc l' r' from ⟨hx,hy⟩)⟩

/-- From the fixed pair of separated windows, both signed quadratic branch
conclusions hold before any admissible change of profile. -/
theorem windows_to_quadratics {p q : ℝ → ℝ} {N c M a b : ℝ}
    (Wp : Window p q N c M) (Wn : Window (minus p) (minus q) N c M)
    (hab : a < b) (hbase : Icc a b ⊆ Wp.S ∩ Wn.S)
    (hWp : Wp.l ≤ Wp.r) (hWn : Wn.l ≤ Wn.r)
    (hdis : Disjoint (Icc Wp.l Wp.r) (Icc Wn.l Wn.r)) :
    ∃ τ > 0, ∃ ε > 0, ∀ F : ℝ × ℝ → ℝ,
      (∀ w (r : ℝ), F (r • w) = r^2*F w) →
      let p' := fun s : ℝ => F (1,s)
      let q' := fun s : ℝ => F (s,1)
      ContDiff ℝ ∞ p' → ContDiff ℝ ∞ q' →
      StrongStable Wp p' q' → StrongStable Wn (minus p') (minus q') →
      Nonempty (Branches F a b τ ε) := by
  have hbp : Icc a b ⊆ Wp.S := hbase.trans inter_subset_left
  have hbn : Icc a b ⊆ Wn.S := hbase.trans inter_subset_right
  obtain ⟨τp,hτp,hsepP⟩ := Window.determinant_margin Wp hab.le (hbp.trans subset_closure) hWp
  obtain ⟨τn,hτn,hsepN⟩ := Window.determinant_margin Wn hab.le (hbn.trans subset_closure) hWn
  obtain ⟨τd,hτd,hsepD⟩ := partner_margin hWp hWn hdis
  let τ := min (min τp τn) τd
  let εp := min Wp.eps (τp^2*Wp.eps)
  let εn := min Wn.eps (τn^2*Wn.eps)
  let ε := min εp εn
  have hε : 0 < ε := lt_min (lt_min Wp.eps_pos (mul_pos (by positivity) Wp.eps_pos))
    (lt_min Wn.eps_pos (mul_pos (by positivity) Wn.eps_pos))
  refine ⟨τ,lt_min (lt_min hτp hτn) hτd,ε,hε,?_⟩
  intro F hF p' q' hp' hq' hstableP hstableN
  have hp3 := hp'.of_le (show (3 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  have hq2 := hq'.of_le (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  have heP : ε ≤ εp := min_le_left _ _
  have heN : ε ≤ εn := min_le_right _ _
  obtain ⟨fp,hfp⟩ := Window.quadratic_branch Wp F 1 one_ne_zero hF hp3 hq2
    hbp hτp hsepP hε (heP.trans (min_le_left _ _)) (heP.trans (min_le_right _ _))
    hstableP (by intros; simp only [one_mul,p',q'])
    (by intros; simp only [one_mul,p',q']) (by intros; simp only [one_mul,p',q'])
  obtain ⟨fn,hfn⟩ := Window.quadratic_branch Wn F (-1) (by norm_num) hF hp3 hq2
    hbn hτn hsepN hε (heN.trans (min_le_left _ _)) (heN.trans (min_le_right _ _))
    hstableN
    (fun s x => by simpa only [neg_one_mul] using directionValue_minus p' q' s x)
    (fun z => by rw [partial_kernel_minus,neg_one_mul])
    (fun z => by rw [second_kernel_minus,neg_one_mul])
  have hP' (s : ℝ) (hs : s ∈ Icc a b) := (hfp s hs).2
  have hN' (s : ℝ) (hs : s ∈ Icc a b) := (hfn s hs).2
  refine ⟨{
    plus := fp
    minus := fn
    plus_inj := injOn_of_smooth_nonzero (fun s hs => ⟨(hP' s hs).1,(hP' s hs).2.1⟩)
    minus_inj := injOn_of_smooth_nonzero (fun s hs => ⟨(hN' s hs).1,(hN' s hs).2.1⟩)
    plus_open := open_image_branch (fun s hs =>
      ⟨(hP' s (Ioo_subset_Icc_self hs)).1,(hP' s (Ioo_subset_Icc_self hs)).2.1⟩)
    minus_open := open_image_branch (fun s hs =>
      ⟨(hN' s (Ioo_subset_Icc_self hs)).1,(hN' s (Ioo_subset_Icc_self hs)).2.1⟩)
    plus_interval := (isPreconnected_Ioo.image fp (fun s hs =>
      (hP' s (Ioo_subset_Icc_self hs)).1.continuousAt.continuousWithinAt)).ordConnected
    minus_interval := (isPreconnected_Ioo.image fn (fun s hs =>
      (hN' s (Ioo_subset_Icc_self hs)).1.continuousAt.continuousWithinAt)).ordConnected
    plus_smooth := fun s hs => (hP' s hs).1
    minus_smooth := fun s hs => (hN' s hs).1
    plus_regular := fun s hs => (hP' s hs).2.1
    minus_regular := fun s hs => (hN' s hs).2.1
    plus_separated := fun s hs t ht => ((min_le_left _ _).trans (min_le_left τp τn)).trans
      (hsepP s hs (fp t) (Ioo_subset_Icc_self (hfp t ht).1))
    minus_separated := fun s hs t ht => ((min_le_left _ _).trans (min_le_right τp τn)).trans
      (hsepN s hs (fn t) (Ioo_subset_Icc_self (hfn t ht).1))
    partner_separated := fun s hs t ht => (min_le_right _ _).trans
      (hsepD (fp s) (Ioo_subset_Icc_self (hfp s hs).1) (fn t) (Ioo_subset_Icc_self (hfn t ht).1))
    plus_contact := fun s hs => (hP' s hs).2.2.2
    minus_contact := fun s hs => (hN' s hs).2.2.2 }⟩

/-- The unperturbed profile selects a shear and one compact base interval.
The signed branch conclusion holds on the whole interval, under fixed
bounds in the two slope charts. -/
theorem quadratic_contact_window (P : ℝ × ℝ → ℝ) (hcont : Continuous P)
    (hsm : ∀ w ≠ 0, ContDiffAt ℝ ∞ P w)
    (hP : ∀ w (r : ℝ), P (r • w) = r^2*P w)
    (hnq : ¬ ∃ a b c : ℝ, ∀ w : ℝ × ℝ, P w = a*w.1^2+b*w.1*w.2+c*w.2^2) :
    ∃ shift a b : ℝ, a < b ∧ ∃ M δ τ ε : ℝ, 0 ≤ M ∧ 0 < δ ∧ 0 < τ ∧ 0 < ε ∧
      let F := fun w : ℝ × ℝ => P (w.1,w.2+shift*w.1)
      let p := fun s : ℝ => F (1,s)
      let q := fun s : ℝ => F (s,1)
      Nonempty (Branches F a b τ ε) ∧
      ∀ F' : ℝ × ℝ → ℝ, (∀ w (r : ℝ), F' (r • w) = r^2*F' w) →
        let p' := fun s : ℝ => F' (1,s)
        let q' := fun s : ℝ => F' (s,1)
        ContDiff ℝ ∞ p' → ContDiff ℝ ∞ q' → Near M δ p q p' q' →
        Nonempty (Branches F' a b τ ε) := by
  obtain ⟨shift,hF,hp,hq,t,u,v,hdu,hdv,hmax,hmin,hcu,hcv,hmu,hmv⟩ :=
    nonquadratic_reference P hcont hsm hP hnq
  let F := fun w : ℝ × ℝ => P (w.1,w.2+shift*w.1)
  let p := fun s : ℝ => F (1,s)
  let q := fun s : ℝ => F (s,1)
  have hqp (s : ℝ) (hs : s ≠ 0) : q s = s^2*p (1/s) := profile_reciprocal_chart (F := F) hF hs
  obtain ⟨N,c,M,Wp,Wn,a,b,ht,hbase,hu,hv,hdis,δ,hδ,H⟩ :=
    separated_pair hp hq hqp (continuous_directionValue hp hq hqp)
      hmax hmin hdu hdv hcu hcv hmu hmv
  have hab : a < b := ht.1.trans ht.2
  obtain ⟨τ,hτ,ε,hε,Q⟩ := windows_to_quadratics Wp Wn hab hbase
    (hu.1.trans hu.2).le (hv.1.trans hv.2).le hdis
  refine ⟨shift,a,b,hab,M,δ,τ,ε,Wp.N_pos.trans Wp.NM,hδ,hτ,hε,?_,?_⟩
  · have hnear : Near M δ p q p q := by
      intro s hs
      simpa only [dist_self] using And.intro hδ hδ
    exact Q F hF hp hq (H hp hq hqp hnear).1 (H hp hq hqp hnear).2
  · intro F' hF' p' q' hp' hq' hj
    have hqp' (s : ℝ) (hs : s ≠ 0) : q' s = s^2*p' (1/s) := profile_reciprocal_chart (F := F') hF' hs
    obtain ⟨Hp,Hn⟩ := H hp' hq' hqp' hj
    exact Q F' hF' hp' hq' Hp Hn

#print axioms windows_to_quadratics
#print axioms quadratic_contact_window
end
end KKM.QuadraticContactWindow
