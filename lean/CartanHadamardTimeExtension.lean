import HadamardContinuation

open Set

namespace KKM.HadamardContinuation

/-- Unique compatible forward trajectories exist for all forward time
when their defining property is local on the half-open interval and every
finite trajectory can continue past its right endpoint. -/
theorem global_of_finite_extension {M : Type*} (R : ℝ → (ℝ → M) → Prop)
    (hr : ∀ {a b} {x}, 0 < a → a ≤ b → R b x → R a x)
    (heq : ∀ {b x y}, R b x → EqOn x y (Ico 0 b) → R b y)
    (hu : ∀ {b c x y}, R b x → R c y → EqOn x y (Ico 0 (min b c)))
    (hstart : ∃ b > 0, ∃ x, R b x)
    (hlocal : ∀ {b x}, 0 < b → (∀ c ∈ Ioo 0 b, R c x) → R b x)
    (hext : ∀ {b x}, 0 < b → R b x → ∃ c > b, ∃ y, R c y) :
    ∃ x, ∀ b > 0, R b x := by
  classical
  obtain ⟨b₀, hb₀, x₀, hx₀⟩ := hstart
  let good : Set ℝ := {b | 0 < b ∧ ∃ x, R b x}
  have hb₀g : b₀ ∈ good := ⟨hb₀,x₀,hx₀⟩
  let eligible (t : ℝ) := ∃ b, (∃ x, R b x) ∧ t ∈ Ico 0 b
  let X (t : ℝ) : M :=
    if h : eligible t then h.choose_spec.1.choose t else x₀ t
  have hrestrict {b : ℝ} (hb : 0 < b) (hB : ∃ c ∈ good, b ≤ c) : R b X := by
    obtain ⟨c, ⟨_, x, hx⟩, hbc⟩ := hB
    have hxb := hr hb hbc hx
    apply heq hxb
    intro t ht
    have ht' : t ∈ Ico 0 c := ⟨ht.1,ht.2.trans_le hbc⟩
    have h : eligible t := ⟨c, ⟨x,hx⟩, ht'⟩
    have hmem := h.choose_spec.2
    have hm : t ∈ Ico 0 (min b h.choose) := ⟨ht.1, lt_min ht.2 hmem.2⟩
    change x t = (if h : eligible t then h.choose_spec.1.choose t else x₀ t)
    rw [dif_pos h]
    exact hu hxb h.choose_spec.1.choose_spec hm
  have hunbounded (b : ℝ) : ∃ c ∈ good, b ≤ c := by
    by_contra! h
    have hbound : BddAbove good := ⟨b, fun c hc => (h c hc).le⟩
    let a := sSup good
    have ha : 0 < a := hb₀.trans_le (le_csSup hbound hb₀g)
    have hRa : R a X := hlocal ha fun c hc => by
      obtain ⟨d, hd, hcd⟩ := exists_lt_of_lt_csSup ⟨b₀,hb₀g⟩ hc.2
      exact hrestrict hc.1 ⟨d,hd,hcd.le⟩
    obtain ⟨d, had, y, hy⟩ := hext ha hRa
    exact (not_lt_of_ge (le_csSup hbound (show d ∈ good from ⟨ha.trans had,y,hy⟩))) had
  exact ⟨X, fun b hb => hrestrict hb (hunbounded b)⟩

#print axioms global_of_finite_extension

end KKM.HadamardContinuation
