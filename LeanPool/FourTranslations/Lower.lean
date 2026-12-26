/-
Copyright (c) 2026 k.a.256 and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: k.a.256 and contributors
-/
module

public import LeanPool.FourTranslations.Directional
public import LeanPool.FourTranslations.Rank

/-! # Necessity for actual closed dissections -/
@[expose] public section

namespace FourTranslations
open Module
noncomputable section

variable {m n k : ℕ} {A : ℝ} {c r o t : ℂ} {P Q : Set ℂ}

theorem Moves.symm (h : Moves P Q k) : Moves Q P k := by
  classical
  obtain ⟨ι, I, v, U, ne, b, inj, poly, p, q⟩ := h
  refine ⟨ι, I, fun i => -v i, fun i => shift (v i) (U i), ne, b,
    fun i j e => inj (neg_inj.mp e), fun i => (poly i).shift _, q, ?_⟩
  simpa [shift] using p

theorem Admits.symm (h : Admits m n A k) : Admits n m A k := by
  classical
  obtain ⟨c, r, o, t, hr, ht, a, b, h⟩ := h
  exact ⟨o, t, c, r, ht, hr, b, a, h.symm⟩

theorem trace_zero {E : Type} [AddCommGroup E] (hn : 3 ≤ n) (o r : ℂ) (f : ℂ → E) :
    trace n o r 0 f = 0 := by
  classical
  simp only [trace, zero_cross, ite_true]
  rw [Finset.sum_range_sub' (fun i => f (o + radial n r i)), radial_end hn, radial_zero, sub_self]

theorem ordered_obstruction (hm : 3 ≤ m) (lt : m < n) (hr : r ≠ 0) (ht : t ≠ 0)
    (area_eq : area m r = area n t) (h : Moves (regular m c r) (regular n o t) k)
    (le : k ≤ 4) : m = 4 ∧ n = 6 ∧ k = 4 := by
  classical
  have hn : 3 ≤ n := by omega
  obtain ⟨ι, I, v, U, ⟨j⟩, b, _, poly, p, q⟩ := h
  have low := difference_rank v j
  have lin (d) : LinearTest m r d = LinearTest n t d := by
    by_cases hd : d = 0
    · subst d
      rw [LinearTest, LinearTest, trace_zero hm, trace_zero hn]
    have g := linear_transport poly p q hd
    rwa [regular_weight hm hr hd, regular_weight hn ht hd, linear_center, linear_center] at g
  obtain ⟨ev, ev'⟩ := parity hm lt hr ht lin
  have bal : Balanced (differences v j) m r n t := by
    intro F G f g d
    by_cases hd : d = 0
    · subst d
      rw [moment, moment, trace_zero hm, trace_zero hn]
    have e := product_transport poly p q hd j F G f g
    have shift : trace n o t d (fun x => test F G (x - v j)) = trace n (o - v j) t d (test F G) :=
      by
      simp only [trace, add_sub_right_comm o _ (v j)]
    rwa [regular_weight hm hr hd, regular_weight hn ht hd, shift, quadratic_center hm ev,
      quadratic_center hn ev'] at e
  obtain ⟨a, e, g⟩ := rank_obstruction hm lt hr ht area_eq lin bal (by omega)
  exact ⟨a, e, by omega⟩

/-- Placements, scales and orientations are unrestricted. -/
theorem obstruction (hm : 3 ≤ m) (hn : 3 ≤ n) (ne : m ≠ n)
    (h : Admits m n A k) (le : k ≤ 4) :
    ((m = 4 ∧ n = 6) ∨ (m = 6 ∧ n = 4)) ∧ k = 4 := by
  classical
  obtain ⟨c, r, o, t, hr, ht, a, b, h⟩ := h
  rcases lt_or_gt_of_ne ne with lt | lt
  · obtain ⟨u, v, w⟩ := ordered_obstruction hm lt hr ht (a.trans b.symm) h le
    exact ⟨.inl ⟨u, v⟩, w⟩
  obtain ⟨u, v, w⟩ := ordered_obstruction hn lt ht hr (b.trans a.symm) h.symm le
  exact ⟨.inr ⟨v, u⟩, w⟩

theorem at_least_four (hm : 3 ≤ m) (hn : 3 ≤ n) (ne : m ≠ n)
    (h : Admits m n A k) : 4 ≤ k := by
  classical
  by_contra! a
  have := (obstruction hm hn ne h a.le).2
  omega

end
end FourTranslations
