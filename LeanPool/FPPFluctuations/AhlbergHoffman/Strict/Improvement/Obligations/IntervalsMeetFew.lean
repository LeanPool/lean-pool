/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Each fine interval meets at most two coarse intervals

Source: Part V, Section 8.3 (the set `𝓘₀`): "A row-change time lies in at most two closed coarse
intervals. A fine trace has diameter at most `2ϱ`. Its
closed occurrence-time interval can meet at most two closed coarse intervals, since otherwise it
contains two consecutive cuts separated by `K/2`. Each
terminal arc occurs after its preceding preliminary mark. A fine interval meeting three terminal
arcs would contain two consecutive preliminary marks,
separated by `K`. Each failed test is incident to at most two pieces and is charged to a bad fine
interval meeting its terminal arc. Thus
`|𝓘₀| ≤ C_K η N + C_fixed ε^fine_n N + O(1)`." Deterministic and generic, in indices. The coarse
intervals (the pieces `[c_j, c_{j+1}]`, or the terminal arcs `[e_j, t_j]`)
are `J_j = [a j, b j]`, `j < m'`, in order (`a j ≤ b j ≤ a (j+1)`); the intervals `I_t = [lo t, hi
t]` (`t ∈ T`: the bad fine intervals, the fine intervals of the row
changes, which may be degenerate) are not allowed to contain any `J_j` (`hno`: a fine trace has
diameter `≤ 2ϱ` while a piece has `(A,B)` displacement `≥ K/2` and a terminal
arc `≥ H_m > 12 ϱ`). Then at most `2 |T|` of the `J_j` meet some `I_t`. Used by
`extraction_pathwise` for `|𝓘₀|` and the number of failed terminal tests.
No dependencies.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement

/-- Intervals none of which contains a coarse interval meet at most two coarse intervals each (Part
V, Section 8.3).
-/
theorem intervalsMeetFew (m' : ℕ) (a b : ℕ → ℕ) (hab : ∀ j, j < m' → a j ≤ b j)
    (hbn : ∀ j, j + 1 < m' → b j ≤ a (j + 1)) (T : Finset ℕ) (lo hi : ℕ → ℕ)
    (_hlh : ∀ t ∈ T, lo t ≤ hi t) (hno : ∀ t ∈ T, ∀ j, j < m' → ¬ (lo t ≤ a j ∧ b j ≤ hi t)) :
    ((Finset.range m').filter fun j => ∃ t ∈ T, lo t ≤ b j ∧ a j ≤ hi t).card ≤ 2 * T.card := by
  classical
  -- `a` is monotone along `j < m'`
  have ha_mono : ∀ i j, i ≤ j → j < m' → a i ≤ a j := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ k hik ih =>
      have hk : k < m' := by omega
      exact (ih hk).trans ((hab k hk).trans (hbn k hj))
  -- a coarse interval ends before every later one starts
  have hba : ∀ i j, i < j → j < m' → b i ≤ a j := fun i j hij hj =>
    (hbn i (by omega)).trans (ha_mono (i + 1) j hij hj)
  -- each interval `I_t` meets at most two coarse intervals
  have hS : ∀ t ∈ T,
      ((Finset.range m').filter fun j => lo t ≤ b j ∧ a j ≤ hi t).card ≤ 2 := by
    intro t ht
    by_contra hc
    replace hc := not_le.mp hc
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp hc
    simp only [Finset.mem_filter, Finset.mem_range] at hx hy hz
    have key : ∀ p q r : ℕ, p < q → q < r → (lo t ≤ b p ∧ a p ≤ hi t) →
        (lo t ≤ b r ∧ a r ≤ hi t) → q < m' → r < m' → False := by
      intro p q r hpq hqr hp hr hq' hr'
      exact hno t ht q hq' ⟨hp.1.trans (hba p q hpq hq'), (hba q r hqr hr').trans hr.2⟩
    rcases Nat.lt_or_gt_of_ne hxy with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hxz with h2 | h2 <;>
      rcases Nat.lt_or_gt_of_ne hyz with h3 | h3 <;>
      first
        | exact key x y z h1 h3 hx.2 hz.2 hy.1 hz.1
        | exact key x z y h2 h3 hx.2 hy.2 hz.1 hy.1
        | exact key y x z h1 h2 hy.2 hz.2 hx.1 hz.1
        | exact key y z x h3 h2 hy.2 hx.2 hz.1 hx.1
        | exact key z x y h2 h1 hz.2 hy.2 hx.1 hy.1
        | exact key z y x h3 h1 hz.2 hx.2 hy.1 hx.1
  calc ((Finset.range m').filter fun j => ∃ t ∈ T, lo t ≤ b j ∧ a j ≤ hi t).card
      ≤ (T.biUnion fun t =>
          (Finset.range m').filter fun j => lo t ≤ b j ∧ a j ≤ hi t).card := by
        refine Finset.card_le_card ?_
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_biUnion] at hj ⊢
        obtain ⟨hjm, t, ht, hjt⟩ := hj
        exact ⟨t, ht, hjm, hjt⟩
    _ ≤ ∑ t ∈ T, ((Finset.range m').filter fun j => lo t ≤ b j ∧ a j ≤ hi t).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ T, 2 := Finset.sum_le_sum hS
    _ = 2 * T.card := by simp [mul_comm]

end AhlbergHoffman.Strict.Improvement
