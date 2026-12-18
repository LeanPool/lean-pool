/-
Copyright (c) 2026 Vova Osmuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vova Osmuk
-/
/-
Original work distributed under the MIT license.
MIT License

Copyright (c) 2026 Vova Osmuk

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import LeanPool.SixthSombor.Definition
public import LeanPool.SixthSombor.Extremal

/-!
# The maximum sixth Sombor index at fixed order

The public statements use the sum over unordered edges, including π.
For each n ≥ 3 the same split graph uniquely maximizes this index
among connected graphs and among all simple graphs up to isomorphism.
-/

@[expose] public section

noncomputable section
namespace SixthSombor
open Finset SimpleGraph

/-- The value for a complete split graph with j universal vertices. -/
def value (n j : ℕ) : ℝ := Real.pi * candidate n j

theorem value_formula (n j : ℕ) :
    value n j = Real.pi * j * ((n : ℝ) - j) *
      (((((n : ℝ) - 1) ^ 2 - (j : ℝ) ^ 2) /
        (Real.sqrt 2 + 2 * Real.sqrt (((n : ℝ) - 1) ^ 2 + (j : ℝ) ^ 2))) ^ 2) := by
  unfold value candidate g Q F
  rw [add_comm ((j : ℝ) ^ 2)]
  ring

/-- The integer optimization is over exactly 1 ≤ j < n. -/
theorem best_iff (n b : ℕ) :
    Best n b ↔ 1 ≤ b ∧ b < n ∧ ∀ j : ℕ, 1 ≤ j → j < n → value n j ≤ value n b := by
  simp only [Best, value, mul_le_mul_iff_right₀ Real.pi_pos]

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- Sharp upper bound with an exact characterization, including disconnected inputs. -/
theorem maximum {b : ℕ} (hn : 3 ≤ Fintype.card V) (hb : Best (Fintype.card V) b) :
    SO6 G ≤ value (Fintype.card V) b ∧
    (SO6 G = value (Fintype.card V) b ↔
      ∃ H : Finset V, H.card = b ∧ IsSplit G H) := by
  rw [SO6_eq, value, mul_le_mul_iff_right₀ Real.pi_pos,
    mul_right_inj' Real.pi_pos.ne']
  exact sharp_bound G hn hb

/-- A connected example on the prescribed vertex set attains the upper bound. -/
theorem attained (V : Type) [Fintype V] [DecidableEq V] {b : ℕ}
    (hb : Best (Fintype.card V) b) :
    ∃ H : Finset V, H.card = b ∧ (splitGraph H).Connected ∧
      SO6 (splitGraph H) = value (Fintype.card V) b := by
  obtain ⟨H, hh, hc, he⟩ := sharp_attainment V hb
  exact ⟨H, hh, hc, by rw [SO6_eq, he, value]⟩

omit [DecidableEq V] in
/-- Characterization framed directly as competition against all connected graphs. -/
theorem maximizer_iff {b : ℕ} (hn : 3 ≤ Fintype.card V) (hb : Best (Fintype.card V) b) :
    (∀ (K : SimpleGraph V) [DecidableRel K.Adj], K.Connected → SO6 K ≤ SO6 G) ↔
      ∃ H : Finset V, H.card = b ∧ IsSplit G H := by
  classical
  rw [← (maximum G hn hb).2]
  constructor
  · intro h
    obtain ⟨H, _, hc, he⟩ := attained V hb
    exact (maximum G hn hb).1.antisymm (he.symm.trans_le (h _ hc))
  · intro hg K _ _
    exact (maximum K hn hb).1.trans_eq hg.symm

omit [DecidableEq V] in
/-- Two maximizers on vertex sets of the same size differ only by a relabelling. -/
theorem unique_maximizer {W : Type} [Fintype W]
    (K : SimpleGraph W) [DecidableRel K.Adj]
    (hn : 3 ≤ Fintype.card V) (he : Fintype.card V = Fintype.card W)
    (hg : ∀ (L : SimpleGraph V) [DecidableRel L.Adj], L.Connected → SO6 L ≤ SO6 G)
    (hk : ∀ (L : SimpleGraph W) [DecidableRel L.Adj], L.Connected → SO6 L ≤ SO6 K) :
    Nonempty (G ≃g K) := by
  obtain ⟨b, hb⟩ := exists_best hn
  obtain ⟨_, hh, hs⟩ := (maximizer_iff G hn hb).mp hg
  rw [he] at hn hb
  obtain ⟨_, hj, ht⟩ := (maximizer_iff K hn hb).mp hk
  exact split_iso G K hs ht he (hh.trans hj.symm)

omit [DecidableEq V] in
/-- The known minimum and all its connected equality cases. -/
theorem minimum (hc : G.Connected) :
    0 ≤ SO6 G ∧ (SO6 G = 0 ↔ ∀ u v : V, G.degree u = G.degree v) := by
  rw [SO6_eq]
  exact ⟨mul_nonneg Real.pi_pos.le (score_nonneg G),
    by rw [mul_eq_zero, or_iff_right Real.pi_pos.ne', score_eq_zero_iff G hc]⟩

theorem attained_minimum (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] :
    (splitGraph (univ : Finset V)).Connected ∧ SO6 (splitGraph (univ : Finset V)) = 0 := by
  obtain ⟨hc, h⟩ := split_univ_min (V := V)
  exact ⟨hc, by rw [SO6_eq, h, mul_zero]⟩

omit [DecidableEq V] in
theorem small_order (hn : Fintype.card V ≤ 2) : SO6 G = 0 := by
  rw [SO6_eq, score_eq_zero_of_card_le_two G hn, mul_zero]

end SixthSombor
