/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FiniteWindows.Offsets
public import Mathlib.Data.Fintype.Prod

/-!
# Counting isolated shifts by pairs of row labels

Each offset may have its own witnessing words and row count. The bound counts the offsets
across all these records.
-/

@[expose] public section

namespace DiscreteTheory.Rows

universe u v w

variable {α : Type u} {M : Type v}

/-- Decode an overlap length and two flags as a signed offset. -/
def token (Q s : Int) (b c : Bool) :=
  let t := if b then s else Q - s
  if c then t else t - Q

/-- An ordered pair of labels and two flags designate an offset. -/
def codes (W : M → Int → α) (Q d : Int) (c : M × M × Bool × Bool) : Prop :=
  ∃ s, longest Q (W c.1) (W c.2.1) s ∧ d = token Q s c.2.2.1 c.2.2.2

theorem code_of {W : M → Int → α} {Q d : Int} (h : isolated W Q d) :
    ∃ c, codes W Q d c := by
  obtain ⟨a, b, s, hmax, e | e | e | e⟩ := dictionary h
  · exact ⟨(a, b, true, true), s, hmax, e⟩
  · exact ⟨(a, b, false, true), s, hmax, e⟩
  · exact ⟨(a, b, true, false), s, hmax, e⟩
  · exact ⟨(a, b, false, false), s, hmax, by simpa [token] using e⟩

theorem code_inj {W : M → Int → α} {Q d e : Int} {c : M × M × Bool × Bool}
    (h : codes W Q d c) (g : codes W Q e c) : d = e := by
  obtain ⟨s, p, h⟩ := h
  obtain ⟨t, q, g⟩ := g
  have eq := Int.le_antisymm (q.2 s p.1) (p.2 t q.1)
  rw [h, g, eq]

/-- Distinct isolatable offsets inject into two labels and two flags. -/
theorem isolated_bound {I : Type w} [Fintype I] [Fintype M] (W : M → Int → α)
    (Q : Int) (D : I → Int) (dist : Function.Injective D)
    (ok : ∀ i, isolated W Q (D i)) :
    Fintype.card I ≤ 4 * (Fintype.card M) ^ 2 := by
  choose f h using fun i => code_of (ok i)
  have inj : Function.Injective f := by
    intro i j a
    have v := h i
    rw [a] at v
    exact dist (code_inj v (h j))
  have lim := Fintype.card_le_of_injective f inj
  simpa [Fintype.card_prod, pow_two, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using lim

end DiscreteTheory.Rows
