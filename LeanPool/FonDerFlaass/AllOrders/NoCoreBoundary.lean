/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.CopyBoundary
public import LeanPool.FonDerFlaass.AllOrders.FlatBoundary
public import LeanPool.FonDerFlaass.AllOrders.ShiftedMotion
public import Mathlib.Data.Int.Interval

/-!
# A zero-core reduction for the shifted functional

Maximize over shadows with no positive core. At maximum zero, keep the
original relation, since the equality analysis needs a core there. At a
non - flat maximum an improving copy has a positive core, and the first
crossing produces the required zero - score pair.
-/

@[expose] public section

open Finset Fdf
noncomputable section
namespace FonDerFlaassV2

variable {V : Type} {G : V → V → Prop}

open scoped Classical in
private theorem extremal_no_core (ho : oriented G) (S : Finset V) (t s : ℤ)
    (hts : 0 ≤ t + s) (h0 : ¬hasCore G S t) (hpos : 0 ≤ shiftedH3 G S t s) :
    ∃ R : V → V → Prop, oriented R ∧ ¬hasCore R S t ∧ 0 ≤ shiftedH3 R S t s ∧
      (shiftedH3 R S t s = 0 → R = G) ∧
      ∀ F : V → V → Prop, oriented F → ¬hasCore F S t → shiftedH3 F S t s ≤ shiftedH3 R S t s := by
  let bound := 3 * (S.card : ℤ) ^ 3 + 6 * (t + s) * ((t + s) ^ 2 - t ^ 2)
  let Q := (Icc (0 : ℤ) bound).filter (fun z =>
    ∃ F : V → V → Prop, oriented F ∧ ¬hasCore F S t ∧ z = shiftedH3 F S t s)
  have cap (F : V → V → Prop) : shiftedH3 F S t s ≤ bound :=
    add_le_add (coord_h3_cap S (t + s) hts) le_rfl
  have mem (F : V → V → Prop) (hf : oriented F) (hn : ¬hasCore F S t)
      (hp : 0 ≤ shiftedH3 F S t s) : shiftedH3 F S t s ∈ Q :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hp, cap F⟩, F, hf, hn, rfl⟩
  have hG := mem G ho h0 hpos
  obtain ⟨z, hz, hmax⟩ := exists_max_image Q id ⟨_, hG⟩
  obtain ⟨hI, R, hr, hn, hR⟩ := mem_filter.mp hz
  have hz0 := (mem_Icc.mp hI).1
  have hall (F : V → V → Prop) (hf : oriented F) (hnf : ¬hasCore F S t) :
      shiftedH3 F S t s ≤ z := by
    by_cases hp : 0 ≤ shiftedH3 F S t s
    · exact hmax _ (mem F hf hnf hp)
    · exact (le_of_not_ge hp).trans hz0
  by_cases h : z = 0
  · exact ⟨G, ho, h0, hpos, fun _ => rfl, fun F hf hnf => (hall F hf hnf).trans (by omega)⟩
  · exact ⟨R, hr, hn, by omega, fun he => False.elim (h (hR.trans he)),
      fun F hf hnf => (hall F hf hnf).trans hR.le⟩

open scoped Classical in
/-- A nonnegative shadow functional without a positive core has one of
three outcomes. Only the first uses the original relation. The other two
exhibit a strictly positive value at a zero core, with integral parameters. -/
theorem no_core_boundary (ho : oriented G) (S : Finset V) (t s : ℤ)
    (ht : 0 < t) (hs : s = 1 ∨ s = 2) (hn : (S.card : ℤ) = 3 * t + 2 * s)
    (h0 : ¬hasCore G S t) (hpos : 0 ≤ shiftedH3 G S t s) :
    (shiftedH3 G S t s = 0 ∧ WeakCore G S t) ∨
    (∃ R : V → V → Prop, oriented R ∧ ¬hasCore R S t ∧
      0 < shiftedH3 R S t s ∧ WeakCore R S t) ∨
    ∃ d : ℕ, 0 < d ∧ ∃ R : (V × ℕ) → (V × ℕ) → Prop,
      oriented R ∧ ¬hasCore R (S ×ˢ range d) (t * d) ∧
      0 < shiftedH3 R (S ×ˢ range d) (t * d) (s * d) ∧
      ∃ A B : Finset (V × ℕ), A ⊆ S ×ˢ range d ∧ B ⊆ S ×ˢ range d ∧ Disjoint A B ∧
      t * d ≤ (A.card : ℤ) ∧ t * d ≤ (B.card : ℤ) ∧ 1 ≤ (A.card : ℤ) + B.card - 2 * (t * d) ∧
      score R A B (t * d) = 0 ∧
      (ExteriorTwins R ((S ×ˢ range d) \ (A ∪ B)) (t * d) ∨
        (d = 2 ∧ s = 2 ∧ (A.card : ℤ) = 2 * t + 1 ∧ (B.card : ℤ) = 2 * t + 4)) := by
  obtain ⟨R, hr, hno, hR, hkeep, hmax⟩ :=
    extremal_no_core ho S t s (by omega) h0 hpos
  by_cases hf : coordFlat R S
  · have hz := le_antisymm (shiftedH3_flat_nonpos hr S t s ht.le (by omega) hn hf hno) hR
    have hw := shiftedH3_flat_weak hr ht (by omega) hn hf hno hR
    have heq := hkeep hz
    rw [heq] at hz hw
    exact Or.inl ⟨hz, hw⟩
  obtain ⟨x, hx, y, hy, hne, hna, h1, h2⟩ := shiftedH3_best_move hr S t s hf
  have hc : hasCore (coordRemap R (coordCopy x y)) S t := by
    by_contra h
    exact (not_le_of_gt h1) (hmax _ (coord_remap_oriented hr _) h)
  rcases copy_boundary hr S t s hs hn hx hy hne hna hno hc with
    hw | ⟨k, d, hk, hkd, hn', hw⟩
  · rcases hR.eq_or_lt with hz | hp
    · have heq := hkeep hz.symm
      rw [heq] at hz hw
      exact Or.inl ⟨hz.symm, hw⟩
    · exact Or.inr (Or.inl ⟨R, hr, hno, hp, hw⟩)
  · exact Or.inr (Or.inr ⟨d, hk.trans hkd, movingGraph R x y k, movingGraph_oriented hr x y k,
      hn', shiftedH3_moving_pos hr S t s hx hy hne hna hk hkd hR h1 h2, hw⟩)

end FonDerFlaassV2
