/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.TT
public import LeanPool.SevenCosines.TTCheck3
public import Mathlib.Tactic.ClearExcept

/-! # Characteristic-two polynomial constraints for the fourth case -/

@[expose] public section

namespace Sept.TT
open Check
variable {E : Type} [Field E] [CharP E 2]
theorem solveTT0222 (r s l q : E) (hr : r ≠ 0) (hs : s ≠ 0)
    (H : casesTT 0 2 2 2 r s l q) :
    r + 1 = 0 ∧ s + 1 = 0 ∧ l ^ 2 + l = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := H
  have hq : q = bb r s l 0 1 := by
    have he := (h1.2 rfl).2.1
    clear h0 h1 h2 h3
    grind only
  subst q
  have hn : r * s * m r l 0 1 * m r l 1 0 * m r l 1 1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hr hs) (h1.2 rfl).2.2) (h2.2 rfl).2.2)
      (h3.2 rfl).2.2
  have g0 : ev r s l 0 TT0222g0 = 0 := by
    conv_rhs => rw [← (h1.2 rfl).1]
    clear * - r s l
    simp only [TT0222g0, ev, mono, aa, bb, m, d]
    grind only
  have g1 : ev r s l 0 TT0222g1 = 0 := by
    conv_rhs => rw [← (h2.2 rfl).1]
    clear * - r s l
    simp only [TT0222g1, ev, mono, aa, bb, m, d]
    grind only
  have g2 : ev r s l 0 TT0222g2 = 0 := by
    conv_rhs => rw [← (h2.2 rfl).2.1]
    clear * - r s l
    simp only [TT0222g2, ev, mono, bb, m, d]
    grind only
  have g3 : ev r s l 0 TT0222g3 = 0 := by
    conv_rhs => rw [← (h3.2 rfl).1]
    clear * - r s l
    simp only [TT0222g3, ev, mono, aa, bb, m, d]
    grind only
  have g4 : ev r s l 0 TT0222g4 = 0 := by
    conv_rhs => rw [← (h3.2 rfl).2.1]
    clear * - r s l
    simp only [TT0222g4, ev, mono, bb, m, d]
    grind only
  obtain ⟨t0, t1, t2⟩ := certTT0222 r s l g0 g1 g2 g3 g4
  refine ⟨cancel_target _ _ hn ?_, cancel_target _ _ hn ?_, cancel_target _ _ hn ?_⟩
  · conv_rhs => rw [← t0]
    clear * - r s l
    simp only [TT0222t0, ev, mono, m]
    grind only
  · conv_rhs => rw [← t1]
    clear * - r s l
    simp only [TT0222t1, ev, mono, m]
    grind only
  · conv_rhs => rw [← t2]
    clear * - r s l
    simp only [TT0222t2, ev, mono, m]
    grind only
theorem solveTT1122 (r s l q : E) (hr : r ≠ 0) (hs : s ≠ 0)
    (H : casesTT 1 1 2 2 r s l q) :
    r + 1 = 0 ∧ s + 1 = 0 ∧ l ^ 2 + l = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := H
  have hq : q = bb r s l 1 0 := by
    have he := (h2.2 rfl).2.1
    clear h0 h1 h2 h3
    grind only
  subst q
  have hn : r * s * m r l 1 0 * m r l 1 1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hr hs) (h2.2 rfl).2.2) (h3.2 rfl).2.2
  have g0 : ev r s l 0 TT1122g0 = 0 := by
    conv_rhs => rw [← h0.1 rfl]
    clear * - r s l
    simp only [TT1122g0, ev, mono, sg, aa, bb, m, d]
    grind only
  have g1 : ev r s l 0 TT1122g1 = 0 := by
    conv_rhs => rw [← h1.1 rfl]
    clear * - r s l
    simp only [TT1122g1, ev, mono, sg, aa, bb, m, d]
    grind only
  have g2 : ev r s l 0 TT1122g2 = 0 := by
    conv_rhs => rw [← (h2.2 rfl).1]
    clear * - r s l
    simp only [TT1122g2, ev, mono, aa, bb, m, d]
    grind only
  have g3 : ev r s l 0 TT1122g3 = 0 := by
    conv_rhs => rw [← (h3.2 rfl).1]
    clear * - r s l
    simp only [TT1122g3, ev, mono, aa, bb, m, d]
    grind only
  have g4 : ev r s l 0 TT1122g4 = 0 := by
    conv_rhs => rw [← (h3.2 rfl).2.1]
    clear * - r s l
    simp only [TT1122g4, ev, mono, bb, m, d]
    grind only
  obtain ⟨t0, t1, t2⟩ := certTT1122 r s l g0 g1 g2 g3 g4
  refine ⟨cancel_target _ _ hn ?_, cancel_target _ _ hn ?_, cancel_target _ _ hn ?_⟩
  · conv_rhs => rw [← t0]
    clear * - r s l
    simp only [TT1122t0, ev, mono, m]
    grind only
  · conv_rhs => rw [← t1]
    clear * - r s l
    simp only [TT1122t1, ev, mono, m]
    grind only
  · conv_rhs => rw [← t2]
    clear * - r s l
    simp only [TT1122t2, ev, mono, m]
    grind only
theorem solveTT1220 (r s : E) (hr : r ≠ 0) (hs : s ≠ 0)
    (H : casesTT 1 2 2 0 r s s (s ^ 4 + s ^ 2)) :
    r ^ 4 + r = 0 ∧ s ^ 4 + s = 0 ∧ (r + 1) * (s + 1) = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := H
  have hn : r * s * m r s 0 1 * m r s 1 0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hr hs) (h1.2 rfl).2.2) (h2.2 rfl).2.2
  have g0 : ev r s 0 0 TT1220g0 = 0 := by
    conv_rhs => rw [← h0.1 rfl]
    clear * - r s
    simp only [TT1220g0, ev, mono, sg, aa, bb, m, d]
    grind only
  have g1 : ev r s 0 0 TT1220g1 = 0 := by
    conv_rhs => rw [← (h1.2 rfl).1]
    clear * - r s
    simp only [TT1220g1, ev, mono, aa, m, d]
    grind only
  have g2 : ev r s 0 0 TT1220g2 = 0 := by
    conv_rhs => rw [← (h1.2 rfl).2.1]
    clear * - r s
    simp only [TT1220g2, ev, mono, bb, m, d]
    grind only
  have g3 : ev r s 0 0 TT1220g3 = 0 := by
    conv_rhs => rw [← (h2.2 rfl).1]
    clear * - r s
    simp only [TT1220g3, ev, mono, aa, m, d]
    grind only
  have g4 : ev r s 0 0 TT1220g4 = 0 := by
    conv_rhs => rw [← (h2.2 rfl).2.1]
    clear * - r s
    simp only [TT1220g4, ev, mono, bb, m, d]
    grind only
  obtain ⟨t0, t1, t2⟩ := certTT1220 r s g0 g1 g2 g3 g4
  refine ⟨cancel_target _ _ hn ?_, cancel_target _ _ hn ?_, cancel_target _ _ hn ?_⟩
  · conv_rhs => rw [← t0]
    clear * - r s
    simp only [TT1220t0, ev, mono, m]
    grind only
  · conv_rhs => rw [← t1]
    clear * - r s
    simp only [TT1220t1, ev, mono, m]
    grind only
  · conv_rhs => rw [← t2]
    clear * - r s
    simp only [TT1220t2, ev, mono, m]
    grind only
theorem solveTT2022 (r s l q : E) (hr : r ≠ 0) (hs : s ≠ 0)
    (H : casesTT 2 0 2 2 r s l q) :
    r + 1 = 0 ∧ s + 1 = 0 ∧ l ^ 2 + l = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := H
  have hq : q = bb r s l 0 0 := by
    have he := (h0.2 rfl).2.1
    clear h0 h1 h2 h3
    grind only
  subst q
  have hn : r * s * m r l 0 0 * m r l 1 0 * m r l 1 1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hr hs) (h0.2 rfl).2.2) (h2.2 rfl).2.2)
      (h3.2 rfl).2.2
  have g0 : ev r s l 0 TT2022g0 = 0 := by
    conv_rhs => rw [← (h0.2 rfl).1]
    clear * - r s l
    simp only [TT2022g0, ev, mono, aa, bb, m, d]
    grind only
  have g1 : ev r s l 0 TT2022g1 = 0 := by
    conv_rhs => rw [← (h2.2 rfl).1]
    clear * - r s l
    simp only [TT2022g1, ev, mono, aa, bb, m, d]
    grind only
  have g2 : ev r s l 0 TT2022g2 = 0 := by
    conv_rhs => rw [← (h2.2 rfl).2.1]
    clear * - r s l
    simp only [TT2022g2, ev, mono, bb, m, d]
    grind only
  have g3 : ev r s l 0 TT2022g3 = 0 := by
    conv_rhs => rw [← (h3.2 rfl).1]
    clear * - r s l
    simp only [TT2022g3, ev, mono, aa, bb, m, d]
    grind only
  have g4 : ev r s l 0 TT2022g4 = 0 := by
    conv_rhs => rw [← (h3.2 rfl).2.1]
    clear * - r s l
    simp only [TT2022g4, ev, mono, bb, m, d]
    grind only
  obtain ⟨t0, t1, t2⟩ := certTT2022 r s l g0 g1 g2 g3 g4
  refine ⟨cancel_target _ _ hn ?_, cancel_target _ _ hn ?_, cancel_target _ _ hn ?_⟩
  · conv_rhs => rw [← t0]
    clear * - r s l
    simp only [TT2022t0, ev, mono, m]
    grind only
  · conv_rhs => rw [← t1]
    clear * - r s l
    simp only [TT2022t1, ev, mono, m]
    grind only
  · conv_rhs => rw [← t2]
    clear * - r s l
    simp only [TT2022t2, ev, mono, m]
    grind only
theorem solveTT2120 (r s : E) (hr : r ≠ 0) (hs : s ≠ 0)
    (H : casesTT 2 1 2 0 r s s (s ^ 4 + s ^ 2)) :
    r ^ 4 + r = 0 ∧ s ^ 4 + s = 0 ∧ (r + 1) * (s + 1) = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := H
  have hn : r * s * m r s 0 0 * m r s 1 0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hr hs) (h0.2 rfl).2.2) (h2.2 rfl).2.2
  have g0 : ev r s 0 0 TT2120g0 = 0 := by
    conv_rhs => rw [← (h0.2 rfl).1]
    clear * - r s
    simp only [TT2120g0, ev, mono, aa, m, d]
    grind only
  have g1 : ev r s 0 0 TT2120g1 = 0 := by
    conv_rhs => rw [← (h0.2 rfl).2.1]
    clear * - r s
    simp only [TT2120g1, ev, mono, bb, m, d]
    grind only
  have g2 : ev r s 0 0 TT2120g2 = 0 := by
    conv_rhs => rw [← h1.1 rfl]
    clear * - r s
    simp only [TT2120g2, ev, mono, sg, aa, bb, m, d]
    grind only
  have g3 : ev r s 0 0 TT2120g3 = 0 := by
    conv_rhs => rw [← (h2.2 rfl).1]
    clear * - r s
    simp only [TT2120g3, ev, mono, aa, m, d]
    grind only
  have g4 : ev r s 0 0 TT2120g4 = 0 := by
    conv_rhs => rw [← (h2.2 rfl).2.1]
    clear * - r s
    simp only [TT2120g4, ev, mono, bb, m, d]
    grind only
  obtain ⟨t0, t1, t2⟩ := certTT2120 r s g0 g1 g2 g3 g4
  refine ⟨cancel_target _ _ hn ?_, cancel_target _ _ hn ?_, cancel_target _ _ hn ?_⟩
  · conv_rhs => rw [← t0]
    clear * - r s
    simp only [TT2120t0, ev, mono, m]
    grind only
  · conv_rhs => rw [← t1]
    clear * - r s
    simp only [TT2120t1, ev, mono, m]
    grind only
  · conv_rhs => rw [← t2]
    clear * - r s
    simp only [TT2120t2, ev, mono, m]
    grind only
theorem solveTT2210 (r s : E) (hr : r ≠ 0) (hs : s ≠ 0)
    (H : casesTT 2 2 1 0 r s s (s ^ 4 + s ^ 2)) :
    r ^ 4 + r = 0 ∧ s ^ 4 + s = 0 ∧ (r + 1) * (s + 1) = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := H
  have hn : r * s * m r s 0 0 * m r s 0 1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hr hs) (h0.2 rfl).2.2) (h1.2 rfl).2.2
  have g0 : ev r s 0 0 TT2210g0 = 0 := by
    conv_rhs => rw [← (h0.2 rfl).1]
    clear * - r s
    simp only [TT2210g0, ev, mono, aa, m, d]
    grind only
  have g1 : ev r s 0 0 TT2210g1 = 0 := by
    conv_rhs => rw [← (h0.2 rfl).2.1]
    clear * - r s
    simp only [TT2210g1, ev, mono, bb, m, d]
    grind only
  have g2 : ev r s 0 0 TT2210g2 = 0 := by
    conv_rhs => rw [← (h1.2 rfl).1]
    clear * - r s
    simp only [TT2210g2, ev, mono, aa, m, d]
    grind only
  have g3 : ev r s 0 0 TT2210g3 = 0 := by
    conv_rhs => rw [← (h1.2 rfl).2.1]
    clear * - r s
    simp only [TT2210g3, ev, mono, bb, m, d]
    grind only
  have g4 : ev r s 0 0 TT2210g4 = 0 := by
    conv_rhs => rw [← h2.1 rfl]
    clear * - r s
    simp only [TT2210g4, ev, mono, sg, aa, bb, m, d]
    grind only
  obtain ⟨t0, t1, t2⟩ := certTT2210 r s g0 g1 g2 g3 g4
  refine ⟨cancel_target _ _ hn ?_, cancel_target _ _ hn ?_, cancel_target _ _ hn ?_⟩
  · conv_rhs => rw [← t0]
    clear * - r s
    simp only [TT2210t0, ev, mono, m]
    grind only
  · conv_rhs => rw [← t1]
    clear * - r s
    simp only [TT2210t1, ev, mono, m]
    grind only
  · conv_rhs => rw [← t2]
    clear * - r s
    simp only [TT2210t2, ev, mono, m]
    grind only
end Sept.TT
