/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.TT
public import LeanPool.SevenCosines.TTCheck2
public import Mathlib.Tactic.ClearExcept

/-! # Characteristic-two polynomial constraints for the third case -/

@[expose] public section

namespace Sept.TT
open Check
variable {E : Type} [Field E] [CharP E 2]
theorem solveTT0221 (r s : E) (hr : r ≠ 0) (hs : s ≠ 0)
    (H : casesTT 0 2 2 1 r s s (s ^ 4 + s ^ 2)) :
    r ^ 4 + r = 0 ∧ s ^ 4 + s = 0 ∧ (r + 1) * (s + 1) = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := H
  have hn : r * s * m r s 0 1 * m r s 1 0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hr hs) (h1.2 rfl).2.2) (h2.2 rfl).2.2
  have g0 : ev r s 0 0 TT0221g0 = 0 := by
    conv_rhs => rw [← (h1.2 rfl).1]
    clear * - r s
    simp only [TT0221g0, ev, mono, aa, m, d]
    grind only
  have g1 : ev r s 0 0 TT0221g1 = 0 := by
    conv_rhs => rw [← (h1.2 rfl).2.1]
    clear * - r s
    simp only [TT0221g1, ev, mono, bb, m, d]
    grind only
  have g2 : ev r s 0 0 TT0221g2 = 0 := by
    conv_rhs => rw [← (h2.2 rfl).1]
    clear * - r s
    simp only [TT0221g2, ev, mono, aa, m, d]
    grind only
  have g3 : ev r s 0 0 TT0221g3 = 0 := by
    conv_rhs => rw [← (h2.2 rfl).2.1]
    clear * - r s
    simp only [TT0221g3, ev, mono, bb, m, d]
    grind only
  have g4 : ev r s 0 0 TT0221g4 = 0 := by
    conv_rhs => rw [← h3.1 rfl]
    clear * - r s
    simp only [TT0221g4, ev, mono, sg, aa, bb, m, d]
    grind only
  obtain ⟨t0, t1, t2⟩ := certTT0221 r s g0 g1 g2 g3 g4
  refine ⟨cancel_target _ _ hn ?_, cancel_target _ _ hn ?_, cancel_target _ _ hn ?_⟩
  · conv_rhs => rw [← t0]
    clear * - r s
    simp only [TT0221t0, ev, mono, m]
    grind only
  · conv_rhs => rw [← t1]
    clear * - r s
    simp only [TT0221t1, ev, mono, m]
    grind only
  · conv_rhs => rw [← t2]
    clear * - r s
    simp only [TT0221t2, ev, mono, m]
    grind only
theorem solveTT1121 (r s : E) (hr : r ≠ 0) (hs : s ≠ 0)
    (H : casesTT 1 1 2 1 r s s (s ^ 4 + s ^ 2)) :
    r ^ 4 + r = 0 ∧ s ^ 4 + s = 0 ∧ (r + 1) * (s + 1) = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := H
  have hn : r * s * m r s 1 0 ≠ 0 := mul_ne_zero (mul_ne_zero hr hs) (h2.2 rfl).2.2
  have g0 : ev r s 0 0 TT1121g0 = 0 := by
    conv_rhs => rw [← h0.1 rfl]
    clear * - r s
    simp only [TT1121g0, ev, mono, sg, aa, bb, m, d]
    grind only
  have g1 : ev r s 0 0 TT1121g1 = 0 := by
    conv_rhs => rw [← h1.1 rfl]
    clear * - r s
    simp only [TT1121g1, ev, mono, sg, aa, bb, m, d]
    grind only
  have g2 : ev r s 0 0 TT1121g2 = 0 := by
    conv_rhs => rw [← (h2.2 rfl).1]
    clear * - r s
    simp only [TT1121g2, ev, mono, aa, m, d]
    grind only
  have g3 : ev r s 0 0 TT1121g3 = 0 := by
    conv_rhs => rw [← (h2.2 rfl).2.1]
    clear * - r s
    simp only [TT1121g3, ev, mono, bb, m, d]
    grind only
  have g4 : ev r s 0 0 TT1121g4 = 0 := by
    conv_rhs => rw [← h3.1 rfl]
    clear * - r s
    simp only [TT1121g4, ev, mono, sg, aa, bb, m, d]
    grind only
  obtain ⟨t0, t1, t2⟩ := certTT1121 r s g0 g1 g2 g3 g4
  refine ⟨cancel_target _ _ hn ?_, cancel_target _ _ hn ?_, cancel_target _ _ hn ?_⟩
  · conv_rhs => rw [← t0]
    clear * - r s
    simp only [TT1121t0, ev, mono, m]
    grind only
  · conv_rhs => rw [← t1]
    clear * - r s
    simp only [TT1121t1, ev, mono, m]
    grind only
  · conv_rhs => rw [← t2]
    clear * - r s
    simp only [TT1121t2, ev, mono, m]
    grind only
theorem solveTT1212 (r s l q : E) (hr : r ≠ 0) (hs : s ≠ 0)
    (H : casesTT 1 2 1 2 r s l q) :
    r + 1 = 0 ∧ s + 1 = 0 ∧ l ^ 2 + l = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := H
  have hq : q = bb r s l 0 1 := by
    have he := (h1.2 rfl).2.1
    clear h0 h1 h2 h3
    grind only
  subst q
  have hn : r * s * m r l 0 1 * m r l 1 1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hr hs) (h1.2 rfl).2.2) (h3.2 rfl).2.2
  have g0 : ev r s l 0 TT1212g0 = 0 := by
    conv_rhs => rw [← h0.1 rfl]
    clear * - r s l
    simp only [TT1212g0, ev, mono, sg, aa, bb, m, d]
    grind only
  have g1 : ev r s l 0 TT1212g1 = 0 := by
    conv_rhs => rw [← (h1.2 rfl).1]
    clear * - r s l
    simp only [TT1212g1, ev, mono, aa, bb, m, d]
    grind only
  have g2 : ev r s l 0 TT1212g2 = 0 := by
    conv_rhs => rw [← h2.1 rfl]
    clear * - r s l
    simp only [TT1212g2, ev, mono, sg, aa, bb, m, d]
    grind only
  have g3 : ev r s l 0 TT1212g3 = 0 := by
    conv_rhs => rw [← (h3.2 rfl).1]
    clear * - r s l
    simp only [TT1212g3, ev, mono, aa, bb, m, d]
    grind only
  have g4 : ev r s l 0 TT1212g4 = 0 := by
    conv_rhs => rw [← (h3.2 rfl).2.1]
    clear * - r s l
    simp only [TT1212g4, ev, mono, bb, m, d]
    grind only
  obtain ⟨t0, t1, t2⟩ := certTT1212 r s l g0 g1 g2 g3 g4
  refine ⟨cancel_target _ _ hn ?_, cancel_target _ _ hn ?_, cancel_target _ _ hn ?_⟩
  · conv_rhs => rw [← t0]
    clear * - r s l
    simp only [TT1212t0, ev, mono, m]
    grind only
  · conv_rhs => rw [← t1]
    clear * - r s l
    simp only [TT1212t1, ev, mono, m]
    grind only
  · conv_rhs => rw [← t2]
    clear * - r s l
    simp only [TT1212t2, ev, mono, m]
    grind only
theorem solveTT2021 (r s : E) (hr : r ≠ 0) (hs : s ≠ 0)
    (H : casesTT 2 0 2 1 r s s (s ^ 4 + s ^ 2)) :
    r ^ 4 + r = 0 ∧ s ^ 4 + s = 0 ∧ (r + 1) * (s + 1) = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := H
  have hn : r * s * m r s 0 0 * m r s 1 0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hr hs) (h0.2 rfl).2.2) (h2.2 rfl).2.2
  have g0 : ev r s 0 0 TT2021g0 = 0 := by
    conv_rhs => rw [← (h0.2 rfl).1]
    clear * - r s
    simp only [TT2021g0, ev, mono, aa, m, d]
    grind only
  have g1 : ev r s 0 0 TT2021g1 = 0 := by
    conv_rhs => rw [← (h0.2 rfl).2.1]
    clear * - r s
    simp only [TT2021g1, ev, mono, bb, m, d]
    grind only
  have g2 : ev r s 0 0 TT2021g2 = 0 := by
    conv_rhs => rw [← (h2.2 rfl).1]
    clear * - r s
    simp only [TT2021g2, ev, mono, aa, m, d]
    grind only
  have g3 : ev r s 0 0 TT2021g3 = 0 := by
    conv_rhs => rw [← (h2.2 rfl).2.1]
    clear * - r s
    simp only [TT2021g3, ev, mono, bb, m, d]
    grind only
  have g4 : ev r s 0 0 TT2021g4 = 0 := by
    conv_rhs => rw [← h3.1 rfl]
    clear * - r s
    simp only [TT2021g4, ev, mono, sg, aa, bb, m, d]
    grind only
  obtain ⟨t0, t1, t2⟩ := certTT2021 r s g0 g1 g2 g3 g4
  refine ⟨cancel_target _ _ hn ?_, cancel_target _ _ hn ?_, cancel_target _ _ hn ?_⟩
  · conv_rhs => rw [← t0]
    clear * - r s
    simp only [TT2021t0, ev, mono, m]
    grind only
  · conv_rhs => rw [← t1]
    clear * - r s
    simp only [TT2021t1, ev, mono, m]
    grind only
  · conv_rhs => rw [← t2]
    clear * - r s
    simp only [TT2021t2, ev, mono, m]
    grind only
theorem solveTT2112 (r s l q : E) (hr : r ≠ 0) (hs : s ≠ 0)
    (H : casesTT 2 1 1 2 r s l q) :
    r + 1 = 0 ∧ s + 1 = 0 ∧ l ^ 2 + l = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := H
  have hq : q = bb r s l 0 0 := by
    have he := (h0.2 rfl).2.1
    clear h0 h1 h2 h3
    grind only
  subst q
  have hn : r * s * m r l 0 0 * m r l 1 1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hr hs) (h0.2 rfl).2.2) (h3.2 rfl).2.2
  have g0 : ev r s l 0 TT2112g0 = 0 := by
    conv_rhs => rw [← (h0.2 rfl).1]
    clear * - r s l
    simp only [TT2112g0, ev, mono, aa, bb, m, d]
    grind only
  have g1 : ev r s l 0 TT2112g1 = 0 := by
    conv_rhs => rw [← h1.1 rfl]
    clear * - r s l
    simp only [TT2112g1, ev, mono, sg, aa, bb, m, d]
    grind only
  have g2 : ev r s l 0 TT2112g2 = 0 := by
    conv_rhs => rw [← h2.1 rfl]
    clear * - r s l
    simp only [TT2112g2, ev, mono, sg, aa, bb, m, d]
    grind only
  have g3 : ev r s l 0 TT2112g3 = 0 := by
    conv_rhs => rw [← (h3.2 rfl).1]
    clear * - r s l
    simp only [TT2112g3, ev, mono, aa, bb, m, d]
    grind only
  have g4 : ev r s l 0 TT2112g4 = 0 := by
    conv_rhs => rw [← (h3.2 rfl).2.1]
    clear * - r s l
    simp only [TT2112g4, ev, mono, bb, m, d]
    grind only
  obtain ⟨t0, t1, t2⟩ := certTT2112 r s l g0 g1 g2 g3 g4
  refine ⟨cancel_target _ _ hn ?_, cancel_target _ _ hn ?_, cancel_target _ _ hn ?_⟩
  · conv_rhs => rw [← t0]
    clear * - r s l
    simp only [TT2112t0, ev, mono, m]
    grind only
  · conv_rhs => rw [← t1]
    clear * - r s l
    simp only [TT2112t1, ev, mono, m]
    grind only
  · conv_rhs => rw [← t2]
    clear * - r s l
    simp only [TT2112t2, ev, mono, m]
    grind only
theorem solveTT2202 (r s l q : E) (hr : r ≠ 0) (hs : s ≠ 0)
    (H : casesTT 2 2 0 2 r s l q) :
    r + 1 = 0 ∧ s + 1 = 0 ∧ l ^ 2 + l = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := H
  have hq : q = bb r s l 0 0 := by
    have he := (h0.2 rfl).2.1
    clear h0 h1 h2 h3
    grind only
  subst q
  have hn : r * s * m r l 0 0 * m r l 0 1 * m r l 1 1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hr hs) (h0.2 rfl).2.2) (h1.2 rfl).2.2)
      (h3.2 rfl).2.2
  have g0 : ev r s l 0 TT2202g0 = 0 := by
    conv_rhs => rw [← (h0.2 rfl).1]
    clear * - r s l
    simp only [TT2202g0, ev, mono, aa, bb, m, d]
    grind only
  have g1 : ev r s l 0 TT2202g1 = 0 := by
    conv_rhs => rw [← (h1.2 rfl).1]
    clear * - r s l
    simp only [TT2202g1, ev, mono, aa, bb, m, d]
    grind only
  have g2 : ev r s l 0 TT2202g2 = 0 := by
    conv_rhs => rw [← (h1.2 rfl).2.1]
    clear * - r s l
    simp only [TT2202g2, ev, mono, bb, m, d]
    grind only
  have g3 : ev r s l 0 TT2202g3 = 0 := by
    conv_rhs => rw [← (h3.2 rfl).1]
    clear * - r s l
    simp only [TT2202g3, ev, mono, aa, bb, m, d]
    grind only
  have g4 : ev r s l 0 TT2202g4 = 0 := by
    conv_rhs => rw [← (h3.2 rfl).2.1]
    clear * - r s l
    simp only [TT2202g4, ev, mono, bb, m, d]
    grind only
  obtain ⟨t0, t1, t2⟩ := certTT2202 r s l g0 g1 g2 g3 g4
  refine ⟨cancel_target _ _ hn ?_, cancel_target _ _ hn ?_, cancel_target _ _ hn ?_⟩
  · conv_rhs => rw [← t0]
    clear * - r s l
    simp only [TT2202t0, ev, mono, m]
    grind only
  · conv_rhs => rw [← t1]
    clear * - r s l
    simp only [TT2202t1, ev, mono, m]
    grind only
  · conv_rhs => rw [← t2]
    clear * - r s l
    simp only [TT2202t2, ev, mono, m]
    grind only
end Sept.TT
