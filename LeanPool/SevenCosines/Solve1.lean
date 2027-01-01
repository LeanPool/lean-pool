/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.TT
public import LeanPool.SevenCosines.TTCheck1
public import Mathlib.Tactic.ClearExcept

/-! # Characteristic-two polynomial constraints for the second case -/

@[expose] public section

namespace Sept.TT
open Check
variable {E : Type} [Field E] [CharP E 2]
theorem solveTT0212 (r s : E) (hr : r ≠ 0) (hs : s ≠ 0)
    (H : casesTT 0 2 1 2 r s s (s ^ 4 + s ^ 2)) :
    r ^ 4 + r = 0 ∧ s ^ 4 + s = 0 ∧ (r + 1) * (s + 1) = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := H
  have hn : r * s * m r s 0 1 * m r s 1 1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hr hs) (h1.2 rfl).2.2) (h3.2 rfl).2.2
  have g0 : ev r s 0 0 TT0212g0 = 0 := by
    conv_rhs => rw [← (h1.2 rfl).1]
    clear * - r s
    simp only [TT0212g0, ev, mono, aa, m, d]
    grind only
  have g1 : ev r s 0 0 TT0212g1 = 0 := by
    conv_rhs => rw [← (h1.2 rfl).2.1]
    clear * - r s
    simp only [TT0212g1, ev, mono, bb, m, d]
    grind only
  have g2 : ev r s 0 0 TT0212g2 = 0 := by
    conv_rhs => rw [← h2.1 rfl]
    clear * - r s
    simp only [TT0212g2, ev, mono, sg, aa, bb, m, d]
    grind only
  have g3 : ev r s 0 0 TT0212g3 = 0 := by
    conv_rhs => rw [← (h3.2 rfl).1]
    clear * - r s
    simp only [TT0212g3, ev, mono, aa, m, d]
    grind only
  have g4 : ev r s 0 0 TT0212g4 = 0 := by
    conv_rhs => rw [← (h3.2 rfl).2.1]
    clear * - r s
    simp only [TT0212g4, ev, mono, bb, m, d]
    grind only
  obtain ⟨t0, t1, t2⟩ := certTT0212 r s g0 g1 g2 g3 g4
  refine ⟨cancel_target _ _ hn ?_, cancel_target _ _ hn ?_, cancel_target _ _ hn ?_⟩
  · conv_rhs => rw [← t0]
    clear * - r s
    simp only [TT0212t0, ev, mono, m]
    grind only
  · conv_rhs => rw [← t1]
    clear * - r s
    simp only [TT0212t1, ev, mono, m]
    grind only
  · conv_rhs => rw [← t2]
    clear * - r s
    simp only [TT0212t2, ev, mono, m]
    grind only
theorem solveTT1112 (r s : E) (hr : r ≠ 0) (hs : s ≠ 0)
    (H : casesTT 1 1 1 2 r s s (s ^ 4 + s ^ 2)) :
    r ^ 4 + r = 0 ∧ s ^ 4 + s = 0 ∧ (r + 1) * (s + 1) = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := H
  have hn : r * s * m r s 1 1 ≠ 0 := mul_ne_zero (mul_ne_zero hr hs) (h3.2 rfl).2.2
  have g0 : ev r s 0 0 TT1112g0 = 0 := by
    conv_rhs => rw [← h0.1 rfl]
    clear * - r s
    simp only [TT1112g0, ev, mono, sg, aa, bb, m, d]
    grind only
  have g1 : ev r s 0 0 TT1112g1 = 0 := by
    conv_rhs => rw [← h1.1 rfl]
    clear * - r s
    simp only [TT1112g1, ev, mono, sg, aa, bb, m, d]
    grind only
  have g2 : ev r s 0 0 TT1112g2 = 0 := by
    conv_rhs => rw [← h2.1 rfl]
    clear * - r s
    simp only [TT1112g2, ev, mono, sg, aa, bb, m, d]
    grind only
  have g3 : ev r s 0 0 TT1112g3 = 0 := by
    conv_rhs => rw [← (h3.2 rfl).1]
    clear * - r s
    simp only [TT1112g3, ev, mono, aa, m, d]
    grind only
  have g4 : ev r s 0 0 TT1112g4 = 0 := by
    conv_rhs => rw [← (h3.2 rfl).2.1]
    clear * - r s
    simp only [TT1112g4, ev, mono, bb, m, d]
    grind only
  obtain ⟨t0, t1, t2⟩ := certTT1112 r s g0 g1 g2 g3 g4
  refine ⟨cancel_target _ _ hn ?_, cancel_target _ _ hn ?_, cancel_target _ _ hn ?_⟩
  · conv_rhs => rw [← t0]
    clear * - r s
    simp only [TT1112t0, ev, mono, m]
    grind only
  · conv_rhs => rw [← t1]
    clear * - r s
    simp only [TT1112t1, ev, mono, m]
    grind only
  · conv_rhs => rw [← t2]
    clear * - r s
    simp only [TT1112t2, ev, mono, m]
    grind only
theorem solveTT1211 (r s : E) (hr : r ≠ 0) (hs : s ≠ 0)
    (H : casesTT 1 2 1 1 r s s (s ^ 4 + s ^ 2)) :
    r ^ 4 + r = 0 ∧ s ^ 4 + s = 0 ∧ (r + 1) * (s + 1) = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := H
  have hn : r * s * m r s 0 1 ≠ 0 := mul_ne_zero (mul_ne_zero hr hs) (h1.2 rfl).2.2
  have g0 : ev r s 0 0 TT1211g0 = 0 := by
    conv_rhs => rw [← h0.1 rfl]
    clear * - r s
    simp only [TT1211g0, ev, mono, sg, aa, bb, m, d]
    grind only
  have g1 : ev r s 0 0 TT1211g1 = 0 := by
    conv_rhs => rw [← (h1.2 rfl).1]
    clear * - r s
    simp only [TT1211g1, ev, mono, aa, m, d]
    grind only
  have g2 : ev r s 0 0 TT1211g2 = 0 := by
    conv_rhs => rw [← (h1.2 rfl).2.1]
    clear * - r s
    simp only [TT1211g2, ev, mono, bb, m, d]
    grind only
  have g3 : ev r s 0 0 TT1211g3 = 0 := by
    conv_rhs => rw [← h2.1 rfl]
    clear * - r s
    simp only [TT1211g3, ev, mono, sg, aa, bb, m, d]
    grind only
  have g4 : ev r s 0 0 TT1211g4 = 0 := by
    conv_rhs => rw [← h3.1 rfl]
    clear * - r s
    simp only [TT1211g4, ev, mono, sg, aa, bb, m, d]
    grind only
  obtain ⟨t0, t1, t2⟩ := certTT1211 r s g0 g1 g2 g3 g4
  refine ⟨cancel_target _ _ hn ?_, cancel_target _ _ hn ?_, cancel_target _ _ hn ?_⟩
  · conv_rhs => rw [← t0]
    clear * - r s
    simp only [TT1211t0, ev, mono, m]
    grind only
  · conv_rhs => rw [← t1]
    clear * - r s
    simp only [TT1211t1, ev, mono, m]
    grind only
  · conv_rhs => rw [← t2]
    clear * - r s
    simp only [TT1211t2, ev, mono, m]
    grind only
theorem solveTT2012 (r s : E) (hr : r ≠ 0) (hs : s ≠ 0)
    (H : casesTT 2 0 1 2 r s s (s ^ 4 + s ^ 2)) :
    r ^ 4 + r = 0 ∧ s ^ 4 + s = 0 ∧ (r + 1) * (s + 1) = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := H
  have hn : r * s * m r s 0 0 * m r s 1 1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hr hs) (h0.2 rfl).2.2) (h3.2 rfl).2.2
  have g0 : ev r s 0 0 TT2012g0 = 0 := by
    conv_rhs => rw [← (h0.2 rfl).1]
    clear * - r s
    simp only [TT2012g0, ev, mono, aa, m, d]
    grind only
  have g1 : ev r s 0 0 TT2012g1 = 0 := by
    conv_rhs => rw [← (h0.2 rfl).2.1]
    clear * - r s
    simp only [TT2012g1, ev, mono, bb, m, d]
    grind only
  have g2 : ev r s 0 0 TT2012g2 = 0 := by
    conv_rhs => rw [← h2.1 rfl]
    clear * - r s
    simp only [TT2012g2, ev, mono, sg, aa, bb, m, d]
    grind only
  have g3 : ev r s 0 0 TT2012g3 = 0 := by
    conv_rhs => rw [← (h3.2 rfl).1]
    clear * - r s
    simp only [TT2012g3, ev, mono, aa, m, d]
    grind only
  have g4 : ev r s 0 0 TT2012g4 = 0 := by
    conv_rhs => rw [← (h3.2 rfl).2.1]
    clear * - r s
    simp only [TT2012g4, ev, mono, bb, m, d]
    grind only
  obtain ⟨t0, t1, t2⟩ := certTT2012 r s g0 g1 g2 g3 g4
  refine ⟨cancel_target _ _ hn ?_, cancel_target _ _ hn ?_, cancel_target _ _ hn ?_⟩
  · conv_rhs => rw [← t0]
    clear * - r s
    simp only [TT2012t0, ev, mono, m]
    grind only
  · conv_rhs => rw [← t1]
    clear * - r s
    simp only [TT2012t1, ev, mono, m]
    grind only
  · conv_rhs => rw [← t2]
    clear * - r s
    simp only [TT2012t2, ev, mono, m]
    grind only
theorem solveTT2111 (r s : E) (hr : r ≠ 0) (hs : s ≠ 0)
    (H : casesTT 2 1 1 1 r s s (s ^ 4 + s ^ 2)) :
    r ^ 4 + r = 0 ∧ s ^ 4 + s = 0 ∧ (r + 1) * (s + 1) = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := H
  have hn : r * s * m r s 0 0 ≠ 0 := mul_ne_zero (mul_ne_zero hr hs) (h0.2 rfl).2.2
  have g0 : ev r s 0 0 TT2111g0 = 0 := by
    conv_rhs => rw [← (h0.2 rfl).1]
    clear * - r s
    simp only [TT2111g0, ev, mono, aa, m, d]
    grind only
  have g1 : ev r s 0 0 TT2111g1 = 0 := by
    conv_rhs => rw [← (h0.2 rfl).2.1]
    clear * - r s
    simp only [TT2111g1, ev, mono, bb, m, d]
    grind only
  have g2 : ev r s 0 0 TT2111g2 = 0 := by
    conv_rhs => rw [← h1.1 rfl]
    clear * - r s
    simp only [TT2111g2, ev, mono, sg, aa, bb, m, d]
    grind only
  have g3 : ev r s 0 0 TT2111g3 = 0 := by
    conv_rhs => rw [← h2.1 rfl]
    clear * - r s
    simp only [TT2111g3, ev, mono, sg, aa, bb, m, d]
    grind only
  have g4 : ev r s 0 0 TT2111g4 = 0 := by
    conv_rhs => rw [← h3.1 rfl]
    clear * - r s
    simp only [TT2111g4, ev, mono, sg, aa, bb, m, d]
    grind only
  obtain ⟨t0, t1, t2⟩ := certTT2111 r s g0 g1 g2 g3 g4
  refine ⟨cancel_target _ _ hn ?_, cancel_target _ _ hn ?_, cancel_target _ _ hn ?_⟩
  · conv_rhs => rw [← t0]
    clear * - r s
    simp only [TT2111t0, ev, mono, m]
    grind only
  · conv_rhs => rw [← t1]
    clear * - r s
    simp only [TT2111t1, ev, mono, m]
    grind only
  · conv_rhs => rw [← t2]
    clear * - r s
    simp only [TT2111t2, ev, mono, m]
    grind only
theorem solveTT2201 (r s : E) (hr : r ≠ 0) (hs : s ≠ 0)
    (H : casesTT 2 2 0 1 r s s (s ^ 4 + s ^ 2)) :
    r ^ 4 + r = 0 ∧ s ^ 4 + s = 0 ∧ (r + 1) * (s + 1) = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := H
  have hn : r * s * m r s 0 0 * m r s 0 1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hr hs) (h0.2 rfl).2.2) (h1.2 rfl).2.2
  have g0 : ev r s 0 0 TT2201g0 = 0 := by
    conv_rhs => rw [← (h0.2 rfl).1]
    clear * - r s
    simp only [TT2201g0, ev, mono, aa, m, d]
    grind only
  have g1 : ev r s 0 0 TT2201g1 = 0 := by
    conv_rhs => rw [← (h0.2 rfl).2.1]
    clear * - r s
    simp only [TT2201g1, ev, mono, bb, m, d]
    grind only
  have g2 : ev r s 0 0 TT2201g2 = 0 := by
    conv_rhs => rw [← (h1.2 rfl).1]
    clear * - r s
    simp only [TT2201g2, ev, mono, aa, m, d]
    grind only
  have g3 : ev r s 0 0 TT2201g3 = 0 := by
    conv_rhs => rw [← (h1.2 rfl).2.1]
    clear * - r s
    simp only [TT2201g3, ev, mono, bb, m, d]
    grind only
  have g4 : ev r s 0 0 TT2201g4 = 0 := by
    conv_rhs => rw [← h3.1 rfl]
    clear * - r s
    simp only [TT2201g4, ev, mono, sg, aa, bb, m, d]
    grind only
  obtain ⟨t0, t1, t2⟩ := certTT2201 r s g0 g1 g2 g3 g4
  refine ⟨cancel_target _ _ hn ?_, cancel_target _ _ hn ?_, cancel_target _ _ hn ?_⟩
  · conv_rhs => rw [← t0]
    clear * - r s
    simp only [TT2201t0, ev, mono, m]
    grind only
  · conv_rhs => rw [← t1]
    clear * - r s
    simp only [TT2201t1, ev, mono, m]
    grind only
  · conv_rhs => rw [← t2]
    clear * - r s
    simp only [TT2201t2, ev, mono, m]
    grind only
theorem solveTT2220 (r s l q : E) (hr : r ≠ 0) (hs : s ≠ 0)
    (H : casesTT 2 2 2 0 r s l q) :
    r + 1 = 0 ∧ s + 1 = 0 ∧ l ^ 2 + l = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := H
  have hq : q = bb r s l 0 0 := by
    have he := (h0.2 rfl).2.1
    clear h0 h1 h2 h3
    grind only
  subst q
  have hn : r * s * m r l 0 0 * m r l 0 1 * m r l 1 0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hr hs) (h0.2 rfl).2.2) (h1.2 rfl).2.2)
      (h2.2 rfl).2.2
  have g0 : ev r s l 0 TT2220g0 = 0 := by
    conv_rhs => rw [← (h0.2 rfl).1]
    clear * - r s l
    simp only [TT2220g0, ev, mono, aa, bb, m, d]
    grind only
  have g1 : ev r s l 0 TT2220g1 = 0 := by
    conv_rhs => rw [← (h1.2 rfl).1]
    clear * - r s l
    simp only [TT2220g1, ev, mono, aa, bb, m, d]
    grind only
  have g2 : ev r s l 0 TT2220g2 = 0 := by
    conv_rhs => rw [← (h1.2 rfl).2.1]
    clear * - r s l
    simp only [TT2220g2, ev, mono, bb, m, d]
    grind only
  have g3 : ev r s l 0 TT2220g3 = 0 := by
    conv_rhs => rw [← (h2.2 rfl).1]
    clear * - r s l
    simp only [TT2220g3, ev, mono, aa, bb, m, d]
    grind only
  have g4 : ev r s l 0 TT2220g4 = 0 := by
    conv_rhs => rw [← (h2.2 rfl).2.1]
    clear * - r s l
    simp only [TT2220g4, ev, mono, bb, m, d]
    grind only
  obtain ⟨t0, t1, t2⟩ := certTT2220 r s l g0 g1 g2 g3 g4
  refine ⟨cancel_target _ _ hn ?_, cancel_target _ _ hn ?_, cancel_target _ _ hn ?_⟩
  · conv_rhs => rw [← t0]
    clear * - r s l
    simp only [TT2220t0, ev, mono, m]
    grind only
  · conv_rhs => rw [← t1]
    clear * - r s l
    simp only [TT2220t1, ev, mono, m]
    grind only
  · conv_rhs => rw [← t2]
    clear * - r s l
    simp only [TT2220t2, ev, mono, m]
    grind only
end Sept.TT
