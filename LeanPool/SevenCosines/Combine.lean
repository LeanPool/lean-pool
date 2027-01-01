/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.Solve0
public import LeanPool.SevenCosines.Solve1
public import LeanPool.SevenCosines.Solve2
public import LeanPool.SevenCosines.Solve3

/-! # Combining residue-class bounds -/

@[expose] public section

namespace Sept.TT
variable {E : Type} [Field E] [CharP E 2]

theorem solve5 (r s : E) (hr : r ≠ 0) (hs : s ≠ 0)
    (a b c d : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2) (hd : d ≤ 2)
    (he : a + b + c + d = 5) (H : casesTT a b c d r s s (s ^ 4 + s ^ 2)) :
    r ^ 4 + r = 0 ∧ s ^ 4 + s = 0 ∧ (r + 1) * (s + 1) = 0 := by
  have P : (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 2) ∨
      (a = 0 ∧ b = 2 ∧ c = 1 ∧ d = 2) ∨
      (a = 0 ∧ b = 2 ∧ c = 2 ∧ d = 1) ∨
      (a = 1 ∧ b = 0 ∧ c = 2 ∧ d = 2) ∨
      (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 2) ∨
      (a = 1 ∧ b = 1 ∧ c = 2 ∧ d = 1) ∨
      (a = 1 ∧ b = 2 ∧ c = 0 ∧ d = 2) ∨
      (a = 1 ∧ b = 2 ∧ c = 1 ∧ d = 1) ∨
      (a = 1 ∧ b = 2 ∧ c = 2 ∧ d = 0) ∨
      (a = 2 ∧ b = 0 ∧ c = 1 ∧ d = 2) ∨
      (a = 2 ∧ b = 0 ∧ c = 2 ∧ d = 1) ∨
      (a = 2 ∧ b = 1 ∧ c = 0 ∧ d = 2) ∨
      (a = 2 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∨
      (a = 2 ∧ b = 1 ∧ c = 2 ∧ d = 0) ∨
      (a = 2 ∧ b = 2 ∧ c = 0 ∧ d = 1) ∨
      (a = 2 ∧ b = 2 ∧ c = 1 ∧ d = 0) := by
    have B (n : ℕ) (hn : n ≤ 2) : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases B a ha with rfl | rfl | rfl <;> rcases B b hb with rfl | rfl | rfl <;>
      rcases B c hc with rfl | rfl | rfl <;> rcases B d hd with rfl | rfl | rfl <;>
      first | decide | (exfalso; exact absurd he (by decide))
  rcases P with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl,
    rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl,
    rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl,
    rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl,
    rfl, rfl⟩
  · exact solveTT0122 r s hr hs H
  · exact solveTT0212 r s hr hs H
  · exact solveTT0221 r s hr hs H
  · exact solveTT1022 r s hr hs H
  · exact solveTT1112 r s hr hs H
  · exact solveTT1121 r s hr hs H
  · exact solveTT1202 r s hr hs H
  · exact solveTT1211 r s hr hs H
  · exact solveTT1220 r s hr hs H
  · exact solveTT2012 r s hr hs H
  · exact solveTT2021 r s hr hs H
  · exact solveTT2102 r s hr hs H
  · exact solveTT2111 r s hr hs H
  · exact solveTT2120 r s hr hs H
  · exact solveTT2201 r s hr hs H
  · exact solveTT2210 r s hr hs H

theorem solve6 (r s l q : E) (hr : r ≠ 0) (hs : s ≠ 0)
    (a b c d : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2) (hd : d ≤ 2)
    (he : a + b + c + d = 6) (H : casesTT a b c d r s l q) :
    r + 1 = 0 ∧ s + 1 = 0 ∧ l ^ 2 + l = 0 := by
  have P : (a = 0 ∧ b = 2 ∧ c = 2 ∧ d = 2) ∨
      (a = 1 ∧ b = 1 ∧ c = 2 ∧ d = 2) ∨
      (a = 1 ∧ b = 2 ∧ c = 1 ∧ d = 2) ∨
      (a = 1 ∧ b = 2 ∧ c = 2 ∧ d = 1) ∨
      (a = 2 ∧ b = 0 ∧ c = 2 ∧ d = 2) ∨
      (a = 2 ∧ b = 1 ∧ c = 1 ∧ d = 2) ∨
      (a = 2 ∧ b = 1 ∧ c = 2 ∧ d = 1) ∨
      (a = 2 ∧ b = 2 ∧ c = 0 ∧ d = 2) ∨
      (a = 2 ∧ b = 2 ∧ c = 1 ∧ d = 1) ∨
      (a = 2 ∧ b = 2 ∧ c = 2 ∧ d = 0) := by
    have B (n : ℕ) (hn : n ≤ 2) : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases B a ha with rfl | rfl | rfl <;> rcases B b hb with rfl | rfl | rfl <;>
      rcases B c hc with rfl | rfl | rfl <;> rcases B d hd with rfl | rfl | rfl <;>
      first | decide | (exfalso; exact absurd he (by decide))
  rcases P with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl,
    rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl,
    rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact solveTT0222 r s l q hr hs H
  · exact solveTT1122 r s l q hr hs H
  · exact solveTT1212 r s l q hr hs H
  · exact solveTT1221 r s l q hr hs H
  · exact solveTT2022 r s l q hr hs H
  · exact solveTT2112 r s l q hr hs H
  · exact solveTT2121 r s l q hr hs H
  · exact solveTT2202 r s l q hr hs H
  · exact solveTT2211 r s l q hr hs H
  · exact solveTT2220 r s l q hr hs H

end Sept.TT
