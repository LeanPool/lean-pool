/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Cert.Data.YTabValid0
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.YTabValid1
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.YTabValid2
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.YTabValid3
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.YTabValid4
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.YTabValid5

@[expose] public section

namespace YuHalf.Cert.YTable

theorem lookupTier0_valid (idx : Nat) : YCellValid (lookupTier0 idx) := by
  unfold lookupTier0 treeTier0From0To1025
  cases Nat.blt idx 512 with | false => exact yt0_512_1025_valid idx | true => exact yt0_0_512_valid idx

theorem lookupTier1_valid (idx : Nat) : YCellValid (lookupTier1 idx) := by
  unfold lookupTier1 treeTier1From0To1024
  cases Nat.blt idx 512 with | false => exact yt1_512_1024_valid idx | true => exact yt1_0_512_valid idx

theorem lookupTier2_valid (idx : Nat) : YCellValid (lookupTier2 idx) := by
  unfold lookupTier2 treeTier2From0To696
  cases Nat.blt idx 348 with | false => exact yt2_348_696_valid idx | true => exact yt2_0_348_valid idx

private theorem bsel_valid (b : Bool) {x y : YCell}
    (hx : YCellValid x) (hy : YCellValid y) : YCellValid (bsel b x y) := by
  cases b with | false => exact hy | true => exact hx

private theorem of_eq_valid {a b : YCell} (h : a = b) (hb : YCellValid b) : YCellValid a :=
  h ▸ hb

private theorem lookupYCell_def (p : B) :
    lookupYCell p =
      (let off96 := Nat.sub p.M B.cO
       bsel (B.lt p c9At256)
         (lookupTier0 (B.natMin 1024 (Nat.sub (Nat.shiftRight off96 81) 127)))
         (bsel (B.lt p c41At256)
           (lookupTier1 (B.natMin 1023 (Nat.sub (Nat.shiftRight off96 83) 288)))
           (lookupTier2 (B.natMin 695 (Nat.sub (Nat.shiftRight off96 85) 328))))) := rfl

theorem lookupYCell_valid (p : B) : YCellValid (lookupYCell p) :=
  of_eq_valid (lookupYCell_def p)
    (bsel_valid (B.lt p c9At256)
      (lookupTier0_valid _)
      (bsel_valid (B.lt p c41At256) (lookupTier1_valid _) (lookupTier2_valid _)))

end YuHalf.Cert.YTable
