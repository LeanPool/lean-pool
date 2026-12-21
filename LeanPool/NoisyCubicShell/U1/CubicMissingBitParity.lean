/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicMissingBitGeometry
public import LeanPool.NoisyCubicShell.U1.CubicGroundParity
public import LeanPool.NoisyCubicShell.U1.TrianglePairFibers

/-! # Cubic Missing Bit Parity -/

@[expose] public section

namespace U1.Chi
open U1.OpenFace

/-- The repair identity for the actual rational-function character at any lattice anchor. -/
theorem missingBit_dyadicRepair (C : RF →+ Bit) (p : Site) (e : ℕ) :
    C (siteM (p + missingBitRepairShift (2 ^ e) false)) +
        C (siteM (p + missingBitRepairShift (2 ^ e) true)) =
      C (siteM p) :=
  by
  let x : RF := RatFunc.X
  have hsum : x + (x + 1) = 1 :=
    by
    have htwo : (2 : RF) = 0 := CharP.cast_eq_zero RF 2
    calc
      x + (x + 1) = 2 * x + 1 := by ring
      _ = 1 := by rw [htwo, zero_mul, zero_add]
  have hfrob : x ^ (2 ^ e : ℕ) + (x + 1) ^ (2 ^ e : ℕ) = 1 := by
    rw [← add_pow_char_pow, hsum, one_pow]
  have hx : siteM (missingBitRepairShift (2 ^ e) false) = x ^ (2 ^ e : ℕ) :=
    by
    simp [missingBitRepairShift, siteM, x]
    rfl
  have hy : siteM (missingBitRepairShift (2 ^ e) true) = (x + 1) ^ (2 ^ e : ℕ) :=
    by
    simp [missingBitRepairShift, siteM, x]
    rfl
  rw [← map_add, siteM_add_cubic, siteM_add_cubic, hx, hy, ← mul_add, hfrob, mul_one]

/-- Each inner vote is the parity of two literal leaf readings. -/
def missingBitInnerVote {J K : ℕ} (read : MissingBitLeaf J K → Bit) (j : Fin J) (arm : Bool)
    (i : Fin K) : Bit :=
  read (j, arm, i, false) + read (j, arm, i, true)

/-- A top vote combines two repairs made entirely from inner pair votes. -/
def missingBitTopVote {J K : ℕ} (repair : (Fin K → Bit) → Bit)
    (read : MissingBitLeaf J K → Bit) (j : Fin J) : Bit :=
  repair (missingBitInnerVote read j false) + repair (missingBitInnerVote read j true)

theorem missingBitInnerVote_clean {J K : ℕ} (C : RF →+ Bit) (n : ℕ) (p : Site) (j : Fin J)
    (arm : Bool) (i : Fin K) :
    missingBitInnerVote (fun leaf => C (siteM (missingBitLeafSite n p leaf))) j arm i =
      C (siteM (p + missingBitRepairShift (2 ^ (n + (K + 2 + j.val))) arm)) :=
  by
  simp only [missingBitInnerVote, missingBitLeafSite_eq_shifts]
  exact missingBit_dyadicRepair C _ _

/-- Any inner rule correct on constant rows yields the anchor character from clean leaves. -/
theorem missingBitTopVote_clean {J K : ℕ} (repair : (Fin K → Bit) → Bit)
    (hrepair : ∀ b, repair (fun _ => b) = b) (C : RF →+ Bit) (n : ℕ) (p : Site) (j : Fin J) :
    missingBitTopVote repair (fun leaf => C (siteM (missingBitLeafSite n p leaf))) j =
      C (siteM p) :=
  by
  have h (arm : Bool) :
    missingBitInnerVote (fun leaf => C (siteM (missingBitLeafSite n p leaf))) j arm = fun _ =>
      C (siteM (p + missingBitRepairShift (2 ^ (n + (K + 2 + j.val))) arm)) :=
    funext fun i => missingBitInnerVote_clean C n p j arm i
  rw [missingBitTopVote, h false, h true, hrepair, hrepair]
  exact missingBit_dyadicRepair C p _

end U1.Chi
