/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Word.TwoEndedObserver
public import LeanPool.BurnsideX.Proof.Turns.Measured

/-! # Bounds on the periodic gaps at pulled-back boundaries -/

@[expose] public section

namespace BurnsideX.Proof

open ART

private theorem length_residue_ge_mul {d z : ℕ} (hd : 0 < d) {k : ℕ}
    (h : k * d ≤ z) : k * d + z % d ≤ z := by
  have hdiv := (Nat.le_div_iff_mul_le hd).mpr h
  calc
    k * d + z % d ≤ (z / d) * d + z % d :=
      Nat.add_le_add_right (Nat.mul_le_mul_right d hdiv) _
    _ = z := by rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]

private theorem span_lt_of_overlap_lt_fine_wilf {d e o : ℕ}
    (ho : 15 * d ≤ o) (he : e ≤ 15 * d) (hf : o < d + e) :
    o - 15 * d + (15 * d - e) < d := by
  apply Nat.lt_of_add_lt_add_left (n := e)
  rw [← Nat.add_assoc, Nat.add_right_comm e (o - 15 * d) (15 * d - e),
    Nat.add_sub_of_le he, Nat.add_sub_of_le ho, Nat.add_comm e d]
  exact hf

/-- When the left boundary has been erased first, a long common suffix
places the second overlap at the right end of the original observer.
This needs no rectangle identity for the untracked occurrence. -/
theorem gap_pullbacks_preserve_seventy_eight_of_literal_ports
    {m n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (z mid old shared leftPort rightPort : List (Fin m × Bool)) (K : ℕ)
    (hz : z <+: (List.replicate K a.toWord).flatten)
    (d eL eR : ℕ) (hd : a.toWord.length = d)
    (hLong : 139 * d ≤ z.length)
    (hSharedZ : shared <:+ z) (hSharedMid : shared <:+ mid)
    (hSharedLong : z.length < shared.length + 31 * d)
    (hLeftPort : leftPort <+: z) (hRightPort : rightPort <:+ mid)
    (hRightShort : rightPort.length < 16 * d)
    (hLargeL : 15 * d ≤ leftPort.length) (hLargeR : 15 * d ≤ rightPort.length)
    (heL : eL < 15 * d) (heR : eR < 15 * d)
    (hFineL : leftPort.length < d + eL) (hFineR : rightPort.length < d + eR)
    (hPeriodL : leftPort.HasPeriod eL) (hPeriodR : rightPort.HasPeriod eR)
    (hLossL : z.length ≤ mid.length + (15 * d + leftPort.length))
    (hLossR : mid.length ≤ old.length + (15 * d + rightPort.length)) :
    78 * d < old.length := by
  have hRightShared : rightPort.length ≤ shared.length := by
    have hcharge : 16 * d + 31 * d ≤ 139 * d := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (show 47 ≤ 139 from Nat.le_add_right 47 92)
    exact (Nat.lt_of_add_lt_add_right (hcharge.trans_lt (hLong.trans_lt hSharedLong))).le.trans'
      hRightShort.le
  have hRightZ : rightPort <:+ z :=
    (List.suffix_of_suffix_length_le hRightPort hSharedMid hRightShared).trans hSharedZ
  let tL := leftPort.length - 15 * d
  let tR := rightPort.length - 15 * d
  let sL := 15 * d - eL
  let sR := 15 * d - eR
  have hsL : 0 < sL := Nat.sub_pos_of_lt heL
  have hsR : 0 < sR := Nat.sub_pos_of_lt heR
  have hoL : leftPort.length = 15 * d + tL := (Nat.add_sub_of_le hLargeL).symm
  have hoR : rightPort.length = 15 * d + tR := (Nat.add_sub_of_le hLargeR).symm
  obtain ⟨hPrimitive, hCyclic⟩ := root_properties_of_pow_mem_relators n r hn hr a ha
  have hExcess := observer_two_ended_period_excess_lt a hPrimitive hCyclic z leftPort rightPort
    K hz.isInfix hd hLeftPort hRightZ hPeriodL hPeriodR hoL hoR
    (Nat.add_sub_of_le heL.le : eL + sL = 15 * d)
    (Nat.add_sub_of_le heR.le : eR + sR = 15 * d) hsL hsR
    (span_lt_of_overlap_lt_fine_wilf hLargeL heL.le hFineL)
    (span_lt_of_overlap_lt_fine_wilf hLargeR heR.le hFineR)
  have hdpos : 0 < d := (Nat.zero_le eL).trans_lt heL |> fun h =>
    Nat.pos_of_ne_zero (fun hd0 => by rw [hd0, Nat.mul_zero] at h; exact Nat.lt_irrefl 0 h)
  have hWithResidue := length_residue_ge_mul hdpos hLong
  have htotal := hWithResidue.trans (hLossL.trans (Nat.add_le_add_right hLossR _))
  have hRewrite :
      old.length + (15 * d + rightPort.length) + (15 * d + leftPort.length) =
        (60 * d + (tL + tR)) + old.length := by
    rw [hoL, hoR,
      show (60 : ℕ) * d = 15 * d + 15 * d + 15 * d + 15 * d by
        rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]]
    ac_rfl
  have hBase : 139 * d + z.length % d = (60 * d + (d + z.length % d)) + 78 * d := by
    rw [show (139 : ℕ) * d = 60 * d + 78 * d + d by
      rw [← Nat.add_mul, ← Nat.succ_mul]]
    ac_rfl
  rw [hRewrite, hBase] at htotal
  exact Nat.lt_of_add_lt_add_left
    ((Nat.add_lt_add_right (Nat.add_lt_add_left hExcess _) _).trans_le htotal)

/-- If one pullback costs at most 30 periods, a second costing fewer
than 31 leaves more than 78 from an observer of at least 139 periods. -/
theorem gap_pullbacks_preserve_seventy_eight_of_one_short_loss
    {d z mid old : ℕ} (hLong : 139 * d ≤ z)
    (hL : z ≤ mid + 30 * d) (hR : mid < old + 31 * d) : 78 * d < old := by
  have h := hLong.trans_lt (hL.trans_lt (Nat.add_lt_add_right hR _))
  have hSplit : 139 * d = 78 * d + (31 * d + 30 * d) := by
    rw [← Nat.add_mul, ← Nat.add_mul]
  rw [hSplit, Nat.add_assoc] at h
  exact Nat.lt_of_add_lt_add_right h


end BurnsideX.Proof
