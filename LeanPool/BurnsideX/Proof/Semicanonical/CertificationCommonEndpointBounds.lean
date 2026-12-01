/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationScanWords

/-! # Actual low scan endpoints under later common toggles

The nonadjacent case uses equality of the prescribed body's literal length.
All measures retain that body's actual period denominator and processing mask.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n r N : ℕ}
    {lengths : Fin N → ℕ} {words : Finset (Fin N) → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {a t : ℕ} {ha : a + 1 < N} {b : Bool} {threshold : ℕ → ℚ}
    {g : ℕ → Bool} {mask : Finset (Fin N)} {W : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
      a t ha b threshold g mask W)
    (hlocal : ∀ S i j, i ≠ j → ¬(i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      (signedOcc (if i ∈ S then S.erase i else insert i S) j).2.1.length =
        (signedOcc S j).2.1.length)

include hScan hlocal

/-- The actual terminal test controls the immediate next toggle. Every
later nonadjacent toggle preserves the same measured periodic body length. -/
theorem rank_certification_low_terminal_right_toggle_le
    (j : Fin N) (hj : j.val = a + t)
    (hlow : ((signedOcc mask j).2.1.length : ℚ) / (lengths j : ℚ) ≤ threshold t)
    (i : Fin N) (hji : j < i) :
    ((signedOcc (if i ∈ mask then mask.erase i else insert i mask) j).2.1.length : ℚ) /
      (lengths j : ℚ) ≤ threshold t := by
  have hjiVal : j.val < i.val := hji
  by_cases hnext : i.val = j.val + 1
  · have hnextBound : a + t + 1 < N := by have := i.isLt; omega
    have hterminal := hScan.terminal hnextBound
    dsimp only at hterminal
    have hterminalIndex : (⟨a + t, hScan.end_bound⟩ : Fin N) = j :=
      Fin.ext hj.symm
    have hnextIndex : (⟨a + t + 1, hnextBound⟩ : Fin N) = i :=
      Fin.ext (by change a + t + 1 = i.val; omega)
    rw [hterminalIndex, hnextIndex] at hterminal
    exact hterminal.mp hlow
  · have hbody := hlocal mask i j (ne_of_gt hji) (by
      rintro (hback | hforward)
      · omega
      · exact hnext hforward.symm)
    rw [hbody]
    exact hlow

/-- If a continuing label's immediate old successor is absent from the
common family, every later common toggle is nonadjacent. The actual current
row and every such toggle therefore remain below that row's scan threshold. -/
theorem rank_certification_continuing_common_gap_right_toggle_le {K : ℕ}
    (oldIndex : Fin K → Fin N) (hold : StrictMono oldIndex)
    (T : Finset (Fin K)) (hmask : T.image oldIndex = mask)
    (q : ℕ) (hq : 1 ≤ q) (hqt : q < t) (j : Fin K)
    (hj : (oldIndex j).val = a + q)
    (hmissing : ∀ i, (oldIndex i).val ≠ a + q + 1) :
    (((signedOcc (T.image oldIndex) (oldIndex j)).2.1.length : ℚ) /
      (lengths (oldIndex j) : ℚ) ≤ threshold q) ∧
    ∀ i, j < i →
      ((signedOcc (if oldIndex i ∈ T.image oldIndex then (T.image oldIndex).erase (oldIndex i)
        else insert (oldIndex i) (T.image oldIndex)) (oldIndex j)).2.1.length : ℚ) /
          (lengths (oldIndex j) : ℚ) ≤ threshold q := by
  have hrow := (hScan.rows q hq hqt).1
  have hindex : (⟨a + q, by have := hScan.end_bound; omega⟩ : Fin N) = oldIndex j :=
    Fin.ext hj.symm
  rw [hindex] at hrow
  have hcurrent : ((signedOcc (T.image oldIndex) (oldIndex j)).2.1.length : ℚ) /
      (lengths (oldIndex j) : ℚ) ≤ threshold q := by
    rw [hmask]
    exact hrow
  refine ⟨hcurrent, ?_⟩
  intro i hji
  have hOldLt := hold hji
  have hOldVal : (oldIndex j).val < (oldIndex i).val := hOldLt
  have hbody := hlocal (T.image oldIndex) (oldIndex i) (oldIndex j)
    (ne_of_gt hOldLt) (by
      rintro (hback | hforward)
      · omega
      · exact hmissing i (by omega))
  rw [hbody]
  exact hcurrent

end

end BurnsideX.Proof
