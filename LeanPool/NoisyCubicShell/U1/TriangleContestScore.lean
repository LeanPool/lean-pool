/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.FaceThermalTransfer

/-! # Triangle Contest Score -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section

theorem decodeTriangleRow_sub (u v : ℕ → Bit) (j i : ℕ) :
    decodeTriangleRow (fun k => u k - v k) j i =
      decodeTriangleRow u j i - decodeTriangleRow v j i :=
  by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    simp only [decodeTriangleRow, ih]
    ring

theorem finitelySupported_sub {L : ℕ} (u v : Fin L → Bit) (i : ℕ) :
    finitelySupported (u - v) i = finitelySupported u i - finitelySupported v i := by
  by_cases h : i < L <;> simp [finitelySupported, h]

theorem triangleReadout_sub {N : ℕ} (u v : Child N) (p : ↥(triangleGrid N)) :
    triangleReadout (u - v) p = triangleReadout u p - triangleReadout v p :=
  by
  unfold triangleReadout
  have h :
    finitelySupported (u - v) = fun i => finitelySupported u i - finitelySupported v i :=
    funext (finitelySupported_sub u v)
  rw [h, decodeTriangleRow_sub]

/-- Precisely the distinct detector coordinates whose clean labels differ between two words.
-/
def contestSites {N : ℕ} (u v : Child N) : Finset (↥(triangleGrid N)) :=
  univ.filter fun p => triangleReadout u p ≠ triangleReadout v p

theorem contestSites_card {N : ℕ} (u v : Child N) :
    (contestSites u v).card = codeWeight (u - v) :=
  by
  unfold codeWeight
  rw [triangleWeight_eq_grid, ← sum_coe_sort]
  change _ = ∑ p : ↥(triangleGrid N), if triangleReadout (u - v) p ≠ 0 then (1 : ℕ) else 0
  simp_rw [triangleReadout_sub, sub_ne_zero]
  rw [← sum_filter]
  simp [contestSites]

theorem triangleHamming_eq_sum {N : ℕ} (y : TriangleOutput N) (u : Child N) :
    (triangleHamming y u : ℝ) = ∑ p, if y p ≠ triangleReadout u p then (1 : ℝ) else 0 :=
  by
  rw [← sum_filter]
  simp [triangleHamming, nsmul_eq_mul]

theorem contest_increment (y a b : Bit) :
    (if y ≠ b then (1 : ℝ) else 0) - (if y ≠ a then 1 else 0) =
      if a ≠ b then bitSign (y - a) else 0 :=
  by
  by_cases h : a = b
  · subst b; simp
  · have hs : (1 : Bit) - 0 = 1 := by decide
    have ht : (0 : Bit) - 1 = 1 := by decide
    rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
        rcases bit_cases y with rfl | rfl <;>
      simp_all [bitSign]

/-- The competitor wins or ties exactly when the true-word-aligned score over the actual
difference set is nonpositive. Identical coordinates cancel, with no independence assumption.
-/
theorem triangleContest_score_diff {N : ℕ} (u v : Child N) (y : TriangleOutput N) :
    (triangleHamming y v : ℝ) - (triangleHamming y u : ℝ) =
      ∑ p ∈ contestSites u v, bitSign (y p - triangleReadout u p) :=
  by
  rw [triangleHamming_eq_sum, triangleHamming_eq_sum, ← sum_sub_distrib]
  simp_rw [contest_increment]
  rw [← sum_filter, contestSites]

theorem triangleContest_event {N : ℕ} (u v : Child N) (y : TriangleOutput N) :
    triangleHamming y v ≤ triangleHamming y u ↔
      (∑ p ∈ contestSites u v, bitSign (y p - triangleReadout u p)) ≤ 0 :=
  by
  rw [← triangleContest_score_diff, sub_nonpos]
  norm_cast

end
end U1.OpenFace
