/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Dean, Haley Havard, Elizabeth
   Hawkins, Patch Heard, Andrew Lott, Alex Rice, "Notes and computations on forbidden
   differences", arXiv:2508.03650, https://arxiv.org/abs/2508.03650. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See the Lean Pool project card for the upstream source.
-/

public import LeanPool.ForbiddenDifferences.Defs
public import LeanPool.ForbiddenDifferences.NatCertificate

/-!
# Certificate Constants for Shifted Squares $S + 2$

Defines the difference list `sp2Diffs150`, bitmask `sp2Mask150`, and reusable soundness helpers
for verifying upper bounds `forbidDiffMax (shiftSet posSquareSet 2) N ≤ bound + 1` for `N ≤ 150`.
-/

public section

namespace ForbiddenDifferences

/-- Positive elements of `S + 2` below `150`. -/
@[expose] def sp2Diffs150 : List Nat :=
  [3, 6, 11, 18, 27, 38, 51, 66, 83, 102, 123, 146]

/-- GMP bitmask encoding `sp2Diffs150`. -/
@[expose] def sp2Mask150 : Nat :=
  0x4000008000040000800040008004008040848

/-- Every member of `sp2Diffs150` lies in `shiftSet posSquareSet 2`. -/
theorem forall_mem_sp2Diffs150 :
    ∀ d ∈ sp2Diffs150, (d : ℤ) ∈ shiftSet posSquareSet 2 := by
  intro d hd
  simp only [sp2Diffs150, List.mem_cons, List.not_mem_nil, or_false] at hd
  rw [mem_shiftSet_sub_iff, mem_posSquareSet_iff]
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩
  · exact ⟨4, by decide, by decide⟩
  · exact ⟨5, by decide, by decide⟩
  · exact ⟨6, by decide, by decide⟩
  · exact ⟨7, by decide, by decide⟩
  · exact ⟨8, by decide, by decide⟩
  · exact ⟨9, by decide, by decide⟩
  · exact ⟨10, by decide, by decide⟩
  · exact ⟨11, by decide, by decide⟩
  · exact ⟨12, by decide, by decide⟩

private lemma sp2Mask150_all :
    (List.range 150).all (fun d ↦ !natBit sp2Mask150 d || decide (d ∈ sp2Diffs150)) = true := by
  decide

private lemma sp2Mask150_all_le {N : Nat} (hN : N ≤ 150) :
    (List.range N).all (fun d ↦ !natBit sp2Mask150 d || decide (d ∈ sp2Diffs150)) = true := by
  rw [List.all_eq_true]
  intro d hd
  rw [List.mem_range] at hd
  exact List.all_eq_true.mp sp2Mask150_all d (List.mem_range.mpr (lt_of_lt_of_le hd hN))

/-- Specialized upper-bound theorem for `D(S + 2, N)` when `N ≤ 150` from an existential
`checkNatCert` certificate using `sp2Diffs150` and `sp2Mask150`. -/
theorem forbidDiffMax_sp2_le_succ_of_exists_checkNatCert {N cand bound : Nat} (hN : N ≤ 150)
    (hcand : (List.range N).all
      (fun d ↦ decide (d = 0) || decide (d ∈ sp2Diffs150) || natBit cand d) = true)
    (hcert : ∃ cert : NatCert,
      checkNatCert N sp2Diffs150 sp2Mask150 cand bound cert = true) :
    forbidDiffMax (shiftSet posSquareSet 2) N ≤ bound + 1 :=
  forbidDiffMax_le_succ_of_exists_checkNatCert forall_mem_sp2Diffs150
    (sp2Mask150_all_le hN) hcand hcert

end ForbiddenDifferences
