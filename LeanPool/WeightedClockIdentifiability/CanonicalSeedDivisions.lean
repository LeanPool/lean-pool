/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.CanonicalRationalChart

/-! Exact safety of every candidate K4 reconstruction at the actual physical
seed matrices, including all fourteen rejected candidates. The rational root
recipe adds the leading coefficient divisor; BranchDefined covers the reverse
star roots and every chord-row header difference. These finite facts are
proved by kernel arithmetic, without supplied nonzero hypotheses. -/

@[expose] public section

namespace CXS6106n.CanonicalSeedDivisions

open Matrix K4BranchCompleteness K4SeedUniqueness CanonicalRationalChart
open CellObservationUniqueness

noncomputable section

lemma seedA_sorted_roots_nonzero (q : Chord) (b : Bool) : rootsA q b ≠ 0 := by
  fin_cases q <;> cases b <;> norm_num [rootsA, qRootsA]

lemma seedB_sorted_roots_nonzero (q : Chord) (b : Bool) : rootsB q b ≠ 0 := by
  fin_cases q <;> cases b <;> norm_num [rootsB, qRootsB]

private def ratBranchHeader (X : Matrix Edge Edge ℚ) (roots : Chord → Bool → ℚ)
    (bits : Branch) : Matrix Star Star ℚ :=
  !![X 0 0, roots 0 (bits 0), roots 1 (bits 1);
     X 0 1 * X 1 0 / roots 0 (bits 0), X 1 1, roots 2 (bits 2);
     X 0 2 * X 2 0 / roots 1 (bits 1), X 1 2 * X 2 1 / roots 2 (bits 2), X 2 2]

private theorem cast_ratBranchHeader (X : Matrix Edge Edge ℚ) (roots : Chord → Bool → ℚ)
    (bits : Branch) (i j : Star) :
    (ratBranchHeader X roots bits i j : ℝ) =
      branchHeader
        ⟨fun e => (X e e : ℝ), fun e f => (X e f : ℝ) * (X f e : ℝ)⟩
        (fun q b => (roots q b : ℝ)) bits i j := by
  fin_cases i <;> fin_cases j <;>
    simp [ratBranchHeader, branchHeader, Rat.cast_mul, Rat.cast_div]

private theorem branchHeader_difference_nonzero (X : Matrix Edge Edge ℚ)
    (roots : Chord → Bool → ℚ) (bits : Branch) (i q : Star)
    (h : ratBranchHeader X roots bits i (right q) -
      ratBranchHeader X roots bits i (left q) ≠ 0) :
    let H := branchHeader
      ⟨fun e => (X e e : ℝ), fun e f => (X e f : ℝ) * (X f e : ℝ)⟩
      (fun q b => (roots q b : ℝ)) bits
    H i (right q) - H i (left q) ≠ 0 := by
  dsimp only
  rw [← cast_ratBranchHeader, ← cast_ratBranchHeader, ← Rat.cast_sub]
  exact_mod_cast h

private theorem seedA_rat_header_differences_nonzero :
    ∀ (bits : Branch) (i : Star) (q : Chord),
      ratBranchHeader K4Witness.A qRootsA bits i (right q) -
        ratBranchHeader K4Witness.A qRootsA bits i (left q) ≠ 0 := by
  decide +kernel

private theorem seedB_rat_header_differences_nonzero :
    ∀ (bits : Branch) (i : Star) (q : Chord),
      ratBranchHeader K4Witness.B qRootsB bits i (right q) -
        ratBranchHeader K4Witness.B qRootsB bits i (left q) ≠ 0 := by
  decide +kernel

/-- Every sorted-root branch has all three root divisors and all nine
header-difference divisors nonzero at seed A. -/
theorem seedA_sorted_branch_defined (bits : Branch) : BranchDefined dataA rootsA bits := by
  constructor
  · exact fun q => seedA_sorted_roots_nonzero q (bits q)
  · intro i q
    exact branchHeader_difference_nonzero K4Witness.A qRootsA bits i q
      (seedA_rat_header_differences_nonzero bits i q)

/-- Every sorted-root branch has all three root divisors and all nine
header-difference divisors nonzero at seed B. -/
theorem seedB_sorted_branch_defined (bits : Branch) : BranchDefined dataB rootsB bits := by
  constructor
  · exact fun q => seedB_sorted_roots_nonzero q (bits q)
  · intro i q
    exact branchHeader_difference_nonzero K4Witness.B qRootsB bits i q
      (seedB_rat_header_differences_nonzero bits i q)

/-- Boolean relabeling changes no reconstruction divisor. -/
theorem branchDefined_relabel (D : Invariants) (roots : Chord → Bool → ℝ)
    (base bits : Branch) :
    BranchDefined D (relabelRoots roots base) bits ↔
      BranchDefined D roots (relabelBranch base bits) := by
  constructor <;> intro h <;> exact ⟨h.roots_nonzero, h.chord_denominators⟩

/-- All eight canonical branch reconstructions are defined at actual seed A. -/
theorem seedA_all_canonical_branches_defined (bits : Branch) :
    BranchDefined (invariants seedA) (canonicalRoots seedA) bits := by
  rw [seedA_canonical_roots]
  exact seedA_sorted_branch_defined bits

/-- All eight canonical branch reconstructions are defined at actual seed B,
including the seven rejected branches after flipping the second root label. -/
theorem seedB_all_canonical_branches_defined (bits : Branch) :
    BranchDefined (invariants seedB) (canonicalRoots seedB) bits := by
  rw [canonicalRoots_eq_relabel seedB rootsB seedB_roots retainedB seedB_actual_roots,
    branchDefined_relabel]
  exact seedB_sorted_branch_defined (relabelBranch retainedB bits)

/-- Complete seed divisors for the rational recipe: its extra leading
coefficient divisions and every branch reconstruction division. -/
theorem both_seed_recipe_divisions :
    ((∀ q, leading (invariants seedA) q ≠ 0) ∧
      ∀ bits, BranchDefined (invariants seedA) (canonicalRoots seedA) bits) ∧
    ((∀ q, leading (invariants seedB) q ≠ 0) ∧
      ∀ bits, BranchDefined (invariants seedB) (canonicalRoots seedB) bits) := by
  exact ⟨⟨seedA_rational_guards.leading_nonzero, seedA_all_canonical_branches_defined⟩,
    ⟨seedB_rational_guards.leading_nonzero, seedB_all_canonical_branches_defined⟩⟩

end

end CXS6106n.CanonicalSeedDivisions
