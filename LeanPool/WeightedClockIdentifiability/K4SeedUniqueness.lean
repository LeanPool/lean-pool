/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.K4BranchCompleteness
public import LeanPool.WeightedClockIdentifiability.K4Witness

/-! Exact all-real K4 seed uniqueness from the pinned DRE8 real-root and
branch-residual certificates. The physical rational matrices are imported
from the separately kernel-checked physical witness and mapped to ℝ.
Every numerical proposal below is checked by Lean, with no native evaluation.
-/

@[expose] public section

namespace CXS6106n.K4SeedUniqueness

open CXS6106n.K4BranchCompleteness


noncomputable section

/-- The star-column row factor extracted from a seed matrix. -/
def seedRows (X : EdgeMatrix) : Rows := fun e i => X e (K4BranchCompleteness.star i)

/-- Entrywise rational-to-real image of the pinned physical A matrix. -/
def seedA : EdgeMatrix := K4Witness.A.map (fun x : ℚ => (x : ℝ))

/-- The exact diagonal and opposite-entry product invariants of seed A. -/
def dataA : Invariants where
  diagonal := fun e => seedA e e
  product := fun e f => seedA e f * seedA f e

/-- Pinned sorted roots of the three DRE8 quadratics, without rounding. -/
def qRootsA (q : Chord) (b : Bool) : ℚ :=
  if b then ![(75182281 / 635326125), (54907525 / 469294231), (11211195 / 42043099)] q
  else ![(145 / 1238), (9895 / 85422), (11297 / 42711)] q

/-- The pinned rational roots for seed A cast to the reals. -/
def rootsA (q : Chord) (b : Bool) : ℝ := (qRootsA q b : ℝ)
/-- The retained choice of roots for all three chords of seed A. -/
def retainedA : Branch := ![false, false, false]

/-- Exact source residual on pair (3,4); zero precisely on the accepted branch. -/
def sourceResidualA (bits : Branch) : ℚ :=
  if bits 0 then
    (if bits 1 then (if bits 2 then
        (-403263384231260624130091790769595 / 26108037552259617666449787079574112)
      else (-3934381944677453386344772375 / 656069085569377620576547086816))
      else (if bits 2 then
        (-712050917879505543793375465 / 42304757967261689709353049864)
      else (-267532343701148405 / 43798683595752542664)))
  else
    (if bits 1 then (if bits 2 then
        (-1434322665740167927297318903 / 387479886831471854820629817642)
      else (-19383625444435 / 99005407079721099))
      else (if bits 2 then (-9356863697271334878259 / 1965480822371003660524836) else (0)))

theorem seedA_matches : Matches dataA seedA := by
  constructor
  · intro e; rfl
  · intro e f _hef; rfl

theorem seedA_factor : seedA = seedRows seedA * U4 := by
  rw [← kernelMatrix_eq_mul]
  ext e f
  fin_cases e <;> fin_cases f <;>
    norm_num [seedA, seedRows, kernelMatrix, Matrix.map, K4Witness.A, K4BranchCompleteness.star]

theorem seedA_nonzero : NonzeroProducts dataA := by
  constructor
  · intro i j hij
    have hq := K4Witness.invariant_products_nonzero K4Witness.A (by simp)
      (K4BranchCompleteness.star i) (K4BranchCompleteness.star j) (fun h => hij (star_injective h))
    change (K4Witness.A (K4BranchCompleteness.star i) (K4BranchCompleteness.star j) : ℝ) *
      (K4Witness.A (K4BranchCompleteness.star j) (K4BranchCompleteness.star i) : ℝ) ≠ 0
    exact_mod_cast hq
  · intro i q
    have hq := K4Witness.invariant_products_nonzero K4Witness.A (by simp)
      (K4BranchCompleteness.star i) (K4BranchCompleteness.chord q) (star_chord_ne i q)
    change (K4Witness.A (K4BranchCompleteness.star i) (K4BranchCompleteness.chord q) : ℝ) *
      (K4Witness.A (K4BranchCompleteness.chord q) (K4BranchCompleteness.star i) : ℝ) ≠ 0
    exact_mod_cast hq

theorem seedA_roots : RootCertificate dataA rootsA := by
  constructor
  · intro q
    fin_cases q <;> norm_num [leading, quadA, dataA, seedA, Matrix.map,
      K4Witness.A, K4BranchCompleteness.star, K4BranchCompleteness.left, K4BranchCompleteness.right,
      K4BranchCompleteness.chord]
  · intro q
    fin_cases q <;> norm_num [rootsA, qRootsA]
  · intro q b
    fin_cases q <;> cases b <;>
      norm_num [quadratic, quad, quadA, quadB, quadC, dataA, seedA,
        Matrix.map, K4Witness.A, K4BranchCompleteness.star, K4BranchCompleteness.left,
        K4BranchCompleteness.right, K4BranchCompleteness.chord, rootsA, qRootsA]

theorem exact_residualA (bits : Branch) :
    branchMatrix dataA rootsA bits 3 4 * branchMatrix dataA rootsA bits 4 3 -
      dataA.product 3 4 = (sourceResidualA bits : ℝ) := by
  cases h0 : bits 0 <;> cases h1 : bits 1 <;> cases h2 : bits 2 <;>
    norm_num [branchMatrix, branchRows, rowsFromHeader, branchHeader, kernelMatrix,
      dataA, seedA, Matrix.map, K4Witness.A, rootsA, qRootsA, K4BranchCompleteness.star,
      sourceResidualA, h0, h1, h2]

theorem source_residualA_nonzero :
    ∀ bits : Branch, bits ≠ retainedA → sourceResidualA bits ≠ 0 := by
  decide +kernel

theorem seedA_rejection : RejectionCertificate dataA rootsA retainedA := by
  constructor
  intro bits hne
  have hq := source_residualA_nonzero bits hne
  have hr : (sourceResidualA bits : ℝ) ≠ 0 := by exact_mod_cast hq
  have hp : branchMatrix dataA rootsA bits 3 4 *
      branchMatrix dataA rootsA bits 4 3 - dataA.product 3 4 ≠ 0 := by
    rw [exact_residualA]
    exact hr
  exact Or.inr (Or.inr (Or.inr ⟨3, 4, by decide, sub_ne_zero.mp hp⟩))

/-- Any real competitor with the seed invariants and known column relations
is the physical seed A, with no positivity or rationality restriction. -/
theorem seedA_unique (X : EdgeMatrix) (hm : Matches dataA X)
    (hfactor : ∃ C : Rows, X = C * U4) : X = seedA := by
  exact certificate_unique_matrices dataA seedA X seedA_matches hm
    ⟨seedRows seedA, seedA_factor⟩ hfactor seedA_nonzero rootsA
    seedA_roots retainedA seedA_rejection

/-- Entrywise rational-to-real image of the pinned physical B matrix. -/
def seedB : EdgeMatrix := K4Witness.B.map (fun x : ℚ => (x : ℝ))

/-- The exact diagonal and opposite-entry product invariants of seed B. -/
def dataB : Invariants where
  diagonal := fun e => seedB e e
  product := fun e f => seedB e f * seedB f e

/-- Pinned sorted roots of the three DRE8 quadratics, without rounding. -/
def qRootsB (q : Chord) (b : Bool) : ℚ :=
  if b then ![(20843 / 139740), (589 / 4110), (15281 / 50964)] q
  else ![(20 / 137), (26651 / 189060), (3647 / 12330)] q

/-- The pinned rational roots for seed B cast to the reals. -/
def rootsB (q : Chord) (b : Bool) : ℝ := (qRootsB q b : ℝ)
/-- The retained choice of roots for all three chords of seed B. -/
def retainedB : Branch := ![false, true, false]

/-- Exact source residual on pair (3,4); zero precisely on the accepted branch. -/
def sourceResidualB (bits : Branch) : ℚ :=
  if bits 0 then
    (if bits 1 then (if bits 2 then (-130295402321 / 2803564944900) else (-588747 / 52553200))
      else (if bits 2 then (-35416677680683 / 682408474736400) else (-19477909499 / 1216596069360)))
  else
    (if bits 1 then (if bits 2 then (-119519369731 / 16116279631200) else (0))
      else (if bits 2 then (-257973824227 / 21015117011160) else (-16681165 / 3862209744)))

theorem seedB_matches : Matches dataB seedB := by
  constructor
  · intro e; rfl
  · intro e f _hef; rfl

theorem seedB_factor : seedB = seedRows seedB * U4 := by
  rw [← kernelMatrix_eq_mul]
  ext e f
  fin_cases e <;> fin_cases f <;>
    norm_num [seedB, seedRows, kernelMatrix, Matrix.map, K4Witness.B, K4BranchCompleteness.star]

theorem seedB_nonzero : NonzeroProducts dataB := by
  constructor
  · intro i j hij
    have hq := K4Witness.invariant_products_nonzero K4Witness.B (by simp)
      (K4BranchCompleteness.star i) (K4BranchCompleteness.star j) (fun h => hij (star_injective h))
    change (K4Witness.B (K4BranchCompleteness.star i) (K4BranchCompleteness.star j) : ℝ) *
      (K4Witness.B (K4BranchCompleteness.star j) (K4BranchCompleteness.star i) : ℝ) ≠ 0
    exact_mod_cast hq
  · intro i q
    have hq := K4Witness.invariant_products_nonzero K4Witness.B (by simp)
      (K4BranchCompleteness.star i) (K4BranchCompleteness.chord q) (star_chord_ne i q)
    change (K4Witness.B (K4BranchCompleteness.star i) (K4BranchCompleteness.chord q) : ℝ) *
      (K4Witness.B (K4BranchCompleteness.chord q) (K4BranchCompleteness.star i) : ℝ) ≠ 0
    exact_mod_cast hq

theorem seedB_roots : RootCertificate dataB rootsB := by
  constructor
  · intro q
    fin_cases q <;> norm_num [leading, quadA, dataB, seedB, Matrix.map,
      K4Witness.B, K4BranchCompleteness.star, K4BranchCompleteness.left, K4BranchCompleteness.right,
      K4BranchCompleteness.chord]
  · intro q
    fin_cases q <;> norm_num [rootsB, qRootsB]
  · intro q b
    fin_cases q <;> cases b <;>
      norm_num [quadratic, quad, quadA, quadB, quadC, dataB, seedB,
        Matrix.map, K4Witness.B, K4BranchCompleteness.star, K4BranchCompleteness.left,
        K4BranchCompleteness.right, K4BranchCompleteness.chord, rootsB, qRootsB]

theorem exact_residualB (bits : Branch) :
    branchMatrix dataB rootsB bits 3 4 * branchMatrix dataB rootsB bits 4 3 -
      dataB.product 3 4 = (sourceResidualB bits : ℝ) := by
  cases h0 : bits 0 <;> cases h1 : bits 1 <;> cases h2 : bits 2 <;>
    norm_num [branchMatrix, branchRows, rowsFromHeader, branchHeader, kernelMatrix,
      dataB, seedB, Matrix.map, K4Witness.B, rootsB, qRootsB, K4BranchCompleteness.star,
      sourceResidualB, h0, h1, h2]

theorem source_residualB_nonzero :
    ∀ bits : Branch, bits ≠ retainedB → sourceResidualB bits ≠ 0 := by
  decide +kernel

theorem seedB_rejection : RejectionCertificate dataB rootsB retainedB := by
  constructor
  intro bits hne
  have hq := source_residualB_nonzero bits hne
  have hr : (sourceResidualB bits : ℝ) ≠ 0 := by exact_mod_cast hq
  have hp : branchMatrix dataB rootsB bits 3 4 *
      branchMatrix dataB rootsB bits 4 3 - dataB.product 3 4 ≠ 0 := by
    rw [exact_residualB]
    exact hr
  exact Or.inr (Or.inr (Or.inr ⟨3, 4, by decide, sub_ne_zero.mp hp⟩))

/-- Any real competitor with the seed invariants and known column relations
is the physical seed B, with no positivity or rationality restriction. -/
theorem seedB_unique (X : EdgeMatrix) (hm : Matches dataB X)
    (hfactor : ∃ C : Rows, X = C * U4) : X = seedB := by
  exact certificate_unique_matrices dataB seedB X seedB_matches hm
    ⟨seedRows seedB, seedB_factor⟩ hfactor seedB_nonzero rootsB
    seedB_roots retainedB seedB_rejection

theorem both_seed_matrices_unique (X Y : EdgeMatrix)
    (hX : Matches dataA X) (hY : Matches dataB Y)
    (hfX : ∃ C : Rows, X = C * U4) (hfY : ∃ C : Rows, Y = C * U4) :
    X = seedA ∧ Y = seedB := by
  exact ⟨seedA_unique X hX hfX, seedB_unique Y hY hfY⟩


end
end CXS6106n.K4SeedUniqueness
