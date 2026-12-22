/-
Copyright (c) 2026 The Erdos36LowerBound Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nakamoto Umaru
-/

/-
Modified by Lean Pool for module paths, lint, and proof compilation.
-/

module

public import LeanPool.Erdos36LowerBound.Regime1IntegerArithmetic
public import LeanPool.Erdos36LowerBound.Regime1ClenshawData
public import LeanPool.Erdos36LowerBound.Regime1ClenshawEarlyData

/-! # Checkpoint replay and Chebyshev kernel checks for Regime I -/

@[expose] public section

open Erdos36.Regime1Data

namespace Erdos36.Regime1Cert

/-! ### Checkpointed Exact Bivariate Clenshaw Verification -/

/-- Row block 0 of Clenshaw state matrix A after 15 steps. -/
def snap15AChunk0 : List (List Int) := [
  [Int.ofNat 4589163794040671872, Int.ofNat 0, Int.negSucc 651067236816078731, Int.ofNat 0,
    Int.negSucc 39603996451487087, Int.ofNat 0, Int.negSucc 48263184265314603, Int.ofNat 0,
    Int.ofNat 23798340941871936, Int.ofNat 0, Int.negSucc 8834110373257099, Int.ofNat 0,
    Int.negSucc 1329549385153391, Int.ofNat 0, Int.negSucc 9934670136171],
  [Int.ofNat 0, Int.ofNat 5769712648070590784, Int.ofNat 0, Int.negSucc 776457786965019119,
    Int.ofNat 0, Int.negSucc 104724665770873167, Int.ofNat 0, Int.ofNat 54760380554305568,
    Int.ofNat 0, Int.negSucc 10076667155471263, Int.ofNat 0, Int.ofNat 10490036430094576,
    Int.ofNat 0, Int.ofNat 278170763812816],
  [Int.negSucc 651067236816078731, Int.ofNat 0, Int.ofNat 1970950743885647488, Int.ofNat 0,
    Int.negSucc 247141273201510663, Int.ofNat 0, Int.negSucc 123107209584825663, Int.ofNat 0,
    Int.ofNat 55701312847465976, Int.ofNat 0, Int.negSucc 19724891105070783, Int.ofNat 0,
    Int.negSucc 1808109964783303],
  [Int.ofNat 0, Int.negSucc 776457786965019119, Int.ofNat 0, Int.ofNat 702270224426419648,
    Int.ofNat 0, Int.negSucc 154338291217547167, Int.ofNat 0, Int.ofNat 3672231287936528,
    Int.ofNat 0, Int.ofNat 6684711500648016, Int.ofNat 0, Int.ofNat 7232439859133216],
  [Int.negSucc 39603996451487087, Int.ofNat 0, Int.negSucc 247141273201510663, Int.ofNat 0,
    Int.ofNat 395315113531464448, Int.ofNat 0, Int.negSucc 202112470837567511, Int.ofNat 0,
    Int.ofNat 54571632767699168, Int.ofNat 0, Int.negSucc 19889209612616343],
  [Int.ofNat 0, Int.negSucc 104724665770873167, Int.ofNat 0, Int.negSucc 154338291217547167,
    Int.ofNat 0, Int.ofNat 323603776277678400, Int.ofNat 0, Int.negSucc 143004399343644431,
    Int.ofNat 0, Int.ofNat 39778419225232688],
  [Int.negSucc 48263184265314603, Int.ofNat 0, Int.negSucc 123107209584825663, Int.ofNat 0,
    Int.negSucc 202112470837567511, Int.ofNat 0, Int.ofNat 186727675513534848, Int.ofNat 0,
    Int.negSucc 59667628837849031],
  [Int.ofNat 0, Int.ofNat 54760380554305568, Int.ofNat 0, Int.ofNat 3672231287936528, Int.ofNat 0,
    Int.negSucc 143004399343644431, Int.ofNat 0, Int.ofNat 68191575814684608],
  [Int.ofNat 23798340941871936, Int.ofNat 0, Int.ofNat 55701312847465976, Int.ofNat 0,
    Int.ofNat 54571632767699168, Int.ofNat 0, Int.negSucc 59667628837849031],
  [Int.ofNat 0, Int.negSucc 10076667155471263, Int.ofNat 0, Int.ofNat 6684711500648016,
    Int.ofNat 0, Int.ofNat 39778419225232688],
  [Int.negSucc 8834110373257099, Int.ofNat 0, Int.negSucc 19724891105070783, Int.ofNat 0,
    Int.negSucc 19889209612616343],
  [Int.ofNat 0, Int.ofNat 10490036430094576, Int.ofNat 0, Int.ofNat 7232439859133216],
  [Int.negSucc 1329549385153391, Int.ofNat 0, Int.negSucc 1808109964783303],
  [Int.ofNat 0, Int.ofNat 278170763812816],
  [Int.negSucc 9934670136171]
]
/-- Clenshaw state matrix A after 15 steps. -/
def snap15A : List (List Int) := snap15AChunk0

/-- Row block 0 of Clenshaw state matrix B after 15 steps. -/
def snap15BChunk0 : List (List Int) := [
  [Int.ofNat 0, Int.ofNat 1227975954849798272, Int.ofNat 0, Int.ofNat 9097497838729068,
    Int.ofNat 0, Int.ofNat 2675804324002044, Int.ofNat 0, Int.negSucc 8733917816368991,
    Int.ofNat 0, Int.ofNat 3869203143542048, Int.ofNat 0, Int.ofNat 1101051972021436, Int.ofNat 0,
    Int.ofNat 9934670136172],
  [Int.negSucc 1227975954849798271, Int.ofNat 0, Int.ofNat 865799731320761952, Int.ofNat 0,
    Int.ofNat 32992096938975048, Int.ofNat 0, Int.negSucc 59757641404695311, Int.ofNat 0,
    Int.ofNat 15660448573361472, Int.ofNat 0, Int.negSucc 7433550854340911, Int.ofNat 0,
    Int.negSucc 258301423540471],
  [Int.ofNat 0, Int.negSucc 865799731320761951, Int.ofNat 0, Int.ofNat 295797540471387104,
    Int.ofNat 0, Int.ofNat 23901556316738160, Int.ofNat 0, Int.negSucc 28241848486746095,
    Int.ofNat 0, Int.ofNat 10304406223495472, Int.ofNat 0, Int.ofNat 1549808541242832],
  [Int.negSucc 9097497838729067, Int.ofNat 0, Int.negSucc 295797540471387103, Int.ofNat 0,
    Int.ofNat 168940089016299520, Int.ofNat 0, Int.negSucc 42376506470200559, Int.ofNat 0,
    Int.ofNat 6023884895801080, Int.ofNat 0, Int.negSucc 5682631317890383],
  [Int.ofNat 0, Int.negSucc 32992096938975047, Int.ofNat 0, Int.negSucc 168940089016299519,
    Int.ofNat 0, Int.ofNat 150691513608638208, Int.ofNat 0, Int.negSucc 48984873357889655,
    Int.ofNat 0, Int.ofNat 14206578294725960],
  [Int.negSucc 2675804324002043, Int.ofNat 0, Int.negSucc 23901556316738159, Int.ofNat 0,
    Int.negSucc 150691513608638207, Int.ofNat 0, Int.ofNat 90741084840818016, Int.ofNat 0,
    Int.negSucc 25571840930506727],
  [Int.ofNat 0, Int.ofNat 59757641404695312, Int.ofNat 0, Int.ofNat 42376506470200560, Int.ofNat 0,
    Int.negSucc 90741084840818015, Int.ofNat 0, Int.ofNat 34095787907342304],
  [Int.ofNat 8733917816368992, Int.ofNat 0, Int.ofNat 28241848486746096, Int.ofNat 0,
    Int.ofNat 48984873357889656, Int.ofNat 0, Int.negSucc 34095787907342303],
  [Int.ofNat 0, Int.negSucc 15660448573361471, Int.ofNat 0, Int.negSucc 6023884895801079,
    Int.ofNat 0, Int.ofNat 25571840930506728],
  [Int.negSucc 3869203143542047, Int.ofNat 0, Int.negSucc 10304406223495471, Int.ofNat 0,
    Int.negSucc 14206578294725959],
  [Int.ofNat 0, Int.ofNat 7433550854340912, Int.ofNat 0, Int.ofNat 5682631317890384],
  [Int.negSucc 1101051972021435, Int.ofNat 0, Int.negSucc 1549808541242831],
  [Int.ofNat 0, Int.ofNat 258301423540472],
  [Int.negSucc 9934670136171]
]
/-- Clenshaw state matrix B after 15 steps. -/
def snap15B : List (List Int) := snap15BChunk0

section ClenshawCheckpoints

private abbrev CheckpointState := List (List Int) × List (List Int)

-- Boolean equality traverses the matrices without building an equality proof for each cell.
@[instance_reducible]
private def checkpointDecidableEq : DecidableEq CheckpointState :=
  fun first second => decidable_of_iff ((first == second) = true) beq_iff_eq

attribute [local instance] checkpointDecidableEq

theorem h_snap15 : clenshawAdvance 0 15 ([], []) = (snap15A, snap15B) := by decide +kernel
theorem h_snap25 : clenshawAdvance 15 10 (snap15A, snap15B) = (snap25A, snap25B) := by
  decide +kernel
theorem h_snap40 : clenshawAdvance 25 15 (snap25A, snap25B) = (snap40A, snap40B) := by
  decide +kernel

private def takeCheckpointRows (count : Nat) (state : CheckpointState) : CheckpointState :=
  (state.1.take count, state.2.take count)

private def dropCheckpointRows (count : Nat) (state : CheckpointState) : CheckpointState :=
  (state.1.drop count, state.2.drop count)

private theorem list_eq_of_take_drop {α : Type} {left right : List α} {count : Nat}
    (prefixEquality : left.take count = right.take count)
    (suffixEquality : left.drop count = right.drop count) : left = right := by
  rw [← List.take_append_drop count left, prefixEquality, suffixEquality, List.take_append_drop]

private theorem checkpoint_eq_of_rows {left right : CheckpointState} {count : Nat}
    (prefixEquality : takeCheckpointRows count left = takeCheckpointRows count right)
    (suffixEquality : dropCheckpointRows count left = dropCheckpointRows count right) : left = right :=
  Prod.ext
    (list_eq_of_take_drop (congrArg Prod.fst prefixEquality) (congrArg Prod.fst suffixEquality))
    (list_eq_of_take_drop (congrArg Prod.snd prefixEquality) (congrArg Prod.snd suffixEquality))

-- The triangular checkpoints have more entries in the first rows. Check a shorter prefix
-- and the remaining rows separately to bound the kernel's reduction cache.
private theorem snap50_rows_prefix :
    takeCheckpointRows 15 (clenshawAdvance 40 10 (snap40A, snap40B)) =
      takeCheckpointRows 15 (snap50A, snap50B) := by decide +kernel

private theorem snap50_rows_suffix :
    dropCheckpointRows 15 (clenshawAdvance 40 10 (snap40A, snap40B)) =
      dropCheckpointRows 15 (snap50A, snap50B) := by decide +kernel

theorem h_snap50 : clenshawAdvance 40 10 (snap40A, snap40B) = (snap50A, snap50B) := by
  as_aux_lemma =>
    exact checkpoint_eq_of_rows snap50_rows_prefix snap50_rows_suffix

private theorem snap58_rows_prefix :
    takeCheckpointRows 17 (clenshawAdvance 50 8 (snap50A, snap50B)) =
      takeCheckpointRows 17 (snap58A, snap58B) := by decide +kernel

private theorem snap58_rows_suffix :
    dropCheckpointRows 17 (clenshawAdvance 50 8 (snap50A, snap50B)) =
      dropCheckpointRows 17 (snap58A, snap58B) := by decide +kernel

theorem h_snap58 : clenshawAdvance 50 8 (snap50A, snap50B) = (snap58A, snap58B) := by
  as_aux_lemma =>
    exact checkpoint_eq_of_rows snap58_rows_prefix snap58_rows_suffix

private theorem snap65_rows_prefix :
    takeCheckpointRows 21 (clenshawAdvance 58 7 (snap58A, snap58B)) =
      takeCheckpointRows 21 (snap65A, snap65B) := by decide +kernel

private theorem snap65_rows_suffix :
    dropCheckpointRows 21 (clenshawAdvance 58 7 (snap58A, snap58B)) =
      dropCheckpointRows 21 (snap65A, snap65B) := by decide +kernel

theorem h_snap65 : clenshawAdvance 58 7 (snap58A, snap58B) = (snap65A, snap65B) := by
  as_aux_lemma =>
    exact checkpoint_eq_of_rows snap65_rows_prefix snap65_rows_suffix

private theorem snap71_rows_prefix :
    takeCheckpointRows 23 (clenshawAdvance 65 6 (snap65A, snap65B)) =
      takeCheckpointRows 23 (snap71A, snap71B) := by decide +kernel

private theorem snap71_rows_suffix :
    dropCheckpointRows 23 (clenshawAdvance 65 6 (snap65A, snap65B)) =
      dropCheckpointRows 23 (snap71A, snap71B) := by decide +kernel

theorem h_snap71 : clenshawAdvance 65 6 (snap65A, snap65B) = (snap71A, snap71B) := by
  as_aux_lemma =>
    exact checkpoint_eq_of_rows snap71_rows_prefix snap71_rows_suffix

private theorem snap76_rows_prefix :
    takeCheckpointRows 25 (clenshawAdvance 71 5 (snap71A, snap71B)) =
      takeCheckpointRows 25 (snap76A, snap76B) := by decide +kernel

private theorem snap76_rows_suffix :
    dropCheckpointRows 25 (clenshawAdvance 71 5 (snap71A, snap71B)) =
      dropCheckpointRows 25 (snap76A, snap76B) := by decide +kernel

theorem h_snap76 : clenshawAdvance 71 5 (snap71A, snap71B) = (snap76A, snap76B) := by
  as_aux_lemma =>
    exact checkpoint_eq_of_rows snap76_rows_prefix snap76_rows_suffix

private theorem snap80_rows_prefix :
    takeCheckpointRows 26 (clenshawAdvance 76 4 (snap76A, snap76B)) =
      takeCheckpointRows 26 (snap80A, snap80B) := by decide +kernel

private theorem snap80_rows_suffix :
    dropCheckpointRows 26 (clenshawAdvance 76 4 (snap76A, snap76B)) =
      dropCheckpointRows 26 (snap80A, snap80B) := by decide +kernel

theorem h_snap80 : clenshawAdvance 76 4 (snap76A, snap76B) = (snap80A, snap80B) := by
  as_aux_lemma =>
    exact checkpoint_eq_of_rows snap80_rows_prefix snap80_rows_suffix

end ClenshawCheckpoints

/-- Common denominator of the bivariate kernel coefficients. -/
def DDen : Int := qDenSq * (2 ^ 81 : Int)

/-- Check vanishing of the opposite-parity entries of a kernel row. -/
def checkDParityRow (D : List (List Int)) (j : Nat) : Bool :=
  let row := D.getD j []
  (List.range row.length).all fun l =>
    if (j + l) % 2 == 1 then row.getD l 0 == 0 else true

/-- Check the kernel parity condition across a range of rows. -/
def checkDParityRange (lo hi : Nat) : Bool :=
  let D := finalStep snap80A snap80B
  D.length ≤ 81 && (List.range (hi - lo)).all (fun t => checkDParityRow D (lo + t))

theorem h_D_parity_0 : checkDParityRange 0 41 = true := by decide +kernel
theorem h_D_parity_1 : checkDParityRange 41 81 = true := by decide +kernel

/-- Check the listed rows of the even block against the kernel coefficients. -/
def checkDeRows (lo hi : Nat) : Bool :=
  let D := finalStep snap80A snap80B
  (List.range (hi - lo)).all fun t =>
    let j := lo + t
    let dRow := D.getD (2 * (j + 1)) []
    let aRow := deApprox.getD j []
    (List.range 40).all fun l =>
      Int.natAbs (S52 * dRow.getD (2 * (l + 1)) 0 - DDen * aRow.getD l 0) ≤ Int.natAbs DDen

/-- Check the listed rows of the odd block against the kernel coefficients. -/
def checkDoRows (lo hi : Nat) : Bool :=
  let D := finalStep snap80A snap80B
  (List.range (hi - lo)).all fun t =>
    let j := lo + t
    let dRow := D.getD (2 * j + 1) []
    let aRow := doApprox.getD j []
    (List.range 40).all fun l =>
      Int.natAbs (S52 * dRow.getD (2 * l + 1) 0 - DDen * aRow.getD l 0) ≤ Int.natAbs DDen

theorem h_de_rows0 : checkDeRows 0 10 = true := by decide +kernel
theorem h_de_rows1 : checkDeRows 10 20 = true := by decide +kernel
theorem h_de_rows2 : checkDeRows 20 30 = true := by decide +kernel
theorem h_de_rows3 : checkDeRows 30 40 = true := by decide +kernel

theorem h_do_rows0 : checkDoRows 0 10 = true := by decide +kernel
theorem h_do_rows1 : checkDoRows 10 20 = true := by decide +kernel
theorem h_do_rows2 : checkDoRows 20 30 = true := by decide +kernel
theorem h_do_rows3 : checkDoRows 30 40 = true := by decide +kernel

/-- Check symmetry entry by entry over the given square matrix size. -/
def checkMatSymm (n : Nat) (M : List (List Int)) : Bool :=
  (List.range n).all fun i =>
    let ri := M.getD i []
    (List.range n).all fun j => ri.getD j 0 == (M.getD j []).getD i 0

/-- Compare each off-diagonal pair once, using its entry below the diagonal. -/
private def checkLowerTriangle (size : Nat) (matrix : List (List Int)) : Bool :=
  (List.range size).all fun rowIndex =>
    let row := matrix.getD rowIndex []
    (List.range rowIndex).all fun columnIndex =>
      row.getD columnIndex 0 == (matrix.getD columnIndex []).getD rowIndex 0

private theorem checkLowerTriangle_iff (size : Nat) (matrix : List (List Int)) :
    checkLowerTriangle size matrix = true ↔ checkMatSymm size matrix = true := by
  delta checkLowerTriangle checkMatSymm
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro lower row hrow column hcolumn
    rcases Nat.lt_trichotomy row column with less | equal | greater
    · exact (lower column hcolumn row less).symm
    · subst column
      rfl
    · exact lower row hrow column greater
  · intro symmetric row hrow column hcolumn
    exact symmetric row hrow column (Nat.lt_trans hcolumn hrow)

section MatrixSymmetry

@[instance_reducible]
private def symmetryDecidable (size : Nat) (matrix : List (List Int)) :
    Decidable (checkMatSymm size matrix = true) :=
  decidable_of_iff _ (checkLowerTriangle_iff size matrix)

attribute [local instance] symmetryDecidable

theorem h_de_symm : checkMatSymm 40 deApprox = true := by decide +kernel
theorem h_do_symm : checkMatSymm 40 doApprox = true := by decide +kernel

end MatrixSymmetry

end Erdos36.Regime1Cert
