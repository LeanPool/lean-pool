/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module
public import LeanPool.ConservedThermalRegister.C200CompactOuterMeter

/-! # Count field operations and charged storage in a single physical decoder run -/
@[expose] public section
namespace C200.Protected.ArrayCore

/-- Combine an independently priced container procedure with the number of
actually scheduled finite-field operations. The data and memory count match
the already checked array implementation. -/
structure Paid (A : Type u) where
  /-- The computed result returned with both resource counts. -/
  data : A
  /-- The accumulated charge for storage operations in the array implementation. -/
  memory : Nat
  /-- The number of scalar field operations scheduled by this run, including counted zero tests. -/
  scalar : Nat

/-- The same first-nonzero scan, recording one field-zero test for every
visited row, including the decisive row if present. -/
def pivotBoth (w : Nat) (op : Ops A) : List (Equation A (n + 1)) → Paid (Option (Equation A (n +
  1)))
  | [] => ⟨none, 1, 0⟩
  | r :: rs =>
    let a := read w r.coeff 0 op.zero
    let mem := a.2 + rowWidth w (n + 1) + 1
    if op.nonzero a.1 then ⟨some r, mem, 1⟩
    else
      let tail := pivotBoth w op rs
      ⟨tail.data, tail.memory + mem, tail.scalar + 1⟩

/-- Field tests, original data and full memory tally travel together; no evaluation
of the old scan at run time is needed to recover its counts. -/
theorem pivotBoth_ok (w : Nat) (op : Ops A) (rows : List (Equation A (n + 1))) :
    ((pivotBoth w op rows).data, (pivotBoth w op rows).memory) = findPivot w op rows ∧
    (pivotBoth w op rows).scalar ≤ rows.length := by
  induction rows with
  | nil => simp [pivotBoth, findPivot]
  | cons r rs ih =>
    have d : (pivotBoth w op rs).data = (findPivot w op rs).1 := congrArg Prod.fst ih.1
    have mem : (pivotBoth w op rs).memory = (findPivot w op rs).2 := congrArg Prod.snd ih.1
    have ct := ih.2
    cases b : op.nonzero (read w r.coeff 0 op.zero).1
    · simp [pivotBoth, findPivot, b, d, mem, ct]
    · simp [pivotBoth, findPivot, b]

/-- For a nonzero pivot the exact native schedule divides once per row, fires
two field operations per surviving entry and for the RHS, and executes one
dot/sub/div back-substitution. A dropped column has no such work. -/
def affineScalars {A : Type u} (n rows : Nat) : Option (Equation A (n + 1)) → Nat
  | none => 0
  | some _ => rows * (2 * (n + 1) + 1) + (2 * n + 2)

/-- Execute the same affine solver, carrying its own two meters through the
actual first-nonzero decisions and through recursive storage states. -/
def solveBoth (w : Nat) (op : Ops A) : {n : Nat} → List (Equation A n) → Paid (Vector A n)
  | 0, _ => ⟨#v[], 0, 0⟩
  | n + 1, rows =>
    let p := pivotBoth w op rows
    let down := nextRows w op p.data rows
    let x := solveBoth w op down.1
    let lead := match p.data with
      | none => (op.zero, 0)
      | some q => backWords w op q x.data
    let answer := prependWords w op lead.1 x.data
    ⟨answer.1, p.memory + down.2 + x.memory + lead.2 + answer.2,
      p.scalar + x.scalar + affineScalars n rows.length p.data⟩

/-- Uniform scalar-operation allowance for one actual shrinking column. -/
def scalarStage (rows n : Nat) := rows * (2 * (n + 1) + 2) + 2 * (n + 1)

theorem scalarStage_mono (rows : Nat) {r s : Nat} (h : r ≤ s) :
    scalarStage rows r ≤ scalarStage rows s := by
  unfold scalarStage
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)

private theorem affine_le_stage {A : Type u} (n rows ct : Nat)
    (pick : Option (Equation A (n + 1))) (h : ct ≤ rows) :
    ct + affineScalars n rows pick ≤ scalarStage rows n := by
  cases pick
  · have x := Nat.mul_le_mul_left rows (show 1 ≤ 2 * (n + 1) + 2 by omega)
    rw [Nat.mul_one] at x
    simp only [affineScalars, scalarStage]
    omega
  · have x : rows * (2 * (n + 1) + 2) = rows * (2 * (n + 1) + 1) + rows := by
      rw [show 2 * (n + 1) + 2 = (2 * (n + 1) + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
    simp only [affineScalars, scalarStage]
    omega

/-- Matrix data and memory usage are exactly unchanged; the field-operation
count is polynomial in the native source dimension and numbers of rows. -/
theorem solveBoth_ok (w : Nat) (op : Ops A) {n : Nat} (rows : List (Equation A n)) :
    ((solveBoth w op rows).data, (solveBoth w op rows).memory) = solveWords w op rows ∧
    (solveBoth w op rows).scalar ≤ n * scalarStage rows.length n := by
  induction n with
  | zero => simp [solveBoth, solveWords]
  | succ n ih =>
    let p := pivotBoth w op rows
    let down := nextRows w op p.data rows
    let x := solveBoth w op down.1
    have hp := pivotBoth_ok w op rows
    have pd : p.data = (findPivot w op rows).1 := congrArg Prod.fst hp.1
    have pm : p.memory = (findPivot w op rows).2 := congrArg Prod.snd hp.1
    have sub := ih down.1
    have xd : x.data = (solveWords w op down.1).1 := congrArg Prod.fst sub.1
    have xm : x.memory = (solveWords w op down.1).2 := congrArg Prod.snd sub.1
    have len : down.1.length = rows.length := by
      simp [down, (nextRows_ok ..).1, nextReference]
    constructor
    · change ((prependWords w op
        (match p.data with | none => (op.zero, 0) | some q => backWords w op q x.data).1 x.data).1,
        p.memory + down.2 + x.memory +
        (match p.data with | none => (op.zero, 0) | some q => backWords w op q x.data).2 +
        (prependWords w op
          (match p.data with | none => (op.zero, 0) | some q => backWords w op q x.data).1
            x.data).2) = _
      rw [xd, xm, pm]
      simp only [down, pd, solveWords]; rfl
    · have pc : p.scalar ≤ rows.length := hp.2
      have lc := affine_le_stage n rows.length p.scalar p.data pc
      have small : x.scalar ≤ n * scalarStage rows.length n := by
        rw [←len]
        exact sub.2
      have up := scalarStage_mono rows.length (Nat.le_succ n)
      have step := Nat.mul_le_mul_left n up
      simp only [Nat.succ_eq_add_one] at up step
      change p.scalar + x.scalar + affineScalars n rows.length p.data ≤ _
      simp only [Nat.add_mul, Nat.one_mul]
      omega

end C200.Protected.ArrayCore
end
