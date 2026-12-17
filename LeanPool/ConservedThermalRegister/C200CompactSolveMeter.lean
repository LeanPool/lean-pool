/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module
public import LeanPool.ConservedThermalRegister.C200CompactEliminationMeter

/-! # Exact entire Gaussian-elimination traversal with charged dense containers -/
@[expose] public section
namespace C200.Protected.ArrayCore

/-- Native row-elimination order including the first nonzero pivot and
zero-setting of the free coefficient when no pivot is found. -/
def solveReference (op : Ops A) : {n : Nat} → List (Equation A n) → Vector A n
  | 0, _ => #v[]
  | n + 1, rows =>
    let p := rows.find? (fun r => op.nonzero r.coeff[0])
    let x := solveReference op (nextReference op p rows)
    let c := match p with
      | none => op.zero
      | some v => op.div (op.sub v.rhs (dotReference op
        (Vector.ofFn fun i : Fin n => v.coeff[i.succ]) x)) v.coeff[0]
    Vector.ofFn (Fin.cases c fun i => x[i])

/-- Paid implementation, with explicit source reads and materialized
write at each smaller matrix, including both kinds of pivot outcome. -/
def solveWords (w : Nat) (op : Ops A) : {n : Nat} → List (Equation A n) → Vector A n × Nat
  | 0, _ => (#v[], 0)
  | _n + 1, rows =>
    let pivot := findPivot w op rows
    let down := nextRows w op pivot.1 rows
    let x := solveWords w op down.1
    let lead := match pivot.1 with
      | none => (op.zero, 0)
      | some p => backWords w op p x.1
    let ans := prependWords w op lead.1 x.1
    (ans.1, pivot.2 + down.2 + x.2 + lead.2 + ans.2)

/-- Per-pivot memory overhead, covering even a singular pivot or wrong word. -/
def stageCap (w n rows : Nat) : Nat :=
  pivotCap w n rows + sweepCap w n rows + backCap w n + copyCap w (n + 1) n

/-- Exact-length envelope before closing its sum by a single polynomial. -/
def solveCap (w rows : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => solveCap w rows n + stageCap w n rows

theorem solveWords_ok (w : Nat) (op : Ops A) {n : Nat} (rows : List (Equation A n)) :
    (solveWords w op rows).1 = solveReference op rows ∧
    (solveWords w op rows).2 ≤ solveCap w rows.length n := by
  induction n with
  | zero => simp [solveWords, solveReference, solveCap]
  | succ n ih =>
    let p := findPivot w op rows
    let r := nextRows w op p.1 rows
    let a := solveWords w op r.1
    let b := match p.1 with
      | none => (op.zero, 0)
      | some p => backWords w op p a.1
    have hp := findPivot_ok w op rows
    have hr := nextRows_ok w op p.1 rows
    have pl : r.1.length = rows.length := by simp [r, hr.1, nextReference]
    have ha := ih r.1
    have hb : b.2 ≤ backCap w n := by
      unfold b
      cases e : p.1 with
      | none => exact Nat.zero_le _
      | some v => exact (backWords_ok w op v a.1).2
    have pf := prependWords_ok w op b.1 a.1
    constructor
    · have readback : a.1 = solveReference op (nextReference op p.1 rows) := by
        unfold a
        rw [ha.1, hr.1]
      have bc : b.1 = match p.1 with
        | none => op.zero
        | some v => op.div (op.sub v.rhs (dotReference op (Vector.ofFn
            fun i : Fin n => v.coeff[i.succ]) a.1)) v.coeff[0] := by
        unfold b
        cases e : p.1 with
        | none => rfl
        | some v => exact (backWords_ok w op v a.1).1
      change (prependWords w op b.1 a.1).1 = _
      rw [pf.1, bc, readback]
      have identity : p.1 = rows.find? (fun r => op.nonzero r.coeff[0]) := hp.1
      rw [identity]
      rfl
    · have ap := hp.2
      have ar := hr.2
      have aw := pf.2
      have ac := ha.2
      rw [pl] at ac
      change p.2 + r.2 + a.2 + b.2 + (prependWords w op b.1 a.1).2 ≤ _
      change p.2 ≤ _ at ap
      change r.2 ≤ _ at ar
      change a.2 ≤ _ at ac
      simp only [solveCap, stageCap]
      omega

/-- Increasing the materialized bank length never reduces its read cap. -/
theorem capRead_mono (w : Nat) {n m : Nat} (le : n ≤ m) :
    readCap w n ≤ readCap w m := by
  unfold readCap
  exact Nat.mul_le_mul_right _ (by omega)

private theorem width_mono (w : Nat) {n m : Nat} (le : n ≤ m) :
    rowWidth w n ≤ rowWidth w m := by
  unfold rowWidth
  exact Nat.mul_le_mul_right _ (by omega)

/-- Copy overhead is monotone in source and destination widths. -/
theorem copy_mono (w : Nat) {n m j k : Nat} (nm : n ≤ m) (jk : j ≤ k) :
    copyCap w n j ≤ copyCap w m k := by
  have first := Nat.mul_le_mul nm (Nat.add_le_add_right (Nat.add_le_add_right (capRead_mono w jk)
    w) 2)
  have next := Nat.mul_le_mul_right (w + 2) nm
  have last := Nat.mul_le_mul nm (Nat.add_le_add_right nm 1)
  unfold copyCap
  omega

private theorem reduction_mono (w : Nat) {n m : Nat} (nm : n ≤ m) :
    rowReductionCap w n ≤ rowReductionCap w m := by
  have h := capRead_mono w (Nat.add_le_add_right nm 1)
  have h2 : 2 * readCap w (n + 1) ≤ 2 * readCap w (m + 1) := Nat.mul_le_mul_left _ h
  have first := Nat.mul_le_mul nm (Nat.add_le_add_right (Nat.add_le_add_right h2 w) 2)
  have next := Nat.mul_le_mul_right (w + 2) nm
  have last := Nat.mul_le_mul nm (Nat.add_le_add_right nm 1)
  dsimp only [rowReductionCap]
  omega

private theorem dot_mono (w : Nat) {n m : Nat} (nm : n ≤ m) :
    dotCap w n ≤ dotCap w m := by
  have h := capRead_mono w nm
  have h2 : 2 * readCap w n ≤ 2 * readCap w m := Nat.mul_le_mul_left _ h
  have first := Nat.mul_le_mul nm (Nat.add_le_add_right (Nat.add_le_add_right h2 w) 2)
  have next := Nat.mul_le_mul_right (w + 2) nm
  have last := Nat.mul_le_mul nm (Nat.add_le_add_right nm 1)
  have len := width_mono w nm
  unfold dotCap
  omega

/-- The explicit per-column polynomial is monotone in the allocated
column width, so a single fixed-size bound prices every shrinking row. -/
theorem stageCap_mono (w R : Nat) {n m : Nat} (nm : n ≤ m) :
    stageCap w n R ≤ stageCap w m R := by
  have step := Nat.add_le_add_right nm 1
  have h := capRead_mono w step
  have pl := width_mono w step
  have pc := Nat.mul_le_mul_left R (show readCap w (n + 1) + rowWidth w (n + 1) + 1 ≤
    readCap w (m + 1) + rowWidth w (m + 1) + 1 by omega)
  have red := reduction_mono w nm
  have lr := width_mono w nm
  have sc := Nat.mul_le_mul_left R (show rowReductionCap w n + rowWidth w n + 2 ≤
    rowReductionCap w m + rowWidth w m + 2 by omega)
  have dc := dot_mono w nm
  have bc := copy_mono w nm step
  have fc := copy_mono w step nm
  unfold stageCap pivotCap sweepCap backCap
  omega

theorem solveCap_poly (w rows n : Nat) : solveCap w rows n ≤ n * stageCap w n rows := by
  induction n with
  | zero => simp [solveCap]
  | succ n ih =>
    have h := stageCap_mono w rows (Nat.le_succ n)
    have j := Nat.mul_le_mul_left n h
    simp only [Nat.succ_eq_add_one] at h j
    simp only [solveCap, Nat.add_mul, Nat.one_mul]
    omega

/-- On all inputs, actual output and a polynomial in bit width, matrix rank
dimension and number of rows. This is additional memory/access work only. -/
theorem dense_memory_paid (w : Nat) (op : Ops A) {n : Nat} (rows : List (Equation A n)) :
    (solveWords w op rows).1 = solveReference op rows ∧
    (solveWords w op rows).2 ≤ n * stageCap w n rows.length :=
  ⟨(solveWords_ok w op rows).1, Nat.le_trans (solveWords_ok w op rows).2 (solveCap_poly w
    rows.length n)⟩

end C200.Protected.ArrayCore
end
