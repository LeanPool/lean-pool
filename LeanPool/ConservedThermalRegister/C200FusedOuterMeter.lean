/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module
public import LeanPool.ConservedThermalRegister.C200OuterScalarMeter

/-! # End-to-end RS operation-count attachment with no duplicate native run -/
@[expose] public section
namespace C200.Protected.ArrayCore

/-- Reference count of actual field-zero tests. This is only used in the
readback proof; no decoder runs this in addition to the paid pivot scan. -/
def pivotReference (op : Ops A) : List (Equation A (n + 1)) → Option (Equation A (n + 1)) × Nat
  | [] => (none, 0)
  | r :: rs =>
    if op.nonzero r.coeff[0] then (some r, 1)
    else
      let q := pivotReference op rs
      (q.1, q.2 + 1)

theorem pivotScalars_exact (w : Nat) (op : Ops A) (rows : List (Equation A (n + 1))) :
    ((pivotBoth w op rows).data, (pivotBoth w op rows).scalar) = pivotReference op rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have b := (read_ok w r.coeff 0 op.zero).1
    have data : (pivotBoth w op rs).data = (pivotReference op rs).1 := congrArg Prod.fst ih
    have qty : (pivotBoth w op rs).scalar = (pivotReference op rs).2 := congrArg Prod.snd ih
    cases h : op.nonzero r.coeff[0] <;>
      simp [pivotBoth, pivotReference, b, h, data, qty]

/-- Formula for the existing native scalar meter, updated only along the
actual pivot branches and row lists. No assumed upper meter is fed in. -/
def scalarReference (op : Ops A) : {n : Nat} → List (Equation A n) → Nat
  | 0, _ => 0
  | n + 1, rows =>
    let p := pivotReference op rows
    let q := scalarReference op (nextReference op p.1 rows)
    p.2 + q + affineScalars n rows.length p.1

/-- The field-operation tally obtained in the fused execution is exactly
the native branching formula, even for inconsistent or rank-deficient inputs. -/
theorem solveScalars_exact (w : Nat) (op : Ops A) {n : Nat} (rows : List (Equation A n)) :
    (solveBoth w op rows).scalar = scalarReference op rows := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let step := pivotBoth w op rows
    let down := nextRows w op step.data rows
    have eq := pivotScalars_exact w op rows
    have pt : step.data = (pivotReference op rows).1 := congrArg Prod.fst eq
    have pc : step.scalar = (pivotReference op rows).2 := congrArg Prod.snd eq
    have dt : down.1 = nextReference op step.data rows := (nextRows_ok w op step.data rows).1
    have tail := ih down.1
    change step.scalar + (solveBoth w op down.1).scalar + affineScalars n rows.length step.data = _
    rw [tail, pc, dt, pt]
    rfl

/-- Native field operations in row assembly: b+t chained powers, two operations
per locator tap, one terminal RHS multiplication. On n rows b=k+t. -/
def matrixScalars (k t n : Nat) : Nat := n * (k + 4 * t + 1)

/-- At each monic reduction, only the high t coefficients get a multiply and
subtract; copied coefficients are billed by the independent memory meter. -/
def monicScalars (k t : Nat) : Nat := 2 * k * t

/-- Full dual-meter receiver: one matrix build, one pivot execution, one quotient.
The jointly paid result never re-runs a field solver merely to find its cost. -/
def outerBoth (w : Nat) (op : Ops A) (k t : Nat) (nodes samples : Vector A n) : Paid (Vector A k) :=
  let rows := makeAllWords w k t op nodes samples
  let a := solveBoth w op rows.1
  let e := assemble w t (fun j => read w a.data (j.natAdd (k + t)) op.zero)
  let v := assemble w (k + t) (fun i => read w a.data (i.castAdd t) op.zero)
  let ans := quotientWords w op e.1 k v.1
  ⟨ans.1, rows.2 + a.memory + e.2 + v.2 + ans.2 + 2 * rowWidth w n,
    matrixScalars k t n + a.scalar + monicScalars k t⟩

/-- Finite-field-operation polynomial before attaching the known per-word
binary field primitive price. -/
def scalarCap (k t n : Nat) : Nat :=
  matrixScalars k t n + ((k + t) + t) * scalarStage n ((k + t) + t) + monicScalars k t

theorem outerBoth_ok (w : Nat) (op : Ops A) (k t : Nat) (nodes samples : Vector A n) :
    ((outerBoth w op k t nodes samples).data, (outerBoth w op k t nodes samples).memory) =
      outerWords w op k t nodes samples ∧
    (outerBoth w op k t nodes samples).scalar ≤ scalarCap k t n := by
  let rows := makeAllWords w k t op nodes samples
  let a := solveBoth w op rows.1
  let e := assemble w t (fun j => read w a.data (j.natAdd (k + t)) op.zero)
  let v := assemble w (k + t) (fun i => read w a.data (i.castAdd t) op.zero)
  let ans := quotientWords w op e.1 k v.1
  have h := solveBoth_ok w op rows.1
  have data : a.data = (solveWords w op rows.1).1 := congrArg Prod.fst h.1
  have mem : a.memory = (solveWords w op rows.1).2 := congrArg Prod.snd h.1
  have len : rows.1.length = n := by simp [rows, (makeAllWords_ok ..).1]
  constructor
  · change (ans.1, rows.2 + a.memory + e.2 + v.2 + ans.2 + 2 * rowWidth w n) = _
    simp only [ans, e, v, data, mem, rows, outerWords]
  · have ca : a.scalar ≤ ((k + t) + t) * scalarStage n ((k + t) + t) := by rw [←len]; exact h.2
    unfold scalarCap
    change matrixScalars k t n + a.scalar + monicScalars k t ≤ _
    omega

/-- Attach one actual field setup price and the verified maximum price of a
binary field primitive to the recorded execution-specific scalar count. -/
def paidRuntime (setup primitive : Nat) (r : Paid A) : Nat :=
  r.memory + setup + r.scalar * primitive

/-- The attached resource has both the established exact decision and the
sum of two independently displayed polynomial bounds. The separate bit
implementation is supplied at the native instance, not assumed here. -/
theorem fusedRuntime_ok (w k t setup primitive : Nat) (op : Ops A) (nodes samples : Vector A n) :
    let r := outerBoth w op k t nodes samples
    r.data = outerReference op k t nodes samples ∧
    paidRuntime setup primitive r ≤ outerCap w k t n + setup + scalarCap k t n * primitive := by
  intro r
  have new := outerBoth_ok w op k t nodes samples
  have old := outerWords_ok w op k t nodes samples
  have dt := congrArg (fun p : Vector A k × Nat => p.1) new.1
  have data : r.data = (outerWords w op k t nodes samples).1 := dt
  have wt := congrArg (fun p : Vector A k × Nat => p.2) new.1
  have mem : r.memory = (outerWords w op k t nodes samples).2 := wt
  refine ⟨data.trans old.1, ?_⟩
  unfold paidRuntime
  rw [mem]
  have h := Nat.mul_le_mul_right primitive new.2
  change r.scalar * primitive ≤ _ at h
  have m := old.2
  omega

end C200.Protected.ArrayCore
end
