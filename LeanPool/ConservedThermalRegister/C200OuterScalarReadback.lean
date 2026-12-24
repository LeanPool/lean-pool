/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module
public import LeanPool.ConservedThermalRegister.C200OuterDepthBound

/-! # Keep the exact old scalar debit when charging the new contiguous memory -/
@[expose] public section
namespace C200.Protected.ArrayCore

/-- Pure readback of the pre-existing scalar schedule, using the reference
matrix shape and the actual recursively selected affine pivot. The executable
decoder does not run this auxiliary function. -/
def outerScalarReference (op : Ops A) (k t : Nat) (nodes samples : Vector A n) : Nat :=
  let rows := List.ofFn fun i : Fin n => makeReference op (k + t) t nodes[i] samples[i]
  matrixScalars k t n + scalarReference op rows + monicScalars k t

/-- One exact operation-count equality across all three outer phases.
The matrix and quotient debit are the native lengths; the middle debit is the
qualified branch-dependent count, not a new assumed bound. -/
theorem outerScalars_exact (w : Nat) (op : Ops A) (k t : Nat) (nodes samples : Vector A n) :
    (outerBoth w op k t nodes samples).scalar = outerScalarReference op k t nodes samples := by
  let rows := makeAllWords w k t op nodes samples
  have r : rows.1 = List.ofFn (fun i : Fin n => makeReference op (k + t) t nodes[i] samples[i]) :=
    (makeAllWords_ok w k t op nodes samples).1
  change matrixScalars k t n + (solveBoth w op rows.1).scalar + monicScalars k t = _
  rw [solveScalars_exact, r]
  rfl

/-- An exact price identity when the real setup run reports its cost. Adding
the new measured array traffic neither recounts nor substitutes for the old
field setup or scalar debit. -/
theorem exact_runtime_split (w k t actualSetup : Nat) (op : Ops A) (nodes samples : Vector A n) :
    let r := outerBoth w op k t nodes samples
    paidRuntime actualSetup (binaryPrimitivePrice w) r =
      (actualSetup + outerScalarReference op k t nodes samples * binaryPrimitivePrice w) +
        r.memory := by
  dsimp only [paidRuntime]
  rw [outerScalars_exact]
  omega

/-- With the independently proved setup budget, replacing the bound by the
measured charge still gives the same original-depth polynomial. -/
theorem exact_runtime_original_depth (M D w k t actualSetup : Nat) (op : Ops A)
    {n : Nat} (nodes samples : Vector A n) (hsetup : actualSetup ≤ binarySetupPrice w)
    (hq : 2 ^ w ≤ (2 * (D + 1)) ^ M) (hk : k ≤ D) (ht : t ≤ D) (hn : n ≤ D) :
    paidRuntime actualSetup (binaryPrimitivePrice w) (outerBoth w op k t nodes samples) ≤
      originalDepthOuterCap M D := by
  have same := (binaryPaid_original_depth M D w k t op nodes samples hq hk ht hn).2
  apply Nat.le_trans _ same
  simp only [paidRuntime, binaryPaid]
  omega

end C200.Protected.ArrayCore
end
