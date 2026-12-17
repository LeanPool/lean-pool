/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module
public import LeanPool.ConservedThermalRegister.C200OuterScalarReadback
public import LeanPool.ConservedThermalRegister.C200OriginalWidth

/-! # Charge the outer decoder at the frozen native logarithmic block schedule -/
@[expose] public section
namespace C200.Protected.ArrayCore

/-- This is exactly the v33 geometry, `(log₂(D+1)+1)*M`. -/
def publicBlockWidth (M D : Nat) := ((D + 1).log2 + 1) * M

/-- Conservative explicitly metered outer work at the actual original-depth
arrangement. The source field setup is debited only once, using its own count. -/
theorem block_depth_runtime (M D w m setup : Nat) (op : Ops A)
    (nodes samples : Vector A (D / publicBlockWidth M D))
    (hw : w ≤ publicBlockWidth M D) (hm : m ≤ D / publicBlockWidth M D)
    (hsetup : setup ≤ binarySetupPrice w) :
    let n := D / publicBlockWidth M D
    let t := (n - m) / 2
    let run := outerBoth w op m t nodes samples
    run.data = outerReference op m t nodes samples ∧
      paidRuntime setup (binaryPrimitivePrice w) run ≤ originalDepthOuterCap M D := by
  intro n t run
  have raw := C200.CloudOriginalWidth.packed_address_count_le 1 1 M D w
    (by simpa [publicBlockWidth] using hw)
  have q : 2 ^ w ≤ (2 * (D + 1)) ^ M := by simpa only [Nat.one_mul] using raw
  have dim : n ≤ D := Nat.div_le_self ..
  have mD : m ≤ D := Nat.le_trans hm dim
  have zD : t ≤ D :=
    Nat.le_trans (Nat.div_le_self (n - m) 2) (Nat.le_trans (Nat.sub_le n m) dim)
  have a := fusedRuntime_ok w m t setup (binaryPrimitivePrice w) op nodes samples
  exact ⟨a.1, exact_runtime_original_depth M D w m t setup op nodes samples hsetup q mD zD dim⟩

end C200.Protected.ArrayCore
end
