/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Fold.CompleteGate
public import LeanPool.C179Clock.C179Recovered.C179.ClassInterfaces

/-! # Short Clock

Support for the physical clock synchronization theorem. -/

@[expose] public section
namespace C179
open A62U5.Deck A62U5.Verify Matrix UpperHalfPlane Set Polynomial
open scoped MatrixGroups UpperHalfPlane
noncomputable section
theorem traces_on_twelve (f : ℕ → ℝ) (τ : ℝ)
    (trace : ∀ n, f (n + 3) - f n = τ * (f (n + 2) - f (n + 1))) :
    fourRowTrace (fun i => f i.val) τ := by
  intro r
  have e0 : ∀ i : Rows, (atRow i 0).val=starts i := by decide
  have e1 : ∀ i : Rows, (atRow i 1).val=starts i+1 := by decide
  have e2 : ∀ i : Rows, (atRow i 2).val=starts i+2 := by decide
  have e3 : ∀ i : Rows, (atRow i 3).val=starts i+3 := by decide
  simp only [e0,e1,e2,e3]
  exact trace (starts r)

end
end C179
