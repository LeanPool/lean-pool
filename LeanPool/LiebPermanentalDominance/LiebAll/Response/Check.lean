/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Response.Grid

/-! # Verification of the shift and retention intervals -/

public section

namespace Lieb.Response
namespace Bound

set_option Elab.async false

private def batch (k : ℕ) := (List.range 32).all fun i =>
  (first (32*k+i)).check && (second (32*k+i)).check

private theorem verified (k : Fin 16) : batch k = true := by
  fin_cases k <;> decide +kernel

theorem checked (i : ℕ) (hi : i < 512) : (first i).check = true ∧ (second i).check = true := by
  have h := List.all_eq_true.mp (show (List.range 32).all (fun j =>
      (first (32*(i/32)+j)).check && (second (32*(i/32)+j)).check) = true from
        verified ⟨i/32, by omega⟩) (i%32) (List.mem_range.mpr (by omega))
  rw [Nat.div_add_mod, Bool.and_eq_true_iff] at h
  exact h

end Bound

end Lieb.Response
