/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Growth.Orbit

/-! # A canonical invariant filtration with bounded action on successive quotients -/

@[expose] public section

open Set Filter Topology Metric
namespace LiYau
noncomputable section
namespace Growth
variable {X E : Type*} [MetricSpace X] [Group X] [IsIsometricSMul X X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable (A : X →* (E →L[ℝ] E))

/-- The increasing flag obtained by repeatedly adjoining bounded quotient orbits. -/
def flag : ℕ → Submodule ℝ E
  | 0 => ⊥
  | n+1 => step A (flag n)

section
omit [MetricSpace X] [IsIsometricSMul X X] [FiniteDimensional ℝ E]

theorem flag_stable (n : ℕ) : Stable A (flag A n) := by
  cases n with
  | zero =>
    intro x v h
    simp [flag] at h
    simp [flag,h]
  | succ n => exact step_stable _ _

theorem flag_mono : Monotone (flag A) :=
  monotone_nat_of_le_succ (fun n => step_le A _ (flag_stable A n))

theorem flag_bound (n : ℕ) {v : E} (h : v ∈ flag A (n + 1)) :
    ∃ C : ℝ, ∀ x : X, ‖(flag A n).mkQ (A x v)‖ ≤ C := h

end

theorem flag_top {C d : ℝ} (hd : 0 ≤ d)
    (b : ∀ x : X, ‖A x‖ ≤ C * (1 + dist x 1)^d) :
    flag A (Module.finrank ℝ E) = ⊤ := by
  by_contra n
  have s (m : ℕ) (l : m ≤ Module.finrank ℝ E) :
      m ≤ Module.finrank ℝ (flag A m) := by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have k := Nat.le_of_succ_le l
      have j : flag A m ≠ ⊤ := fun e => n (top_unique (e ▸ flag_mono A k))
      have a : flag A m < flag A (m+1) := step_lt _ _ (flag_stable A m) j hd b
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih k) (Submodule.finrank_lt_finrank_of_lt a))
  exact n (Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (s _ le_rfl)))

end Growth
end
end LiYau
