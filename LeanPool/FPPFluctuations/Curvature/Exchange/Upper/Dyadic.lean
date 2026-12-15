/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Channel
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.ApiRadii
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Integer layer offsets of the marked radius and the dyadic hole. -/

public section

namespace FPPCurvature

/-- At sufficiently large marked radii, half the radius and the hole offset are integral layer
counts. The hole offset is itself a power of two. -/
theorem upper_mark_dyadic_offsets (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000)
    (j : ℕ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ r ∈ markRadii h₀ k, ∃ s q : ℕ,
      (r : ℝ) = 2 * s * (k ^ 19 : ℕ) ∧
      (2 : ℝ)⁻¹ ^ j * r = (2 : ℝ) ^ q * (k ^ 19 : ℕ) := by
  obtain ⟨k₁, hdiv⟩ := pow_dvd_of_mem_markRadii h₀ hh₀ hh₀' (j + 1)
  refine ⟨max 2 k₁, ?_⟩
  intro k hk r hr
  obtain ⟨m, _, hm, _, _⟩ := (mem_markRadii_iff h₀ k r).mp hr
  have hmR : (r : ℝ) = (2 : ℝ) ^ m * (k ^ 19 : ℕ) := by exact_mod_cast hm
  have hD := hdiv k ((le_max_right ..).trans hk) r hr 1 (Or.inl rfl) (2 ^ m) (by
    rw [one_mul, hmR]
    push_cast
    rfl)
  have hjm : j + 1 ≤ m := by
    have hh := Nat.le_of_dvd (by positivity : 0 < 2 ^ m) hD
    exact (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp hh
  refine ⟨2 ^ (m - 1), m - j, ?_, ?_⟩
  · have hm' : m = (m - 1) + 1 := by omega
    rw [hmR]
    conv_lhs => rw [hm', pow_succ]
    push_cast
    ring
  · have hm' : m = (m - j) + j := by omega
    rw [hmR]
    conv_lhs => rw [hm', pow_add]
    rw [inv_pow]
    field_simp

end FPPCurvature
