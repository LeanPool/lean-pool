/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.FinitePathRegularity.MovingVariation

/-! # First Variation -/

@[expose] public section

namespace Hilbert16.FinitePathRegularity

/-- An arbitrary finite source path is the identity at zero parameter and has first
field equal to the negative sum of the individual conjugate fields.

Source: §3.3, lines 330–348. Induct by appending the last step. The induction
hypothesis makes the moving input at zero equal to the original input. The preceding
chain rule subtracts the new field from its velocity. List sum and fold append
identities give exactly the displayed sum. The empty path has zero velocity.
-/
theorem finite_path_first_variation {ι : Type*} (m : ℕ) (c : List (ι × ℝ))
    (B : ι → OpenPartialHomeomorph ℝ ℝ) (x : ℝ)
    (hB : ∀ s ∈ c, x ∈ (B s.1).source ∧ 0 < B s.1 x ∧
      DifferentiableAt ℝ (B s.1) x ∧ deriv (B s.1) x ≠ 0) :
    let run := fun η ↦ c.foldl (fun y s ↦
      (B s.1).symm ((ExactPowerFlows.word m (-s.2) η).eval (B s.1 y))) x
    run 0 = x ∧ HasDerivAt run
      (-((c.map (fun s ↦ s.2 * Real.rpow (B s.1 x) (-(m : ℝ)) /
        deriv (B s.1) x)).sum)) 0 := by
  induction c using List.reverseRecOn with
  | nil => simpa using hasDerivAt_const (0 : ℝ) x
  | append_singleton c s ih =>
    have hc := ih (fun t ht ↦ hB t (List.mem_append_left _ ht))
    have hs := hB s (by simp)
    dsimp only at hc ⊢
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, add_zero]
    refine ⟨?_, ?_⟩
    · rw [hc.1, ExactPowerFlows.word_zero m (-s.2) (B s.1 x) hs.2.1]
      exact (B s.1).left_inv hs.1
    · have hd := conjugate_moving_first_variation m s.2 (B s.1)
        (fun η ↦ c.foldl (fun y t ↦
          (B t.1).symm ((ExactPowerFlows.word m (-t.2) η).eval (B t.1 y))) x)
        _ (by simpa only [hc.1] using hs.1) (by simpa only [hc.1] using hs.2.1)
        (by simpa only [hc.1] using hs.2.2.1)
        (by simpa only [hc.1] using hs.2.2.2) hc.2
      simpa only [hc.1, neg_add_rev, sub_eq_add_neg, add_comm] using hd

end Hilbert16.FinitePathRegularity
