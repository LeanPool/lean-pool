/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.CompleteErdosSpace

/-!
# A clopen obstruction in the complete Erdős-type space

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Filter Topology TopologicalSpace
open scoped lp
namespace TopologyByExample.CompleteErdosSpace
open ErdosSpace (initialSum partial_succ partial_apply single inclusion_single)

/-- A clopen neighbourhood of zero cannot lie in the unit ball. -/
theorem not_clopen_small {U : Set CompleteErdosSpace} (hU : IsClopen U) (h0 : 0 ∈ U)
    (hb : ∀ x ∈ U, ‖inclusion x‖ < 1) : False := by
  classical
  let State (n : ℕ) := {x : U // ∀ k, n ≤ k → x.val.val k = 0}
  let pick (n : ℕ) (x : State n) := Nat.find
    (exists_dyadic_append hU.isOpen x.val.property n (x.property n le_rfl))
  let next (n : ℕ) (x : State n) : State (n + 1) :=
    ⟨⟨append x.val.val n (pick n x) (x.property n le_rfl), Nat.find_spec
      (exists_dyadic_append hU.isOpen x.val.property n (x.property n le_rfl))⟩, by
      intro k hk
      have hkn : k ≠ n := by omega
      change x.val.val.val k +
        Pi.single (M := fun _ : ℕ ↦ ℝ) n ((1 / 2 : ℝ) ^ pick n x) k = 0
      simp [hkn, x.property k (by omega)]⟩
  let u : (n : ℕ) → State n := Nat.rec ⟨⟨0, h0⟩, fun _ _ ↦ rfl⟩ next
  let m : ℕ → ℕ := fun n ↦ pick n (u n)
  let q : ℕ → ℚ := fun n ↦ (1 / 2 : ℚ) ^ m n
  have hu : ∀ n, inclusion (u n).val.val = initialSum q n := by
    intro n
    induction n with
    | zero => simp [u]
    | succ n ih =>
      change inclusion (append (u n).val.val n (m n) ((u n).property n le_rfl)) =
        initialSum q (n + 1)
      rw [inclusion_append, ih, partial_succ]
  have hm : ∀ n, m n ≠ 0 := by
    intro n hn
    have hc : ErdosSpace.inclusion (initialSum q (n + 1)) n = 1 := by
      simp [partial_apply, q, hn]
    have hlt : ‖initialSum q (n + 1)‖ < 1 := by
      rw [← hu (n + 1)]
      exact hb _ (u (n + 1)).val.property
    have he : ‖ErdosSpace.inclusion (initialSum q (n + 1))‖ = ‖initialSum q (n + 1)‖ := by
      simpa only [dist_zero_right, ErdosSpace.inclusion_zero] using
        ErdosSpace.isometry_inclusion.dist_eq (initialSum q (n + 1)) 0
    have hnorm : 1 ≤ ‖initialSum q (n + 1)‖ := by
      rw [← he]
      have h := lp.norm_apply_le_norm (p := 2) (by norm_num)
        (ErdosSpace.inclusion (initialSum q (n + 1))) n
      rw [hc, norm_one] at h
      exact h
    exact (not_lt_of_ge hnorm) hlt
  have hout : ∀ n, initialSum q n + single n (2 * q n) ∈ inclusion '' Uᶜ := by
    intro n
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hm n)
    have hp : (1 / 2 : ℚ) ^ k = 2 * q n := by
      dsimp [q]
      rw [hk, pow_succ]
      ring
    have hf := Nat.find_min
      (exists_dyadic_append hU.isOpen (u n).val.property n ((u n).property n le_rfl))
      (show k < pick n (u n) by change k < m n; omega)
    refine ⟨append (u n).val.val n k ((u n).property n le_rfl), hf, ?_⟩
    rw [inclusion_append, hu, hp]
  obtain ⟨x, _, hlim⟩ := ErdosSpace.exists_limit_of_bounded_partial q 1
    (fun n ↦ (hu n ▸ hb (u n).val.val (u n).val.property).le)
  have hx : x ∈ inclusion '' U :=
    (isometry_inclusion.isClosedEmbedding.isClosedMap U hU.isClosed).mem_of_tendsto hlim
      (Eventually.of_forall fun n ↦ ⟨(u n).val.val, (u n).val.property, hu n⟩)
  have hshift : Tendsto (fun n ↦ initialSum q (n + 1)) atTop (𝓝 x) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hterm : Tendsto (fun n ↦ single n (q n)) atTop (𝓝 0) := by
    simpa only [partial_succ, add_sub_cancel_left, sub_self] using hshift.sub hlim
  have hlim' : Tendsto (fun n ↦ initialSum q n + single n (2 * q n)) atTop (𝓝 x) := by
    have he : ∀ n, initialSum q n + single n (2 * q n) =
        initialSum q (n + 1) + single n (q n) := by
      intro n
      rw [two_mul, ErdosSpace.single_add, partial_succ, add_assoc]
    simpa only [he, add_zero] using hshift.add hterm
  have hx' : x ∈ inclusion '' Uᶜ :=
    (isometry_inclusion.isClosedEmbedding.isClosedMap Uᶜ hU.compl.isClosed).mem_of_tendsto
      hlim' (Eventually.of_forall hout)
  obtain ⟨y, hy, hye⟩ := hx
  obtain ⟨z, hz, hze⟩ := hx'
  exact hz (isometry_inclusion.injective (hye.trans hze.symm) ▸ hy)

/-- The complete Erdős-type space is not zero-dimensional. -/
theorem not_zeroDimensionalSpace : ¬ZeroDimensionalSpace CompleteErdosSpace := by
  intro h
  obtain ⟨U, hU, h0, hsub⟩ := exists_isClopen_mem_of_isOpen Metric.isOpen_ball
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1) :
      (0 : CompleteErdosSpace) ∈ Metric.ball 0 1)
  apply not_clopen_small hU h0
  intro x hx
  have hd := hsub hx
  change dist x 0 < 1 at hd
  simpa only [← isometry_inclusion.dist_eq x 0, inclusion_zero, dist_zero_right] using hd

end TopologyByExample.CompleteErdosSpace
