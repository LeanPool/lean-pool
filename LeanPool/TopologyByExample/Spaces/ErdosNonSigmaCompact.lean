/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.ErdosBoundaryStep
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Compact subsets of complete Erdős space have empty interior

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ENNReal

namespace TopologyByExample.CompleteErdos

/-- Inserting a reciprocal at a zero coordinate changes distance by exactly that reciprocal. -/
theorem dist_insertReciprocal (x : CompleteErdos) (i : ℕ) (hi : x.val i = 0) (n : ℕ) :
    dist (insertReciprocal x i hi n) x = 1 / ((n : ℝ) + 1) := by
  rw [Subtype.dist_eq, dist_eq_norm]
  simp [insertReciprocal, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2),
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]

/-- A compact metric set cannot contain an infinite uniformly separated sequence. -/
theorem no_compact_separated_sequence {X : Type*} [MetricSpace X] {K : Set X}
    (hK : IsCompact K) (u : ℕ → X) (hu : ∀ n, u n ∈ K) (ε : ℝ) (hε : 0 < ε)
    (hsep : ∀ n m, n ≠ m → ε ≤ dist (u n) (u m)) : False := by
  obtain ⟨z, _, φ, hφ, hz⟩ := hK.tendsto_subseq hu
  have hd : Tendsto (fun n ↦ dist (u (φ n)) (u (φ (n + 1)))) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_apply, dist_self] using
      hz.dist (hz.comp (tendsto_add_atTop_nat 1))
  have hle : ε ≤ 0 := ge_of_tendsto hd
    (.of_forall fun n ↦ hsep (φ n) (φ (n + 1)) (ne_of_lt (hφ (Nat.lt_succ_self n))))
  exact (not_le_of_gt hε) hle

/-- Every compact subset has empty interior. -/
theorem interior_eq_empty_of_isCompact {K : Set CompleteErdos} (hK : IsCompact K) :
    interior K = ∅ := by
  by_contra hne
  obtain ⟨x, hx, hxK⟩ := dense_finiteStages.exists_mem_open isOpen_interior
    (Set.ne_empty_iff_nonempty.mpr hne)
  obtain ⟨N, hN⟩ := mem_iUnion.mp hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hxK)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 1 / ((k : ℝ) + 1) < ε :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε).exists
  let u : ℕ → CompleteErdos := fun n ↦ insertReciprocal x (N + n)
    (hN (N + n) (Nat.le_add_right N n)) k
  have huK : ∀ n, u n ∈ K := by
    intro n
    apply interior_subset
    apply hball
    change dist (insertReciprocal x (N + n) _ k) x < ε
    rw [dist_insertReciprocal]
    exact hk
  have hsep : ∀ n m, n ≠ m → 1 / ((k : ℝ) + 1) ≤ dist (u n) (u m) := by
    intro n m hnm
    have h := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      ((u n).val - (u m).val) (N + n)
    have hn : (u n).val (N + n) = 1 / ((k : ℝ) + 1) := insertReciprocal_at _ _ _ _
    have hm : (u m).val (N + n) = 0 := by
      rw [insertReciprocal_away _ _ _ _ _ (by omega)]
      exact hN _ (by omega)
    simpa only [Subtype.dist_eq, dist_eq_norm, FunLike.coe_sub, Pi.sub_apply, hn, hm,
      sub_zero, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / ((k : ℝ) + 1))] using h
  exact no_compact_separated_sequence hK u huK (1 / ((k : ℝ) + 1))
    (by positivity) hsep

/-- Complete Erdős space is not σ-compact. -/
theorem not_sigmaCompactSpace : ¬SigmaCompactSpace CompleteErdos := by
  intro h
  let := h
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed
    (fun n ↦ (isCompact_compactCovering CompleteErdos n).isClosed)
    (iUnion_compactCovering CompleteErdos)
  rw [interior_eq_empty_of_isCompact (isCompact_compactCovering CompleteErdos n)] at hn
  exact Set.not_nonempty_empty hn

end TopologyByExample.CompleteErdos
