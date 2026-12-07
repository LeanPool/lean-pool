/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactContinuityRefinement

/-!
# Compact Quantization Family
-/

@[expose] public section

namespace Agafonov.Kamae1973

open MeasureTheory

/-- A nested family of finite continuity quantizations with nondegenerate
letter laws and an explicit vanishing mesh schedule, as in the compact-metric
partition construction in the proof of Kamae (1973), Theorem 4. -/
structure CompactPartitionFamily
    (X : Type*) [MetricSpace X] [MeasurableSpace X]
    (P : Measure X) where
  /-- Quantization at a given stage of the nested partition family. -/
  stage : ℕ → CompactQuantization X P
  nested :
    ∀ m : ℕ, QuantizationRefines (stage (m + 1)) (stage m)
  two_positive : ∀ m : ℕ, NontrivialQuantization (stage m)
  fine :
    ∀ m : ℕ,
      QuantizationMeshLt (stage m) (1 / ((m + 1 : ℕ) : ℝ))

/-- One refinement step of the nested continuity partitions: a fresh
nontrivial quantization of mesh below `1/(m+2)` is refined jointly with the
current stage, keeping the fresh mesh bound and nontriviality. Proof of
Kamae (1973), Theorem 4, compact-metric construction. -/
private theorem exists_next_compact_quantization
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (hP : ¬ IsDiracMeasure P) (m : ℕ) (q : CompactQuantization X P) :
    ∃ v : CompactQuantization X P,
      QuantizationRefines v q ∧
      NontrivialQuantization v ∧
      QuantizationMeshLt v (1 / ((m + 2 : ℕ) : ℝ)) := by
  have hpos : (0 : ℝ) < 1 / ((m + 2 : ℕ) : ℝ) := by
    have h : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < m + 2)
    exact one_div_pos.mpr h
  obtain ⟨fresh, hfreshMesh, hfreshNontrivial⟩ :=
    exists_fine_continuity_quantization P hP (1 / ((m + 2 : ℕ) : ℝ)) hpos
  obtain ⟨v, _hvFresh, hvq, hvMesh, hvNontrivial⟩ :=
    exists_common_continuity_refinement fresh q
  exact ⟨v, hvq, hvNontrivial hfreshNontrivial, hvMesh _ hfreshMesh⟩

/-- Every non-Dirac Borel probability on a compact metric alphabet admits
nested finite continuity partitions of arbitrarily small mesh, each retaining
two positive-mass cells. This is the continuity-partition construction used
in the proof of Kamae (1973), Theorem 4. -/
theorem exists_compactPartitionFamily
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (hP : ¬ IsDiracMeasure P) :
    Nonempty (CompactPartitionFamily X P) := by
  classical
  obtain ⟨initial, hinitialMesh, hinitialNontrivial⟩ :=
    exists_fine_continuity_quantization P hP (1 : ℝ) zero_lt_one
  let step : ℕ → CompactQuantization X P → CompactQuantization X P :=
    fun m q =>
      Classical.choose (exists_next_compact_quantization P hP m q)
  let stage : ℕ → CompactQuantization X P :=
    Nat.rec initial step
  have stage_succ (m : ℕ) :
      stage (m + 1) = step m (stage m) := rfl
  have step_spec (m : ℕ) :
      QuantizationRefines (step m (stage m)) (stage m) ∧
      NontrivialQuantization (step m (stage m)) ∧
      QuantizationMeshLt (step m (stage m))
        (1 / ((m + 2 : ℕ) : ℝ)) := by
    simpa [step] using
      (Classical.choose_spec
        (exists_next_compact_quantization P hP m (stage m)))
  refine ⟨⟨stage, ?_, ?_, ?_⟩⟩
  · intro m
    rw [stage_succ]
    exact (step_spec m).1
  · intro m
    cases m with
    | zero =>
        change NontrivialQuantization initial
        exact hinitialNontrivial
    | succ n =>
        rw [stage_succ]
        exact (step_spec n).2.1
  · intro m
    cases m with
    | zero =>
        change QuantizationMeshLt initial (1 / (((0 : ℕ) + 1 : ℕ) : ℝ))
        simpa using hinitialMesh
    | succ n =>
        rw [stage_succ]
        exact (step_spec n).2.2

end Agafonov.Kamae1973
