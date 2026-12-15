/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactPreservationTransfer
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.RandomFillStatement

/-!
# Coordinatewise random filling on a compact alphabet

The formalization fills the positions outside the range of a selector with
an auxiliary sequence while preserving the prescribed selected word.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open MeasureTheory

/-- Retain the prescribed sequence on the range of the selector and use
the auxiliary sequence off that range. -/
noncomputable def compactRandomFill
    {X : Type*} (τ : ℕ → ℕ)
    (y z : ℕ → X) (k : ℕ) : X :=
  @dite _ (k ∈ Set.range τ) (Classical.propDecidable _)
    (fun hk => y (Classical.choose hk)) (fun _ => z k)

/-- At every selected coordinate, the compact random fill agrees with
the prescribed sequence. Strict monotonicity makes the witness in the
selector's range unique. -/
theorem compactRandomFill_selected
    {X : Type*} (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (y z : ℕ → X) :
    (fun n => compactRandomFill τ y z (τ n)) = y := by
  funext n
  classical
  have hmem : τ n ∈ Set.range τ := ⟨n, rfl⟩
  have hchoose : Classical.choose hmem = n := by
    apply hτ.injective
    exact Classical.choose_spec hmem
  unfold compactRandomFill
  rw [dite_eq_left hmem, hchoose]

/-- Coordinatewise quantization commutes with compact random filling.
The same range test chooses either the prescribed or auxiliary sequence
before and after applying the finite code. -/
theorem compactRandomFill_quantize
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} (q : CompactQuantization X P)
    (τ : ℕ → ℕ) (y z : ℕ → X) :
    quantizeSequence q (compactRandomFill τ y z) =
      randomFill τ (quantizeSequence q y) (quantizeSequence q z) := by
  funext k
  classical
  by_cases hk : k ∈ Set.range τ
  · simp [compactRandomFill, randomFill, quantizeSequence, hk]
  · simp [compactRandomFill, randomFill, quantizeSequence, hk]

/-- The compact random fill depends measurably on the auxiliary sequence:
each output coordinate is either constant or the corresponding input
coordinate. -/
theorem compactRandomFill_measurable
    {X : Type*} [MeasurableSpace X]
    (τ : ℕ → ℕ) (y : ℕ → X) :
    Measurable (fun z : ℕ → X => compactRandomFill τ y z) := by
  classical
  rw [measurable_pi_iff]
  intro k
  by_cases hk : k ∈ Set.range τ
  · simp [compactRandomFill, hk]
  · simpa [compactRandomFill, hk] using (measurable_pi_apply k)

end Agafonov.Kamae1973
