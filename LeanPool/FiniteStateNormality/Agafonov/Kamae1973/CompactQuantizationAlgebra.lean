/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactQuantizationLaw

/-!
# Algebra of finite quantizations

These identities commute coordinatewise quantization with selection and finite
windows. They connect the finite and compact formulations of Kamae's Theorem 4.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open MeasureTheory

/-- Apply a finite continuity quantization to every coordinate of a sequence. -/
def quantizeSequence
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} (q : CompactQuantization X P)
    (ξ : ℕ → X) : ℕ → Fin q.size :=
  fun i => q.code (ξ i)

/-- Apply a finite continuity quantization to a finite word, coordinatewise. -/
def quantizeWindow
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} (q : CompactQuantization X P)
    {r : ℕ} (w : Fin r → X) : Fin r → Fin q.size :=
  fun i => q.code (w i)

/-- The coordinatewise code of a sequence is measurable, so product measures
can be pushed through finite quantizations. -/
theorem quantizeSequence_measurable
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} (q : CompactQuantization X P) :
    Measurable (quantizeSequence q) := by
  rw [measurable_pi_iff]
  intro i
  exact q.measurable_code.comp (measurable_pi_apply i)

/-- Coordinatewise quantization commutes with selecting a subsequence. -/
theorem quantizeSequence_selection
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} (q : CompactQuantization X P)
    (ξ : ℕ → X) (τ : ℕ → ℕ) :
    quantizeSequence q (fun n => ξ (τ n)) =
      fun n => (quantizeSequence q ξ) (τ n) := by
  rfl

/-- Quantizing a compact window is the same as taking the corresponding
window of the quantized sequence. -/
theorem quantizeWindow_compactWindow
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} (q : CompactQuantization X P)
    (ξ : ℕ → X) (i r : ℕ) :
    quantizeWindow q (compactWindow ξ i r) =
      (fun j : Fin r => (quantizeSequence q ξ) (i + j.val)) := by
  rfl

end Agafonov.Kamae1973
