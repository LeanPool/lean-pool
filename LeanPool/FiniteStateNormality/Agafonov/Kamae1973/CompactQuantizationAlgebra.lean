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

A finite quantization acts coordinatewise on sequences and finite windows.
It commutes definitionally with taking selected subsequences and with
extracting finite windows. These identities are the algebraic bridge used
in the compact-metric reduction of Kamae (1973), Section 3.2.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open MeasureTheory

/-- Apply a finite continuity quantization to every coordinate of a sequence.
This is the symbolic coding used in the compact-metric reduction of
Kamae (1973), Section 3.2. -/
def quantizeSequence
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} (q : CompactQuantization X P)
    (ξ : ℕ → X) : ℕ → Fin q.size :=
  fun i => q.code (ξ i)

/-- Apply a finite continuity quantization to a finite word, coordinatewise.
This is the finite-window coding in Kamae (1973), Section 3.2. -/
def quantizeWindow
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} (q : CompactQuantization X P)
    {r : ℕ} (w : Fin r → X) : Fin r → Fin q.size :=
  fun i => q.code (w i)

/-- The coordinatewise code of a sequence is measurable. This is needed to
push product measures through finite quantizations in Kamae (1973),
Section 3.2. -/
theorem quantizeSequence_measurable
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} (q : CompactQuantization X P) :
    Measurable (quantizeSequence q) := by
  rw [measurable_pi_iff]
  intro i
  exact q.measurable_code.comp (measurable_pi_apply i)

/-- Coordinatewise quantization commutes with selecting a subsequence.
This is the algebraic identity used in the compact-metric reduction of
Kamae (1973), Section 3.2. -/
theorem quantizeSequence_selection
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} (q : CompactQuantization X P)
    (ξ : ℕ → X) (τ : ℕ → ℕ) :
    quantizeSequence q (fun n => ξ (τ n)) =
      fun n => (quantizeSequence q ξ) (τ n) := by
  rfl

/-- Quantizing a compact window is the same as taking the corresponding
window of the quantized sequence. This is the finite-coordinate identity
used in Kamae (1973), Section 3.2. -/
theorem quantizeWindow_compactWindow
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} (q : CompactQuantization X P)
    (ξ : ℕ → X) (i r : ℕ) :
    quantizeWindow q (compactWindow ξ i r) =
      (fun j : Fin r => (quantizeSequence q ξ) (i + j.val)) := by
  rfl

end Agafonov.Kamae1973
