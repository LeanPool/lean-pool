/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25BundledGrouped1426Genus1Q23ChartData

/-! # Candidate 25 bundled grouped 1426 genus 1 q23 row batch 0

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25BundledGrouped1426Genus1Q23KernelsRow0 :
    ∀ b : Fin 23,
      candidate25BundledGrouped1426Genus1Q23KernelsTest (.inl (0, b)) = true :=
  by decide +kernel
theorem candidate25BundledGrouped1426Genus1Q23KernelsRow1 :
    ∀ b : Fin 23,
      candidate25BundledGrouped1426Genus1Q23KernelsTest (.inl (1, b)) = true :=
  by decide +kernel
theorem candidate25BundledGrouped1426Genus1Q23KernelsRow2 :
    ∀ b : Fin 23,
      candidate25BundledGrouped1426Genus1Q23KernelsTest (.inl (2, b)) = true :=
  by decide +kernel
theorem candidate25BundledGrouped1426Genus1Q23KernelsRow3 :
    ∀ b : Fin 23,
      candidate25BundledGrouped1426Genus1Q23KernelsTest (.inl (3, b)) = true :=
  by decide +kernel
theorem candidate25BundledGrouped1426Genus1Q23KernelsRow4 :
    ∀ b : Fin 23,
      candidate25BundledGrouped1426Genus1Q23KernelsTest (.inl (4, b)) = true :=
  by decide +kernel
theorem candidate25BundledGrouped1426Genus1Q23KernelsRow5 :
    ∀ b : Fin 23,
      candidate25BundledGrouped1426Genus1Q23KernelsTest (.inl (5, b)) = true :=
  by decide +kernel

end Freely290
