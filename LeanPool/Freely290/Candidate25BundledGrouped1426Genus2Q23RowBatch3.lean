/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25BundledGrouped1426Genus2Q23ChartData

/-! # Candidate 25 bundled grouped 1426 genus 2 q23 row batch 3

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25BundledGrouped1426Genus2Q23KernelsRow18 :
    ∀ b : Fin 23,
      candidate25BundledGrouped1426Genus2Q23KernelsTest (.inl (18, b)) = true :=
  by decide +kernel
theorem candidate25BundledGrouped1426Genus2Q23KernelsRow19 :
    ∀ b : Fin 23,
      candidate25BundledGrouped1426Genus2Q23KernelsTest (.inl (19, b)) = true :=
  by decide +kernel
theorem candidate25BundledGrouped1426Genus2Q23KernelsRow20 :
    ∀ b : Fin 23,
      candidate25BundledGrouped1426Genus2Q23KernelsTest (.inl (20, b)) = true :=
  by decide +kernel
theorem candidate25BundledGrouped1426Genus2Q23KernelsRow21 :
    ∀ b : Fin 23,
      candidate25BundledGrouped1426Genus2Q23KernelsTest (.inl (21, b)) = true :=
  by decide +kernel
theorem candidate25BundledGrouped1426Genus2Q23KernelsRow22 :
    ∀ b : Fin 23,
      candidate25BundledGrouped1426Genus2Q23KernelsTest (.inl (22, b)) = true :=
  by decide +kernel

end Freely290
