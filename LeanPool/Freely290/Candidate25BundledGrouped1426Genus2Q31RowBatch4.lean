/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25BundledGrouped1426Genus2Q31ChartData

/-! # Candidate 25 bundled grouped 1426 genus 2 q31 row batch 4

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25BundledGrouped1426Genus2Q31KernelsRow24 :
    ∀ b : Fin 31,
      candidate25BundledGrouped1426Genus2Q31KernelsTest (.inl (24, b)) = true :=
  by decide +kernel
theorem candidate25BundledGrouped1426Genus2Q31KernelsRow25 :
    ∀ b : Fin 31,
      candidate25BundledGrouped1426Genus2Q31KernelsTest (.inl (25, b)) = true :=
  by decide +kernel
theorem candidate25BundledGrouped1426Genus2Q31KernelsRow26 :
    ∀ b : Fin 31,
      candidate25BundledGrouped1426Genus2Q31KernelsTest (.inl (26, b)) = true :=
  by decide +kernel
theorem candidate25BundledGrouped1426Genus2Q31KernelsRow27 :
    ∀ b : Fin 31,
      candidate25BundledGrouped1426Genus2Q31KernelsTest (.inl (27, b)) = true :=
  by decide +kernel
theorem candidate25BundledGrouped1426Genus2Q31KernelsRow28 :
    ∀ b : Fin 31,
      candidate25BundledGrouped1426Genus2Q31KernelsTest (.inl (28, b)) = true :=
  by decide +kernel
theorem candidate25BundledGrouped1426Genus2Q31KernelsRow29 :
    ∀ b : Fin 31,
      candidate25BundledGrouped1426Genus2Q31KernelsTest (.inl (29, b)) = true :=
  by decide +kernel

end Freely290
