/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25BundledGrouped1426Genus2Q31ChartData

/-! # Candidate 25 bundled grouped 1426 genus 2 q31 row batch 2

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25BundledGrouped1426Genus2Q31KernelsRow12 :
    ∀ b : Fin 31,
      candidate25BundledGrouped1426Genus2Q31KernelsTest (.inl (12, b)) = true :=
  by decide +kernel
theorem candidate25BundledGrouped1426Genus2Q31KernelsRow13 :
    ∀ b : Fin 31,
      candidate25BundledGrouped1426Genus2Q31KernelsTest (.inl (13, b)) = true :=
  by decide +kernel
theorem candidate25BundledGrouped1426Genus2Q31KernelsRow14 :
    ∀ b : Fin 31,
      candidate25BundledGrouped1426Genus2Q31KernelsTest (.inl (14, b)) = true :=
  by decide +kernel
theorem candidate25BundledGrouped1426Genus2Q31KernelsRow15 :
    ∀ b : Fin 31,
      candidate25BundledGrouped1426Genus2Q31KernelsTest (.inl (15, b)) = true :=
  by decide +kernel
theorem candidate25BundledGrouped1426Genus2Q31KernelsRow16 :
    ∀ b : Fin 31,
      candidate25BundledGrouped1426Genus2Q31KernelsTest (.inl (16, b)) = true :=
  by decide +kernel
theorem candidate25BundledGrouped1426Genus2Q31KernelsRow17 :
    ∀ b : Fin 31,
      candidate25BundledGrouped1426Genus2Q31KernelsTest (.inl (17, b)) = true :=
  by decide +kernel

end Freely290
