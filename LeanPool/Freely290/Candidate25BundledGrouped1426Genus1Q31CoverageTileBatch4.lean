/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25BundledGrouped1426Genus1Q31MaskData

/-! # Candidate 25 bundled grouped 1426 genus 1 q31 coverage tile batch 4

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25BundledGrouped1426Genus1Q31KernelsCoverageTile32 :
    finiteBoolTile candidate25BundledGrouped1426Genus1Q31KernelsCoverageCheck 4 512 =
      true :=
  by decide +kernel
theorem candidate25BundledGrouped1426Genus1Q31KernelsCoverageTile33 :
    finiteBoolTile candidate25BundledGrouped1426Genus1Q31KernelsCoverageCheck 4 528 =
      true :=
  by decide +kernel

end Freely290
