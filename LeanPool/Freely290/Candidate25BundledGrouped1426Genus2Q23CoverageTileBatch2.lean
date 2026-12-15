/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25BundledGrouped1426Genus2Q23MaskData

/-! # Candidate 25 bundled grouped 1426 genus 2 q23 coverage tile batch 2

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25BundledGrouped1426Genus2Q23KernelsCoverageTile16 :
    finiteBoolTile candidate25BundledGrouped1426Genus2Q23KernelsCoverageCheck 4 256 =
      true :=
  by decide +kernel
theorem candidate25BundledGrouped1426Genus2Q23KernelsCoverageTile17 :
    finiteBoolTile candidate25BundledGrouped1426Genus2Q23KernelsCoverageCheck 4 272 =
      true :=
  by decide +kernel
theorem candidate25BundledGrouped1426Genus2Q23KernelsCoverageTile18 :
    finiteBoolTile candidate25BundledGrouped1426Genus2Q23KernelsCoverageCheck 4 288 =
      true :=
  by decide +kernel

end Freely290
