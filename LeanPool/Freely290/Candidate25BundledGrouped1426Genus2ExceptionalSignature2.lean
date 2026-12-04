/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25BundledGrouped1426Genus2ClassData
public import LeanPool.Freely290.GroupedCosetExceptionPairs

/-! # Candidate 25 bundled grouped 1426 genus 2 exceptional signature 2

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25BundledGrouped1426Genus2ExceptionalSignature2 :
    (candidate25BundledGrouped1426Genus2Q2Set 0).all
        (fun a ↦
          (candidate25BundledGrouped1426Genus2Q23Set 0).all fun b ↦
            (candidate25BundledGrouped1426Genus2Q31Set 1).all fun v ↦
              groupedCosetCommonCheck 63 a b v) =
      true :=
  by
  apply
      groupedJointSet_of_exception_masks 0xffffff
        [0x354bffffff000000, 0x4ab5ffffff000000] <;>
    decide +kernel

end Freely290
