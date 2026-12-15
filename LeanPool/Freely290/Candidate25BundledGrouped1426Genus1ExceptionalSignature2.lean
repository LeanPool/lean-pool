/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25BundledGrouped1426Genus1ClassData
public import LeanPool.Freely290.GroupedCosetExceptionPairs

/-! # Candidate 25 bundled grouped 1426 genus 1 exceptional signature 2

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25BundledGrouped1426Genus1ExceptionalSignature2 :
    (candidate25BundledGrouped1426Genus1Q2Set 0).all
        (fun a ↦
          (candidate25BundledGrouped1426Genus1Q23Set 0).all fun b ↦
            (candidate25BundledGrouped1426Genus1Q31Set 1).all fun v ↦
              groupedCosetCommonCheck 105 a b v) =
      true :=
  by
  apply
      groupedJointSet_of_exception_masks 0x3fffffff
        [0x902041408250fffffc0000000, 0x10840822104897ffffc0000000,
          0x2208408041250fffffc0000000, 0x4410210080c897ffffc0000000,
          0x80408208241267ffffc0000000, 0x100211041021267ffffc0000000] <;>
    decide +kernel

end Freely290
