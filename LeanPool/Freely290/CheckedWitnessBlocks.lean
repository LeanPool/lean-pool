/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

/- Added for the Lean Pool port of Freely290 v1.0.0. -/

module

/-! A certificate interface for finite initial witnesses and an infinite tail. -/

@[expose] public section

namespace Freely290

universe codeLevel witnessLevel

/-- Finite witness blocks checked independently of the action of the tail checker.

The arithmetic checks are parameters. Generated structure projections can therefore be
elaborated before specializing to a particular finite search. -/
structure CheckedWitnessBlocks (Code : Type codeLevel) (Witness : Type witnessLevel)
    (validCode : Code → Prop)
    (checkTail : Code → Bool) (blockCount : Code → Nat)
    (checkBlock : Code → Nat → Witness → Bool) where
  /-- The code specifying the form and the finite check ranges. -/
  code : Code
  valid : validCode code
  tail_checked : checkTail code = true
  /-- The witnesses supplied for each finite block. -/
  witnesses : Fin (blockCount code) → Witness
  checked : ∀ block : Fin (blockCount code), checkBlock code block.val (witnesses block) = true

/-- A dependent vector of witnesses checked together by a finite computation. -/
structure CheckedWitnessVector (Code : Type codeLevel) (Witness : Type witnessLevel)
    (validCode : Code → Prop) (count : Code → Nat)
    (check : (code : Code) → (Fin (count code) → Witness) → Bool) where
  /-- The code specifying the form and the finite check ranges. -/
  code : Code
  valid : validCode code
  /-- A witness for each required finite test value. -/
  witnesses : Fin (count code) → Witness
  checked : check code witnesses = true

/-- A dependent vector of finite witnesses with a separate infinite-tail check. -/
structure CheckedTailWitnessVector (Code : Type codeLevel) (Witness : Type witnessLevel)
    (validCode : Code → Prop) (checkTail : Code → Bool) (count : Code → Nat)
    (check : (code : Code) → (Fin (count code) → Witness) → Bool) where
  /-- The code specifying the form and the finite check ranges. -/
  code : Code
  valid : validCode code
  tail_checked : checkTail code = true
  /-- A witness for each required finite test value. -/
  witnesses : Fin (count code) → Witness
  checked : check code witnesses = true

end Freely290
