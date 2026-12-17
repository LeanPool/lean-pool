/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.FiniteIntegralRelationAlgebras.Cert.SegmentReplay

/-! # Checkpoints for the orbit-column replay -/

@[expose] public section

namespace RACert.SegmentReplay

/-- Check two adjacent slices independently to bound the lifetime of their
permutation matrices. Each slice still checks order, minimality and orbit sizes. -/
noncomputable def decideCheckpoint {width size lo mid hi : ℕ} {columns : List ℕ}
    {perms : List (List ℕ × List ℕ)} {gens : List (ℕ × List ℕ)} {inv : List ℕ}
    {left right segment : List (ℕ × ℕ)} (group : checkBitGroup width perms gens inv = true)
    (groupSize : perms.length = size) (checkedColumns : cols width size perms = columns)
    (joined : left ++ right = segment)
    (prefixCheck : checkSegment width size lo mid columns left = true)
    (suffixCheck : checkSegment width size mid hi columns right = true) :
    Decidable (checkSegUsingColumns width size lo hi columns segment = true) :=
  isTrue (checkSegUsingColumns_of_checkSegment group groupSize checkedColumns
    (joined ▸ checkSegment_append prefixCheck suffixCheck))

end RACert.SegmentReplay
