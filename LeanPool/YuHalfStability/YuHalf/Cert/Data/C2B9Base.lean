/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Cert.Check2Eval

@[expose] public section

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

/-- Parameters for correlation band B9 in Check 2. -/
def bandC2B9 : BandSpec :=
  { name := "B9"
    dLo  := ⟨320, 10000⟩
    dHi  := ⟨370, 10000⟩
    al   := ⟨68, 100⟩
    mu   := ⟨9432, 10000⟩
    lam  := ⟨990, 1000⟩ }

/-- Check 2 leaf evaluator for region 2 of band B9. -/
abbrev region2B9Leaf := checkReg2Leaf bandC2B9.al.toB bandC2B9.mu.toB bandC2B9.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2B9.al.toB (B.sub B.one bandC2B9.al.toB)))))
/-- Check 2 leaf evaluator for region 3a of band B9. -/
abbrev region3AB9Leaf := checkReg3aSmoothLeaf bandC2B9.al.toB bandC2B9.mu.toB bandC2B9.lam.toB
/-- Check 2 leaf evaluator for region 3c of band B9. -/
abbrev region3CB9Leaf := checkReg3cLeaf bandC2B9.al.toB bandC2B9.mu.toB bandC2B9.lam.toB
/-- Check 2 leaf evaluator for region 4a of band B9. -/
abbrev region4AB9Leaf := checkReg4aLeaf bandC2B9.al.toB bandC2B9.mu.toB
/-- Check 2 leaf evaluator for region 4b of band B9. -/
abbrev region4BB9Leaf := checkReg4bLeaf bandC2B9.al.toB bandC2B9.mu.toB bandC2B9.lam.toB

end YuHalf.Cert.Data
