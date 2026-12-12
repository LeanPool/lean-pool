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

/-- Parameters for correlation band B10 in Check 2. -/
def bandC2B10 : BandSpec :=
  { name := "B10"
    dLo  := ⟨370, 10000⟩
    dHi  := ⟨420, 10000⟩
    al   := ⟨68, 100⟩
    mu   := ⟨9528, 10000⟩
    lam  := ⟨975, 1000⟩ }

/-- Check 2 leaf evaluator for region 2 of band B10. -/
abbrev region2B10Leaf := checkReg2Leaf bandC2B10.al.toB bandC2B10.mu.toB bandC2B10.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2B10.al.toB (B.sub B.one bandC2B10.al.toB)))))
/-- Check 2 leaf evaluator for region 3a of band B10. -/
abbrev region3AB10Leaf := checkReg3aSmoothLeaf bandC2B10.al.toB bandC2B10.mu.toB bandC2B10.lam.toB
/-- Check 2 leaf evaluator for region 3c of band B10. -/
abbrev region3CB10Leaf := checkReg3cLeaf bandC2B10.al.toB bandC2B10.mu.toB bandC2B10.lam.toB
/-- Check 2 leaf evaluator for region 4a of band B10. -/
abbrev region4AB10Leaf := checkReg4aLeaf bandC2B10.al.toB bandC2B10.mu.toB
/-- Check 2 leaf evaluator for region 4b of band B10. -/
abbrev region4BB10Leaf := checkReg4bLeaf bandC2B10.al.toB bandC2B10.mu.toB bandC2B10.lam.toB

end YuHalf.Cert.Data
