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

/-- Parameters for correlation band B4 in Check 2. -/
def bandC2B4 : BandSpec :=
  { name := "B4"
    dLo  := ⟨50, 10000⟩
    dHi  := ⟨90, 10000⟩
    al   := ⟨74, 100⟩
    mu   := ⟨8624, 10000⟩
    lam  := ⟨960, 1000⟩ }

/-- Check 2 leaf evaluator for region 2 of band B4. -/
abbrev region2B4Leaf := checkReg2Leaf bandC2B4.al.toB bandC2B4.mu.toB bandC2B4.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2B4.al.toB (B.sub B.one bandC2B4.al.toB)))))
/-- Check 2 leaf evaluator for region 3a of band B4. -/
abbrev region3AB4Leaf := checkReg3aSmoothLeaf bandC2B4.al.toB bandC2B4.mu.toB bandC2B4.lam.toB
/-- Check 2 leaf evaluator for region 3c of band B4. -/
abbrev region3CB4Leaf := checkReg3cLeaf bandC2B4.al.toB bandC2B4.mu.toB bandC2B4.lam.toB
/-- Check 2 leaf evaluator for region 4a of band B4. -/
abbrev region4AB4Leaf := checkReg4aLeaf bandC2B4.al.toB bandC2B4.mu.toB
/-- Check 2 leaf evaluator for region 4b of band B4. -/
abbrev region4BB4Leaf := checkReg4bLeaf bandC2B4.al.toB bandC2B4.mu.toB bandC2B4.lam.toB

end YuHalf.Cert.Data
