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

/-- Parameters for correlation band B7 in Check 2. -/
def bandC2B7 : BandSpec :=
  { name := "B7"
    dLo  := ⟨200, 10000⟩
    dHi  := ⟨260, 10000⟩
    al   := ⟨70, 100⟩
    mu   := ⟨9160, 10000⟩
    lam  := ⟨970, 1000⟩ }

/-- Check 2 leaf evaluator for region 2 of band B7. -/
abbrev region2B7Leaf := checkReg2Leaf bandC2B7.al.toB bandC2B7.mu.toB bandC2B7.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2B7.al.toB (B.sub B.one bandC2B7.al.toB)))))
/-- Check 2 leaf evaluator for region 3a of band B7. -/
abbrev region3AB7Leaf := checkReg3aSmoothLeaf bandC2B7.al.toB bandC2B7.mu.toB bandC2B7.lam.toB
/-- Check 2 leaf evaluator for region 3c of band B7. -/
abbrev region3CB7Leaf := checkReg3cLeaf bandC2B7.al.toB bandC2B7.mu.toB bandC2B7.lam.toB
/-- Check 2 leaf evaluator for region 4a of band B7. -/
abbrev region4AB7Leaf := checkReg4aLeaf bandC2B7.al.toB bandC2B7.mu.toB
/-- Check 2 leaf evaluator for region 4b of band B7. -/
abbrev region4BB7Leaf := checkReg4bLeaf bandC2B7.al.toB bandC2B7.mu.toB bandC2B7.lam.toB

end YuHalf.Cert.Data
