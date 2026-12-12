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

/-- Parameters for correlation band B12 in Check 2. -/
def bandC2B12 : BandSpec :=
  { name := "B12"
    dLo  := ⟨460, 10000⟩
    dHi  := ⟨485, 10000⟩
    al   := ⟨68, 100⟩
    mu   := ⟨9682, 10000⟩
    lam  := ⟨985, 1000⟩ }

/-- Check 2 leaf evaluator for region 2 of band B12. -/
abbrev region2B12Leaf := checkReg2Leaf bandC2B12.al.toB bandC2B12.mu.toB bandC2B12.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2B12.al.toB (B.sub B.one bandC2B12.al.toB)))))
/-- Check 2 leaf evaluator for region 3a of band B12. -/
abbrev region3AB12Leaf := checkReg3aSmoothLeaf bandC2B12.al.toB bandC2B12.mu.toB bandC2B12.lam.toB
/-- Check 2 leaf evaluator for region 3c of band B12. -/
abbrev region3CB12Leaf := checkReg3cLeaf bandC2B12.al.toB bandC2B12.mu.toB bandC2B12.lam.toB
/-- Check 2 leaf evaluator for region 4a of band B12. -/
abbrev region4AB12Leaf := checkReg4aLeaf bandC2B12.al.toB bandC2B12.mu.toB
/-- Check 2 leaf evaluator for region 4b of band B12. -/
abbrev region4BB12Leaf := checkReg4bLeaf bandC2B12.al.toB bandC2B12.mu.toB bandC2B12.lam.toB

end YuHalf.Cert.Data
