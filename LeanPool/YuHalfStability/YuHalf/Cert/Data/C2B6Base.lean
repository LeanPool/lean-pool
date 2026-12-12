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

/-- Parameters for correlation band B6 in Check 2. -/
def bandC2B6 : BandSpec :=
  { name := "B6"
    dLo  := ⟨140, 10000⟩
    dHi  := ⟨200, 10000⟩
    al   := ⟨70, 100⟩
    mu   := ⟨8988, 10000⟩
    lam  := ⟨1000, 1000⟩ }

/-- Check 2 leaf evaluator for region 2 of band B6. -/
abbrev region2B6Leaf := checkReg2Leaf bandC2B6.al.toB bandC2B6.mu.toB bandC2B6.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2B6.al.toB (B.sub B.one bandC2B6.al.toB)))))
/-- Check 2 leaf evaluator for region 3a of band B6. -/
abbrev region3AB6Leaf := checkReg3aSmoothLeaf bandC2B6.al.toB bandC2B6.mu.toB bandC2B6.lam.toB
/-- Check 2 leaf evaluator for region 3c of band B6. -/
abbrev region3CB6Leaf := checkReg3cLeaf bandC2B6.al.toB bandC2B6.mu.toB bandC2B6.lam.toB
/-- Check 2 leaf evaluator for region 4a of band B6. -/
abbrev region4AB6Leaf := checkReg4aLeaf bandC2B6.al.toB bandC2B6.mu.toB
/-- Check 2 leaf evaluator for region 4b of band B6. -/
abbrev region4BB6Leaf := checkReg4bLeaf bandC2B6.al.toB bandC2B6.mu.toB bandC2B6.lam.toB

end YuHalf.Cert.Data
