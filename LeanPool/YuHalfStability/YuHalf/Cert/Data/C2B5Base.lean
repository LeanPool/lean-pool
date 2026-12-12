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

/-- Parameters for correlation band B5 in Check 2. -/
def bandC2B5 : BandSpec :=
  { name := "B5"
    dLo  := ⟨90, 10000⟩
    dHi  := ⟨140, 10000⟩
    al   := ⟨72, 100⟩
    mu   := ⟨8810, 10000⟩
    lam  := ⟨970, 1000⟩ }

/-- Check 2 leaf evaluator for region 2 of band B5. -/
abbrev region2B5Leaf := checkReg2Leaf bandC2B5.al.toB bandC2B5.mu.toB bandC2B5.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2B5.al.toB (B.sub B.one bandC2B5.al.toB)))))
/-- Check 2 leaf evaluator for region 3a of band B5. -/
abbrev region3AB5Leaf := checkReg3aSmoothLeaf bandC2B5.al.toB bandC2B5.mu.toB bandC2B5.lam.toB
/-- Check 2 leaf evaluator for region 3c of band B5. -/
abbrev region3CB5Leaf := checkReg3cLeaf bandC2B5.al.toB bandC2B5.mu.toB bandC2B5.lam.toB
/-- Check 2 leaf evaluator for region 4a of band B5. -/
abbrev region4AB5Leaf := checkReg4aLeaf bandC2B5.al.toB bandC2B5.mu.toB
/-- Check 2 leaf evaluator for region 4b of band B5. -/
abbrev region4BB5Leaf := checkReg4bLeaf bandC2B5.al.toB bandC2B5.mu.toB bandC2B5.lam.toB

end YuHalf.Cert.Data
