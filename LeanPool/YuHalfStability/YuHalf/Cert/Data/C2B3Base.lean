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

/-- Parameters for correlation band B3 in Check 2. -/
def bandC2B3 : BandSpec :=
  { name := "B3"
    dLo  := ⟨35, 10000⟩
    dHi  := ⟨50, 10000⟩
    al   := ⟨808, 1000⟩
    mu   := ⟨8518, 10000⟩
    lam  := ⟨890, 1000⟩ }

/-- Check 2 leaf evaluator for region 2 of band B3. -/
abbrev region2B3Leaf := checkReg2Leaf bandC2B3.al.toB bandC2B3.mu.toB bandC2B3.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2B3.al.toB (B.sub B.one bandC2B3.al.toB)))))
/-- Check 2 leaf evaluator for region 3a of band B3. -/
abbrev region3AB3Leaf := checkReg3aQuadLeaf bandC2B3.al.toB bandC2B3.mu.toB bandC2B3.lam.toB
/-- Check 2 leaf evaluator for region 3b of band B3. -/
abbrev region3BB3Leaf := fun p0a p0b va vb (_ _ : B) tag =>
  checkReg3bQuadLeaf bandC2B3.al.toB bandC2B3.mu.toB p0a p0b va vb bandC2B3.dLo.toB.lowerBall bandC2B3.dHi.toB.upperBall tag
/-- Check 2 leaf evaluator for region 3c of band B3. -/
abbrev region3CB3Leaf := checkReg3cLeaf bandC2B3.al.toB bandC2B3.mu.toB bandC2B3.lam.toB
/-- Check 2 leaf evaluator for region 4a of band B3. -/
abbrev region4AB3Leaf := checkReg4aLeaf bandC2B3.al.toB bandC2B3.mu.toB
/-- Check 2 leaf evaluator for region 4b of band B3. -/
abbrev region4BB3Leaf := checkReg4bLeaf bandC2B3.al.toB bandC2B3.mu.toB bandC2B3.lam.toB

end YuHalf.Cert.Data
