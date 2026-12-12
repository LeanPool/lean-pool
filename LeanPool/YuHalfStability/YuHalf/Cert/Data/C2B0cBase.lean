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

/-- Parameters for correlation band B0c in Check 2. -/
def bandC2B0c : BandSpec :=
  { name := "B0c"
    dLo  := ⟨5, 100000⟩
    dHi  := ⟨15, 100000⟩
    al   := ⟨808, 1000⟩
    mu   := ⟨8118, 10000⟩
    lam  := ⟨825, 1000⟩ }

/-- Check 2 leaf evaluator for region 2 of band B0c. -/
abbrev region2B0cLeaf := checkReg2Leaf bandC2B0c.al.toB bandC2B0c.mu.toB bandC2B0c.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2B0c.al.toB (B.sub B.one bandC2B0c.al.toB)))))
/-- Check 2 leaf evaluator for region 3a of band B0c. -/
abbrev region3AB0cLeaf := checkReg3aQuadLeaf bandC2B0c.al.toB bandC2B0c.mu.toB bandC2B0c.lam.toB
/-- Check 2 leaf evaluator for region 3b of band B0c. -/
abbrev region3BB0cLeaf := fun p0a p0b va vb (_ _ : B) tag =>
  checkReg3bQuadLeaf bandC2B0c.al.toB bandC2B0c.mu.toB p0a p0b va vb bandC2B0c.dLo.toB.lowerBall bandC2B0c.dHi.toB.upperBall tag
/-- Check 2 leaf evaluator for region 3c of band B0c. -/
abbrev region3CB0cLeaf := checkReg3cLeaf bandC2B0c.al.toB bandC2B0c.mu.toB bandC2B0c.lam.toB
/-- Check 2 leaf evaluator for region 4a of band B0c. -/
abbrev region4AB0cLeaf := checkReg4aLeaf bandC2B0c.al.toB bandC2B0c.mu.toB
/-- Check 2 leaf evaluator for region 4b of band B0c. -/
abbrev region4BB0cLeaf := checkReg4bLeaf bandC2B0c.al.toB bandC2B0c.mu.toB bandC2B0c.lam.toB

end YuHalf.Cert.Data
