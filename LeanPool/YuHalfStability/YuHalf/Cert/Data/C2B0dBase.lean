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

/-- Parameters for correlation band B0d in Check 2. -/
def bandC2B0d : BandSpec :=
  { name := "B0d"
    dLo  := ⟨15, 100000⟩
    dHi  := ⟨3, 10000⟩
    al   := ⟨808, 1000⟩
    mu   := ⟨8159, 10000⟩
    lam  := ⟨830, 1000⟩ }

/-- Check 2 leaf evaluator for region 2 of band B0d. -/
abbrev region2B0dLeaf := checkReg2Leaf bandC2B0d.al.toB bandC2B0d.mu.toB bandC2B0d.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2B0d.al.toB (B.sub B.one bandC2B0d.al.toB)))))
/-- Check 2 leaf evaluator for region 3a of band B0d. -/
abbrev region3AB0dLeaf := checkReg3aQuadLeaf bandC2B0d.al.toB bandC2B0d.mu.toB bandC2B0d.lam.toB
/-- Check 2 leaf evaluator for region 3b of band B0d. -/
abbrev region3BB0dLeaf := fun p0a p0b va vb (_ _ : B) tag =>
  checkReg3bQuadLeaf bandC2B0d.al.toB bandC2B0d.mu.toB p0a p0b va vb bandC2B0d.dLo.toB.lowerBall bandC2B0d.dHi.toB.upperBall tag
/-- Check 2 leaf evaluator for region 3c of band B0d. -/
abbrev region3CB0dLeaf := checkReg3cLeaf bandC2B0d.al.toB bandC2B0d.mu.toB bandC2B0d.lam.toB
/-- Check 2 leaf evaluator for region 4a of band B0d. -/
abbrev region4AB0dLeaf := checkReg4aLeaf bandC2B0d.al.toB bandC2B0d.mu.toB
/-- Check 2 leaf evaluator for region 4b of band B0d. -/
abbrev region4BB0dLeaf := checkReg4bLeaf bandC2B0d.al.toB bandC2B0d.mu.toB bandC2B0d.lam.toB

end YuHalf.Cert.Data
