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

/-- Parameters for correlation band B0a in Check 2. -/
def bandC2B0a : BandSpec :=
  { name := "B0a"
    dLo  := ⟨0, 1⟩
    dHi  := ⟨1, 100000⟩
    al   := ⟨808, 1000⟩
    mu   := ⟨8061, 10000⟩
    lam  := ⟨815, 1000⟩ }

/-- Check 2 leaf evaluator for region 2 of band B0a. -/
abbrev region2B0aLeaf := checkReg2Leaf bandC2B0a.al.toB bandC2B0a.mu.toB bandC2B0a.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2B0a.al.toB (B.sub B.one bandC2B0a.al.toB)))))
/-- Check 2 leaf evaluator for region 3a of band B0a. -/
abbrev region3AB0aLeaf := checkReg3aQuadLeaf bandC2B0a.al.toB bandC2B0a.mu.toB bandC2B0a.lam.toB
/-- Check 2 leaf evaluator for region 3b of band B0a. -/
abbrev region3BB0aLeaf := fun p0a p0b va vb (_ _ : B) tag =>
  checkReg3bQuadLeaf bandC2B0a.al.toB bandC2B0a.mu.toB p0a p0b va vb bandC2B0a.dLo.toB.lowerBall bandC2B0a.dHi.toB.upperBall tag
/-- Check 2 leaf evaluator for region 3c of band B0a. -/
abbrev region3CB0aLeaf := checkReg3cLeaf bandC2B0a.al.toB bandC2B0a.mu.toB bandC2B0a.lam.toB
/-- Check 2 leaf evaluator for region 4a of band B0a. -/
abbrev region4AB0aLeaf := checkReg4aLeaf bandC2B0a.al.toB bandC2B0a.mu.toB
/-- Check 2 leaf evaluator for region 4b of band B0a. -/
abbrev region4BB0aLeaf := checkReg4bLeaf bandC2B0a.al.toB bandC2B0a.mu.toB bandC2B0a.lam.toB

end YuHalf.Cert.Data
