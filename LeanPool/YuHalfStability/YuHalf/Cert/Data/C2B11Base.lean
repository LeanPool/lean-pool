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

/-- Parameters for correlation band B11 in Check 2. -/
def bandC2B11 : BandSpec :=
  { name := "B11"
    dLo  := ⟨420, 10000⟩
    dHi  := ⟨460, 10000⟩
    al   := ⟨68, 100⟩
    mu   := ⟨9616, 10000⟩
    lam  := ⟨980, 1000⟩ }

/-- Check 2 leaf evaluator for region 2 of band B11. -/
abbrev region2B11Leaf := checkReg2Leaf bandC2B11.al.toB bandC2B11.mu.toB bandC2B11.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2B11.al.toB (B.sub B.one bandC2B11.al.toB)))))
/-- Check 2 leaf evaluator for region 3a of band B11. -/
abbrev region3AB11Leaf := checkReg3aSmoothLeaf bandC2B11.al.toB bandC2B11.mu.toB bandC2B11.lam.toB
/-- Check 2 leaf evaluator for region 3c of band B11. -/
abbrev region3CB11Leaf := checkReg3cLeaf bandC2B11.al.toB bandC2B11.mu.toB bandC2B11.lam.toB
/-- Check 2 leaf evaluator for region 4a of band B11. -/
abbrev region4AB11Leaf := checkReg4aLeaf bandC2B11.al.toB bandC2B11.mu.toB
/-- Check 2 leaf evaluator for region 4b of band B11. -/
abbrev region4BB11Leaf := checkReg4bLeaf bandC2B11.al.toB bandC2B11.mu.toB bandC2B11.lam.toB

end YuHalf.Cert.Data
