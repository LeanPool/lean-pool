/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.Certificate.Box.NumDef

/-!
# Cell-index proposals `o`, rows 1680–1681 (data)

One literal per row: the cell index proposed for the query `k` is its `12`-bit digit `k`.
-/

@[expose] public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

/-- The packed cell indices of row `1680`. -/
def oRow_1680 : Nat :=
  0x0

/-- The packed cell indices of row `1681`. -/
def oRow_1681 : Nat :=
  0x0

/-- The packed rows `1680 + i`. -/
def oRowP35 (i : Nat) : Nat :=
  cond (Nat.blt i 1) (
    oRow_1680) (
    oRow_1681)

end SandierSerfaty.CertData.Box
