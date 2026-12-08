/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Core.Cells

/-!
# Assertion A2, shard 0 (kernel)

`decide +kernel` shards of the finite-core test on pieces of the core cells.
-/

public section

namespace SandierSerfaty.CertData

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Assemble

theorem core_0_0_ok : allCells dLit 0 core0At0 = true := by
  decide +kernel

theorem core_0_1_ok : allCells dLit 0 core0At1 = true := by
  decide +kernel

theorem core_0_2_ok : allCells dLit 0 core0At2 = true := by
  decide +kernel

theorem core_0_3_ok : allCells dLit 0 core0At3 = true := by
  decide +kernel

theorem core_0_4_ok : allCells dLit 0 core0At4 = true := by
  decide +kernel

theorem core_0_5_ok : allCells dLit 0 core0At5 = true := by
  decide +kernel

theorem core_0_6_ok : allCells dLit 0 core0At6 = true := by
  decide +kernel

theorem core_0_7_ok : allCells dLit 0 core0At7 = true := by
  decide +kernel

end SandierSerfaty.CertData
