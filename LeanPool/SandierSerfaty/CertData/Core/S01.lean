/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Core.Cells

/-!
# Assertion A2, shard 1 (kernel)

`decide +kernel` shards of the finite-core test on pieces of the core cells.
-/

public section

namespace SandierSerfaty.CertData

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Assemble

theorem core_0_8_ok : allCells dLit 0 core0At8 = true := by
  decide +kernel

theorem core_0_9_ok : allCells dLit 0 core0At9 = true := by
  decide +kernel

theorem core_0_10_ok : allCells dLit 0 core0At10 = true := by
  decide +kernel

theorem core_0_11_ok : allCells dLit 0 core0At11 = true := by
  decide +kernel

theorem core_0_12_ok : allCells dLit 0 core0At12 = true := by
  decide +kernel

theorem core_0_13_ok : allCells dLit 0 core0At13 = true := by
  decide +kernel

theorem core_0_14_ok : allCells dLit 0 core0At14 = true := by
  decide +kernel

theorem core_0_15_ok : allCells dLit 0 core0At15 = true := by
  decide +kernel

end SandierSerfaty.CertData
