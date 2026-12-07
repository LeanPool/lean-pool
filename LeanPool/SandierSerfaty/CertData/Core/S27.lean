/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Core.Cells

/-!
# Assertion A2, shard 27 (kernel)

`decide +kernel` shards of the finite-core test on pieces of the core cells.
-/

public section

namespace SandierSerfaty.CertData

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Assemble

theorem core_4_26_ok : allCells dLit 4 core4At26 = true := by
  decide +kernel

theorem core_4_27_ok : allCells dLit 4 core4At27 = true := by
  decide +kernel

theorem core_4_28_ok : allCells dLit 4 core4At28 = true := by
  decide +kernel

theorem core_4_29_ok : allCells dLit 4 core4At29 = true := by
  decide +kernel

theorem core_4_30_ok : allCells dLit 4 core4At30 = true := by
  decide +kernel

theorem core_4_31_ok : allCells dLit 4 core4At31 = true := by
  decide +kernel

theorem core_4_32_ok : allCells dLit 4 core4At32 = true := by
  decide +kernel

theorem core_4_33_ok : allCells dLit 4 core4At33 = true := by
  decide +kernel

end SandierSerfaty.CertData
