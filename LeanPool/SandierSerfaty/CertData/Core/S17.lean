/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Core.Cells

/-!
# Assertion A2, shard 17 (kernel)

`decide +kernel` shards of the finite-core test on pieces of the core cells.
-/

public section

namespace SandierSerfaty.CertData

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Assemble

theorem core_2_73_ok : allCells dLit 2 core2At73 = true := by
  decide +kernel

theorem core_2_74_ok : allCells dLit 2 core2At74 = true := by
  decide +kernel

theorem core_2_75_ok : allCells dLit 2 core2At75 = true := by
  decide +kernel

theorem core_2_76_ok : allCells dLit 2 core2At76 = true := by
  decide +kernel

theorem core_2_77_ok : allCells dLit 2 core2At77 = true := by
  decide +kernel

theorem core_2_78_ok : allCells dLit 2 core2At78 = true := by
  decide +kernel

theorem core_2_79_ok : allCells dLit 2 core2At79 = true := by
  decide +kernel

theorem core_2_80_ok : allCells dLit 2 core2At80 = true := by
  decide +kernel

end SandierSerfaty.CertData
