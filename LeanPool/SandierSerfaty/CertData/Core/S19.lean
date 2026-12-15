/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Core.Cells

/-!
# Assertion A2, shard 19 (kernel)

`decide +kernel` shards of the finite-core test on pieces of the core cells.
-/

public section

namespace SandierSerfaty.CertData

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Assemble

theorem core_2_89_ok : allCells dLit 2 core2At89 = true := by
  decide +kernel

theorem core_2_90_ok : allCells dLit 2 core2At90 = true := by
  decide +kernel

theorem core_2_91_ok : allCells dLit 2 core2At91 = true := by
  decide +kernel

theorem core_2_92_ok : allCells dLit 2 core2At92 = true := by
  decide +kernel

theorem core_2_93_ok : allCells dLit 2 core2At93 = true := by
  decide +kernel

theorem core_2_94_ok : allCells dLit 2 core2At94 = true := by
  decide +kernel

theorem core_2_95_ok : allCells dLit 2 core2At95 = true := by
  decide +kernel

theorem core_2_96_ok : allCells dLit 2 core2At96 = true := by
  decide +kernel

end SandierSerfaty.CertData
