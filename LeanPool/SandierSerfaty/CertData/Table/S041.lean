/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Table.Data

/-!
# The radial table, shard 41 (kernel)

`decide +kernel` shards of segment `2`: the chunks of the cells `1655, …, 1667` (1 cells per
declaration; estimated 169 s of kernel time).
-/

public section

namespace SandierSerfaty.CertData

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Assemble

theorem chunk_1655 : chunkB 1 dLit nodeAt ctAt ntAt ckAt 2 1655 = true := by
  decide +kernel

theorem chunk_1656 : chunkB 1 dLit nodeAt ctAt ntAt ckAt 2 1656 = true := by
  decide +kernel

theorem chunk_1657 : chunkB 1 dLit nodeAt ctAt ntAt ckAt 2 1657 = true := by
  decide +kernel

theorem chunk_1658 : chunkB 1 dLit nodeAt ctAt ntAt ckAt 2 1658 = true := by
  decide +kernel

theorem chunk_1659 : chunkB 1 dLit nodeAt ctAt ntAt ckAt 2 1659 = true := by
  decide +kernel

theorem chunk_1660 : chunkB 1 dLit nodeAt ctAt ntAt ckAt 2 1660 = true := by
  decide +kernel

theorem chunk_1661 : chunkB 1 dLit nodeAt ctAt ntAt ckAt 2 1661 = true := by
  decide +kernel

theorem chunk_1662 : chunkB 1 dLit nodeAt ctAt ntAt ckAt 2 1662 = true := by
  decide +kernel

theorem chunk_1663 : chunkB 1 dLit nodeAt ctAt ntAt ckAt 2 1663 = true := by
  decide +kernel

theorem chunk_1664 : chunkB 1 dLit nodeAt ctAt ntAt ckAt 2 1664 = true := by
  decide +kernel

theorem chunk_1665 : chunkB 1 dLit nodeAt ctAt ntAt ckAt 2 1665 = true := by
  decide +kernel

theorem chunk_1666 : chunkB 1 dLit nodeAt ctAt ntAt ckAt 2 1666 = true := by
  decide +kernel

theorem chunk_1667 : chunkB 1 dLit nodeAt ctAt ntAt ckAt 2 1667 = true := by
  decide +kernel

end SandierSerfaty.CertData
