/-
Copyright (c) 2026 k.a.256 and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: k.a.256 and contributors
-/
module

public import LeanPool.FourTranslations.Data

/-! # Exact certificate checks by kernel reduction -/
@[expose] public section

namespace FourTranslations.Cert.Example


/-- All triangle matches, concatenated in translation order. -/
def pairs := batchA.pairs ++ batchB.pairs ++ batchC.pairs ++ batchD.pairs

theorem validA : batchA.valid square hexagon = true := by decide +kernel
theorem validB : batchB.valid square hexagon = true := by decide +kernel
theorem validC : batchC.valid square hexagon = true := by decide +kernel
theorem validD : batchD.valid square hexagon = true := by decide +kernel

theorem flat_square : square.flat = true := by decide +kernel
theorem flat_hexagon : hexagon.flat = true := by decide +kernel

theorem paired_square : Mesh.paired (square.chain 4 (pairs.map Match.src)) = true := by
  decide +kernel

theorem paired_hexagon : Mesh.paired (hexagon.chain 6 (pairs.map Match.dst)) = true := by
  decide +kernel

end FourTranslations.Cert.Example
