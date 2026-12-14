/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block3

public import LeanPool.Heilbronn.Nine.C1.OneLower.MixedCapsModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Mixed-caps one-lower cover, chunk 1 (generated)

3 cells, 963 certificate terms, checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerMixedCaps.Model

open Heilbronn.CertificateData

open Cover

/-- The tree of the cell `(0, 0, 5)`. -/
noncomputable def coverTree45 : Cover.Tree MSplit :=
  .node (.tri 4 5 8) [.cert (certificate247), .node (.tri 3 7 8) [.cert (certificate248), .cert
    (certificate249)]]

/-- The tree of the cell `(0, 0, 6)`. -/
noncomputable def coverTree48 : Cover.Tree MSplit :=
  .cert (certificate250)

/-- The tree of the cell `(0, 0, 7)`. -/
noncomputable def coverTree50 : Cover.Tree MSplit :=
  .node (.tri 4 5 8) [.cert (certificate251), .cert (certificate252)]

/-- The cells of chunk 1 with their trees. -/
noncomputable def chunk1 : List ((ℕ × ℕ × ℕ) × Cover.Tree MSplit) :=
  [((0, 0, 5), coverTree45),
    ((0, 0, 6), coverTree48),
    ((0, 0, 7), coverTree50)]

theorem chunk1_ok : chunk1.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerMixedCaps.Model
