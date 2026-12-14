/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block2
public import LeanPool.Heilbronn.Nine.CertificateData.Block3

public import LeanPool.Heilbronn.Nine.C1.OneLower.MixedCapsModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Mixed-caps one-lower cover, chunk 0 (generated)

3 cells, 2554 certificate terms, checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerMixedCaps.Model

open Heilbronn.CertificateData

open Cover

/-- The tree of the cell `(0, 0, 2)`. -/
noncomputable def coverTree3 : Cover.Tree MSplit :=
  .node (.tri 3 5 8) [.cert (certificate233), .cert (certificate234)]

/-- The tree of the cell `(0, 0, 3)`. -/
noncomputable def coverTree6 : Cover.Tree MSplit :=
  .node (.tri 6 7 8) [.node (.tri 0 6 8) [.node (.tri 0 5 7) [.cert (certificate235), .cert
    (certificate236)], .node (.tri 3 5 8) [.node (.tri 4 5 8) [.cert (certificate237), .cert
    (certificate238)], .cert (certificate239)]], .node (.tri 1 6 8) [.node (.tri 5 6 8) [.cert
    (certificate240), .node (.tri 3 5 8) [.cert (certificate241), .cert (certificate242)]], .node
    (.tri 3 5 8) [.node (.tri 0 5 7) [.cert (certificate243), .cert (certificate244)], .cert
    (certificate245)]]]

/-- The tree of the cell `(0, 0, 4)`. -/
noncomputable def coverTree8 : Cover.Tree MSplit :=
  .cert (certificate246)

/-- The cells of chunk 0 with their trees. -/
noncomputable def chunk0 : List ((ℕ × ℕ × ℕ) × Cover.Tree MSplit) :=
  [((0, 0, 2), coverTree3),
    ((0, 0, 3), coverTree6),
    ((0, 0, 4), coverTree8)]

theorem chunk0_ok : chunk0.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerMixedCaps.Model
