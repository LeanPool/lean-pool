/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block7

public import LeanPool.Heilbronn.Nine.C1.OneLower.TopTriangleModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Top-triangle one-lower cover, chunk 5 (generated)

26 cells, 1870 certificate terms, checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerTopTriangle.Model

open Heilbronn.CertificateData

open Cover

/-- The tree of the cell `(2, 1, 4)`. -/
noncomputable def coverTree182 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate933)

/-- The tree of the cell `(2, 1, 5)`. -/
noncomputable def coverTree183 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate934)

/-- The tree of the cell `(2, 1, 6)`. -/
noncomputable def coverTree184 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate935)

/-- The tree of the cell `(2, 1, 7)`. -/
noncomputable def coverTree185 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate936)

/-- The tree of the cell `(2, 1, 8)`. -/
noncomputable def coverTree186 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate937)

/-- The tree of the cell `(2, 1, 9)`. -/
noncomputable def coverTree187 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate938)

/-- The tree of the cell `(2, 1, 10)`. -/
noncomputable def coverTree188 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate922)

/-- The tree of the cell `(2, 1, 11)`. -/
noncomputable def coverTree189 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate923)

/-- The tree of the cell `(2, 1, 12)`. -/
noncomputable def coverTree190 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate924)

/-- The tree of the cell `(2, 1, 13)`. -/
noncomputable def coverTree191 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate925)

/-- The tree of the cell `(2, 1, 14)`. -/
noncomputable def coverTree192 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate926)

/-- The tree of the cell `(2, 1, 15)`. -/
noncomputable def coverTree193 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate927)

/-- The tree of the cell `(2, 1, 16)`. -/
noncomputable def coverTree194 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate928)

/-- The tree of the cell `(2, 1, 17)`. -/
noncomputable def coverTree195 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate929)

/-- The tree of the cell `(2, 2, 0)`. -/
noncomputable def coverTree196 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate939)

/-- The tree of the cell `(2, 2, 1)`. -/
noncomputable def coverTree197 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate942)

/-- The tree of the cell `(2, 2, 2)`. -/
noncomputable def coverTree198 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate943)

/-- The tree of the cell `(2, 2, 3)`. -/
noncomputable def coverTree199 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate944)

/-- The tree of the cell `(2, 2, 4)`. -/
noncomputable def coverTree200 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate945)

/-- The tree of the cell `(2, 2, 5)`. -/
noncomputable def coverTree201 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate946)

/-- The tree of the cell `(2, 2, 6)`. -/
noncomputable def coverTree202 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate947)

/-- The tree of the cell `(2, 2, 7)`. -/
noncomputable def coverTree203 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate948)

/-- The tree of the cell `(2, 2, 8)`. -/
noncomputable def coverTree204 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate949)

/-- The tree of the cell `(2, 2, 16)`. -/
noncomputable def coverTree205 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate940)

/-- The tree of the cell `(2, 2, 17)`. -/
noncomputable def coverTree206 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate941)

/-- The tree of the cell `(2, 3, 0)`. -/
noncomputable def coverTree207 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate950)

/-- The cells of chunk 5 with their trees. -/
noncomputable def chunk5 : List ((ℕ × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((2, 1, 4), coverTree182),
    ((2, 1, 5), coverTree183),
    ((2, 1, 6), coverTree184),
    ((2, 1, 7), coverTree185),
    ((2, 1, 8), coverTree186),
    ((2, 1, 9), coverTree187),
    ((2, 1, 10), coverTree188),
    ((2, 1, 11), coverTree189),
    ((2, 1, 12), coverTree190),
    ((2, 1, 13), coverTree191),
    ((2, 1, 14), coverTree192),
    ((2, 1, 15), coverTree193),
    ((2, 1, 16), coverTree194),
    ((2, 1, 17), coverTree195),
    ((2, 2, 0), coverTree196),
    ((2, 2, 1), coverTree197),
    ((2, 2, 2), coverTree198),
    ((2, 2, 3), coverTree199),
    ((2, 2, 4), coverTree200),
    ((2, 2, 5), coverTree201),
    ((2, 2, 6), coverTree202),
    ((2, 2, 7), coverTree203),
    ((2, 2, 8), coverTree204),
    ((2, 2, 16), coverTree205),
    ((2, 2, 17), coverTree206),
    ((2, 3, 0), coverTree207)]

theorem chunk5_ok : chunk5.all (fun p => checkTree ((fun k => spec k.1 k.2.1 k.2.2) p.1) [] p.2) =
    true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerTopTriangle.Model
