/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block1
public import LeanPool.Heilbronn.Nine.CertificateData.Block2

public import LeanPool.Heilbronn.Nine.C1.OneLower.ConvexTopModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Convex-top one-lower cover, chunk 9 (generated)

32 cells, 2566 certificate terms, checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerConvexTop.Model

open Heilbronn.CertificateData

open Cover

/-- The tree of the cell `(false, 4, 20)`. -/
noncomputable def coverTree329 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate204)

/-- The tree of the cell `(false, 4, 21)`. -/
noncomputable def coverTree330 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate205)

/-- The tree of the cell `(false, 4, 22)`. -/
noncomputable def coverTree331 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate206)

/-- The tree of the cell `(false, 4, 23)`. -/
noncomputable def coverTree332 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate207)

/-- The tree of the cell `(false, 4, 24)`. -/
noncomputable def coverTree333 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate208)

/-- The tree of the cell `(false, 4, 25)`. -/
noncomputable def coverTree334 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate209)

/-- The tree of the cell `(false, 4, 26)`. -/
noncomputable def coverTree335 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate210)

/-- The tree of the cell `(false, 4, 27)`. -/
noncomputable def coverTree336 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate211)

/-- The tree of the cell `(false, 4, 28)`. -/
noncomputable def coverTree337 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate212)

/-- The tree of the cell `(true, 0, 0)`. -/
noncomputable def coverTree338 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1)

/-- The tree of the cell `(true, 0, 1)`. -/
noncomputable def coverTree339 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate2)

/-- The tree of the cell `(true, 0, 2)`. -/
noncomputable def coverTree340 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate3)

/-- The tree of the cell `(true, 0, 3)`. -/
noncomputable def coverTree341 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate4)

/-- The tree of the cell `(true, 0, 4)`. -/
noncomputable def coverTree342 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate5)

/-- The tree of the cell `(true, 0, 5)`. -/
noncomputable def coverTree343 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate6)

/-- The tree of the cell `(true, 0, 6)`. -/
noncomputable def coverTree344 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate7)

/-- The tree of the cell `(true, 0, 7)`. -/
noncomputable def coverTree345 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate8)

/-- The tree of the cell `(true, 0, 8)`. -/
noncomputable def coverTree346 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate9)

/-- The tree of the cell `(true, 0, 9)`. -/
noncomputable def coverTree347 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate10)

/-- The tree of the cell `(true, 1, 0)`. -/
noncomputable def coverTree348 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate11)

/-- The tree of the cell `(true, 1, 1)`. -/
noncomputable def coverTree349 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate12)

/-- The tree of the cell `(true, 1, 2)`. -/
noncomputable def coverTree350 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate13)

/-- The tree of the cell `(true, 1, 3)`. -/
noncomputable def coverTree351 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate14)

/-- The tree of the cell `(true, 1, 4)`. -/
noncomputable def coverTree352 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate15)

/-- The tree of the cell `(true, 1, 5)`. -/
noncomputable def coverTree353 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate16)

/-- The tree of the cell `(true, 1, 6)`. -/
noncomputable def coverTree354 : Cover.Tree C1ZeroLower.Model.Split :=
  .node (.tri 4 7 8) [.cert (certificate17), .cert (certificate18)]

/-- The tree of the cell `(true, 1, 7)`. -/
noncomputable def coverTree355 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate19)

/-- The tree of the cell `(true, 1, 8)`. -/
noncomputable def coverTree356 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate20)

/-- The tree of the cell `(true, 1, 9)`. -/
noncomputable def coverTree357 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate21)

/-- The tree of the cell `(true, 2, 0)`. -/
noncomputable def coverTree358 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate22)

/-- The tree of the cell `(true, 2, 1)`. -/
noncomputable def coverTree359 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate23)

/-- The tree of the cell `(true, 2, 2)`. -/
noncomputable def coverTree360 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate24)

/-- The cells of chunk 9 with their trees. -/
noncomputable def chunk9 : List ((Bool × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((false, 4, 20), coverTree329),
    ((false, 4, 21), coverTree330),
    ((false, 4, 22), coverTree331),
    ((false, 4, 23), coverTree332),
    ((false, 4, 24), coverTree333),
    ((false, 4, 25), coverTree334),
    ((false, 4, 26), coverTree335),
    ((false, 4, 27), coverTree336),
    ((false, 4, 28), coverTree337),
    ((true, 0, 0), coverTree338),
    ((true, 0, 1), coverTree339),
    ((true, 0, 2), coverTree340),
    ((true, 0, 3), coverTree341),
    ((true, 0, 4), coverTree342),
    ((true, 0, 5), coverTree343),
    ((true, 0, 6), coverTree344),
    ((true, 0, 7), coverTree345),
    ((true, 0, 8), coverTree346),
    ((true, 0, 9), coverTree347),
    ((true, 1, 0), coverTree348),
    ((true, 1, 1), coverTree349),
    ((true, 1, 2), coverTree350),
    ((true, 1, 3), coverTree351),
    ((true, 1, 4), coverTree352),
    ((true, 1, 5), coverTree353),
    ((true, 1, 6), coverTree354),
    ((true, 1, 7), coverTree355),
    ((true, 1, 8), coverTree356),
    ((true, 1, 9), coverTree357),
    ((true, 2, 0), coverTree358),
    ((true, 2, 1), coverTree359),
    ((true, 2, 2), coverTree360)]

theorem chunk9_ok : chunk9.all (fun p => checkTree ((fun k => spec k.1 k.2.1 k.2.2) p.1) [] p.2) =
    true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerConvexTop.Model
