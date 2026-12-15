/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block16

public import LeanPool.Heilbronn.Nine.SixBoundary.OppositeCapModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Opposite-cap cover: the height certificates of the sharp word

The two certificates `left` (`e_x ≤ c`) and `low` (`g_y ≤ h`) of the sharp word, on its atoms. -/

@[expose] public section

noncomputable section

namespace Heilbronn.Nine.SixBoundaryOppositeCapCompletion.Trees

open Heilbronn.CertificateData

open Cert Cert.Expr Model
open Cover hiding branchFacts

/-- The facts of the sharp word `(4, 3, 3, 2, 3, 4, 5, 4)` along the cover. -/
def sharpFacts : List SFact :=
  (((((((([] ++ branchFacts 4 3) ++ branchFacts 5 4) ++ branchFacts 0 4) ++ branchFacts 1 3) ++
      branchFacts 2 3) ++ branchFacts 3 2) ++ branchFacts 6 5) ++ branchFacts 7 4)

/-- The `left` certificate (264 terms): the atoms of the sharp word and the branch factor `c -
e_x`. -/
theorem left_ok : Cert.check (atoms sharpFacts ++ [v 3 - v 6])
    (certificate2960) = true := by
  decide +kernel

/-- The `low` certificate (265 terms): the atoms of the sharp word and the branch factor `h -
g_y`. -/
theorem low_ok : Cert.check (atoms sharpFacts ++ [v 1 - v 9])
    (certificate2961) = true := by
  decide +kernel

end Heilbronn.Nine.SixBoundaryOppositeCapCompletion.Trees
