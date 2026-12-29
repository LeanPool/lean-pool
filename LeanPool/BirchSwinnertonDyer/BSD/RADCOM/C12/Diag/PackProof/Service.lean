/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Diag.Theory
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Diag.PackProof.Base
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Diag.PackProof.Price
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Diag.PackProof.Graph
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Diag.PackProof.Tight
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Diag.PackProof.Sat
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Diag.PackProof.Slice
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Diag.PackProof.Stable
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Envelope.ChartTheory

/-! Bundle the proofs of the pack calculus. -/

namespace OAI.NumberTheory.BSD.RADCOM.Diag.Pack

public instance theory : Theory where
  family F L := by
    have : Laws F L := laws
    have : Price.Laws F L := lawsPrice
    have : Graph.Laws F L := lawsGraph
    have : Tight.Laws F L := lawsTight
    have : Isom.Laws F L := lawsIsom
    have : Same.Laws F L := lawsSame
    have : NL.Laws F L := lawsNL
    have : Sat.Laws F L := lawsSat
    have : Sliced.Laws F L := lawsSliced
    exact ⟨‹_›, ‹_›, lawsWit, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›,
      lawsSliceOK, lawsStable, lawsTotal, lawsArr⟩

end OAI.NumberTheory.BSD.RADCOM.Diag.Pack
