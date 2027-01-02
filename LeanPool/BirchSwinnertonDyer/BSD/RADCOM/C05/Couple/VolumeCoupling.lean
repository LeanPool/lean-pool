/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Output
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Coupling.Padded
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Coupling.Scales
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Post.WorldGood
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.ProductDefs

/-! # Volume coupling -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C05

open Filter

/-- From scored grids of arbitrarily high pair count, extract systems
whose volumes approach the desired coupled determinant. -/
class VolumeCoupling : Prop where
  extract {T : Tower} [T.Laws]
      {C : Sheet} [C.Length] [C.Complete] [C.HonestMeets] [C.Ab] [C.Tensor] [C.Rectangle]
      [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB] (hC : Scales C)
      {W : World T C} [W.Good] {p : Pairs} (hp : p.Valid W.k W.pool)
      {col : Color} (hc : ∀ i ∈ W.pool, W.k i = true → color i = col)
      (h : GridOutput W.k p W.toPadGrid) {b : ℕ} (hb : 2 ≤ b)
      {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop) :
    ∃ V r c, Padded.CoupledLimit (T := T) V W.k p b
      ⟨fun s => (W.grid s).wall ∅, fun s t => W.mul s t ∅ ∅⟩ U r c

end OAI.NumberTheory.BSD.RADCOM.C05
