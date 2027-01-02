/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Couple.VolumeCoupling
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Couple.Runs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Couple.Response

/-! # Final extraction and collapse interfaces -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Couple

open Filter Topology

/-- Extraction: from a grid output with trailing padding, produces a sequence of padded grids
running the padded pairs. -/
class Asymptote : Prop where
  extract {T : Tower} [T.Laws] {C : Sheet} [Ambient C]
      {k pool} {p : Pairs} (hp : p.Valid k pool)
      {col : Color} (hc : ∀ i ∈ pool, k i = true → color i = col)
      {Y : PadGrid T C} (hy : Y.Trailing k p.pad)
      (h : GridOutput k p Y) {b : ℕ} (hb : 2 ≤ b)
      {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop) :
    ∃ (W : ℕ → PadGrid T C), (∀ n, (W n).Runs p.pad Y (p.run k 0 b)) ∧
      ∃ c > (0 : ℝ), ∀ s ⊆ p.pad, ∀ A, k.Valid (p.axes b ∪ s) false A →
        Tendsto
          (fun n => ((W n).grid s).vol (k.coord (p.axes b ∪ s)) ∅ A /
            (W n).ground.massAt (p.run k 0 b))
          (U : Filter ℕ)
          (𝓝 (((A + c • p.form b).restr (p.axes b ∪ s)).detP))

/-- Collapse: a good world's grid is trailing for the pairs' padding, and padded runs give padded
results. -/
class Collapse : Prop where
  trail {T : Tower} [T.Laws] {C : Sheet} [Ambient C]
      {Y : World T C} [Y.Good] {p : Pairs} (hp : p.Valid Y.k Y.pool) :
    Y.toPadGrid.Trailing Y.k p.pad
  padded {T : Tower} [T.Laws] {C : Sheet} [Ambient C]
      {Y : World T C} [Y.Good] {p : Pairs} (hp : p.Valid Y.k Y.pool)
      {b : ℕ} {W : PadGrid T C} (h : W.Runs p.pad Y.toPadGrid (p.run Y.k 0 b)) :
    ∃ V : Padded T C,
      V.CoupledLaws Y.k p b ⟨fun s => (Y.grid s).wall ∅, fun s t => Y.mul s t ∅ ∅⟩ ∧
      ∀ s A, (V.X s A).rk = (W.grid s).vol (Y.k.coord (p.axes b ∪ s)) ∅ A

end OAI.NumberTheory.BSD.RADCOM.C05.Couple
