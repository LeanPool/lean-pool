/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Couple.VolumeCoupling
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Couple.Runs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Couple.Response
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Couple.Final
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Couple.Asymptotic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Couple.Collapse

/-! # Consequences of `Asymptote`, `Collapse` -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Couple

open Filter Topology

instance finish : VolumeCoupling where
  extract {T} _ {C} _ _ _ _ _ _ _ _ _ _ hC {Y} _ {p} hp _ hc h {b} hb _ hu := by
    let := ambient hC
    obtain ⟨W, hw, c, hc, he⟩ := Asymptote.extract hp hc (Collapse.trail hp) h hb hu
    choose V laws rk using fun n => Collapse.padded hp (hw n)
    refine ⟨V, fun n => ((W n).ground.massAt (p.run Y.k 0 b))⁻¹, c,
      laws, hc, fun n => inv_pos.mpr (hw n).pos, ?_⟩
    intro s A hs hA
    simpa only [rk, ← div_eq_inv_mul] using he s hs A hA

end OAI.NumberTheory.BSD.RADCOM.C05.Couple
