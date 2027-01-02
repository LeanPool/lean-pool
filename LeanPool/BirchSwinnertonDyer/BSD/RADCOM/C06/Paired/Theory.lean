/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Frame.Raw
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.B.VMark.Valid
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Tower.Bridge
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.Neutral
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.NarrowLinear

/-! # Paired theory -/

namespace OAI.NumberTheory.BSD.RADCOM.Paired

/-- Raw seed supply from paired modules. -/
public class Theory : Prop where
  seed (T : Tower) [T.Laws] [T.Levels] [T.Bridge]
    (W : Coh) (P : GoodSet)
    [W.Coords] [W.Dense] [W.Trimmed] [W.Monster] [W.TorComplete] [W.Scaled]
    [W.RRegular P]
    (good : ∀ h : Color, ∀ p ∈ P, (h.curve T.E).Good p)
    (marker : ∀ (h : Color) (y : Finset ℕ), 2 ≤ y.card → (∀ i ∈ y, color i = .M) →
      ∃ (K : ℝ) (v : VMark T h W P), 0 ≤ K ∧ v.Strong y 1 K) :
    SF.Seed T W.N

end OAI.NumberTheory.BSD.RADCOM.Paired
