/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.Upgrade
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Trim.Defs

/-! # Theory of installing coordinates -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

/-- Literal structures can be installed as coordinates, and suitable maps preserve them. -/
class CoordTheory : Prop where
  install {W : Coh} [W.Here] (L : W.Lit ⊤) :
    (∀ r (t : ℝ), L.line (t • Bill.atRP r) = (W.place r).line t) →
    ∃ d : W.AddCoords, let := d.coords; W.lit = L

  install_dense {W : Coh} [W.Core] [W.Dense] [W.TorComplete] (L : W.Lit ⊤) :
    ∃ d : W.CoordsData, let := d.coords; W.lit = L

  map_here {W V : Coh} [W.Here] [V.Here] [W.Dense] (F : W.Map V) :
    (∀ r t, F.c.ob ((W.place r).line t) = (V.place r).line t) →
    F.Here

  map_coords {W V : Coh} [W.Coords] [V.Coords] (F : W.Map V) [F.Here] :
    F.PreservesLit W.lit V.lit → F.Coords

  push_here {W V : Coh} [W.Here] [V.Core] [W.Dense] [V.Dense] [V.TorComplete]
    (F : W.Strong V) :
    ∃ d : V.HereData, let := d.here; F.Here

  push_lit {W V : Coh} [W.Core] [V.Core] (F : W.Strong V)
    {g : Ground} (L : W.Lit g) :
    ∃ M : V.Lit g, F.PreservesLit L M

  trim_lit {W V : Coh} [W.Core] [V.Core] [W.Dense] [W.Trimmed]
    (F : W.Strong V) [F.Trim] {g : Ground} (M : V.Lit g) :
    ∃ L : W.Lit g, F.PreservesLit L M

end OAI.NumberTheory.BSD.RADCOM.Coh
