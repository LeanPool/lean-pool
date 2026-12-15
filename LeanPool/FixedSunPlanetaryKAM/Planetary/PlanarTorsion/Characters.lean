/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import LeanPool.FixedSunPlanetaryKAM.Planetary.PlanarTorsion.Characters.Defs
public import LeanPool.FixedSunPlanetaryKAM.Planetary.PlanarTorsion.Characters.Basic
public import LeanPool.FixedSunPlanetaryKAM.Planetary.PlanarTorsion.Characters.CharPoly
public import LeanPool.FixedSunPlanetaryKAM.Planetary.PlanarTorsion.Characters.Average
public import LeanPool.FixedSunPlanetaryKAM.Planetary.PlanarTorsion.Characters.Bracket

/-!
# Planar quartic torsion: characters (facade)

Blueprint P, Part 11b (`bpP:p11b:sec-bnf#data`, `bpP:p11b:char`).  Definitions in `Characters/Defs`
(`QuarticFamily`, `p11cRotation`, `p11cCharacter`, `p11cAverage`, `p11cNR4`,
  `p11cOscillatorHamiltonian`,
`p11cBracket`); `char` in `Characters/Basic`; `character_polynomial` in `Characters/CharPoly`;
`average_action_polynomial` in `Characters/Average`; `character_bracket` in `Characters/Bracket`.
The one-plane trigonometric machinery is in `Characters/Trig`, `Characters/Factor`,
    `Characters/Poly`.
-/
