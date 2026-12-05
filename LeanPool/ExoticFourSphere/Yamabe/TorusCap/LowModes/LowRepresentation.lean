/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.LowModes.Flag
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.TorusCharacters
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DivisorCharacter

/-!
# Low Modes: Low Representation
-/

namespace ExoticFourSphere


public noncomputable section

namespace Yamabe.TorusCap.LowModes
open Yamabe.Manifolds Yamabe.Monopole Yamabe.Gauge Chambers

/-- Abbreviation for `Axis.tchar (lowerAxis t i)`. -/
abbrev transverseCharacter (t : TorusAngles) (i : ↥t.roots) : CentralizerGroup ∅ →G Circle :=
  Axis.tchar (lowerAxis t i)

/-- Abbreviation for `Weight.tchar i`. -/
abbrev spinorCharacter (c : Chamber) (t : TorusAngles) (i : ↥(t.res \ c.plus t)) :
    CentralizerGroup ∅ →G Circle :=
  Weight.tchar i

/-- Abbreviation for `diagonalRepresentation (transverseCharacter t)`. -/
abbrev lowTransverseRepresentation (t : TorusAngles) : SmoothRepresentation (CentralizerGroup ∅)
    (LowTransverse t) :=
  diagonalRepresentation (transverseCharacter t)

/-- Abbreviation for `diagonalRepresentation (spinorCharacter c t)`. -/
abbrev lowSpinorRepresentation (c : Chamber) (t : TorusAngles) : SmoothRepresentation
    (CentralizerGroup ∅) (LowSpinor c t) :=
  diagonalRepresentation (spinorCharacter c t)

end Yamabe.TorusCap.LowModes

end

end ExoticFourSphere
