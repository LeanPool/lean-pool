/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Spectrum.Scene

/-!
# Deterministic mass theorem

For any invariant cut there is a mass giving every pure line
degree increment there, at the corresponding column probes.

This does not assume the scene centered.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum

open C11EC

variable {C : Sheet} [C.Ab] [C.Length] [C.Complete] [C.Linear KB]
variable {S : Shell C} {β : Beta} {I : Type} [Fintype I] [DecidableEq I]
variable (D : Scene S β I)

namespace Scene

/-- The mass `v` computes, on every channel and probe, the degree increment of `K` between the pure
line and the base. -/
def Measures (K : C.Cut) (v : Mass I) : Prop :=
  ∀ a x, (v a).quad x =
    (D.col x fstDir).deg (D.line (onlyLine fstDir (FreeAddCommGroup.of a))) K -
    (D.col x fstDir).deg D.base K

/-- A chosen mass measuring the cut `K`. -/
def mass (K : C.Cut) : Mass I :=
  Classical.epsilon (D.Measures K)

/-- The mass of `K` is a valid mass and gives the degree increments of `K` at pure lines, for both
column and lens probes. -/
structure HasMass (K : C.Cut) : Prop where
  isMass : IsMass (D.mass K)
  col (B : BiDir) x U V :
    (D.col x B.z).deg (D.line (B.pureLine U V)) K =
    monoScore (D.mass K) x U + (D.col x B.z).deg D.base K
  lens (B : BiDir) (l : Lens I) U V :
    (D.lens l B.z).deg (D.line (B.pureLine U V)) K =
    l.value (D.mass K) U + (D.lens l B.z).deg D.base K

end Scene

/-- Theorem interface stating that every invariant cut has a mass. -/
class MassTheorem : Prop where
  holds {C : Sheet} [C.Ab] [C.Length] [C.Complete] [C.Linear KB]
    {S : Shell C} {β : Beta} {I : Type} [Fintype I] [DecidableEq I]
    {D : Scene S β I} {K} : D.Invariant K → D.HasMass K

end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
