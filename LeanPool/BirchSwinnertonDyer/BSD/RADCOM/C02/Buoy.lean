/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Listen
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Anchor

/-! # Buoys and their anchored values in a room -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil AR G

open OAI.NumberTheory.HeckeWeil.Ent

variable {F : Frame} [Copies F]

/-- Template for ray anchors among specified signals. -/
structure Buoy (s : Scale) (S : Signals F) where
  /-- The recoding of the scale's frame into the frame of the signals. -/
  r : Recode (frame s) F
  /-- The anchor signal on the recoded register of `A`, of nonpositive cost. -/
  anchor (A : Reg s) : S.Var (r A)
  free (A : Reg s) : S.cost (anchor A) ≤ 0

variable {s : Scale} {S : Signals F}

/-- The path in room `m` obtained by playing the anchor of the buoy `b` on register `A`. -/
abbrev Buoy.atRoom (b : Buoy s S) (m : Room S)
    (A : Reg s) : ℝ → m.W (b.r A) :=
  m.play (b.anchor A)

/-- The anchor laws hold in room `m` for the buoy's anchored paths, with the nonnegativity
predicate. -/
abbrev Buoy.Holds (b : Buoy s S) (m : Room S) : Prop :=
  AnchorLaws b.r (b.atRoom m) (0 ≤ ·)

end OAI.NumberTheory.BSD.RADCOM.C02
