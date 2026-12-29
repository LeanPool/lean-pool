/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.FactorDef
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.Embed
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.Setup
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.Spectator
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.Amplify

/-! # Consequences of `Amplifier` -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

variable {P : Type} {ν : P → ℝ}

/-- Amplified stage over S. -/
structure Exhibit (S : Stage ν) where
  X : Web S.F
  [lat : Lat X]
  [blocks : Blocks X]
  [cone : Conic X]
  [tight : AllTight X]
  [trivialCenter : TrivialCenter X]
  setup : Setup X (fun v => (S.Y v).amp) ν
  gen : Emb S.X X
  gen_law : gen.Law
  out : Emb X S.X.amp
  out_law : out.Law
  triangle {A} (x : S.X A) : out (gen x) = S.X.inc x

  R_gen {A} (v : P) (x : S.X A) :
    setup.stage.R v (gen x) = (S.Y v).inc (S.R v x)
  height {A} (x : S.X A) : setup.stage.h (gen x) ≤ S.h x
  factor : HeightFactor setup.stage

namespace Exhibit

variable {S : Stage ν} (d : Exhibit S)

abbrev stage : Stage ν := d.setup.stage

lemma solar {A} (v : P) (x : S.X A) :
    d.stage.R v (d.gen x) = (S.Y v).inc (S.R v x) :=
  d.R_gen ..

end Exhibit

end OAI.NumberTheory.HeckeWeil.G
