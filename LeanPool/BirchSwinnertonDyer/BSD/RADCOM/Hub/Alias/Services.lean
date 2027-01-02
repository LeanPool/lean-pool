/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Strong.Comp

/-!
# External inputs to alias argument

* Slope reflection via Strong API (#51): Reg recovered from pressure
  equalities, and flag tilts preserved.
* Spectators via Spect API (#1): transport through equivalence, compose,
  transport along isomorphisms.

We'll supply via those imports separately.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Alias

open Sheet

/-- Hypothesis class: strong maps reflect regularity of cuts and yield tilt compatibility. -/
class Reflection : Prop where
  reg {W V : Coh} [W.Core] [V.Core] (F : Strong W V) {A U} :
    W.Host A U → V.Reg (F.c.ob A) (F.g.cut U) → W.Reg A U
  tilt {W V : Coh} [W.Strict] [W.Metric] [V.Core] (F : Strong W V) :
    W.TiltCompat

/-- Hypothesis class: the spectator property holds for equivalences and is closed under composition
and monoidal isomorphism. -/
class Spectators : Prop where
  equiv {W V : Coh} [W.Core] [V.Core] (F : Strong W V) :
    F.g.IsEquiv → F.Spect
  comp {W V Z : Coh} [W.Core] [V.Core] [Z.Core] (F : Strong V Z) (G : Strong W V) :
    F.Spect → G.Spect → (F.comp G).Spect
  iso {W V : Coh} [W.Core] [V.Core] (F G : Strong W V) (α : F.g.Trans G.g) :
    α.IsIso → α.Monoidal → F.Spect → G.Spect

end OAI.NumberTheory.BSD.RADCOM.Coh.Alias
