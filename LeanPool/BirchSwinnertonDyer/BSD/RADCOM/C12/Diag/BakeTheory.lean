/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Oven
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Diag.Bake
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.Diag
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.Neutral
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Coh.LinearDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Section.OptimalDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Diagram retention

`Bake` furnishes ovens. This file specifies the task of proving it,
in just the setting needed (horizontal or vertical, identity-base).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Diag
open Sheet Coh C12

variable {ι : Type 1} {U : Ultrafilter ι}
variable {W D : Coh} [W.Here] {G : QGroup}
variable (T : Tower)

/-- Use Bake as retention criterion. -/
def Flavor.oven {L : Joint U W D} {Z : Type 1} [One Z]
    (S : Flavor (Strong.id W) L Z) : Oven T D Z := ⟨fun F => Bake S F⟩

/-- The horizontal oven obtained from the horizontal flavor along the identity. -/
abbrev horizontal (L : Joint U W D) :=
  (horiz (Strong.id W) L).oven T

/-- The vertical oven obtained from the vertical flavor of the rig. -/
abbrev Rig.vertical {L : Joint U W D} {Φ : CoreAction W G}
    (M : Rig (Strong.id W) L Φ) :=
  M.vert.oven T

variable [D.Here] [D.Linear KB]

/-- Horizontal and vertical ovens satisfying laws and heat conditions, with the vertical one stable.
-/
structure ReadyOvens {L : Joint U W D} (i : L.Const) {Φ : CoreAction W G}
    (M : Rig (Strong.id W) L Φ) : Prop where
  hor : (horizontal T L).Laws
  vert : (M.vertical T).Laws
  heat_h (Y : Tests T W.N) : (horizontal T L).Heat ((Y.push W.NIncl).push i.c)
  heat_v (Y : Tests T W.N) : (M.vertical T).Heat ((Y.push W.NIncl).push i.c)
  stable : (M.vertical T).Stable (fun z => (z.lim U).s)

/-- Theorem interface providing ready ovens for every tower and rig. -/
class BakeTheory : Prop where
  ready {ι : Type 1} {U : Ultrafilter ι} [FreeUl U]
    {W D : Coh} [W.Here] [D.Here] [D.Linear KB] {G : QGroup}
    (T : Tower) [T.Laws]
    {L : Joint U W D} [Shifted L] (i : L.Const)
    {Φ : CoreAction W G} [Φ.Optimal]
    (M : Rig (Strong.id W) L Φ) :
    ReadyOvens T i M

end OAI.NumberTheory.BSD.RADCOM.Diag
