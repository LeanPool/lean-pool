/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Tail
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Couple.Slot
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Output
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Coupling.Scales
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.ProductDefs

/-! # Grids and anchored objects after freezing a slot -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet

namespace Couple

/-- Standard sheet context for this stage of the proof. -/
class Ambient (C : Sheet) where
  /-- The `Length` structure on the sheet `C`. -/
  [length : C.Length]
  [complete : C.Complete]
  [honestMeets : C.HonestMeets]
  /-- The `Ab` structure on the sheet `C`. -/
  [ab : C.Ab]
  /-- The tensor structure on the sheet `C`. -/
  [tensor : C.Tensor]
  /-- The `Rectangle` structure on the sheet `C`. -/
  [rectangle : C.Rectangle]
  [productLength : C.ProductLength]
  [biexact : C.Biexact]
  /-- The `KB`-linear structure on the sheet `C`. -/
  [linear : C.Linear KB]
  [compatible : C.Compatible KB]
  scales : Scales C

attribute [instance_reducible] Ambient.length Ambient.ab Ambient.tensor Ambient.rectangle
  Ambient.linear

attribute [scoped instance] Ambient.length Ambient.complete Ambient.honestMeets Ambient.ab
  Ambient.tensor Ambient.rectangle Ambient.productLength Ambient.biexact
  Ambient.linear Ambient.compatible

/-- Wrap the individual assumptions. -/
abbrev ambient {C : Sheet} [C.Length] [C.Complete] [C.HonestMeets] [C.Ab] [C.Tensor]
    [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB]
    (h : Scales C) : Ambient C where
  scales := h

end Couple

open Couple

variable {T : Tower} {C : Sheet} {k : Kinds}

namespace Grid

variable (W : Grid T C) (L R : Slot k)

open scoped Classical in
/-- After freezing a slot (at its anchor and test width). -/
def after : Grid T C := W.freeze L.anchor L.width

open scoped Classical in
/-- Value at anchor. -/
abbrev anchorOb : C.Ob := W.X L.anchor L.width

open scoped Classical in
theorem anchorOb_after : (W.after L).anchorOb R = W.anchorOb (L+R) := rfl

open scoped Classical in
/-- Evaluation of empty sections at anchor. -/
def evalAt : C.Arr :=
  (W.sections L.shape).res ∅ L.anchor L.width

open scoped Classical in
/-- Empty section cut in anchor. -/
def sectionCut : C.Cut :=
  (W.evalAt L).im

variable [C.Length]

open scoped Classical in
/-- Mass (with this slot normalization). -/
def massAt : ℝ := (W.anchorOb L).rk

open scoped Classical in
theorem massAt_after : (W.after L).massAt R = W.massAt (L+R) := rfl

open scoped Classical in
/-- Density: how much of the anchor comes from compatible sections. -/
def dens : ℝ :=
  W.vol L.shape ∅ L.width / W.massAt L

open scoped Classical in
/-- Response to a test with active slot L and spectator slot R. -/
def response : ℝ := (W.after R).dens L

variable [C.Linear KB]

open scoped Classical in
/-- Sound (but possibly mass zero). -/
structure Sound : Prop extends W.Good L.shape L.pair (W.massAt L) where
  ind : L.Independent

open scoped Classical in
/-- Runs at a slot. -/
structure Runs : Prop extends W.Sound L where
  pos : 0 < W.massAt L

end Grid

namespace PadGrid

variable (W : PadGrid T C)

open scoped Classical in
/-- Ground grid, i.e., without padding. -/
abbrev ground : Grid T C := W.grid ∅

open scoped Classical in
/-- After freezing a slot. -/
def after (L : Slot k) : PadGrid T C := W.freeze L.anchor L.width

open scoped Classical in
theorem grid_after (L : Slot k) (s : Finset ℕ) :
    (W.after L).grid s = (W.grid s).after L := rfl

open scoped Classical in
theorem ground_after (L : Slot k) :
    (W.after L).ground = W.ground.after L := rfl

variable [C.Length] [C.Linear KB]

open scoped Classical in
/-- Conditions on trailing grids needed for conditioning padded systems. -/
structure Trailing [C.Tensor] (k : Kinds) (p : Finset ℕ) : Prop extends W.Tail k false p where
  kind : k.Mono false p

variable [C.Tensor]
variable (p : Finset ℕ) (Y : PadGrid T C) (L : Slot k)

open scoped Classical in
/-- Sound (but possibly mass zero). -/
structure Sound : Prop extends W.Good L.shape L.pair p Y (W.ground.massAt L) where
  ind : L.Independent
  apart : L.shape.Apart (k.coord p)
  trail : Y.Trailing k p

open scoped Classical in
/-- Runs at a slot. -/
structure Runs : Prop extends W.Sound p Y L where
  pos : 0 < W.ground.massAt L

end PadGrid

end OAI.NumberTheory.BSD.RADCOM.C05
