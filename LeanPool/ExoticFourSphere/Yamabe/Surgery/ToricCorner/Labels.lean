/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Local corner sector labels

The estimates use only sector coordinates (positive quadrant), side decorations,
and the developed linear coordinates supplied by the topology.
-/

namespace ExoticFourSphere

@[expose] public section
namespace Yamabe.Surgery.ToricCorner

/-- Depth class for interpolation along a sector ray. -/
inductive PitchClass
| deep | ordinary | special
deriving DecidableEq

/-- The bend with `neg`. -/
inductive Bend
| neg | zero | pos
deriving DecidableEq

/-- The integer displacement sign associated with the bend. -/
def Bend.int : Bend → ℤ
| neg => -1
| zero => 0
| pos => 1

/-- The real displacement sign associated with the bend. -/
def Bend.d : Bend → ℝ
| neg => -1
| zero => 0
| pos => 1

/-- Scale defined by `1 / (1 - b.d/2)`. -/
noncomputable def Bend.scale (b : Bend) : ℝ := 1 / (1 - b.d/2)

/-- Source sector accommodates the metric angular shear. -/
structure Seam where
  /-- Bend of `Seam`, of type `Bend`. -/
  bend : Bend
  /-- Source of `Seam`, of type `Bool`. -/
  source : Bool
deriving DecidableEq

/-- Rev defined by `⟨s.bend, !s.source⟩`. -/
def Seam.rev (s : Seam) : Seam := ⟨s.bend, !s.source⟩

/-- Amt defined by `if s.source then s.bend.d else 0`. -/
def Seam.amt (s : Seam) : ℝ := if s.source then s.bend.d else 0

/-- Data for ray consisting of `seam`, `pace`. -/
structure Ray where
  /-- Seam of `Ray`, of type `Seam`. -/
  seam : Seam
  /-- Pace of `Ray`, of type `PitchClass`. -/
  pace : PitchClass
deriving DecidableEq

/-- Rev defined by `⟨r.seam.rev,r.pace⟩`. -/
def Ray.rev (r : Ray) : Ray := ⟨r.seam.rev,r.pace⟩

/-- Valid defined by `r.pace = .special → r.seam.bend = .zero`. -/
def Ray.Valid (r : Ray) : Prop := r.pace = .special → r.seam.bend = .zero
deriving Decidable

/-- Label on one quadrant. x-ray means pinning in x, i.e. ray x=0.

`frame` maps quadrant column momenta into the global developed plane at
a non-exceptional corner only (give any frame if `exc`).
-/
structure Sector where
  /-- X of `Sector`, of type `Ray`. -/
  x : Ray
  /-- Y of `Sector`, of type `Ray`. -/
  y : Ray
  /-- Frame of `Sector`, of type `Matrix (Fin 2) (Fin 2) ℤ`. -/
  frame : Matrix (Fin 2) (Fin 2) ℤ
  /-- The exceptional of `Sector`, with type `Bool := false`. -/
  exceptional : Bool := false

/-- The transition across x=0 to the adjacent quadrant, in corresponding
coordinate order (pin x, transverse y). -/
def Bend.crossZ (b : Bend) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![-1, 0; b.int, 1]

/-- Cross defined by `!![-1, 0; b.d, 1]`. -/
def Bend.cross (b : Bend) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1, 0; b.d, 1]

/-- Switch z defined by `!![0,1;1,0]`. -/
def switchZ : Matrix (Fin 2) (Fin 2) ℤ := !![0,1;1,0]

/-- Switch defined by `!![0,1;1,0]`. -/
def switch : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;1,0]

/-- Swap defined by `⟨s.y,s.x,s.frame * switchZ,s.exceptional⟩`. -/
def Sector.swap (s : Sector) : Sector := ⟨s.y,s.x,s.frame * switchZ,s.exceptional⟩

/-- Basis defined by `.of fun i j => s.frame i j`. -/
noncomputable def Sector.basis (s : Sector) : Matrix (Fin 2) (Fin 2) ℝ :=
  .of fun i j => s.frame i j

/-- The valid with `x`, `y`, `deep_x_of_special_y`, `deep_y_of_special_x`, `exceptionalX`. -/
structure Sector.Valid (s : Sector) : Prop where
  x : s.x.Valid
  y : s.y.Valid
  deep_x_of_special_y : s.y.pace = .special → s.x.pace = .deep
  deep_y_of_special_x : s.x.pace = .special → s.y.pace = .deep
  exceptionalX : s.exceptional = true → s.x.seam.bend = .zero ∧ s.x.pace = .ordinary
  exceptionalY : s.exceptional = true → s.y.seam.bend = .zero ∧ s.y.pace = .ordinary
  small : ∀ i j, |s.frame i j| ≤ 3
  det : |s.frame 0 0 * s.frame 1 1 - s.frame 0 1 * s.frame 1 0| = 1

/-- The match with `ray`, `frame`. -/
structure Sector.Match (s t : Sector) : Prop where
  ray : t.x = s.x.rev
  frame : t.frame * s.x.seam.bend.crossZ = s.frame

/-- The fits with `ray`, `exceptional`, `frame`. -/
structure Sector.Fits (s t : Sector) : Prop where
  ray : t.x = s.x.rev
  exceptional : t.exceptional = s.exceptional
  frame : s.exceptional = false → t.frame * s.x.seam.bend.crossZ = s.frame

end Yamabe.Surgery.ToricCorner

end

end ExoticFourSphere
