/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.First.Matrix
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.First.Arrow
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Slot.BoxDefs
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Frobenius

/-!
# The first tapes

One component system with matrices, restriction packets and local action; the
data below. See further files in this directory for classes of laws.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Tape OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil OAI.NumberTheory.HeckeWeil.AR
    First

/-- Place weights for the entropy system. -/
abbrev First.tapeWeight (F : NF) : FinPlace F → ℝ := fun _ => (absDeg F)⁻¹

/-- Data of a component first system. -/
structure First where
  /-- The ambient field for places. -/
  big : NF
  /-- The coefficient field for tapes, Galois. -/
  K : NF
  le : K ≤ big
  [galois : IsGalois ℚ K]
  /-- Rank units for dimensions. -/
  M : WeightPlan
  /-- Tape of given dimensions and width (meaningful at nonnegative widths). -/
  arith : Dim M → ℝ → Arith.{1} (tapeWeight big)
  /-- Integral action of a matrix. Needs bounds for composition. -/
  mat {d e : Dim M} : IMat d e → (w u : ℝ) → Arrow (arith d w) (arith e u)
  /-- Packet. -/
  slot (d : Dim M) (w : ℝ) (B : Box) (g : Gal(K/ℚ)) : (arith d w).L
  /-- Local restriction on a packet at a place and duration. -/
  beta (d : Dim M) (w : ℝ) (B : Box) (g : Gal(K/ℚ))
      (v : FinPlace big) (t : ℝ) : Win ((arith d w).Y v) t
  /-- Local action on digit coordinates for p. -/
  radial {d e : Dim M} (A : IMat d e) (w : ℝ) (v : FinPlace big) (t : ℝ) :
    Pull (Win ((arith d w).Y v) t) (Win ((arith e w).Y v) t)

attribute [instance] First.galois

namespace First

variable (T : First)

/-- The Galois group of `T.K` over `ℚ`. -/
abbrev Color := Gal(T.K/ℚ)
/-- The finite places of the field `T.big`. -/
abbrev Place := FinPlace T.big

/-- The embedding of `T.K` obtained by restricting the embedding of the place `v`. -/
def emb (v : T.Place) : FinEmb T.K v.1 := v.2.comp (NF.incl T.le).toRingHom

/-- Frobenius acting on colors on the left. -/
def frob (v : T.Place) : T.Color := frobeniusAt (T.emb v)

/-- The lattice `L` of the arithmetic data of dimension `d` and width `w`. -/
abbrev L (d : Dim T.M) (w : ℝ) := (T.arith d w).L

/-- Rank multiplier of the tape. -/
def factor (d : Dim T.M) : ℝ := d.ratio * absDeg T.K

/-- Tape identity, possibly dropping width. -/
def drop (d : Dim T.M) (w u : ℝ) := T.mat (IMat.one d) w u

variable {d : Dim T.M}

variable (w : ℝ) (B : Box) (g : T.Color)

/-- Represent a good row space in a packet. -/
def cyl (S : Row d) : T.L d w :=
  ⨆ (e) (A : IMat e d) (W) (_ : w ≤ W) (_ : A.Small T.K (W - w))
      (_ : ∀ᶠ i in limFilter, A.row i = S i),
    (T.mat A W w).map (T.slot e W B g)

/-- Represent a portrait, varying good row spaces by age. -/
def paint (S : ℝ → Row d) : T.L d w :=
  ⨆ u ∈ Set.Ioc 0 B.h, T.cyl w (B.band.box u) g (S u)

end First
end OAI.NumberTheory.BSD.RADCOM
