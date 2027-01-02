/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.Pins
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.Signal
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Energy.Packet
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Volume.Edges

/-! # Individuals, atoms and atom embeddings -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10
open C09
open scoped Quaternion

variable {I I' I'' : Type}

open scoped Classical in
/-- Individual vertex querying anchors. `b` is width apart from the cost of
querying anchors: thus effective width plus internal-background cost.
`h` is full-exit prefix length (may even exceed actual width). -/
@[ext] structure Ind (I : Type) where
  /-- The signal queried at each anchor. -/
  ask : I → Signal
  /-- The nonnegative number `b`, at most `h`. -/
  b : ℝ
  /-- The full-exit prefix length, at least `b`. -/
  h : ℝ
  nonneg : 0 ≤ b
  fits : b ≤ h

open scoped Classical in
/-- The column of quaternions `(v.ask i).q` of the individual. -/
def Ind.col [Finite I] (v : Ind I) : QCol I :=
  .ofMatrix (Matrix.of fun i _ => (v.ask i).q)

open scoped Classical in
/-- The individual with its asks extended by zero along the anchor embedding `f`. -/
def Ind.map (v : Ind I) (f : I ↪ I') : Ind I' where
  ask := Function.extend f v.ask 0
  b := v.b
  h := v.h
  nonneg := v.nonneg
  fits := v.fits

open scoped Classical in
/-- Tag palette for spread vertices.
Left palette useful e.g. for installed or hidden pins. -/
abbrev Shade := ℕ ⊕ ℕ

open scoped Classical in
/-- A colored query configuration. -/
structure Atom (I : Type) where
  /-- The pin system spread over the anchors. -/
  spr : Pins I
  /-- The distinct shades tinting the spread pins. -/
  tint : spr.J ↪ Shade
  /-- The finite index type of the individuals in the atom. -/
  K : Type
  [fin : Fintype K]
  /-- The individual at each vertex. -/
  ind : K → Ind I
  /-- The distinct natural number ink of each individual. -/
  ink : K ↪ ℕ
  /-- The background edges between individuals, valued in packets. -/
  bg : Edges K Packet

open scoped Classical in
attribute [instance] Atom.fin

open scoped Classical in
/-- Induced-subatom embedding with given anchor embedding. Tags may change.
In particular widths of anchors and all retained vertices unchanged. -/
@[ext] structure AtomEmb [Finite I] (f : I ↪ I') (A : Atom I) (B : Atom I') where
  /-- The embedding of the spread pins. -/
  spr : A.spr.J ↪ B.spr.J
  /-- The embedding of the individuals. -/
  ind : A.K ↪ B.K
  cols : B.spr.mat * (QMat.select spr).adj = (QMat.select f).adj * A.spr.mat
  verts : ∀ k, B.ind (ind k) = (A.ind k).map f
  edges : ∀ k l, B.bg (ind k) (ind l) = A.bg k l

variable {A : Atom I} {B : Atom I'} {f : I ↪ I'}

open scoped Classical in
/-- An atom embedding that preserves spread tints and individual inks. -/
structure AtomEmb.Preserving [Finite I] (e : AtomEmb f A B) : Prop where
  tint : ∀ j, B.tint (e.spr j) = A.tint j
  ink : ∀ k, B.ink (e.ind k) = A.ink k

open scoped Classical in
/-- Auxiliary vertices exhausted. -/
structure AtomEmb.Full [Finite I] (e : AtomEmb f A B) : Prop where
  spr : Function.Surjective e.spr
  ind : Function.Surjective e.ind

open scoped Classical in
/-- The atom pushed forward along the anchor embedding `f`. -/
@[instance_reducible]
def Atom.map [Finite I] (A : Atom I) (f : I ↪ I') : Atom I' where
  spr := A.spr.map f
  tint := A.tint
  K := A.K
  ind k := (A.ind k).map f
  ink := A.ink
  bg := A.bg

open scoped Classical in
/-- Atom consisting entirely of a colored pin list. -/
@[instance_reducible]
def Pins.atom (P : Pins I) (t : P.J ↪ Shade) : Atom I where
  spr := P
  tint := t
  K := Empty
  ind := Empty.elim
  ink := Function.Embedding.ofIsEmpty
  bg := 0

open scoped Classical in
/-- Individual-only atom. -/
@[instance_reducible]
def Atom.ofInd {K : Type} [Fintype K] (v : K → Ind I) (t : K ↪ ℕ)
    (b : Edges K Packet) : Atom I where
  spr := .empty I
  tint := show Empty ↪ _ from Function.Embedding.ofIsEmpty
  K := K
  ind := v
  ink := t
  bg := b

open scoped Classical in
/-- Singleton-individual atom. -/
@[instance_reducible]
def Ind.atom (v : Ind I) (t : ℕ) : Atom I :=
  .ofInd (K := Unit) (fun _ => v) ⟨fun _ => t, fun _ _ _ => Subsingleton.elim ..⟩ 0

open scoped Classical in
/-- Recoloring. -/
@[instance_reducible]
def Atom.recolor (A : Atom I) (t : A.spr.J ↪ Shade) (k : A.K ↪ ℕ) : Atom I :=
  { A with tint := t, ink := k }

open scoped Classical in
/-- Colors of plug positions. -/
inductive Hue
| anc (tag : ℕ)
| spr (tag : Shade)
| ind (tag : ℕ)
| extra (tag : ℕ)
deriving DecidableEq

open scoped Classical in
/-- Uncolored index for anchor/exit object. For spread exits width is per leaf. -/
inductive Plug
| anc
| spr (width : NW → ℝ) (r : ℝ)
| ind (width : NW → ℝ) (l r : ℝ)

end OAI.NumberTheory.BSD.RADCOM.C10
