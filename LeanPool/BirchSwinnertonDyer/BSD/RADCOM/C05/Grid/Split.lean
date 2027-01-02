/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Core
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Ops

/-!
# Padding

Interface for padding a grid by trailing axes.
At each level (subset of allowed padding axes) we have a grid on the sum of
the main shape and the padding shape for the level. We have splitting
isomorphisms for two disjoint levels `a`, `b`: the value at level `a`, times the
trailing value at level `b`, identifies with the value at level `a ∪ b`. This is
specified for the case of node faces (point or curve) on both sides and at most
one curve. The splitting must respect the grid structure after freezing either
side at a point, and it must associate on points.

In applications the main shape sums directly with the total padding shape.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.PadGrid

open Sheet

variable {T : Tower} {C : Sheet} {k : Kinds} (W : PadGrid T C)

open scoped Classical in
/-- Splitting isomorphisms for padding. -/
structure Split [C.Tensor] (s : Shape k) (rw : Bool) (p : Finset ℕ) (Y : PadGrid T C) :
    Prop where
  left {a b F A} :
    a ⊆ p → b ⊆ p → Disjoint a b →
    (s + k.coord a).Point F → (s + k.coord a).Valid rw A →
    ((Y.grid b).tensorLeft ((W.grid a).X F A)).Iso ((k.coord b).dom rw)
      ((W.grid (a ∪ b)).freeze F A) (fun G B => W.mul a b F G A B)
  right {a b G B} :
    a ⊆ p → b ⊆ p → Disjoint a b →
    (k.coord b).Point G → (k.coord b).Valid rw B →
    ((W.grid a).tensorRight ((Y.grid b).X G B)).Iso ((s + k.coord a).dom rw)
      ((W.grid (a ∪ b)).freeze G B) (fun F A => W.mul a b F G A B)
  assoc {a b c F G H A B D} :
    a ⊆ p → b ⊆ p → c ⊆ p → Disjoint a b → Disjoint a c → Disjoint b c →
    (s + k.coord a).Point F → (k.coord b).Point G → (k.coord c).Point H →
    (s + k.coord a).Valid rw A → (k.coord b).Valid rw B → (k.coord c).Valid rw D →
    W.mul (a ∪ b) c (F ∪ G) H (A + B) D ⊚ W.mul a b F G A B * ((Y.grid c).X H D).id =
      W.mul a (b ∪ c) F (G ∪ H) A (B + D) ⊚ ((W.grid a).X F A).id * Y.mul b c G H B D

/-! ## Operations -/

open scoped Classical in
/-- Freeze on left. -/
def freeze (F : Face) (A : HMat ℕ) : PadGrid T C where
  grid a := (W.grid a).freeze F A
  mul a b G H B D := W.mul a b (F ∪ G) H (A + B) D

open scoped Classical in
/-- The pad grid with all widths shifted by `A`. -/
def shift (A : HMat ℕ) : PadGrid T C where
  grid a := (W.grid a).shift A
  mul a b F G B D := W.mul a b F G (A + B) D

open scoped Classical in
/-- Scale the left. -/
def tensorLeft [C.Tensor] (X : C.Ob) : PadGrid T C where
  grid a := (W.grid a).tensorLeft X
  mul a b F G A B := X.id * W.mul a b F G A B

end OAI.NumberTheory.BSD.RADCOM.C05.PadGrid
