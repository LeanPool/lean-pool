/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Post.World
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Ops
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Laws

/-!
# Good worlds

The axioms of a world, and the right action of a world on a grid.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.World
open Sheet

variable {T : Tower} {C : Sheet} [C.Tensor] (W : World T C)

open scoped Classical in
/-- Right action of W on grid P over scope r. -/
structure Action (r : Scope) (P : PadGrid T C) : Prop where
  left {t u F A} :
    W.On r t F A → W.Has u → Disjoint t u →
    ((W.grid u).tensorLeft ((P.grid t).X F A)).Iso (W.dom u)
      ((P.grid (t ∪ u)).freeze F A) (fun G B => P.mul t u F G A B)
  right {t u G B} :
    r.axes t → W.At u G B → Disjoint t u →
    ((P.grid t).tensorRight (W.X u G B)).Iso (W.domain r t)
      ((P.grid (t ∪ u)).freeze G B) (fun F A => P.mul t u F G A B)
  mul_unit {t F A} :
    W.On r t F A → P.mul t ∅ F ∅ A 0 = ((P.grid t).X F A).id
  assoc {t u v F G H A B D} :
    W.On r t F A → W.At u G B → W.At v H D →
    Disjoint t u → Disjoint t v → Disjoint u v →
    P.mul (t ∪ u) v (F ∪ G) H (A + B) D ⊚ P.mul t u F G A B * (W.X v H D).id =
      P.mul t (u ∪ v) F (G ∪ H) A (B + D) ⊚ ((P.grid t).X F A).id * W.mul u v G H B D

open scoped Classical in
/-- World axioms. Use the self-action as `W.action`. -/
class Good [C.Linear KB] [C.Length] : Prop where
  infinite (c : Bool) : {i ∈ W.pool | W.k i = c}.Infinite
  regular {s} : W.Has s → (W.grid s).Regular (W.dom s)
  cuts {s} : W.Has s → (W.grid s).Cuts (W.dom s)
  rk {s F A} :
    W.At s F A → (W.X s F A).rk = (HMat.diagId s).capacity F.cost A
  action : W.Action W.all W.toPadGrid
  unit : W.X ∅ ∅ 0 = 1
  comm {s t F G A B} :
    W.At s F A → W.At t G B → Disjoint s t →
    W.mul t s G F B A ⊚ (W.X s F A).swap (W.X t G B) = W.mul s t F G A B

variable {W} {r : Scope} {P : PadGrid T C}
  {s t : Finset ℕ} {F G : Face} {A B : HMat ℕ}

open scoped Classical in
theorem Action.on (h : W.Action r P) (hF : W.On r s F A) (hG : W.At t G B)
    (hd : Disjoint s t) :
    P.mul s t F G A B :ₒ (P.grid s).X F A * W.X t G B ⟶ (P.grid (s ∪ t)).X (F ∪ G) (A + B) :=
  (h.left hF hG.axes hd).on hG.face hG.valid

open scoped Classical in
theorem Action.iso (h : W.Action r P) (hF : W.On r s F A) (hG : W.At t G B)
    (hd : Disjoint s t) : (P.mul s t F G A B).Iso :=
  (h.left hF hG.axes hd).iso hG.face hG.valid

/-! Wrappers for the good world class projections, taking W explicitly. -/

variable (W) [C.Linear KB] [C.Length] [h : W.Good]
include h

open scoped Classical in
theorem infinite (c : Bool) : {i ∈ W.pool | W.k i = c}.Infinite :=
  h.infinite c

open scoped Classical in
theorem regular (hs : W.Has s) : (W.grid s).Regular (W.dom s) :=
  h.regular hs

open scoped Classical in
theorem cuts (hs : W.Has s) : (W.grid s).Cuts (W.dom s) :=
  h.cuts hs

open scoped Classical in
theorem rk (hF : W.At s F A) :
    (W.X s F A).rk = (HMat.diagId s).capacity F.cost A :=
  h.rk hF

open scoped Classical in
theorem action : W.Action W.all W.toPadGrid := h.action

open scoped Classical in
theorem unit : W.X ∅ ∅ 0 = 1 := h.unit

open scoped Classical in
theorem comm (hF : W.At s F A) (hG : W.At t G B) (hd : Disjoint s t) :
    W.mul t s G F B A ⊚ (W.X s F A).swap (W.X t G B) = W.mul s t F G A B :=
  h.comm hF hG hd

end OAI.NumberTheory.BSD.RADCOM.C05.World
