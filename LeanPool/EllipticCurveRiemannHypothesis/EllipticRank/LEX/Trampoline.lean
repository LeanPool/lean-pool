/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.LEX.Tap
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.LEX.Seat

/-! # Trampoline estimates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

open scoped Classical in
/-- Inputs for one instance of simultaneous padding. Think of the depth pair (m,b)
as the fuel depth and resulting offset. Only three forward propagations are used. -/
structure Trampoline {X Y F : Type} [AddCommGroup X] [AddCommGroup Y]
    {fuel : Station E.C F} (f : E.Seat fuel) (p : Station E.C X)
    (x : E.Ω → X) (y : E.Ω → Y) (yp : E.Seat p → E.Ω → Y)
    (m b cap loss ε : ℝ) : Prop where
  xknown (τ : E.Trace) : τ.Live (tap x + tap f.sym) y
  pknown (z : E.Seat p) (τ : E.Trace) : τ.Live (tap z.sym + tap f.sym) (yp z)
  copy (z : E.Seat p) (τ : E.Trace) :
    τ.May (tap (x + z.sym) 1) (tap (x + z.sym)) cap
  forward (z : E.Seat p) (τ : E.Trace) :
    τ.May (tap (y + yp z) (1 + b)) (tap (x + z.sym) 1 + tap f.sym m) ε
  up (z : E.Seat p) (τ : E.Trace) :
    τ.May (tap (yp z) 1) (tap z.sym 1 + tap f.sym) ε
  down (z : E.Seat p) (τ : E.Trace) :
    τ.May (tap (yp z) (-(1 + b))) (tap z.sym (-1) + tap f.sym (-m)) ε

  active (z : E.Seat p) (h : f.root ≠ z.root) :
    cap ≤ (Trace.start {f.root, z.root}).H (tap z.sym + tap f.sym) (yp z) + loss

open scoped Classical in
/-- Result promised on a trampoline. -/
def Bounce {X Y F : Type} {fuel : Station E.C F} (f : E.Seat fuel)
    (x : E.Ω → X) (y : E.Ω → Y) (m b err : ℝ) : Prop :=
  ∀ (τ : E.Trace) (_ : f.root ∉ τ.roots) (A : Exact E.Ω),
    τ.Good (A + tap x) →
    τ.p (A + tap x 1) + m * E.rate fuel ≤
      (τ.enlarge {f.root}).p (A + tap x + tap f.sym m + tap y (1 + b)) + err

/- Target (proved in `Bounce`): Trampoline.bounce : Bounce f x y m b (loss + 3*ε). -/

end Env
end OAI.NumberTheory.EllipticRank.LEX
