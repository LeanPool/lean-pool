/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Desk.Concert
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Flux.Template

/-! # Desk scoring -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX

open XTR Flux

variable {G G' : Scale} {k : Sig G} {k' : Sig G'} {C : HX G k} {C' : HX G' k'}
variable {V : C.Obj} {W : C'.Obj}

/-- The scale through which emit lengths are transferred. -/
abbrev receipt := SlackS 600000000

/-- Nondecreasing transfer of cuts preserving meet lengths. -/
structure Forwards {N : Type} (x : N → V.Sub) (y : N → W.Sub) : Prop where
  bot {i} : x i = ⊥ → y i = ⊥
  top {i} : x i = ⊤ → y i = ⊤
  mono {i j} : x i ≤ x j → y i ≤ y j
  dim (i j) :
    ((y i ⊓ y j).dim / W.dim).val =ₐ[receipt.v] ((x i ⊓ x j).dim / V.dim).val

/-- Good templates furnish ray certificates on transferred spaces. All
cuts are legally witnessed by transferred emits. -/
def Reads (p : Concert) (t : Template C) :=
  ∀ {V : C.Obj} (u : t.N → V.Sub), Legal u → 1 ≤ V.dim → t.penalty u ≤ V.dim / 100 →
  ∀ {k' : Sig receipt} {C' : HX receipt k'} {W : C'.Obj} (y : t.N → W.Sub),
    Legal y → W.dim = 1 → Forwards (t.emit u) y →
    ∃ (book : p.Book W) (sel : Temp p.I → Lane p.I lanes → ℝˢ → t.N),
      Legal sel ∧
      ∀ v l a, y (sel v l a) = (book.flag v l).cut a

/-- XTR-side target. -/
def SheetMusic :=
  ∀ {G : Scale}, receipt ≤ G → ∀ {k : Sig G} (C : HX G k) (p : Concert),
    ∃ t : Template C, Reads p t

end OAI.NumberTheory.EllipticRank.Desk
