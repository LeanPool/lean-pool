/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Fam.Robust
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.KB

/-!
# Vertical port: a family and a choice of vertical frame
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Ferry
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Linear KB]

/-- A family in one frame. -/
structure Port (S : Shell C) (W : C.Ob) (X : AG.Space KB) where
  /-- The operator family on `W` over `X` underlying the port. -/
  op : Op W X
  /-- The shapes chosen on the shell `S`. -/
  q : S.Shapes
  /-- The base frame of the shell chosen for the port. -/
  base : S.F

namespace Port

variable {S : Shell C} {W : C.Ob} {X : AG.Space KB} (p : Port S W X)

/-- Generic section action, in default family gauges throughout. -/
def sect (L M : AG.Line X) (s : X.Fn) : C.Arr :=
  (p.op.val (p.op.lframe L) (p.op.lframe M) s).arr

theorem sect_on (L M : AG.Line X) (s : X.Fn) : p.sect L M s :ₒ W ⟶ W :=
  (p.op.val _ _ _).on

@[simp]
theorem src_sect (L M : AG.Line X) (s : X.Fn) : (p.sect L M s).src = W :=
  (p.sect_on ..).src

@[simp]
theorem tgt_sect (L M : AG.Line X) (s : X.Fn) : (p.sect L M s).tgt = W :=
  (p.sect_on ..).tgt

/-- A vertical actor-commuting integral endomorphism. -/
structure Acts (c : Chart S ℝ) (f : C.Arr) : Prop where
  integral : c.Integral p.base p.base f
  comm (a : p.op.A) : (p.op.act a).arr ⊚ f = f ⊚ (p.op.act a).arr

variable [C.Ab]

/-- Frame evaluating the line, over W. -/
def ev (L : AG.Line X) : S.F :=
  p.op.objL p.q p.base L (p.op.lframe L)

/-- Robust at this frame. -/
def Valid (c : Chart S ℝ) : Prop :=
  p.op.Robust c p.q p.base

namespace Valid

variable {p} {c : Chart S ℝ} (h : p.Valid c)
include h

theorem robust : p.op.Robust c p.q p.base := h

theorem good : p.op.Good c p.q p.base := h.robust.good

theorem rational : p.op.Rational c p.base := h.robust.rational

theorem law : c.Law := h.good.law

theorem ok : S.Ok p.base := h.good.ok

theorem eta : S.η p.base = W := h.good.eta

theorem ev_ok (L) : S.Ok (p.ev L) := h.good.ok_objL (p.op.lframe_spec L)

theorem ev_eta (L) : S.η (p.ev L) = W := h.good.eta_objL

end Valid
end Port

/-- Integration-compatible retract between frames. -/
def Retracted {S : Shell C} (c : Chart S ℝ) (F B : S.F) : Prop :=
  ∃ i r : C.Arr, c.Integral F B i ∧ c.Integral B F r ∧ r ⊚ i = (S.η F).id

end OAI.NumberTheory.BSD.RADCOM.C11.Ferry
