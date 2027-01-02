/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Engine.Dye
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism

/-! # Stages: numerator and denominator subobjects and subquotients -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism

open HX DeskTheory

namespace Boat
open Params
variable (z : Boat)

/-- Presentation of a hot object on the standard wire. -/
structure Stage where
  /-- The numerator zone of `z.w`, containing `den`. -/
  num : z.H.Zone z.w
  /-- The denominator zone of `z.w`, contained in `num`. -/
  den : z.H.Zone z.w
  le : den ≤ num

namespace Stage
variable {z}

instance : Law z.Stage (z.H.zoneSpace.prod z.H.zoneSpace) :=
  Law.pull (fun X => (X.num,X.den))

instance : AllLegal z.Stage := ⟨fun X I => ⟨legal_all X.num I,legal_all X.den I⟩⟩

@[legal] lemma legal_mk : Legal (mk (z := z)) := by
  legal_intro I x hx y hy l hl; exact ⟨hx,hy⟩

@[legal] lemma legal_num : Legal (num (z := z)) := legal_fun (fun _ _ h => h.1)
@[legal] lemma legal_den : Legal (den (z := z)) := legal_fun (fun _ _ h => h.2)

/-- The object presented by the stage, namely the subquotient of `z.w` given by numerator and
denominator. -/
@[reducible] def obj (X : z.Stage) : z.H.Obj := ⟨z.w,X.num,X.den,X.le⟩

/-- The type of subobjects of the object presented by the stage. -/
abbrev Sub (X : z.Stage) := X.obj.Sub
/-- The type of elements of the object presented by the stage. -/
abbrev El (X : z.Stage) := X.obj.El
/-- The view of the stage's object. -/
abbrev view (X : z.Stage) {o} := X.obj.view (s := o)
/-- The dimension of the stage's object. -/
abbrev dim (X : z.Stage) := X.obj.dim

@[legal] lemma legal_obj : Legal (obj (z := z)) := by unfold obj; legal

/-- The stage presenting the subobject `U`: numerator `U.zone` over the same denominator. -/
@[reducible] def sub (X : z.Stage) (U : X.Sub) : z.Stage :=
  ⟨U.zone,X.den,U.lo⟩
/-- The stage presenting the quotient by `U`: the same numerator over denominator `U.zone`. -/
@[reducible] def quo (X : z.Stage) (U : X.Sub) : z.Stage :=
  ⟨X.num,U.zone,U.hi⟩

@[legal] lemma legal_sub : Legal (sub (z := z)) := by unfold sub; legal
@[legal] lemma legal_quo : Legal (quo (z := z)) := by unfold quo; legal

end Stage

variable {z} [Fair z] {p : HPrime}

/-- The stage embeds into land interval [K,L]. -/
structure Fits (X : z.Stage) (K L : z.soil p) : Prop where
  hp : z.Has p
  low : z.sea ≤ K
  le : K ≤ L
  cover : L ≤ K ⊔ z.earth
  num : X.num ≤ z.hot L
  den : X.num ⊓ z.hot K = X.den

/-- The stage models the entire interval. -/
structure Model (X : z.Stage) (K L : z.soil p) : Prop extends Fits X K L where
  fills : X.num ⊔ z.hot K = z.hot L

variable (z)

/-- Canonical model -/
def theater (K L : z.soil p) : z.Stage :=
  ⟨z.hot L,z.hot L ⊓ z.hot K, inf_le_left⟩

omit [Fair z] in
@[legal] lemma legal_theater : Legal (fun p => z.theater (p := p)) := by unfold theater; legal

variable {K L : z.soil p}

lemma theater_model (hp : z.Has p) (low : z.sea ≤ K) (le : K ≤ L) (cover : L ≤ K ⊔ z.earth) :
    Model (z.theater K L) K L where
  hp := hp
  low := low
  le := le
  cover := cover
  num := le_rfl
  den := rfl
  fills := sup_of_le_left (z.hot_mono hp low le)

variable {z} {X : z.Stage}

namespace Fits
variable (h : Fits X K L)
include h
omit [Fair z] in
lemma high : z.sea ≤ L := h.low.trans h.le

lemma master : X.num ≤ z.master p := h.num.trans (z.hot_le _)
lemma hue {o} {x : z.Bit o} (hx : x ∈ₕ X.num) : Hue (z.dyeHot p x) L :=
  z.dyeHot_member h.hp h.high (h.num hx)

lemma tint {o} {x y : z.Bit o} (hx : x ∈ₕ X.num) (hy : y ∈ₕ X.num) :
    Tint K (z.dyeHot p x) (z.dyeHot p y) ↔ X.view x hx = X.view y hy := by
  rw [z.dyeHot_tint h.hp h.low (h.master hx) (h.master hy), HX.Obj.view_eq]
  change _ ↔ x-y ∈ₕ X.den
  rw [← h.den,Zone.mem_inf,and_iff_right (X.num.sub_mem hx hy)]

omit [Fair z] in
lemma link : z.Link K L := link_ground h.low h.le h.cover

omit [Fair z] in
lemma amount : X.dim = (X.num ⊔ z.hot K).dim - (z.hot K).dim := by
  change X.num.dim - X.den.dim = _
  rw [← h.den]; linarith [Zone.dim_inf_add_sup X.num (z.hot K)]

lemma model (large : z.vol K L ≤ₐ[z.G.v] (X.dim / z.unit).val) : Model X K L := by
  refine ⟨h, Zone.eq_of_le_of_dim_ge (sup_le h.num (z.hot_mono h.hp h.low h.le)) ?_⟩
  rw [h.amount] at large
  apply sub_le_sub_iff_right (z.hot K).dim |>.mp
  apply (div_le_div_iff_of_pos_right z.unit_pos).mp
  rtrop [z.gap_hot h.hp h.low h.le h.cover]

end Fits

namespace Model
variable (h : Model X K L)
include h

/-- The underlying `Fits X K L` of the hypothesis `h`. -/
abbrev fits : Fits X K L := h.toFits

lemma size : (X.dim / z.unit).val =ₐ[z.G.v] z.vol K L := by
  rw [h.amount,h.fills]; exact z.gap_hot h.hp h.low h.le h.cover

lemma lift {o} {x : z.Bit o} (hx : x ∈ₕ z.hot L) :
    ∃ y ∈ₕ X.num, Tint K (z.dyeHot p x) (z.dyeHot p y) := by
  obtain ⟨y,hy,u,hu,eq⟩ := Zone.mem_sup.mp (h.fills ▸ hx : x ∈ₕ X.num ⊔ z.hot K)
  exact ⟨y,hy,(z.dyeHot_tint h.hp h.low (z.hot_le _ hx) (h.master hy)).mpr
    (by rwa [← eq,add_sub_cancel_left])⟩

end Model

end Boat
end OAI.NumberTheory.RankCircuits.Square
