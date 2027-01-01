/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.DescPi

/-! # Maps equipped with descriptions -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX

open NSA

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}

variable {X Y Z : C.Obj} {A B : I → C.Obj} {f : X ⟶ₕ Y}

/-- A wire spelling of a given morphism. -/
abbrev Spell (f : X ⟶ₕ Y) :=
  {u : kx.Arr X.wire Y.wire // ∃ h : Descends X Y u, h.hom = f}

namespace Spell

theorem desc (p : Spell f) : Descends X Y p.val := p.prop.choose
theorem hom (p : Spell f) : p.desc.hom = f := p.prop.choose_spec

/-- The spell of the map underlying a description. -/
def ofDesc {u} (h : Descends X Y u) : Spell h.hom :=
  ⟨u,h,rfl⟩

/-- The spell of the identity map. -/
def id (X : C.Obj) : Spell (Hom.id X) := ofDesc (Descends.id X)
/-- The spell of the zero map. -/
def zero (X Y : C.Obj) : Spell (0 : X ⟶ₕ Y) := ofDesc (Descends.zero X Y)
/-- The spell of the first projection. -/
def fst (X Y : C.Obj) : Spell (Hom.fst X Y) := ofDesc (Descends.fst X Y)
/-- The spell of the second projection. -/
def snd (X Y : C.Obj) : Spell (Hom.snd X Y) := ofDesc (Descends.snd X Y)

/-- Transports a spell of `f` to a spell of an equal map `g`. -/
def move {g : X ⟶ₕ Y} (p : Spell f) (h : f = g) : Spell g :=
  ⟨p.val,p.desc,p.hom.trans h⟩

/-- The spell of a composite of maps. -/
def comp {g : Y ⟶ₕ Z} (q : Spell g) (p : Spell f) : Spell (g.comp f) :=
  ⟨_,q.desc.comp p.desc,by
    conv_rhs => rw [←p.hom,←q.hom]
    ext x
    induction x using Obj.El.ind; simp⟩

/-- The spell of the pairing of two maps. -/
def pair {g : X ⟶ₕ Z} (p : Spell f) (q : Spell g) : Spell (f.pair g) :=
  ⟨_,p.desc.pair q.desc,by
    conv_rhs => rw [←p.hom,←q.hom]
    ext x
    · induction x using Obj.El.ind; simp
    · induction x using Obj.El.ind; simp⟩

/-- The spell of a sum of maps. -/
def add {g : X ⟶ₕ Y} (p : Spell f) (q : Spell g) : Spell (f+g) :=
  ⟨_,p.desc.add q.desc,by
    conv_rhs => rw [←p.hom,←q.hom]
    ext x
    induction x using Obj.El.ind; simp⟩

/-- The spell of the negation of a map. -/
def neg (p : Spell f) : Spell (-f) :=
  ⟨_,p.desc.neg,by
    conv_rhs => rw [←p.hom]
    ext x
    induction x using Obj.El.ind; simp⟩

variable [G.Small I]

/-- The spell of the tupling of a family of maps. -/
def pi {v : ∀ i, X ⟶ₕ A i} (p : ∀ i, Spell (v i))
    (hA : Legal A := by legal) (hp : Legal p := by legal) : Spell (Hom.pi v) :=
  ⟨_,Descends.tuple (fun i => (p i).desc),by
    rw [Descends.hom_tuple (fun i => (p i).desc)]
    simp only [hom]⟩

/-- The spell of the blockwise product of a family of maps. -/
def block {v : ∀ i, A i ⟶ₕ B i} (p : ∀ i, Spell (v i))
    (hA : Legal A := by legal) (hB : Legal B := by legal)
    (hp : Legal p := by legal) : Spell (Hom.block v) :=
  ⟨_,Descends.block (fun i => (p i).desc),by
    rw [Descends.hom_block (fun i => (p i).desc)]
    simp only [hom]⟩

/-- The spell of the evaluation at index `i`. -/
def eval (A : I → C.Obj) (i : I) : Spell (Hom.eval A i) := ofDesc (Descends.eval A i)

/-- The spell of the inclusion of factor `i`. -/
def single (A : I → C.Obj) (i : I) (hA : Legal A := by legal) :
    Spell (Hom.single A i) :=
  (ofDesc (Descends.single A i)).move (Descends.hom_single hA)

/-- The spell of the codiagonal map over `I`. -/
def codiag (I : NSA.Obj.{0}) [G.Small I] (X : C.Obj) : Spell (Hom.codiag I X) :=
  ofDesc (Descends.codiag I X)

@[legal] theorem legal_ofDesc : Legal (@ofDesc G kx C) := by unfold ofDesc; legal

@[legal] theorem legal_id : Legal (@id G kx C) := by unfold id; legal

@[legal] theorem legal_zero : Legal (@zero G kx C) := by unfold zero; legal

@[legal] theorem legal_fst : Legal (@fst G kx C) := by unfold fst; legal

@[legal] theorem legal_snd : Legal (@snd G kx C) := by unfold snd; legal

@[legal] theorem legal_move : Legal (@move G kx C) := by unfold move; legal

@[legal] theorem legal_comp : Legal (@comp G kx C) := by unfold comp; legal

@[legal] theorem legal_pair : Legal (@pair G kx C) := by unfold pair; legal

@[legal] theorem legal_add : Legal (@add G kx C) := by unfold add; legal

@[legal] theorem legal_neg : Legal (@neg G kx C) := by unfold neg; legal

@[legal] theorem legal_pi : Legal (@pi G kx C) := by unfold pi; legal

@[legal] theorem legal_block : Legal (@block G kx C) := by unfold block; legal

@[legal] theorem legal_eval : Legal (@eval G kx C) := by unfold eval; legal

@[legal] theorem legal_single : Legal (@single G kx C) := by unfold single; legal

@[legal] theorem legal_codiag : Legal (@codiag G kx C) := by unfold codiag; legal

end Spell
end OAI.NumberTheory.RankCircuits.HX
