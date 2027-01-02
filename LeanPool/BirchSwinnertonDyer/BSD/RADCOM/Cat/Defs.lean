/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Sheets, cuts and arrows -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

/-- A sheet: objects as fibers in an ambient abelian group `El`, admissible subgroups, projections
and arrows as block endomorphisms. -/
structure Sheet where
  /-- The type of objects of the sheet. -/
  Ob : Type 1
  /-- The ambient abelian group in which all object fibers and cuts live. -/
  El : Type 1
  [grp : AddCommGroup El]
  /-- Admissibility predicate on (external) subgroups. -/
  adm : AddSubgroup El → Prop
  /-- The subgroup of `El` serving as the fiber of an object. -/
  fiber : Ob → AddSubgroup El
  /-- The projection endomorphism of the ambient group attached to an object. -/
  pr : Ob → (El →+ El)
  /-- Morphisms represented as ambient endomorphisms concentrated on a block. -/
  arrows : Ob → Ob → AddSubgroup (El →+ El)
  /-- The chosen zero object of the sheet. -/
  zero : Ob
  /-- The binary sum operation on objects. -/
  plus : Ob → Ob → Ob
  /-- The endomorphism projecting the sum of two objects onto its first summand. -/
  fst : Ob → Ob → (El →+ El)
  /-- The endomorphism projecting the sum of two objects onto its second summand. -/
  snd : Ob → Ob → (El →+ El)
  /-- The endomorphism injecting the first summand into the sum of two objects. -/
  inl : Ob → Ob → (El →+ El)
  /-- The endomorphism injecting the second summand into the sum of two objects. -/
  inr : Ob → Ob → (El →+ El)
  adm_bot : adm ⊥
  adm_inf {U V} : adm U → adm V → adm (U ⊓ V)
  adm_sup {U V} : adm U → adm V → adm (U ⊔ V)
  adm_fiber (X) : adm (fiber X)
  pr_mem (X x) : pr X x ∈ fiber X
  pr_self (X) {x} : x ∈ fiber X → pr X x = x
  pr_ne {X Y x} : X ≠ Y → x ∈ fiber Y → pr X x = 0
  adm_closed {U} : adm U → ∀ X, ∀ x ∈ U, pr X x ∈ U
  adm_finite {U} : adm U → ∃ s : Finset Ob, ∀ x ∈ U, ∑ X ∈ s, pr X x = x
  src_rule {X Y f} : f ∈ arrows X Y → ∀ x, f (pr X x) = f x
  tgt_rule {X Y f} : f ∈ arrows X Y → ∀ x, f x ∈ fiber Y
  adm_map {X Y f U} : f ∈ arrows X Y → adm U → adm (U.map f)
  adm_comap {X Y f V} :
    f ∈ arrows X Y → adm V → adm (fiber X ⊓ V.comap f)
  id_rule (X) : pr X ∈ arrows X X
  comp_rule {X Y Z f g} :
    f ∈ arrows X Y → g ∈ arrows Y Z → g.comp f ∈ arrows X Z
  fiber_zero : fiber zero = ⊥
  fst_rule (X Y) : fst X Y ∈ arrows (plus X Y) X
  snd_rule (X Y) : snd X Y ∈ arrows (plus X Y) Y
  inl_rule (X Y) : inl X Y ∈ arrows X (plus X Y)
  inr_rule (X Y) : inr X Y ∈ arrows Y (plus X Y)
  fst_pair (X Y x y) : fst X Y (inl X Y x + inr X Y y) = pr X x
  snd_pair (X Y x y) : snd X Y (inl X Y x + inr X Y y) = pr Y y
  pair_fst_snd (X Y z) :
    inl X Y (fst X Y z) + inr X Y (snd X Y z) = pr (plus X Y) z
  graph_rule (X Y) (f : El →+ El) :
    (∀ x, f (pr X x) = f x) →
    (∀ x, f x ∈ fiber Y) →
    adm ((fiber X).map (inl X Y + (inr X Y).comp f)) →
    f ∈ arrows X Y

attribute [instance] Sheet.grp

namespace Sheet
variable {C : Sheet}

/-- The biproduct of two objects of the sheet. -/
def Ob.plus (X Y : C.Ob) : C.Ob := C.plus X Y

instance : Zero C.Ob := ⟨C.zero⟩

/-- A cut: an admissible subgroup of the ambient group of the sheet. -/
structure Cut (C : Sheet) where
  /-- The underlying additive subgroup of the ambient group. -/
  sg : AddSubgroup C.El
  adm : C.adm sg

/-- The class of types with a binary operation `plus`. -/
class HasPlus (α : Type 1) where
  /-- The binary operation on `α`. -/
  plus : α → α → α

/-- Notation for `HasPlus.plus`, the binary sum. -/
scoped infixr:65 " ⊞ " => OAI.NumberTheory.BSD.RADCOM.Sheet.HasPlus.plus

instance : HasPlus C.Ob := ⟨Ob.plus⟩

/-- The full cut of an object: its fiber. -/
def Ob.full (X : C.Ob) : C.Cut := ⟨_, C.adm_fiber X⟩

theorem Cut.sg_injective : Function.Injective (sg : C.Cut → _) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h
  cases h
  rfl

instance : Membership C.El C.Cut := ⟨fun U x => x ∈ U.sg⟩

instance : Lattice C.Cut where
  __ := PartialOrder.lift Cut.sg Cut.sg_injective
  le U V := ∀ ⦃x : C.El⦄, x ∈ U → x ∈ V
  inf U V := ⟨_, C.adm_inf U.adm V.adm⟩
  sup U V := ⟨_, C.adm_sup U.adm V.adm⟩
  inf_le_left U V := inf_le_left (a := U.sg) (b := V.sg)
  inf_le_right U V := inf_le_right (a := U.sg) (b := V.sg)
  le_inf U V W := @le_inf _ _ U.sg V.sg W.sg
  le_sup_left U V := le_sup_left (a := U.sg) (b := V.sg)
  le_sup_right U V := le_sup_right (a := U.sg) (b := V.sg)
  sup_le U V W := @sup_le _ _ U.sg V.sg W.sg

instance : OrderBot C.Cut where
  bot := ⟨_, C.adm_bot⟩
  bot_le U := bot_le (a := U.sg)

/-- An arrow: a source, a target and an endomorphism of the ambient group in the arrow set of that
block. -/
structure Arr (C : Sheet) where
  /-- The source object of the arrow. -/
  src : C.Ob
  /-- The target object of the arrow. -/
  tgt : C.Ob
  /-- The endomorphism of the ambient group underlying the arrow. -/
  run : C.El →+ C.El
  good : run ∈ C.arrows src tgt

instance : CoeFun C.Arr (fun _ => C.El → C.El) := ⟨fun f => f.run⟩

/-- The arrow `f` has source `X` and target `Y`. -/
structure Arr.On (f : C.Arr) (X Y : C.Ob) : Prop where
  src : f.src = X
  tgt : f.tgt = Y

/-- Notation for `Arr.On`, saying that `f` is an arrow from `X` to `Y`. -/
scoped notation:50 f:51 " :ₒ " X:51 " ⟶ " Y:51 => OAI.NumberTheory.BSD.RADCOM.Sheet.Arr.On f X Y

/-- Parallel arrows. -/
def Arr.Par (f g : C.Arr) : Prop := f :ₒ g.src ⟶ g.tgt

namespace Ob

/-- The identity arrow of the object `X`. -/
@[implicit_reducible] def id (X : C.Ob) : C.Arr := ⟨X, X, _, C.id_rule X⟩
/-- The zero arrow from `X` to `Y`. -/
@[implicit_reducible] def zero (X Y : C.Ob) : C.Arr := ⟨X, Y, 0, AddSubgroup.zero_mem _⟩
/-- The first projection arrow from `X ⊞ Y` to `X`. -/
@[implicit_reducible] def fst (X Y : C.Ob) : C.Arr := ⟨X ⊞ Y, X, _, C.fst_rule X Y⟩
/-- The second projection arrow from `X ⊞ Y` to `Y`. -/
@[implicit_reducible] def snd (X Y : C.Ob) : C.Arr := ⟨X ⊞ Y, Y, _, C.snd_rule X Y⟩
/-- The first injection arrow from `X` into `X ⊞ Y`. -/
@[implicit_reducible] def inl (X Y : C.Ob) : C.Arr := ⟨X, X ⊞ Y, _, C.inl_rule X Y⟩
/-- The second injection arrow from `Y` into `X ⊞ Y`. -/
@[implicit_reducible] def inr (X Y : C.Ob) : C.Arr := ⟨Y, X ⊞ Y, _, C.inr_rule X Y⟩

end Ob

/-- The composite arrow `g` after `f`, from the source of `f` to the target of `g`. -/
@[implicit_reducible] def Arr.comp (g f : C.Arr) : C.Arr where
  src := f.src
  tgt := g.tgt
  run := g.run.comp f.run
  good := by
    by_cases e : g.src = f.tgt
    · exact C.comp_rule f.good (Y := f.tgt) (by rw [← e]; exact g.good)
    suffices g.run.comp f.run = 0 by rw [this]; exact AddSubgroup.zero_mem _
    ext x
    change g.run (f.run x) = 0
    rw [← C.src_rule g.good (f.run x), C.pr_ne e (C.tgt_rule f.good x), map_zero]

/-- Notation for `Arr.comp`, composition of arrows. -/
scoped infixr:67 " ⊚ " => OAI.NumberTheory.BSD.RADCOM.Sheet.Arr.comp

instance : Neg C.Arr := ⟨fun f =>
  ⟨f.src, f.tgt, -f.run, AddSubgroup.neg_mem _ f.good⟩⟩

instance : Add C.Arr := ⟨fun f g =>
  ⟨f.src, f.tgt, _, (C.arrows _ _).add_mem f.good
    (f.tgt.id ⊚ g ⊚ f.src.id).good⟩⟩

instance : Sub C.Arr := ⟨fun f g => f + -g⟩

/-- Image of a cut. -/
def Arr.map (f : C.Arr) (U : C.Cut) : C.Cut :=
  ⟨_, C.adm_map f.good U.adm⟩

/-- Preimage of a cut (inside the source). -/
def Arr.comap (f : C.Arr) (U : C.Cut) : C.Cut :=
  ⟨_, C.adm_comap f.good U.adm⟩

/-- The kernel of an arrow: the preimage of `⊥`. -/
def Arr.ker (f : C.Arr) : C.Cut := f.comap ⊥
/-- The image of an arrow: the image of the full cut of its source. -/
def Arr.im (f : C.Arr) : C.Cut := f.map f.src.full

/-- An arrow is mono if its kernel is `⊥`. -/
def Arr.Mono (f : C.Arr) : Prop := f.ker = ⊥
/-- An arrow is epi if its image is the full cut of its target. -/
def Arr.Epi (f : C.Arr) : Prop := f.im = f.tgt.full
/-- An arrow is an isomorphism if it is mono and epi. -/
def Arr.Iso (f : C.Arr) : Prop := f.Mono ∧ f.Epi

/-- Exactness *at a matching middle object*. -/
structure Exact (f g : C.Arr) : Prop where
  mid : f.tgt = g.src
  eq : f.im = g.ker

/-- A short exact pair of arrows: exact, with `f` mono and `g` epi. -/
structure ShortExact (f g : C.Arr) : Prop extends Exact f g where
  mono : f.Mono
  epi : g.Epi

/-- The arrow into the sum of the targets built from `f` and `g` using injections. -/
@[implicit_reducible] def Arr.pair (f g : C.Arr) : C.Arr :=
  f.tgt.inl g.tgt ⊚ f + f.tgt.inr g.tgt ⊚ g

/-- The arrow out of the sum of the sources built from `f` and `g` using projections. -/
@[implicit_reducible] def Arr.copair (f g : C.Arr) : C.Arr :=
  f ⊚ f.src.fst g.src + g ⊚ f.src.snd g.src

instance : HasPlus C.Arr :=
  ⟨fun f g => (f ⊚ f.src.fst g.src).pair (g ⊚ f.src.snd g.src)⟩

/-- The graph of an arrow: the image of the pairing of the identity and `f`. -/
def Arr.graph (f : C.Arr) : C.Cut :=
  (f.src.id.pair f).im

/-- External direct sum *realized on the biproduct fiber*. -/
def Ob.box (X Y : C.Ob) (U V : C.Cut) : C.Cut :=
  (X.inl Y).map U ⊔ (X.inr Y).map V

/-- Objects realizing all cuts as subobjects. -/
class Reg (C : Sheet) where
  /-- The inclusion arrow realizing a cut `U` below the full cut of `X`. -/
  incl (X : C.Ob) (U : C.Cut) (h : U ≤ X.full) : C.Arr
  incl_tgt (X U h) : (incl X U h).tgt = X
  incl_mono (X U h) : (incl X U h).Mono
  incl_im (X U h) : (incl X U h).im = U

/-- Cokernel data: for each object and cut below its full cut an epi projection arrow with that
kernel. -/
class Coker (C : Sheet) where
  /-- The projection arrow out of `X` modeling the quotient by the cut `U`. -/
  proj (X : C.Ob) (U : C.Cut) (h : U ≤ X.full) : C.Arr
  proj_src (X U h) : (proj X U h).src = X
  proj_epi (X U h) : (proj X U h).Epi
  proj_ker (X U h) : (proj X U h).ker = U

/-- An abelian sheet: one with regular subobjects and cokernels. -/
class Ab (C : Sheet) extends C.Reg, C.Coker

/-- The inclusion arrow of the subobject of `X` cut out by `U ⊓ X.full`. -/
def Ob.incl [C.Reg] (X : C.Ob) (U : C.Cut) : C.Arr :=
  Reg.incl X (U ⊓ X.full) inf_le_right

/-- The subobject of `X` given by the source of the inclusion of the cut `U`. -/
@[implicit_reducible] def Ob.sub [C.Reg] (X : C.Ob) (U : C.Cut) : C.Ob :=
  (X.incl U).src

/-- The projection arrow of `X` onto its quotient by `U ⊓ X.full`. -/
def Ob.proj [C.Coker] (X : C.Ob) (U : C.Cut) : C.Arr :=
  Coker.proj X (U ⊓ X.full) inf_le_right

@[implicit_reducible] def Ob.quot [C.Coker] (X : C.Ob) (U : C.Cut) : C.Ob :=
  (X.proj U).tgt

/-- Subquotient interval from lo to hi. -/
@[implicit_reducible] def Ob.cell [C.Ab] (X : C.Ob) (lo hi : C.Cut) : C.Ob :=
  (X.sub hi).quot ((X.incl hi).comap lo)

/-- Canonical arrow from the upper endpoint to the cell. -/
@[implicit_reducible] def Ob.cls [C.Ab] (X : C.Ob) (lo hi : C.Cut) : C.Arr :=
  (X.sub hi).proj ((X.incl hi).comap lo)

end Sheet
end OAI.NumberTheory.BSD.RADCOM
