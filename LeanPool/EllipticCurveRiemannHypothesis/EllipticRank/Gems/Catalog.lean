/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gems.Shape
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Flow.Test

/-! # Slot lists, contexts and catalogs -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

universe u v

/-- An unordered list on a finite small index type. -/
structure SlotList (W : Type u) where
  /-- The finite index type of the list. -/
  I : Type
  [fintype : Fintype I]
  /-- The element of `W` at each index of the list. -/
  slot : I → W

attribute [instance] SlotList.fintype
variable {W : Type u} {W' : Type v}

namespace SlotList

/-- The slot list indexed by a finite type `I` with slots given by `s`. -/
@[implicit_reducible] def ofFamily {I : Type} [Fintype I] (s : I → W) : SlotList W :=
    { I := I, slot := s }
/-- The slot list obtained by applying `f` to each slot of `l`. -/
@[implicit_reducible] def map (f : W → W') (l : SlotList W) := ofFamily fun i => f (l.slot i)
/-- The slot list consisting of the single slot `w`. -/
@[implicit_reducible] def single (w : W) := ofFamily fun _ : Unit => w
/-- The concatenation of two slot lists, indexed by the sum of their index types. -/
@[implicit_reducible] def prod (l l' : SlotList W) := ofFamily (Sum.elim l.slot l'.slot)
/-- The disjoint union of a finite family of slot lists. -/
@[implicit_reducible] def pi {ι : Type} [Fintype ι] (l : ι → SlotList W) :=
  ofFamily fun s : Σ i, (l i).I => (l s.1).slot s.2
/-- An assignment of a value of type `α` at each slot of the list `l`. -/
abbrev Val (l : SlotList W) (α : W → Type) := ∀ i, α (l.slot i)

end SlotList

/-- A list with joint symbol carrier. -/
structure Ctx (α : W → Type) extends SlotList W where
  /-- The joint carrier type of symbols of the context. -/
  Ω : Type
  /-- The equivalence identifying `Ω` with choices of a symbol at every index. -/
  symbols : Ω ≃ ∀ i, α (slot i)

variable {α : W → Type} {β : W' → Type}

/-- The context on the slot list `l` whose sample space is the set of all assignments of values. -/
@[implicit_reducible] def SlotList.ctx (l : SlotList W) (α : W → Type) : Ctx α :=
  ⟨l, l.Val α, .refl _⟩

/-- The places and probe types. `none` is the cold mode. -/
structure Clock where
  /-- The finite type of places of the clock. -/
  V : Type
  [fintype : Fintype V]
  /-- The real weight of each place. -/
  wt : V → ℝ
  /-- The ports attached to each place. -/
  hot : V → Ports

/-- As in OAI.NumberTheory.RankCircuits.DeskTheory.plain in the seed. -/
abbrev Clock.dry : Ports where
  Label := PEmpty
  Val := fun _ => Unit

/-- The ports of the clock at an optional index, being `Clock.dry` for `none`. -/
@[reducible] def Clock.ports (K : Clock) : Option K.V → Ports
  | none => Clock.dry
  | some v => K.hot v

attribute [instance] Clock.fintype

namespace Ctx

/-- The symbol at slot `i` of the sample point `x`. -/
def sym (c : Ctx α) (i : c.I) (x : c.Ω) : α (c.slot i) := c.symbols x i

/-- Read all symbols at their respective starts. -/
def reveals (c : Ctx α) {P : Ports} (s : c.I → ℝ) : Test P c.Ω :=
  ∑ i, Test.exact (s i) (c.sym i)

instance (c : Ctx α) [∀ w, Finite (α w)] : Finite c.Ω := .of_equiv _ c.symbols.symm
instance (c : Ctx α) [∀ w, Nonempty (α w)] : Nonempty c.Ω :=
    c.symbols.nonempty_congr.mpr inferInstance

/-- The context with slots `f i` whose sample space is the product of the symbol types. -/
@[implicit_reducible] def ofFamily (α : W → Type) {I : Type} [Fintype I] (f : I → W) : Ctx α where
  I := I
  slot := f
  Ω := ∀ i, α (f i)
  symbols := .refl _

/-- The context with a single slot `s`, whose sample space is `α s`. -/
@[implicit_reducible] def single (α : W → Type) (s : W) : Ctx α where
  I := Unit
  slot := fun _ => s
  Ω := α s
  symbols := {
    toFun x _ := x
    invFun y := y ()
    left_inv _ := rfl
    right_inv _ := rfl
  }

/-- The product of two contexts, with disjoint union of slots and product of sample spaces. -/
@[implicit_reducible] def prod (c c' : Ctx α) : Ctx α where
  I := c.I ⊕ c'.I
  slot := Sum.elim c.slot c'.slot
  Ω := c.Ω × c'.Ω
  symbols := (c.symbols.prodCongr c'.symbols).trans
    (Equiv.sumPiEquivProdPi (fun i => α (Sum.elim c.slot c'.slot i))).symm

/-- The product of a finite family of contexts. -/
@[implicit_reducible] def pi {J : Type} [Fintype J] (d : J → Ctx α) : Ctx α where
  I := Σ j, (d j).I
  slot := fun i => (d i.1).slot i.2
  Ω := ∀ j, (d j).Ω
  symbols := (Equiv.piCongrRight fun j => (d j).symbols).trans
    (Equiv.piCurry (fun j i => α ((d j).slot i))).symm

@[simp] theorem single_sym (s : W) (i : Unit) (x) : (single α s).sym i x = x := rfl
@[simp] theorem ofFamily_sym {I : Type} [Fintype I] (f : I → W) (i) (x) :
    (ofFamily α f).sym i x = x i := rfl
@[simp] theorem prod_sym_inl (c c' : Ctx α) (i) (x) :
    (c.prod c').sym (.inl i) x = c.sym i x.1 := rfl
@[simp] theorem prod_sym_inr (c c' : Ctx α) (i) (x) :
    (c.prod c').sym (.inr i) x = c'.sym i x.2 := rfl
@[simp] theorem pi_sym {J : Type} [Fintype J] (d : J → Ctx α) (s) (x) :
    (pi d).sym s x = (d s.1).sym s.2 (x s.1) := rfl

end Ctx

/-- Context, mode (`none` for cold), starts, test. For pricing, the test is on
top of the reveals at starts. -/
structure Query (α : W → Type) (K : Clock) where
  /-- The context of the query. -/
  c : Ctx α
  /-- The mode of the query, a place of `K` or `none` for cold. -/
  v : Option K.V
  /-- The real start value at each index of the context. -/
  s : c.I → ℝ
  /-- The test on `c.Ω` with the ports of the mode `v`. -/
  t : Test (K.ports v) c.Ω

/-- Pressure table on unrestricted queries. No assumptions about behavior. -/
abbrev Db (α : W → Type) (K : Clock) := Query α K → ℝ

namespace Db

variable {K : Clock}

/-- Price of one exact read at depth one; starts zero; cold. -/
def ent (p : Db α K) (c : Ctx α) {A : Type} (f : c.Ω → A) : ℝ :=
  p ⟨c, none, 0, Test.exact 1 f⟩

/-- The entropy of the single-slot context at `s` under `p`. -/
def rate (p : Db α K) (s : W) : ℝ := p.ent (.single α s) id

end Db

/-- A symbol-renaming map. Useful to inject primitives into the
tokenized catalog or transport the latter to positions. -/
structure Rename (α : W → Type) (β : W' → Type) where
  /-- The map sending each slot of `W` to a slot of `W'`. -/
  slot : W → W'
  /-- The equivalence from the alphabet of each slot to that of its image. -/
  alphabet : ∀ s, α s ≃ β (slot s)

/-- The context obtained by renaming the slots of `c` and transporting symbols along the alphabet
equivalences. -/
@[implicit_reducible] def Rename.ctx (r : Rename α β) (c : Ctx α) : Ctx β where
  I := c.I
  slot := fun i => r.slot (c.slot i)
  Ω := c.Ω
  symbols := c.symbols.trans (Equiv.piCongrRight fun i => r.alphabet (c.slot i))

/-- The query obtained by renaming its context along `r`. -/
abbrev Rename.query (r : Rename α β) {K : Clock} (q : Query α K) : Query β K :=
  ⟨r.ctx q.c, q.v, q.s, q.t⟩

/-- The opaque symbol repertoires. Keys carry cell-colored linear structure;
auxiliary sources need not. -/
structure Catalog (g : Grid) where
  /-- The type of keys of the catalog. -/
  Key : Type u
  /-- The shape over `g` of each key. -/
  shape : Key → Shape g
  /-- The type indexing the auxiliary sources. -/
  Aux : Type v
  /-- The finite nonempty symbol set of each auxiliary source. -/
  auxSym : Aux → Type
  [finite (a) : Finite (auxSym a)]
  [nonempty (a) : Nonempty (auxSym a)]

attribute [instance] Catalog.finite Catalog.nonempty

variable {g : Grid}

namespace Catalog

/-- A slot of a catalog, either a key or an auxiliary index. -/
inductive Slot (C : Catalog g)
  | key (k : C.Key)
  | aux (a : C.Aux)

/-- The symbol type of a catalog slot: the shape's labels for a key, `auxSym` for an auxiliary
index. -/
@[reducible]
def Sym (C : Catalog g) : C.Slot → Type
  | .key k => (C.shape k).Label
  | .aux a => C.auxSym a

instance (C : Catalog g) (s : C.Slot) : Finite (C.Sym s) := by
  cases s <;> unfold Sym <;> infer_instance

instance (C : Catalog g) (s : C.Slot) : Nonempty (C.Sym s) := by
  cases s <;> unfold Sym <;> infer_instance

end Catalog

namespace SlotList

variable (C : Catalog g) (l : SlotList C.Key)

/-- Bundle a lot of keys into one shape. -/
abbrev bundle : Shape g := Shape.pi (fun i => C.shape (l.slot i))

theorem vol_bundle :
    (l.bundle C).vol = ∑ i, (C.shape (l.slot i)).vol := by
  rw [bundle, Shape.vol_pi, finsum_eq_sum_of_fintype]

/-- Lot of keys, as a context. -/
@[implicit_reducible] def lot : Ctx C.Sym where
  toSlotList := l.map Catalog.Slot.key
  Ω := (l.bundle C).Label
  symbols := {
    toFun x i r := x r i
    invFun x r i := x i r
    left_inv _ := rfl
    right_inv _ := rfl
  }

@[simp] theorem lot_sym (x : (l.bundle C).Label) (i : l.I) (r) :
    (l.lot C).sym i x r = x r i := rfl

end SlotList
end OAI.NumberTheory.EllipticRank.Gems
