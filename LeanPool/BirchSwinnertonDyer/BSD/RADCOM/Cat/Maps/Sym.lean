/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Maps.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Defs

/-!
# Symmetric monoidal structures on sheet maps: definitions

`F.Sym` uses the colax direction of the coherence isomorphisms.
`F.Rect` adds compatibility with rectangle products.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

variable {C D : Sheet}

/-- Coherence on object labels. Kept separate to support transport
of tensor structure along full and faithful functors. -/
structure Splits [D.Tensor] {ι : Type 1} [Monoid ι]
    (Dom : ι → Prop) (ob : ι → D.Ob) where
  dom_one : Dom 1
  dom_mul {X Y} : Dom X → Dom Y → Dom (X * Y)
  /-- The arrow comparing the image of the unit label with the tensor unit. -/
  unit : D.Arr
  /-- The arrow splitting the image of a product label into a tensor product. -/
  split : ι → ι → D.Arr
  unit_on : unit :ₒ ob 1 ⟶ 1
  split_on (X Y) : split X Y :ₒ ob (X * Y) ⟶ ob X * ob Y
  unit_iso : unit.Iso
  split_iso (X Y) : Dom X → Dom Y → (split X Y).Iso
  split_one_mul (X) : Dom X → unit * (ob X).id ⊚ split 1 X = (ob X).id
  split_mul_one (X) : Dom X → (ob X).id * unit ⊚ split X 1 = (ob X).id
  split_assoc (X Y Z) : Dom X → Dom Y → Dom Z →
    split X Y * (ob Z).id ⊚ split (X * Y) Z =
      (ob X).id * split Y Z ⊚ split X (Y * Z)

variable [C.Tensor] [D.Tensor] (F : C.Map D)

/-- A symmetric monoidal structure on a sheet map: coherent splittings of `F.ob (X * Y)` that are
natural and compatible with swaps. -/
class Sym extends Splits F.Dom F.ob where
  natural (f g : C.Arr) : F.Dom f.src → F.Dom f.tgt → F.Dom g.src → F.Dom g.tgt →
    F.arr f * F.arr g ⊚ split f.src g.src = split f.tgt g.tgt ⊚ F.arr (f * g)
  swap (X Y) : F.Dom X → F.Dom Y →
    (F.ob X).swap (F.ob Y) ⊚ split X Y = split Y X ⊚ F.arr (X.swap Y)

/-- The underlying coherent splitting data of a symmetric monoidal map. -/
def splits [F.Sym] : Splits F.Dom F.ob := Sym.toSplits
/-- The unit comparison arrow of a symmetric monoidal map. -/
def unit [F.Sym] : D.Arr := F.splits.unit
/-- The splitting arrow of a symmetric monoidal map at `X` and `Y`, from `F.ob (X * Y)` to `F.ob X *
F.ob Y`. -/
def split [F.Sym] (X Y : C.Ob) : D.Arr := F.splits.split X Y

/-- Rectangle products preserved. Only needed as an extra hypothesis
if not using a regular source with domain closed under subobjects. -/
class Rect [C.Rectangle] [D.Rectangle] [F.Sym] [F.PP] : Prop where
  split_cut (X Y) : F.Dom X → F.Dom Y →
    ∀ U V, U ≤ X.full → V ≤ Y.full →
      (F.split X Y).map (F.cut (U * V)) = F.cut U * F.cut V

/-- A symmetric monoidal map whose unit comparison is `1` and whose splittings are identities. -/
class StrictMul [F.Sym] : Prop where
  unit_one : F.unit = 1
  split_id (X Y) : F.Dom X → F.Dom Y → F.split X Y = (F.ob X * F.ob Y).id

/-- A map that commutes with tag-entering arrows: `F.arr (X.enter r) = (F.ob X).enter r` on its
domain. -/
class StrictTag [C.Tag] [D.Tag] : Prop where
  enter (X r) : F.Dom X → F.arr (X.enter r) = (F.ob X).enter r

/-- Combined Prop assumption used when requiring strict preservation
of all basic operations on tagged abelian tensor sheets. -/
class Strict [C.Ab] [D.Ab] [C.Tag] [D.Tag] [F.Sym] [F.PP] : Prop
  extends F.StrictAdd, F.StrictSub, F.StrictQuot, F.StrictMul, F.StrictTag

variable {F} {G : C.Map D}

/-- A transformation between symmetric monoidal maps that is compatible with their units and
splittings. -/
structure Trans.Monoidal [F.Sym] [G.Sym] (η : F.Trans G) : Prop where
  unit : G.unit ⊚ η.app 1 = F.unit
  split (X Y) : F.Dom X → F.Dom Y →
    G.split X Y ⊚ η.app (X * Y) = η.app X * η.app Y ⊚ F.split X Y

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
