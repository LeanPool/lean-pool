/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Maps.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Sub
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Defs.Consequences

/-!
# Ultraproduct links

For `F : (UP U C).Map D`, a UP link `l` links an actual family of
objects (not just an ultraproduct label) to an object in D.
Use `l.Cut A B` for transport of a cut family A to B; similarly
`l.Arr m f g`. These predicates include hosting assumptions (all
eventual). Use `l.cut A` for the cut to which A transports,
with automatic restriction to the host.
-/

@[expose] public section
noncomputable section

open Filter
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map
open Sheet.UP

variable {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length] {D : Sheet}

/-- A link from a family of objects to an object of `D`: an isomorphism from `F.ob` of the
ultraproduct class of the family. -/
structure UPLink (F : (UP U C).Map D) where
  /-- The family of source objects being linked. -/
  src : ∀ i, (C i).Ob
  /-- The object of `D` at the other end of the link. -/
  tgt : D.Ob
  fits : Fits U src
  dom : F.Dom (UP.ob U src)
  /-- The isomorphism from the image of the class of `src` to `tgt`. -/
  iso : D.Arr
  iso_on : iso :ₒ F.ob (UP.ob U src) ⟶ tgt
  isIso : iso.Iso

namespace UPLink

variable {F : (UP U C).Map D}

/-- The ordinary link underlying an ultraproduct link. -/
def toLink (l : F.UPLink) : F.Link :=
  ⟨_, _, l.dom, l.iso, l.iso_on, l.isIso⟩

/-- An ultraproduct link obtained from a link and a family representing its source. -/
def ofLink (l : F.Link) {X : ∀ i, (C i).Ob}
    (hx : Fits U X) (he : UP.ob U X = l.src) : F.UPLink :=
  ⟨X, l.tgt, hx, he ▸ l.dom, l.iso, he ▸ l.iso_on, l.isIso⟩

/-- The family of arrows `f` transported to `D` through the links `l` and `m`. -/
def arr (l m : F.UPLink) (f : ∀ i, (C i).Arr) : D.Arr :=
  m.iso ⊚ F.arr (UP.arr U f) ⊚ l.iso.inv

/-- The family `f` is eventually hosted between the sources of `l` and `m` and transports to the
arrow `g`. -/
structure Arr (l m : F.UPLink) (f : ∀ i, (C i).Arr) (g : D.Arr) : Prop where
  host : ∀ᶠ i in (U : Filter ι), f i :ₒ l.src i ⟶ m.src i
  eq : l.arr m f = g

variable [F.PP]

/-- The cut of `l.tgt` obtained by transporting the family `A`, restricted to the hosts. -/
def cut (l : F.UPLink) (A : ∀ i, (C i).Cut) : D.Cut :=
  l.toLink.cut (UP.cut U (fun i => A i ⊓ (l.src i).full))

/-- The family of cuts `A` is eventually hosted on the source of `l` and transports to the cut `B`.
-/
structure Cut (l : F.UPLink) (A : ∀ i, (C i).Cut) (B : D.Cut) : Prop where
  host : ∀ᶠ i in (U : Filter ι), A i ≤ (l.src i).full
  eq : l.cut A = B

end UPLink

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
