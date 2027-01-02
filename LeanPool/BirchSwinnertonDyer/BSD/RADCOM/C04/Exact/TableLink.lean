/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Diagram.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Bind
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Diagram linkage through the bundle ultraproduct

Raw coverage for diagrams of bundles. Per vertex strict binding
between component and target fibers with edge maps linked. Like
`BLink` it allows component data typed only eventually at each
test. In particular this works for widths, boxes or equations that
only appear in a tail/stretch of the family.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter

variable {ι : Type*} [Small.{1} ι]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh}
variable (L : Ultra U W V)

/-- Bundle link with fixed endpoints and strict endpoints on the generic fiber. -/
structure BBind (A : ∀ i, (W i).C.Ob) (B : V.C.Ob) where
  /-- The binding between the component generic objects and the target generic object. -/
  bind : L.g.Bind (fun i => (W i).η.ob (A i)) (V.η.ob B)
  pass : L.Pass A bind.link B

section
variable {L} {A : ∀ i, (W i).C.Ob} {B : V.C.Ob}

/-- The bundle link determined by a binding between the families `A` and `B`. -/
def BBind.link (b : L.BBind A B) : L.BLink :=
  ⟨_, _, b.bind.link, b.pass⟩

@[simp] lemma BBind.src_link (b : L.BBind A B) : b.link.src = A := rfl
@[simp] lemma BBind.tgt_link (b : L.BBind A B) : b.link.tgt = B := rfl
@[simp] lemma BBind.g_link (b : L.BBind A B) : b.link.g = b.bind.link := rfl

/-- The binding built from a functor link whose source is `A` and which passes to `B`. -/
def BBind.mk' (l : L.g.UPLink)
    (hs : l.src = fun i => (W i).η.ob (A i)) (h : L.Pass A l B) : L.BBind A B where
  bind := .mk' l hs (L.passLaw.typed h).2.2.2.symm
  pass := by simpa only [Map.Bind.link_mk']

lemma BBind.link_mk' (l : L.g.UPLink)
    (hs : l.src = fun i => (W i).η.ob (A i)) (h : L.Pass A l B) :
    (BBind.mk' l hs h).link.g = l :=
  Map.Bind.link_mk' ..

lemma BBind.ext {b b' : L.BBind A B} (e : b.link.g = b'.link.g) : b = b' := by
  have hb : b.bind = b'.bind := Map.Bind.ext e
  rcases b; rcases b'; cases hb; rfl

end

variable {N : Net}

/-- Coverage of a diagram, including typedness of edges. -/
structure Cover (X : ∀ i, (W i).C.Table N) (Y : V.C.Table N) where
  /-- The bundle link at each vertex `j` of the diagram. -/
  bind (j) : L.BBind (fun i => (X i).obj j) (Y.obj j)
  edge (e) : (bind (N.src e)).link.Arr (bind (N.tgt e)).link
    (fun i => (X i).arr e) (Y.arr e)

namespace Cover
variable {L} {X : ∀ i, (W i).C.Table N} {Y : V.C.Table N}
variable (c : L.Cover X Y)

/-- The bundle link of the cover at the vertex `j`. -/
def pt (j : N.V) : L.BLink := (c.bind j).link

@[simp] lemma src_pt (j) : (c.pt j).src = fun i => (X i).obj j := rfl
@[simp] lemma tgt_pt (j) : (c.pt j).tgt = Y.obj j := rfl
@[simp] lemma src_g_pt (j) :
    (c.pt j).g.src = fun i => (W i).η.ob ((X i).obj j) := rfl
@[simp] lemma tgt_g_pt (j) : (c.pt j).g.tgt = V.η.ob (Y.obj j) := rfl

lemma arr (e) :
    (c.pt (N.src e)).Arr (c.pt (N.tgt e)) (fun i => (X i).arr e) (Y.arr e) :=
  c.edge e

include c in
lemma valid : Y.Valid := fun e => (c.arr e).on

lemma ext {a b : L.Cover X Y} (h : ∀ j, (a.pt j).g = (b.pt j).g) : a = b := by
  have e : a.bind = b.bind := funext fun j => BBind.ext (h j)
  rcases a; rcases b; cases e; rfl
end Cover

lemma exists_cover [L.BundleLaws] (X : ∀ i, (W i).C.Table N)
    (ha : ∀ j, Adm U W (fun i => (X i).obj j))
    (ht : ∀ e, ∀ᶠ i in U,
      (X i).arr e :ₒ (X i).obj (N.src e) ⟶ (X i).obj (N.tgt e))
    (l : N.V → L.g.UPLink)
    (hl : ∀ j, (l j).src = fun i => (W i).η.ob ((X i).obj j)) :
    ∃ Y, ∃ c : L.Cover X Y, ∀ j, (c.pt j).g = l j := by
  choose B hB using fun j =>
    L.passLaw.exists_pass (ha j) (l j) (Eventually.of_forall fun i => by rw [hl])
  let b (j) := BBind.mk' (l j) (hl j) (hB j)
  let Y : V.C.Table N :=
    ⟨B, fun e => (b (N.src e)).link.arr (b (N.tgt e)).link (fun i => (X i).arr e)⟩
  exact ⟨Y, ⟨b, fun e => BundleLaws.arr _ _ (ht e)⟩, fun j => BBind.link_mk' _ (hl j) (hB j)⟩

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
