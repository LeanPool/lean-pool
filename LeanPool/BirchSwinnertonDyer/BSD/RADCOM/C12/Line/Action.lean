/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Jet.Bpf
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Coh.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Linear.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.KB

/-! # Actions of line bundles by objects and arrows -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

open Sheet CategoryTheory

/-- An assignment of an object to each line bundle on `X` and an arrow to each pair of lines and
function. -/
structure LineAction (W : Coh) (X : AG.Space KB) where
  /-- The object assigned to each line bundle on `X`. -/
  obj : AG.Line X → W.C.Ob
  /-- The arrow assigned to a pair of lines and a function. -/
  map : AG.Line X → AG.Line X → X.Fn → W.C.Arr
  map_on (L M s) : map L M s :ₒ obj L ⟶ obj M

namespace LineAction

variable {X P Y : AG.Space KB} {W : Coh} (F : W.LineAction X)

@[simp] lemma src_map (L M s) : (F.map L M s).src = F.obj L := (F.map_on ..).src
@[simp] lemma tgt_map (L M s) : (F.map L M s).tgt = F.obj M := (F.map_on ..).tgt

/-- The column arrow pairing the actions of the sections `s` and `t` from `L` to `L + D`. -/
def col (L D : AG.Line X) (s t : X.Fn) : W.C.Arr :=
  (F.map L (L+D) s).pair (F.map L (L+D) t)

/-- The row arrow copairing minus the action of `t` with the action of `s`. -/
def row (L D : AG.Line X) (s t : X.Fn) : W.C.Arr :=
  (-F.map (L+D) (L+D+D) t).copair (F.map (L+D) (L+D+D) s)

/-- Exactness laws of a line action: bundles, functoriality on sections and short exactness of
two-section Koszul sequences. -/
structure Ex : Prop where
  bundle (L) : W.Bundle (F.obj L)
  map_one (L) : F.map L L 1 = (F.obj L).id
  map_add (L M : AG.Line X) {s t} :
    s ∈ (M-L).sects → t ∈ (M-L).sects → F.map L M (s+t) = F.map L M s + F.map L M t
  map_comp (L M N : AG.Line X) {s t} :
    s ∈ (M-L).sects → t ∈ (N-M).sects → F.map M N t ⊚ F.map L M s = F.map L N (t*s)
  shortExact (L D : AG.Line X) {s t} :
    s ∈ D.sects → t ∈ D.sects → AG.Bpf s t →
    ShortExact (F.col L D s t) (F.row L D s t)

/-- Scalars in `KB` act on the objects by scalar multiplication. -/
structure Linear [W.C.Linear KB] : Prop where
  map_sca (L) (a : KB) : F.map L L (algebraMap KB X.Fn a) = (F.obj L).sca a

/-- All objects of the action have base `B`. -/
def Over (B : W.G.Ob) : Prop := ∀ L, W.η.ob (F.obj L) = B

/-- An endomorphism of the generic object acts on the whole line action. -/
structure Acts (p : W.G.Arr) : Prop where
  integral (L) : W.Integral (F.obj L) (F.obj L) p
  comm (L M : AG.Line X) {s} :
    s ∈ (M-L).sects → W.η.arr (F.map L M s) ⊚ p = p ⊚ W.η.arr (F.map L M s)

/-- Pad on right. -/
def amp (A : W.C.Ob) : W.LineAction X where
  obj L := F.obj L * A
  map L M s := F.map L M s * A.id
  map_on L M s := by
    constructor
    · rw [Sheet.Tensor.src_mul, src_map]; rfl
    · rw [Sheet.Tensor.tgt_mul, tgt_map]; rfl

/-- Product comparison on split lines, natural on split sections. -/
structure Product (G : W.LineAction P)
    (l : P ⟶ X) (r : P ⟶ Y) (F : W.LineAction X) (H : W.LineAction Y)
    (γ : AG.Line X → AG.Line Y → W.C.Arr) : Prop where
  on (L M) : γ L M :ₒ F.obj L * H.obj M ⟶ G.obj (L.pull l + M.pull r)
  iso (L M) : (γ L M).Iso
  natural (L L' : AG.Line X) (M M' : AG.Line Y) {s t} :
    s ∈ (L'-L).sects → t ∈ (M'-M).sects →
    G.map (L.pull l + M.pull r) (L'.pull l + M'.pull r)
        (l.comap s * r.comap t) ⊚ γ L M =
      γ L' M' ⊚ (F.map L L' s * H.map M M' t)

/-- Acting compatibly with a product comparison. -/
structure Compat (G : W.LineAction P)
    (γ : AG.Line X → AG.Line Y → W.C.Arr) (p : W.G.Arr) : Prop where
  acts : G.Acts p
  comm (L M) : W.η.arr (γ L M) ⊚ p = p ⊚ W.η.arr (γ L M)

open Classical in
/-- Constructor with junk on raw functions with invalid map types. -/
def of (A : AG.Line X → W.C.Ob) (f : AG.Line X → AG.Line X → X.Fn → W.C.Arr) :
    W.LineAction X where
  obj := A
  map L M s := if f L M s :ₒ A L ⟶ A M then f L M s else (A L).zero (A M)
  map_on _ _ _ := by
    split
    · assumption
    · exact ⟨rfl,rfl⟩

lemma of_map {A : AG.Line X → W.C.Ob} {f : AG.Line X → AG.Line X → X.Fn → W.C.Arr}
    {L M s} (h : f L M s :ₒ A L ⟶ A M) : (of A f).map L M s = f L M s := by
  unfold of
  dsimp only
  rw [ite_eq_left h]

end LineAction
end OAI.NumberTheory.BSD.RADCOM.Coh
