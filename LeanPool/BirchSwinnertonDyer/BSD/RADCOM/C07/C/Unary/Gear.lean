/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.C.Unary.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.C.Unary.Comparison
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.MapDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.ProductDefs
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.Map
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Euler.Transform
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Euler.Valid
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.C.Link.Test

/-!
# Parameters for a single rotation
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot

open Sheet Pen Filter Topology
open scoped Quaternion

open Eul

/-- The width geometry on the three axes `x`, `a`, `b` of the recipe. -/
def Recipe.geo (r : Recipe) : Geo := ⟨r.x, r.a, r.b, r.hx.trans r.ha.symm⟩

/-- The comparison slot for the recipe geometry with coefficient `c` and level `n`. -/
def Recipe.slot (r : Recipe) (c : ℚ) (n : ℕ) : Slot := ⟨r.geo, c, n⟩

/-- Data for single rotation, including spectator and embeddings. -/
structure Gear (T : Tower) (C : Sheet) (r : Recipe) where
  /-- The tests on the sheet used in the rotation. -/
  Y : Tests T C
  /-- The edge used in the single rotation. -/
  e : Edge
  /-- The spectator object of the rotation. -/
  U : C.Ob
  /-- A sequence of objects of the sheet, indexed by natural numbers. -/
  P : ℕ → C.Ob
  /-- The embedding arrows for each of the slots at coefficient `c` and level `n`. -/
  embed (c : ℚ) (n : ℕ) : Fin (r.slot c n).count → C.Arr

namespace Gear
variable {T : Tower} {C D : Sheet} {r : Recipe} (g : Gear T C r)

/-- The gear's test restricted to the single color `e`. -/
def test := g.Y {g.e}
/-- The test object at the `part` width of the slot with coefficient `c` and level `n`. -/
def part (c n) := g.test.obj (r.slot c n).part

/-- The gear transported along the map `η`. -/
def push (η : C.Map D) : Gear T D r where
  Y := g.Y.push η
  e := g.e
  U := η.ob g.U
  P n := η.ob (g.P n)
  embed c n i := η.arr (g.embed c n i)

variable [C.Linear KB] [C.Tensor] [C.Length]

/-- Validity of rotation parameters: good test, matching axes, rank conditions on the spectators and
row embeddings at good slots. -/
structure Valid : Prop where
  good : g.Y.Good
  a : r.a = g.e.a
  b : r.b = g.e.b
  unit : g.U.rk = 1
  normalize (n) : (g.P n).rk = Geo.normalize n
  emb {c n} : (r.slot c n).Good →
    SubRow (g.part c n * g.P n) g.U (g.embed c n)

namespace Valid
variable {g} (hg : g.Valid) {c : ℚ} {n : ℕ}
include hg

theorem fine : g.test.Fine := hg.good.fine (.singleton _)

theorem supp_edge : g.test.supp = g.e.supp := by
  simpa [Gear.test] using hg.good.supp (.singleton g.e)

theorem supp : g.test.supp = {r.a, r.b} := by rw [hg.a,hg.b,hg.supp_edge]; rfl

theorem mem (hs : (r.slot c n).Good) : (r.slot c n).part ∈ g.test.dom :=
  LinkRay.test_mem hg.good.toValid hg.a hg.b hs.price_pos

theorem push [D.Linear KB] [D.Tensor] [D.Length] (η : C.Map D)
    [η.Total] [η.PP] [η.Linear KB] [η.Sym] [η.StrictMul] [η.LengthPreserving] :
    (g.push η).Valid where
  good := hg.good.pushT η
  a := hg.a
  b := hg.b
  unit := (η.rk_ob (η.dom_all g.U)).trans hg.unit
  normalize n := (η.rk_ob (η.dom_all (g.P n))).trans (hg.normalize _)
  emb hs := by
    have h := (hg.emb hs).map η
    rw [η.ob_mulT] at h
    exact h

theorem pair [T.Laws] [C.Rectangle] [C.ProductLength] [C.Biexact]
    {F H : Pen T C} (hf : F.Fine) (hh : H.Fine) (hj : H.Joint F g.test)
    (hx : r.x ∈ F.supp) (c n) :
    (r.slot c n).L.Pair F H (Length.loc C) :=
  LinkRay.pair_of_joint hg.good.tuned hf.sound_true hh.sound_true hj
    hx hg.a hg.b r.geo.color

end Valid
end Gear
end OAI.NumberTheory.BSD.RADCOM.Rot
