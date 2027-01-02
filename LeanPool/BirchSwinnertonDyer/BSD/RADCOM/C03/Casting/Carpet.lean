/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Casting.LedgerMap
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Casting.LedgerRank
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Carpet.Studio
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Window.Exact.Representation
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.StageRef.Grid
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.CutProof
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Recognition

/-! # The studio and carpet of symbols over a loom -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting
open OAI.NumberTheory.HeckeWeil AR G C02

variable {c : Loom} {X Y Z : Shape c} {a b d : c.g.G}

namespace Ribbon
variable (X Y : Shape c)

/-- The inclusion ribbon of `X` into `X.plus Y`. -/
def inl : Ribbon X (X.plus Y) :=
  mk fun a => Wire.fwd _ (X.inl Y a)

/-- The inclusion ribbon of `Y` into `X.plus Y`. -/
def inr : Ribbon Y (X.plus Y) :=
  mk fun a => Wire.fwd _ (X.inr Y a)

/-- The projection ribbon from `X.plus Y` onto `X`. -/
def fst : Ribbon (X.plus Y) X :=
  mk fun a => Wire.back _ (X.inl Y a)

/-- The projection ribbon from `X.plus Y` onto `Y`. -/
def snd : Ribbon (X.plus Y) Y :=
  mk fun a => Wire.back _ (X.inr Y a)

lemma unit_zero : unit (0 : Shape c) = 0 :=
  ext fun _ => Matrix.ext fun i => isEmptyElim i

end Ribbon

namespace Loom

/-- The preadditive structure with biproducts on symbols, with ribbons as morphisms. -/
def preadd (c : Loom) :
    Builder.Preadd (Symbol c) (fun A B => Ribbon A.shape B.shape) where
  id A := .unit A.shape
  comp := Ribbon.comp
  plus := Symbol.plus
  inl A B := .inl A.shape B.shape
  inr A B := .inr A.shape B.shape
  fst A B := .fst A.shape B.shape
  snd A B := .snd A.shape B.shape
  id_comp := Ribbon.unit_comp
  comp_id := Ribbon.comp_unit
  comp_assoc _ _ _ := Ribbon.ext fun _ => Matrix.mul_assoc ..
  comp_add _ _ _ := Ribbon.ext fun _ => Matrix.mul_add ..
  add_comp _ _ _ := Ribbon.ext fun _ => Matrix.add_mul ..
  fst_inl A B := Ribbon.ext fun a => (A.shape.fork B.shape a).ll
  fst_inr A B := Ribbon.ext fun a => (A.shape.fork B.shape a).lr
  snd_inl A B := Ribbon.ext fun a => (A.shape.fork B.shape a).rl
  snd_inr A B := Ribbon.ext fun a => (A.shape.fork B.shape a).rr
  biprod A B := Ribbon.ext fun a => (A.shape.fork B.shape a).split

lemma preadd_transport {A B : Symbol c} (h : A = B) :
    c.preadd.transport h = Ribbon.cast (congrArg Symbol.shape h) := by
  subst B; exact Ribbon.cast_rfl.symm

/-- The studio of symbols and ribbons, with tensor and braiding. -/
def studio (c : Loom) : Studio where
  Obj := Symbol c
  Hom A B := Ribbon A.shape B.shape
  toPreadd := c.preadd
  zero := Symbol.blank 0
  tensor := Ribbon.tensor
  braid A B := Ribbon.braid A.shape B.shape
  id_zero := Ribbon.unit_zero
  tensor_id A B := Ribbon.tensor_unit A.shape B.shape
  tensor_comp f g h k := Ribbon.tensor_comp h f k g
  tensor_add := Ribbon.tensor_add
  tensor_one f := by simp only [preadd_transport]; exact Ribbon.tensor_one f
  one_tensor f := by simp only [preadd_transport]; exact Ribbon.one_tensor f
  tensor_assoc f g h := by simp only [preadd_transport]; exact Ribbon.tensor_assoc f g h
  braid_braid A B := Ribbon.braid_braid A.shape B.shape
  braid_nat := Ribbon.braid_nat
  braid_mul A B C := by simp only [preadd_transport]; exact Ribbon.hex A.shape B.shape C.shape

lemma transport {A B : c.studio.Obj} (h : A = B) :
    c.studio.transport h = Ribbon.cast (congrArg Symbol.shape h) :=
  preadd_transport h

open Ledger

/-- The carpet on the symbol studio whose cuts are ledgers. -/
def carpet (c : Loom) : Carpet c.studio where
  Cut A := Ledger A.shape
  map := Ledger.map
  comap := Ledger.comap
  gc f := gc f
  map_id := map_unit
  map_comp := map_comp
  map_zero _ _ := map_zero
  map_sub := map_sub_le
  right x B := Ledger.right x B.shape
  D A := D A.pal
  full A := full A.pal
  rank_nullity := rank_nullity
  rk_one := (rk_dot (1 : c.g.G)).trans c.g.weight_one
  len_right x B := len_right x B.shape
  right_top A B := right_top A.shape B.shape
  right_sup x y B := right_sup x y B.shape
  right_one x := by rw [transport]; exact right_one x
  right_mul x B C := by rw [transport]; exact right_mul x B.shape C.shape
  right_map f x C := right_map f x C.shape
  map_whisker_right_le := passive

lemma left (A : c.studio.Obj) {B} (y : c.carpet.Cut B) :
    c.carpet.left A y = Ledger.left A.shape y :=
  swap y A.shape

lemma isPure (c : Loom) : c.carpet.Pure where
  len_box x y := by
    rw [Carpet.box,left]
    exact len_grid x y

lemma grid (c : Loom) : c.carpet.Grid where
  reg_box {A B} _ _ hx hy := by
    rw [Carpet.box,left]
    exact (Ledger.grid A.pal B.pal hx hy).1
  deg_box {A B} _ _ hx hy := by
    rw [Carpet.box,left]
    exact (Ledger.grid A.pal B.pal hx hy).2.1
  deg_cylinders {A B} _ _ hx hy := by
    rw [Carpet.box,left]
    exact (Ledger.grid A.pal B.pal hx hy).2.2

lemma clean_graph {A B} (f : c.studio.Hom A B) :
    Clean (c.carpet.graph f) :=
  clean_top.map _

lemma reg_graph {A B} (f : c.studio.Hom A B) :
    c.carpet.Reg (c.carpet.graph f) :=
  (clean_graph f).reg

end Loom
end OAI.NumberTheory.BSD.RADCOM.C03.Casting
