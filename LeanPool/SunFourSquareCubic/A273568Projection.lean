/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568MarkDefs

/-! # Projection -/

@[expose] public section

namespace Sun273568.Mark
open Walk

/-- Retain precisely the residue and line data known after a rotation. -/
def projection (a : Label) := (a.x,a.lines,a.back)

/-- The numerical pack v parameter for the projection construction. -/
def packV (v : Vec) : Nat := v.1.toNat * 1024 + v.2.1.toNat * 32 + v.2.2.toNat

/-- The numerical fingerprint parameter for the projection construction. -/
def fingerprint (z : Vec × List (Int × Vec) × Vec) : Nat :=
  z.2.1.foldl (fun h q => h * 1048576 + q.1.toNat * 32768 + packV q.2)
    (packV z.1 * 32768 + packV z.2.2)

/-- The index data used by the projection argument. -/
inductive Index where
  | nil
  | node (k : Nat) (d : Vec) (l r : Index)

/-- The lookup data for the projection construction. -/
def lookup (k : Nat) : Index → Vec
  | .nil => zero
  | .node i d l r => if k == i then d else if k < i then lookup k l else lookup k r

/-- Check the matches key condition in the projection reduction. -/
def matchesKey (b : Book) (table : Index) (i : Nat) : Bool :=
  let a := decode b i
  lookup (fingerprint (projection a)) table == a.go

/-- The both data for the projection construction. -/
def both (b : Book) (table : Index) (g : Component) :=
  (g.incoming ++ g.loop).all (fun e => matchesKey b table e.src && matchesKey b table e.dst)

end Sun273568.Mark
