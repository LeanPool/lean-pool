/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568GeoDefs

/-! # Walk Defs -/

@[expose] public section

namespace Sun273568.Walk

/-- One directed transition of a finite arithmetic walk. -/
structure Arc where
  /-- The index of the state to which the certificate applies. -/
  src : Nat
  /-- The dst component of the arc data. -/
  dst : Nat
  /-- The integer matrix implementing the rotation. -/
  mat : Mat

/-- A finite connected collection of states and directed transitions. -/
structure Component where
  /-- The family component of the component data. -/
  family : Nat
  /-- The first prime in the configured pair. -/
  p : Nat
  /-- The index component of the component data. -/
  index : Nat
  /-- The base component of the component data. -/
  base : Nat
  /-- The loop component of the component data. -/
  loop : List Arc
  /-- The incoming component of the component data. -/
  incoming : List Arc

/-- The compose data for the walk defs construction. -/
def compose (A B : Mat) : Mat := (right A.1 B, right A.2.1 B, right A.2.2 B)

/-- The product data for the walk defs construction. -/
def product : List Arc → Mat
  | [] => ((1,0,0),(0,1,0),(0,0,1))
  | a::l => compose (product l) a.mat

/-- The chain data for the walk defs construction. -/
def chain : Nat → List Arc → Nat → Bool
  | i, [], j => i == j
  | i, a::l, j => i == a.src && chain a.dst l j

/-- The feeds data for the walk defs construction. -/
def feeds (l : List Arc) : List Arc → Bool
  | [] => true
  | a::r => (r ++ l).any (fun b => b.src == a.dst) && feeds l r

/-- Check the test condition in the walk defs reduction. -/
def test (g : Component) : Bool :=
  let P := product g.loop
  match cycles[g.index]? with
  | none => false
  | some c =>
    chain g.base g.loop g.base && feeds g.loop g.incoming &&
    (g.incoming ++ g.loop).all (fun e => Geo.orth e.mat g.p) &&
    (compose P P == c.W) && (((g.p : Int) ^ g.loop.length) ^ 2 == c.D)

end Sun273568.Walk
