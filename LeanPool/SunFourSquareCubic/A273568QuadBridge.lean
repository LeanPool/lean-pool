/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadSparse
public import LeanPool.SunFourSquareCubic.A273568TripleFast

/-! # Quad Bridge -/

@[expose] public section

namespace Sun273568.Quad
open Geo Panels Strips


/-- Compact input is untrusted. Every decoded cell is passed through hit. -/
def unpack (v : Nat) : Cell :=
  let c := fun i : Nat => Int.ofNat ((v >>> (20 + 15 * i)) &&& 32767) - 16384
  ⟨((c 0,c 1,c 2),(c 3,c 4,c 5),(c 6,c 7,c 8)),
    v &&& 31,(v >>> 5) &&& 31,(v >>> 10) &&& 31,(v >>> 15) &&& 31⟩

/-- The cached data for the quad bridge construction. -/
def cached (D E : List Vec) (a : Cell) :=
  let w := 24 * D.length
  Triples.cache (lane w E.length) (E.length + 1) a.l &&&
    Triples.cache (fun k => repeatBits w (lane 24 D.length k) 5) (D.length + 1) a.k &&&
    Triples.cache (fun j => Triples.cache
      (fun i => repeatBits 24 (lane 4 6 j &&& repeatBits 4 (lane 1 4 i) 3) 10) 5 a.i) 7 a.j

/-- The accum data for the quad bridge construction. -/
def accum (p q : Nat) (D E : List Vec) (x b r : Vec) : List Nat → Nat
  | [] => 0
  | v::vs =>
    let a := unpack v
    (if hit p q D E x b r a then cached D E a else 0) ||| accum p q D E x b r vs

theorem accum_eq (p q : Nat) (D E : List Vec) (x b r : Vec) (vs : List Nat) :
    accum p q D E x b r vs = score p q D E x b r (vs.map unpack) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [accum,List.map_cons,score,ih,cached,Triples.cache_eq,mask]

/-- A certificate for one region with coverage inherited from its ancestors. -/
def Certified (p q : Nat) (D E : List Vec) (x b r : Vec) (B : Exceptions) (prev : Nat) : Prop :=
  ∃ T : Quad.Plan, verify p q D E x b r B prev T = true

variable {p q : Nat} {D E : List Vec} {x b r : Vec} {B : Exceptions}
  {prev post : Nat} {vs : List Nat}

theorem terminal (h : prev ||| accum p q D E x b r vs = post)
    (e : sparse D.length E.length post B = true) :
    Certified p q D E x b r B prev := by
  refine ⟨.leaf (vs.map unpack), ?_⟩
  rw [verify, ← accum_eq, h, e]

theorem branch (h : prev ||| accum p q D E x b r vs = post)
    (ha : Certified p q D E x (child b r 1 1 1) r B post)
    (hc : Certified p q D E x (child b r 1 (-1) (-1)) r B post)
    (hd : Certified p q D E x (child b r (-1) 1 (-1)) r B post)
    (he : Certified p q D E x (child b r (-1) (-1) 1) r B post) :
    Certified p q D E x b r B prev := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨c,hc⟩ := hc
  obtain ⟨d,hd⟩ := hd
  obtain ⟨e,he⟩ := he
  refine ⟨.split (vs.map unpack) a c d e, ?_⟩
  rw [verify]
  dsimp
  rw [← accum_eq, h, ha, hc, hd, he]
  rfl

end Sun273568.Quad
