/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleDefs
public import LeanPool.SunFourSquareCubic.A273568LineAudit
public import LeanPool.SunFourSquareCubic.A273568Field23

/-! # Prune23Defs -/

@[expose] public section

namespace Sun273568.Prune23
open Lines Geo Mark Sun273568.Field


/-- The layer data for the prune23defs construction. -/
abbrev Layer := List (Vec × ℕ)
/-- Retrieve the bit mask for one representative in a pruning layer. -/
def live : Layer → Vec → ℕ
  | [], _ => 0
  | (y,n)::t,x => if x == y then n else live t x

/-- The choose pair data for the prune23defs construction. -/
def choosePair (p : ℤ) (D : List Vec) (i : ℕ) : Bundle :=
  (((List.sublistsLen 2 D)[i]?.getD []).map (fun d => (p,d))).reverse

/-- The state data for the prune23defs construction. -/
def state (n : ℕ) : Bundle :=
  choosePair 3 dirs3 (n / 4140) ++ choosePair 5 dirs5 (n / 276 % 15) ++ choosePair 23 dirs23 (n %
    276)

/-- The branch data for the prune23defs construction. -/
def branch (p : ℕ) := if p == 3 then dirs3 else if p == 5 then dirs5 else dirs23

/-- One proposed elimination and the rotation data used to check it. -/
structure Cut where
  /-- The index of the state to which the certificate applies. -/
  src : ℕ
  /-- The prime governing this rotation or elimination. -/
  q : ℕ
  /-- The destination vector after applying the rotation. -/
  y : Vec
  /-- The other prime-tagged directions retained in the state. -/
  rest : Bundle
  /-- The distinguished input direction for the local check. -/
  d : Vec
  /-- The distinguished output direction for the local check. -/
  b : Vec
  /-- The auxiliary direction used in the local check. -/
  c : Vec
  /-- The integer matrix implementing the rotation. -/
  mat : Mat
  /-- The destination indices certifying the outgoing transitions. -/
  targets : List ℕ

/-- Check the dest condition in the prune23defs reduction. -/
def dest (m : ℕ) (L : Bundle) (n : ℕ) : Bool :=
  decide (n < 24840) && !m.testBit n && (state n).all (fun a => L.contains a)

/-- The reaches data for the prune23defs construction. -/
def reaches (m q : ℕ) (K : Bundle) (b : Vec) : List Vec → List ℕ → Bool
  | [], _ => true
  | _, [] => false
  | d::ds, n::ns =>
    (d == b || dest m ((q,d)::(q,b)::K) n) && reaches m q K b ds ns

/-- Check the edge condition in the prune23defs reduction. -/
def edge (H q : ℤ) (x y : Vec) (L K : Bundle) (d b c : Vec) (M : Mat) : Bool :=
  decide (0 < q) && decide (q ∣ H) && orth M q &&
  L.contains (q,d) && aligned q M.1 d && aligned q M.2.1 d && aligned q M.2.2 d &&
  (cut 11 (act M x) == cut 11 (scale q y)) &&
  (cut 2 (act M (0,1,1)) == cut 2 (scale q (0,1,1))) &&
  (cut q b == cut q (act M c)) &&
  K.all (fun a => decide (a.1 ∣ H) && pushed q M L a)

/-- Check the passes condition in the prune23defs reduction. -/
def passes (M : Layer) (x : Vec) (r : Cut) : Bool :=
  (r.q == 3 || r.q == 5 || r.q == 23) && book0.reps.contains r.y &&
  edge 345 r.q x r.y (state r.src) r.rest r.d r.b r.c r.mat &&
  reaches (live M r.y) r.q r.rest r.b (branch r.q) r.targets

/-- Collect the bit positions with a verified elimination in the current layer. -/
def removed (M : Layer) (x : Vec) : List Cut → ℕ
  | [] => 0
  | r::l => (if passes M x r then 1 <<< r.src else 0) ||| removed M x l

theorem removed_append (M : Layer) (x : Vec) (left right : List Cut) :
    removed M x (left ++ right) = removed M x left ||| removed M x right := by
  induction left with
  | nil => simp [removed]
  | cons move left ih => simp only [List.cons_append, removed, ih, Nat.or_assoc]

/-- Test whether the candidate cuts account for the old live positions in a row. -/
def validRow (M N : Layer) (x : Vec) (l : List Cut) :=
  (live M x &&& (live N x ||| removed M x l)) == live M x

/-- The kept data for the prune23defs construction. -/
def kept (x : Vec) (n i : ℕ) :=
  let a := Mark.decode book7 i
  (Twins.keys Walk.family7).contains i && a.x == x &&
  state n == ((3,a.go)::(3,a.back)::a.lines)

/-- The retained mask data for the prune23defs construction. -/
def retainedMask (x : Vec) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (n,i)::l => (if kept x n i then 1 <<< n else 0) ||| retainedMask x l

end Sun273568.Prune23
