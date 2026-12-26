/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import Std

/-!
# Tracking two positions through the marker graph

At a fixed modulus, each track records a zero start, a carry in the sum of the residues and two
endpoint tests. Edges add one higher digit to all three inputs.
-/

@[expose] public section

namespace MarkerExact

/-- Four tests on the position and length residues. -/
structure Track where
  /-- The start is divisible by the modulus. -/
  zero : Bool
  /-- Adding the two residues reaches the modulus. -/
  carry : Bool
  /-- The endpoint is divisible by the modulus. -/
  hit : Bool
  /-- The endpoint precedes a multiple by one. -/
  near : Bool
deriving DecidableEq, Repr

/-- The joint tests and the records for the two tracks. -/
structure Node where
  /-- The length is at least the modulus. -/
  future : Bool
  /-- The starting residues agree. -/
  equal : Bool
  /-- The flags on the first track. -/
  left : Track
  /-- The flags on the second track. -/
  right : Track
deriving DecidableEq, Repr

/-- Evaluate the four track tests at modulus L. -/
def track (L a n : Nat) : Track :=
  ⟨decide (a%L = 0), decide (L ≤ a%L+n%L), decide ((a+n)%L = 0), decide ((a+n)%L+1 = L)⟩

/-- Evaluate the joint node at modulus L. -/
def state (L a b n : Nat) : Node :=
  ⟨decide (L ≤ n), decide (a%L = b%L), track L a n, track L b n⟩

/-- The node at modulus one for a positive length. -/
def initial : Node := ⟨true, true, ⟨true, false, true, true⟩, ⟨true, false, true, true⟩⟩

/-- Insert the next position digit and length digit above the current residues. -/
def advance (k d e : Nat) (t : Track) : Track :=
  let h := d+e+t.carry.toNat
  ⟨t.zero && decide (d = 0), decide (k ≤ h),
   t.hit && decide (h%k = 0), t.near && decide (h%k+1 = k)⟩

/-- Apply both digit updates and record the chosen future flag. -/
def stepNode (k u v e : Nat) (f : Bool) (t : Node) : Node :=
  ⟨f, t.equal && decide (u = v), advance k u e t.left, advance k v e t.right⟩

/-- A joint update with admissible digits and a consistent future flag. -/
def edge (k : Nat) (t t' : Node) : Prop :=
  ∃ u < k, ∃ v < k, ∃ e < k, ∃ f : Bool,
    t.future = (decide (e≠0) || f) ∧ t' = stepNode k u v e f t

end MarkerExact
