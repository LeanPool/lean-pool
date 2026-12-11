/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173Call32StaticSelection

/-! Compressed occurrence counts and exact K4 polynomial factors. -/

@[expose] public section

namespace C173.Call35

/-- The six K4 bit positions in mask order, each with its two endpoints. -/
def cliqueEdges : List (Nat × Nat) := [(0,1),(0,2),(1,2),(0,3),(1,3),(2,3)]

/-- Symmetric bit index for a pair of distinct four-center labels. -/
def edgeIndex (i j : Nat) : Nat :=
  let a := min i j
  let b := max i j
  if b = 1 then 0 else if b = 2 then a + 1 else a + 3

/-- Remaining compulsory degree at one center in the adjacency mask. -/
def neededDegree (missing i : Nat) : Nat :=
  ((List.range 4).filter fun j ↦ i != j && missing.testBit (edgeIndex i j)).length

/-- The compressed first-occurrence recurrence for the complete-graph
class, tracking residual occurrence capacities, missing adjacency edges,
and the remaining mean, adjacency and free multiplicities. The pair
branch count is the number of surviving labeled second occurrences. -/
def completeCount : Nat → List Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, _ => 0
  | fuel+1, slots, missing, m, a, c =>
    if slots.sum = 0 then
      if missing = 0 ∧ m = 0 ∧ a = 0 ∧ c = 0 then 1 else 0
    else if !(List.range 4).all (fun i ↦ decide (neededDegree missing i ≤ slots[i]!)) ||
        !(slots.sum == m + 2*(a+c)) then 0
    else
      let i := ((List.range 4).filter fun i ↦ slots[i]! != 0).headD 0
      let rest := slots.set i (slots[i]! - 1)
      let singleton := if m = 0 then 0 else completeCount fuel rest missing (m-1) a c
      singleton + ((List.range 4).map fun j ↦
        if i = j ∨ rest[j]! = 0 then 0 else
          let rest' := rest.set j (rest[j]! - 1)
          let k := edgeIndex i j
          let missing' := if missing.testBit k then missing - 2^k else missing
          rest[j]! * ((if a = 0 then 0 else completeCount fuel rest' missing' m (a-1) c) +
                      (if c = 0 then 0 else completeCount fuel rest' missing m a (c-1)))).sum

/-- The six realizable K4 signatures are stocked with four physical
occurrences per center, all six adjacency requests, and no identity tags. -/
def staticK4Signatures : List (Nat × Nat × Nat) :=
  [(4,6,0), (2,7,0), (2,6,1), (0,8,0), (0,7,1), (0,6,2)]

-- Check the six closed recurrence evaluations independently.

private theorem completeCount_4_6_0 :
    completeCount 17 [4,4,4,4] 63 4 6 0 = 331776 := by
  decide +kernel

private theorem completeCount_2_7_0 :
    completeCount 17 [4,4,4,4] 63 2 7 0 = 995328 := by
  decide +kernel

private theorem completeCount_2_6_1 :
    completeCount 17 [4,4,4,4] 63 2 6 1 = 1990656 := by
  decide +kernel

private theorem completeCount_0_8_0 :
    completeCount 17 [4,4,4,4] 63 0 8 0 = 248832 := by
  decide +kernel

private theorem completeCount_0_7_1 :
    completeCount 17 [4,4,4,4] 63 0 7 1 = 995328 := by
  decide +kernel

private theorem completeCount_0_6_2 :
    completeCount 17 [4,4,4,4] 63 0 6 2 = 995328 := by
  decide +kernel

/-- Exact compressed-count readback for the six weighted signatures. -/
theorem static_K4_counts :
    (staticK4Signatures.map fun (m,a,c) ↦ completeCount 17 [4,4,4,4] 63 m a c) =
      [331776, 995328, 1990656, 248832, 995328, 995328] := by
  change [completeCount 17 [4,4,4,4] 63 4 6 0,
    completeCount 17 [4,4,4,4] 63 2 7 0,
    completeCount 17 [4,4,4,4] 63 2 6 1,
    completeCount 17 [4,4,4,4] 63 0 8 0,
    completeCount 17 [4,4,4,4] 63 0 7 1,
    completeCount 17 [4,4,4,4] 63 0 6 2] = _
  rw [completeCount_4_6_0, completeCount_2_7_0, completeCount_2_6_1,
    completeCount_0_8_0, completeCount_0_7_1, completeCount_0_6_2]

variable {R : Type} [Lean.Grind.CommRing R]

/-- Exact K4 polynomial in the physical mean and its two allowed pair colors,
with the ten capacity-compatible matching rows used in Call 32. -/
theorem static_K4_matches_Call32 (m b c d half : R)
    (hh : 2 * half = 1) (hd : d = b*c + half*b^2) :
    331776*b^6*m^4 + 995328*b^7*m^2 + 1990656*b^6*c*m^2 +
      248832*b^8 + 995328*b^7*c + 995328*b^6*c^2 =
    24^4 * ((C173.Call05.quarticExtensions.map fun q ↦
      b^(6-C173.Call32.extraCopies q) * d^(C173.Call32.extraCopies q) *
        m^(4-2*C173.Call32.extraCopies q)).sum) := by
  rw [C173.Call32.quartic_extension_polynomial, hd]
  have hh2 := congrArg (fun x : R ↦ x^2) hh
  have h1 := congrArg (fun x : R ↦ x * (995328*b^7*m^2 + 995328*b^7*c)) hh
  have h2 := congrArg (fun x : R ↦ x * (248832*b^8)) hh2
  grind

end C173.Call35
