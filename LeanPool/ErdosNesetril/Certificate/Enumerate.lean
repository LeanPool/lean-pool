/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.CanonicalKey
public import Std.Data.HashSet

/-! Executable enumeration of the reduced patterns in Definition 3.1.
Graph orbits are generated from the edge masks themselves. After fixing the
minimum graph mask, only its automorphisms can improve the marks and leaves. -/

@[expose] public section

namespace EN.Certificate

/-- The pairs of distinct positions in the order used by the certificate. -/
def pairs (n : ℕ) : Array (Nat × Nat) :=
  ((List.range n).flatMap fun i =>
    (List.range (n - (i + 1))).map fun j => (i, i + 1 + j)).toArray

/-- Number an unordered pair of distinct active positions in the mask encoding. -/
def pairNumber (n i j : ℕ) : ℕ :=
  let x := min i j
  let y := max i j
  x * (2 * n - x - 1) / 2 + (y - x - 1)

/-- The stored vertex and edge-position permutations used by the finite enumeration. -/
structure Relabelling where
  /-- The image positions of the unordered pairs. -/
  pairImages : Array Nat
  /-- The vertex images indexed by their original positions. -/
  images : Array Nat
  /-- The inverse vertex images indexed by their destination positions. -/
  reverseImages : Array Nat
  deriving Inhabited

/-- Store the action of a permutation on vertices and pairs as arrays. -/
def Relabelling.ofPerm (ps : Array (Nat × Nat)) (σ : Equiv.Perm (Fin n)) : Relabelling :=
  let images := Array.ofFn fun i => (σ i).val
  ⟨ps.map fun (i, j) => pairNumber n images[i]! images[j]!,
    images, Array.ofFn fun i => (σ.symm i).val⟩

/-- Enumerate the permutation records for the supplied list of active pairs. -/
def relabellings (n : ℕ) (ps : Array (Nat × Nat)) : Array Relabelling :=
  (permsOfList (List.finRange n)).toArray.map (Relabelling.ofPerm ps)

/-- Move every set bit to its image under the edge-position permutation. -/
def remapMask (images : Array Nat) (mask : Nat) : Nat :=
  (List.range images.size).foldl
    (fun out i => if mask.testBit i then out ||| (1 <<< images[i]!) else out) 0

/-- Test whether the finite graph encoded by the adjacency mask is connected. -/
def connected (n : ℕ) (ps : Array (Nat × Nat)) (mask : Nat) : Bool := Id.run do
  let mut seen := 1
  for _ in [:n] do
    for e in [:ps.size] do
      if mask.testBit e then
        let (i, j) := ps[e]!
        if seen.testBit i || seen.testBit j then
          seen := seen ||| (1 <<< i) ||| (1 <<< j)
  return seen == (1 <<< n) - 1

/-- The orbit data for one active size. The table stores one relabelling from
the representative to each mask and the stabilizers of the representatives. -/
structure CanonTable where
  /-- The representative mask number for every labelled mask. -/
  entries : Array Nat
  /-- The relabelings available at the active size of the table. -/
  labellings : Array Relabelling
  /-- The representative masks with the permutations in the corresponding orbits. -/
  orbits : Array (Nat × Array Relabelling)
  /-- The automorphisms of each canonical representative mask. -/
  stabilizers : Std.HashMap Nat (Array Relabelling)

/-- Enumerate mask orbits in increasing order, so the first mask in each
orbit is its representative. -/
def canonTable (n : Fin 6) : CanonTable := Id.run do
  let activeSize := n.val + 2
  let ps := pairs activeSize
  let permutations := relabellings activeSize ps
  let nrMasks := 1 <<< ps.size
  let mut entries := Array.replicate nrMasks 0
  let mut orbits := #[]
  let mut stabilizers := ∅
  for mask in [:nrMasks] do
    if entries[mask]! == 0 then
      let base := mask * permutations.size + 1
      let mut stabilizer := #[]
      for i in [:permutations.size] do
        let p := permutations[i]!
        let image := remapMask p.pairImages mask
        entries := entries.set! image (base + i)
        if image == mask then
          stabilizer := stabilizer.push p
      if connected activeSize ps mask then
        orbits := orbits.push (mask, stabilizer)
        stabilizers := stabilizers.insert mask stabilizer
  return ⟨entries, permutations, orbits, stabilizers⟩

/-- The canonicalization tables for all sizes used in the certificate. -/
def canonTables : Array CanonTable := Array.ofFn canonTable

/-- The lexicographic comparison data for the two marks and the relabelled leaf counts. -/
def marksAndLeaves (σ : Relabelling) (p q : Nat) (leaves : Array Nat) : List Nat :=
  let a := σ.pairImages[p]!
  let b := σ.pairImages[q]!
  min a b :: max a b :: (σ.reverseImages.map fun i => leaves[i]!).toList

/-- Canonicalize reduced data using a representative map and its stabilizer.
The result is defined for connected active masks with two ordered pairs. -/
def canonKey (tables : Array CanonTable) (p : PatternKey) : Option PatternKey := do
  if p.activeSize < 2 then none else
  let table ← tables[p.activeSize - 2]?
  let entry ← table.entries[p.mask]?
  if entry == 0 then none else
  let mask := (entry - 1) / table.labellings.size
  let labelling ← table.labellings[(entry - 1) % table.labellings.size]?
  let stabilizer ← table.stabilizers[mask]?
  let ps := pairs p.activeSize
  let (u, v) ← ps[p.firstMark]?
  let (x, y) ← ps[p.secondMark]?
  let a := pairNumber p.activeSize labelling.reverseImages[u]! labelling.reverseImages[v]!
  let b := pairNumber p.activeSize labelling.reverseImages[x]! labelling.reverseImages[y]!
  let counts := labelling.images.map fun i => p.leaves[i]!
  let best := stabilizer.foldl
    (fun key σ => min key (marksAndLeaves σ a b counts))
    (min a b :: max a b :: counts.toList)
  match best with
  | m :: n :: leaves => some ⟨p.activeSize, mask, m, n, leaves.toArray⟩
  | _ => none

/-- Enumerate the vectors of attached leaf counts within a given total bound. -/
def leafVectors : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n + 1, budget =>
      (List.range (budget + 1)).flatMap fun k =>
        (leafVectors n (budget - k)).map (k :: ·)

/-- Check minimality of the mark and leaf data under all mask stabilizers. -/
def hasMinimumMarksAndLeaves (stabilizer : Array Relabelling)
    (p q : Nat) (leaves : Array Nat) : Bool :=
  stabilizer.all fun σ => decide ((p :: q :: leaves.toList) ≤ marksAndLeaves σ p q leaves)

/-- The patterns of a specified active size, in the serialized form used by
the checker. The remaining positions are inactive leaves. -/
def patternKeysAt (tables : Array CanonTable) (n : Fin 6) : Array PatternKey := Id.run do
  let activeSize := n.val + 2
  let ps := pairs activeSize
  let some table := tables[n.val]? | return #[]
  let orbits := table.orbits
  let leafCases := (leafVectors activeSize (7 - activeSize)).toArray.map List.toArray
  let mut out := #[]
  for (mask, stabilizer) in orbits do
    let edges := (List.range ps.size).filter mask.testBit
    for p in edges do
      for q in edges do
        if p ≤ q then
          for leaves in leafCases do
            if hasMinimumMarksAndLeaves stabilizer p q leaves then
              out := out.push ⟨activeSize, mask, p, q, leaves⟩
  return out

/-- The finite pattern universe generated in Lean. -/
def patternKeys (tables : Array CanonTable := canonTables) : Array PatternKey :=
  (List.finRange 6).foldl (fun keys n => keys ++ patternKeysAt tables n) #[]

/-- Adjacency of two colour classes in the five-cycle. -/
def pentagonAdj (x y : ℕ) : Bool :=
  (x + 1) % 5 == y || (y + 1) % 5 == x

/-- Encode the edges determined by sending the active positions to pentagon classes. -/
def imageMask (ps : Array (Nat × Nat)) (images : Array Nat) : Nat := Id.run do
  let mut mask := 0
  for i in [:ps.size] do
    let (u, v) := ps[i]!
    if pentagonAdj images[u]! images[v]! then
      mask := mask ||| (1 <<< i)
  return mask

/-- Active masks admitting a faithful map into the pentagon. Rotation allows
the first position to be mapped to zero. -/
def pentagonMasks (a : Nat) : Std.HashSet Nat := Id.run do
  let ps := pairs a
  let mut masks := ∅
  for assignment in [:5 ^ (a - 1)] do
    let images := (List.range (a - 1)).toArray.map fun i => (assignment / 5 ^ i) % 5
    masks := masks.insert (imageMask ps (#[0] ++ images))
  return masks

/-- Filter the generated universe by the defining condition of P5. -/
def pentagonPatternKeys : Array PatternKey :=
  let masks := (List.range 6).toArray.map fun i => pentagonMasks (i + 2)
  patternKeys.filter fun p =>
    (p.leaves.all (· == 0)) && (masks[p.activeSize - 2]?.any (·.contains p.mask))

end EN.Certificate
