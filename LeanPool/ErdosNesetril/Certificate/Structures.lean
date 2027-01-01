/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.Enumerate

/-! Encode the admissible structures and gluing in Section 3.
The count test for the attached forest uses the graph formed by removing
the edges between active vertices and joining a new vertex to every active
vertex. This graph is a tree exactly when the inactive branches are a forest
with one attachment per component. -/

@[expose] public section

namespace EN.Certificate

/-- A structure before reduction. The status bit of a position is one when
the position is active. -/
structure StructureKey where
  /-- The number of vertices of the serialized structure. -/
  size : Nat
  /-- The stored adjacency mask. -/
  mask : Nat
  /-- The active-vertex bit mask. -/
  active : Nat
  /-- The number of the first distinguished edge. -/
  firstMark : Nat
  /-- The number of the second distinguished edge. -/
  secondMark : Nat
  deriving Repr

/-- The active positions reachable from a start in the finite adjacency structure. -/
def connectedFrom (n : Nat) (edges : Array (Nat × Nat))
    (allowed start : Nat) : Bool := Id.run do
  let mut seen := start
  for _ in [:n] do
    let mut next := seen
    for (i, j) in edges do
      if allowed.testBit i && allowed.testBit j && (seen.testBit i || seen.testBit j) then
        next := next ||| (1 <<< i) ||| (1 <<< j)
    if next == seen then
      return seen == allowed
    seen := next
  return seen == allowed

/-- Check that the adjacency search reaches every active position. -/
def reachesAll (n : Nat) (edges : Array (Nat × Nat)) (allowed : Nat) : Bool :=
  match (List.range n).find? allowed.testBit with
  | none => false
  | some start => connectedFrom n edges allowed (1 <<< start)

/-- Decide Definition 3.1 by connectedness and the edge count of the
auxiliary graph with a vertex joined to all active positions. -/
def admissible (n mask active : Nat) : Bool :=
  let ps := pairs n
  let edges := ((List.range ps.size).filter mask.testBit).toArray.map fun i => ps[i]!
  let activeCount := (List.range n).countP active.testBit
  reachesAll n edges ((1 <<< n) - 1) &&
    reachesAll n edges active &&
    edges.countP (fun (i, j) => !(active.testBit i && active.testBit j)) == n - activeCount

/-- Check that the marked endpoints lie among the active positions. -/
def markedActive (ps : Array (Nat × Nat)) (mask active mark : Nat) : Bool :=
  (ps[mark]?.any fun (i, j) => active.testBit i && active.testBit j) && mask.testBit mark

/-- The induced type on the first r positions of a flag. -/
structure TypeKey where
  /-- The number of root vertices. -/
  size : Nat
  /-- The adjacency mask on the root vertices. -/
  mask : Nat
  /-- The bit mask of the active root vertices. -/
  active : Nat
  deriving DecidableEq, BEq, Hashable, Repr

/-- Test whether the auxiliary graph of the type is a tree. Starting the
connectivity search at all active positions accounts for the auxiliary root. -/
def typeHasForest (root : TypeKey) : Bool :=
  let ps := pairs root.size
  let edges := ((List.range ps.size).filter root.mask.testBit).toArray.map fun i => ps[i]!
  let activeCount := (List.range root.size).countP root.active.testBit
  connectedFrom root.size edges ((1 <<< root.size) - 1) root.active &&
    edges.countP (fun (i, j) => !(root.active.testBit i && root.active.testBit j)) ==
      root.size - activeCount

/-- The induced graph-edge mask on an initial segment. -/
def inducedMask (n mask r : Nat) : Nat := Id.run do
  let ps := pairs r
  let mut result := 0
  for k in [:ps.size] do
    let (x, y) := ps[k]!
    if mask.testBit (pairNumber n x y) then
      result := result ||| (1 <<< k)
  return result

/-- The shared type of the flag, including the active status of each position. -/
def flagType (r : Nat) (f : FlagKey) : TypeKey :=
  ⟨r, inducedMask (r + f.extensionSize) f.mask r, f.active % (1 <<< r)⟩

/-- The size, status, mark and connectedness conditions on a flag. -/
def validFlag (r : Nat) (f : FlagKey) : Bool :=
  let n := r + f.extensionSize
  let ps := pairs n
  decide (1 ≤ r ∧ r ≤ 5 ∧ f.extensionSize ≤ min 2 ((7 - r) / 2)) &&
    decide (f.mask < 1 <<< ps.size ∧ f.active < 1 <<< n) &&
    markedActive ps f.mask f.active f.mark &&
    admissible n f.mask f.active

/-- The sparse data of an admissible structure's reduction, in the inherited
order of active positions. -/
def reduceStructure (S : StructureKey) : Option PatternKey := do
  let oldPairs := pairs S.size
  let (x, y) ← oldPairs[S.firstMark]?
  let (z, v) ← oldPairs[S.secondMark]?
  let active := ((List.range S.size).filter S.active.testBit).toArray
  let a := active.size
  let ps := pairs a
  let mut mask := 0
  let mut leaves := Array.replicate a 0
  for i in [:ps.size] do
    let (p, q) := ps[i]!
    if S.mask.testBit (pairNumber S.size active[p]! active[q]!) then
      mask := mask ||| (1 <<< i)
  for j in [:S.size] do
    if !S.active.testBit j then
      for i in [:a] do
        if S.mask.testBit (pairNumber S.size active[i]! j) then
          leaves := leaves.modify i (· + 1)
  let idx := active.toList.idxOf
  return ⟨a, mask, pairNumber a (idx x) (idx y), pairNumber a (idx z) (idx v), leaves⟩

/-- Transfer a mask to the enlarged vertex encoding. -/
def embedMask (n mask size : Nat) (image : Nat → Nat) : Nat := Id.run do
  let ps := pairs n
  let mut out := 0
  for k in [:ps.size] do
    if mask.testBit k then
      let (i, j) := ps[k]!
      out := out ||| (1 <<< pairNumber size (image i) (image j))
  return out

/-- Labelled gluings and their canonical reductions. The caller supplies
two flags of the same type. The list retains every admissible cross-edge
choice, even when several choices have the same reduced pattern. -/
def glue (tables : Array CanonTable) (r : Nat) (f g : FlagKey) : Option (Array PatternKey) := do
  if flagType r f != flagType r g then none else
  let a := f.extensionSize
  let b := g.extensionSize
  let n := r + a + b
  let image (i : Nat) := if i < r then i else i + a
  let left := embedMask (r + a) f.mask n id
  let right := embedMask (r + b) g.mask n image
  let active := f.active ||| ((g.active >>> r) <<< (r + a))
  let (x, y) ← (pairs (r + a))[f.mark]?
  let (z, v) ← (pairs (r + b))[g.mark]?
  let p := pairNumber n x y
  let q := pairNumber n (image z) (image v)
  let mut out := #[]
  for bits in [:1 <<< (a * b)] do
    let mut mask := left ||| right
    for i in [:a] do
      for j in [:b] do
        if bits.testBit (i * b + j) then
          mask := mask ||| (1 <<< pairNumber n (r + i) (r + a + j))
    if admissible n mask active then
      let reduced ← reduceStructure ⟨n, mask, active, p, q⟩
      let key ← canonKey tables reduced
      out := out.push key
  return out

/-- Gluing for flags already validated against the same type. The auxiliary
tree criterion permits only cross edges with two active endpoints. Compute
the reduction before enumerating the choices of these cross edges. -/
def glueValidated (tables : Array CanonTable) (root : TypeKey) (f g : FlagKey) :
    Option (Array PatternKey) := do
  if !typeHasForest root then return #[]
  let r := root.size
  let a := f.extensionSize
  let b := g.extensionSize
  let n := r + a + b
  let image (i : Nat) := if i < r then i else i + a
  let left := embedMask (r + a) f.mask n id
  let right := embedMask (r + b) g.mask n image
  let active := f.active ||| ((g.active >>> r) <<< (r + a))
  let (x, y) ← (pairs (r + a))[f.mark]?
  let (z, v) ← (pairs (r + b))[g.mark]?
  let reduced ← reduceStructure
    ⟨n, left ||| right, active, pairNumber n x y, pairNumber n (image z) (image v)⟩
  let activeList := (List.range n).filter active.testBit
  let mut bridges := #[]
  for i in [r:r + a] do
    if active.testBit i then
      for j in [r + a:n] do
        if active.testBit j then
          bridges := bridges.push (pairNumber reduced.activeSize (activeList.idxOf i)
            (activeList.idxOf j))
  let mut out := #[]
  for bits in [:1 <<< bridges.size] do
    let mut mask := reduced.mask
    for i in [:bridges.size] do
      if bits.testBit i then
        mask := mask ||| (1 <<< bridges[i]!)
    let key ← canonKey tables {reduced with mask := mask}
    out := out.push key
  return out

end EN.Certificate
