/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
  Kepler.LP.StaticBridge.NodesS7.Base — Ultra-fast zero-Mathlib pure-Init
  kernel checker `nodesWheelB` for `GoodListNodesTl` on S7 archive graphs.

  Extracts cyclic triples `(u, v, w)` directly from each face of `L` in a
  single pass into a 4-way radix trie `Buckets4` (zero `++`, zero `filterVert`
  rescan, zero `maxVertTriples`) and verifies that for every vertex `u`, the
  local dart wheel `{(v, w) | (u, v, w) ∈ triples}` forms a single directed
  cycle using only primitive `Nat.beq`.
-/
module

@[expose] public section


namespace Kepler.LP.StaticBridge.NodesS7

/-- Extract cyclic triples `(u, v, w)` from a face (meaning dart `(u, v)` has
predecessor `(w, u)` in the face, so `nList L (u, v) = (u, w)`). -/
def faceTriplesLoop (first second : Nat) : Nat → List Nat → List (Nat × Nat × Nat)
  | _, [] => []
  | prev, [last] => [(last, first, prev), (first, second, last)]
  | prev, cur :: next :: rest => (cur, next, prev) :: faceTriplesLoop first second cur (next :: rest)

/-- List each face vertex with its next and previous neighbors in cyclic order. -/
def faceTriples : List Nat → List (Nat × Nat × Nat)
  | [] => []
  | [a] => [(a, a, a)]
  | a :: b :: rest => faceTriplesLoop a b a (b :: rest)

/-- Find and remove the first pair `(v, w)` with `v == cur`, returning `some (w, rest)`. -/
def popEdge (cur : Nat) : List (Nat × Nat) → Option (Nat × List (Nat × Nat))
  | [] => none
  | (v, w) :: rest =>
      if Nat.beq v cur then some (w, rest)
      else match popEdge cur rest with
      | none => none
      | some (w', rest') => some (w', (v, w) :: rest')

/-- Consume exactly the specified number of steps and check return to the starting vertex. -/
def walkCycle (target : Nat) : Nat → Nat → List (Nat × Nat) → Bool
  | 0, cur, [] => Nat.beq cur target
  | 0, _, _ :: _ => false
  | k + 1, cur, rem =>
      match popEdge cur rem with
      | none => false
      | some (nxt, rem') => walkCycle target k nxt rem'

/-- Check that the neighboring pairs around one vertex form a single cycle. -/
def checkVertWheel (edges : List (Nat × Nat)) : Bool :=
  match edges with
  | [] => true
  | (v0, w0) :: rest => walkCycle v0 rest.length w0 rest

/-- 4-way radix trie mapping vertex `u` to its local `(v, w)` edge list.
`fail` records overflow beyond `4^fuel`, ensuring collision-free soundness. -/
inductive Buckets4 where
  | empty
  | fail
  | node (here : List (Nat × Nat)) (c0 c1 c2 c3 : Buckets4)

/-- Add a neighbor pair to the vertex's radix-trie bucket with bounded search depth. -/
def insert4 : Nat → Nat → Nat × Nat → Buckets4 → Buckets4
  | _, _, _, .fail => .fail
  | _, 0, e, .empty => .node [e] .empty .empty .empty .empty
  | _, 0, e, .node h c0 c1 c2 c3 => .node (e :: h) c0 c1 c2 c3
  | 0, _ + 1, _, _ => .fail
  | fuel + 1, u, e, .empty =>
      let q := u / 4
      let r := u % 4
      if Nat.beq r 0 then .node [] (insert4 fuel q e .empty) .empty .empty .empty
      else if Nat.beq r 1 then .node [] .empty (insert4 fuel q e .empty) .empty .empty
      else if Nat.beq r 2 then .node [] .empty .empty (insert4 fuel q e .empty) .empty
      else .node [] .empty .empty .empty (insert4 fuel q e .empty)
  | fuel + 1, u, e, .node h c0 c1 c2 c3 =>
      let q := u / 4
      let r := u % 4
      if Nat.beq r 0 then .node h (insert4 fuel q e c0) c1 c2 c3
      else if Nat.beq r 1 then .node h c0 (insert4 fuel q e c1) c2 c3
      else if Nat.beq r 2 then .node h c0 c1 (insert4 fuel q e c2) c3
      else .node h c0 c1 c2 (insert4 fuel q e c3)

/-- Retrieve a vertex's neighbor pairs within the given radix-trie depth. -/
def lookup4 : Nat → Nat → Buckets4 → List (Nat × Nat)
  | _, _, .empty => []
  | _, _, .fail => []
  | _, 0, .node h _ _ _ _ => h
  | 0, _ + 1, .node _ _ _ _ _ => []
  | fuel + 1, u, .node _ c0 c1 c2 c3 =>
      let q := u / 4
      let r := u % 4
      if Nat.beq r 0 then lookup4 fuel q c0
      else if Nat.beq r 1 then lookup4 fuel q c1
      else if Nat.beq r 2 then lookup4 fuel q c2
      else lookup4 fuel q c3

/-- Insert the remaining cyclic neighbor pairs of a face into its per-vertex buckets. -/
def addFaceLoop4 (first second : Nat) : Nat → List Nat → Buckets4 → Buckets4
  | _, [], bk => bk
  | prev, [last], bk =>
      insert4 8 last (first, prev) (insert4 8 first (second, last) bk)
  | prev, cur :: next :: rest, bk =>
      addFaceLoop4 first second cur (next :: rest) (insert4 8 cur (next, prev) bk)

/-- Insert the cyclic neighbor pairs of one face into the radix trie. -/
def addFace4 : List Nat → Buckets4 → Buckets4
  | [], bk => bk
  | [a], bk => insert4 8 a (a, a) bk
  | a :: b :: rest, bk => addFaceLoop4 a b a (b :: rest) bk

/-- Collect the cyclic neighbor pairs of all faces by vertex. -/
def buildBuckets4 : List (List Nat) → Buckets4 → Buckets4
  | [], bk => bk
  | f :: fs, bk => buildBuckets4 fs (addFace4 f bk)

/-- Verify that every vertex bucket forms a cycle and that no bucket construction failed. -/
def checkBuckets4 : Buckets4 → Bool
  | .empty => true
  | .fail => false
  | .node h c0 c1 c2 c3 =>
      checkVertWheel h && checkBuckets4 c0 && checkBuckets4 c1 && checkBuckets4 c2 && checkBuckets4 c3

/-- Check the single-cycle condition at each vertex of the listed faces. -/
def nodesWheelB (L : List (List Nat)) : Bool :=
  checkBuckets4 (buildBuckets4 L .empty)

end Kepler.LP.StaticBridge.NodesS7
