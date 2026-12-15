/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173PathGraph

/-! # Exact lower-order three-label homomorphism counts -/

@[expose] public section
namespace C173.Call25

open C173.Call05 (verts rowDeg rookAdj shrikhandeAdj)

/-- Number of choices for a third image when its edge constraints to
the first two images are enabled by flags b and c. -/
def thirdImageCount (adj : Nat → Nat → Bool) (i j : Nat) (b c : Bool) : Nat :=
  match b,c with
  | false,false => verts.length
  | true,false => rowDeg adj i
  | false,true => rowDeg adj j
  | true,true => (verts.filter fun k => adj i k && adj j k).length

/-- The optimized row is the actual count of images meeting exactly
the flagged constraints, without imposing injectivity. -/
theorem third_image_exact (adj : Nat → Nat → Bool) (i j : Nat) (b c : Bool) :
    thirdImageCount adj i j b c =
       (verts.filter fun k => (!b || adj i k) && (!c || adj j k)).length := by
  cases b <;> cases c <;> simp [thirdImageCount,rowDeg]
  decide +kernel

/-- Labeled homomorphism count for any simple graph on three labels.
The flags in order are the edges 01, 02 and 12. -/
def homThree (adj : Nat → Nat → Bool) (a b c : Bool) : Nat :=
  (verts.flatMap fun i =>
     ((verts.filter fun j => !a || adj i j).map fun j => thirdImageCount adj i j b c)).foldl (· + ·) 0

/-- The eight masks in lexicographic order (false before true) yields
empty, the single edges, the wedges, and the triangle. -/
def homThreeTable (adj : Nat → Nat → Bool) : List Nat :=
  [false,true].flatMap fun a => [false,true].flatMap fun b =>
    [false,true].map fun c => homThree adj a b c

/-- Exact checked table on both native 16-site adjacency functions.
Isolated labels are counted; no assumption of distinct images is used. -/
theorem hom_three_native_table :
    homThreeTable rookAdj = [4096,1536,1536,576,1536,576,576,192] ∧
    homThreeTable shrikhandeAdj = [4096,1536,1536,576,1536,576,576,192] := by
  decide +kernel

/-- In particular every simple three-label predicate has equal counts. -/
theorem hom_three_equal (a b c : Bool) :
    homThree rookAdj a b c = homThree shrikhandeAdj a b c := by
  have h := hom_three_native_table.1.trans hom_three_native_table.2.symm
  cases a <;> cases b <;> cases c <;>
    simp only [homThreeTable, List.flatMap_cons, List.flatMap_nil, List.map_cons,
      List.map_nil, List.append_nil, List.cons_append, List.nil_append, List.cons.injEq] at h <;> grind

end C173.Call25
