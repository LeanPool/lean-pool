/-
Copyright (c) 2026 Nathan Pflueger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nathan Pflueger
-/
module


public import LeanPool.BrillNoetherGraphs.LowGenus.Generated.G4Row096Witnesses
public import LeanPool.BrillNoetherGraphs.Utilities.Subdivision.ClosedRowProof.Tree
public import LeanPool.BrillNoetherGraphs.LowGenus.GenusFourCubicAtlas

/-!
# Generated proof data for `g4row096`

This checked payload is a deep-embedded proof tree.

The proof data encode the `.rpf` as a tree. The public checker under
`Utilities/Subdivision/ClosedRowProof/` validates the tree in the kernel
and supplies the row obligation.

Shape: 9 leaf/leaves, 13 split(s), 0 cutvertex node(s),
19 `use` citation(s) of 14 named subtree(s),
core `n = 6`, `p = 9`, goal `BNExists _ 1 3` on the **closed** length
orthant.

Everything is `List ℤ` read with `List.getD`; the representation keeps kernel reduction compact.
The entailment certificates were synthesised by exact rational Farkas and
re-verified over `ℤ` before emission; the kernel re-checks them anyway.
-/

@[expose] public section

namespace AtanasovRanganathan.GenusFourGeneratedRows.G4Row096

open Utilities

open MarkedGraphs.Certificate
open Utilities.Certificate
open Utilities.Certificate.ContractionForestCensusGeneral
open Utilities.Subdivision.ClosedRowProof

/-- The public atlas core named by `g4row096.rpf`. -/
abbrev core : ExplicitPotential.Core 6 9 :=
  AtanasovRanganathan.GenusFourCubicAtlas.row096Core

/-! ## The named subtrees

One `def` per `(sub k (entry ...) body)` of the `.rpf`.  Each is checked once,
in the closed root domain extended by its entry forms; the `use` citations in
`main` re-derive those forms from their own chamber.  The entry forms are
listed alongside the body in `proof.subs` below.
-/

/-- Named chamber leaf using `rw0` for row 096; its entry inequalities occupy position 0 in
`proof.subs`. -/
def sub0 : PTree :=
  .richLeaf rw0

/-- Named chamber leaf using `w1` for row 096; its entry inequalities occupy position 1 in
`proof.subs`. -/
def sub1 : PTree :=
  .leaf w1

/-- Named chamber leaf using `rw2` for row 096; its entry inequalities occupy position 2 in
`proof.subs`. -/
def sub2 : PTree :=
  .richLeaf rw2

/-- Named chamber leaf using `rw3` for row 096; its entry inequalities occupy position 3 in
`proof.subs`. -/
def sub3 : PTree :=
  .richLeaf rw3

/-- Named chamber leaf using `rw4` for row 096; its entry inequalities occupy position 4 in
`proof.subs`. -/
def sub4 : PTree :=
  .richLeaf rw4

/-- Named chamber leaf using `rw5` for row 096; its entry inequalities occupy position 5 in
`proof.subs`. -/
def sub5 : PTree :=
  .richLeaf rw5

/-- Named chamber leaf using `w6` for row 096; its entry inequalities occupy position 6 in
`proof.subs`. -/
def sub6 : PTree :=
  .leaf w6

/-- Named chamber leaf using `w7` for row 096; its entry inequalities occupy position 7 in
`proof.subs`. -/
def sub7 : PTree :=
  .leaf w7

/-- Named chamber leaf using `w8` for row 096; its entry inequalities occupy position 8 in
`proof.subs`. -/
def sub8 : PTree :=
  .leaf w8

/-- Chamber subtree for row 096, first splitting on `length[0] - 2*length[3] - length[7] -
length[8] ≥ 0`, then citing earlier subtree indices 3, 4, 5. The other branch uses the integer
complement of the split inequality. -/
def sub9 : PTree :=
  .split [0, 1, 0, 0, -2, 0, 0, 0, -1, -1]
    (.split [0, -1, 0, 0, 2, 1, 0, 0, 1, 1]
      (.use 4 [⟨1, [(9, 1)], [], 0⟩, ⟨1, [(10, 1)], [], 0⟩, ⟨1, [(11, 1)], [], 0⟩, ⟨1, [(12, 1)],
        [], 0⟩, ⟨1, [(16, 1)], [], 0⟩, ⟨1, [(17, 1)], [], 0⟩, ⟨1, [(14, 1)], [], 0⟩, ⟨1, [(15, 1)],
        [], 0⟩])
      (.use 5 [⟨1, [(9, 1)], [], 0⟩, ⟨1, [(10, 1)], [], 0⟩, ⟨1, [(11, 1)], [], 0⟩, ⟨1, [(12, 1)],
        [], 0⟩, ⟨1, [(17, 1)], [], 1⟩, ⟨1, [(14, 1)], [], 0⟩, ⟨1, [(15, 1)], [], 0⟩]))
    (.use 3 [⟨1, [(9, 1)], [], 0⟩, ⟨1, [(10, 1)], [], 0⟩, ⟨1, [(11, 1)], [], 0⟩, ⟨1, [(12, 1)], [],
      0⟩, ⟨1, [(13, 1)], [], 0⟩, ⟨1, [(16, 1)], [], 1⟩, ⟨1, [(15, 1)], [], 0⟩])

/-- Chamber subtree for row 096, first splitting on `length[0] - 2*length[3] - length[7] -
length[8] ≥ 0`, then citing earlier subtree indices 6, 7, 8. The other branch uses the integer
complement of the split inequality. -/
def sub10 : PTree :=
  .split [0, 1, 0, 0, -2, 0, 0, 0, -1, -1]
    (.split [0, -1, 0, 0, 2, 1, 0, 0, 1, 1]
      (.use 7 [⟨1, [(9, 1)], [], 0⟩, ⟨1, [(10, 1)], [], 0⟩, ⟨1, [(11, 1)], [], 0⟩, ⟨1, [(12, 1)],
        [], 0⟩, ⟨1, [(16, 1)], [], 0⟩, ⟨1, [(17, 1)], [], 0⟩, ⟨1, [(14, 1)], [], 0⟩, ⟨1, [(15, 1)],
        [], 0⟩])
      (.use 8 [⟨1, [(9, 1)], [], 0⟩, ⟨1, [(10, 1)], [], 0⟩, ⟨1, [(11, 1)], [], 0⟩, ⟨1, [(12, 1)],
        [], 0⟩, ⟨1, [(17, 1)], [], 1⟩, ⟨1, [(14, 1)], [], 0⟩, ⟨1, [(15, 1)], [], 0⟩]))
    (.use 6 [⟨1, [(9, 1)], [], 0⟩, ⟨1, [(10, 1)], [], 0⟩, ⟨1, [(11, 1)], [], 0⟩, ⟨1, [(12, 1)], [],
      0⟩, ⟨1, [(13, 1)], [], 0⟩, ⟨1, [(16, 1)], [], 1⟩, ⟨1, [(15, 1)], [], 0⟩])

/-- Chamber subtree for row 096, first splitting on `-1 + length[7] ≥ 0`, then citing earlier
subtree indices 9, 10. The other branch uses the integer complement of the split inequality. -/
def sub11 : PTree :=
  .split [-1, 0, 0, 0, 0, 0, 0, 0, 1]
    (.use 9 [⟨1, [(9, 1)], [], 0⟩, ⟨1, [(10, 1)], [], 0⟩, ⟨1, [(11, 1)], [], 0⟩, ⟨1, [(12, 1)], [],
      0⟩, ⟨1, [(13, 1)], [], 0⟩, ⟨1, [(14, 1)], [], 0⟩, ⟨1, [(15, 1)], [], 0⟩])
    (.use 10 [⟨1, [(9, 1)], [], 0⟩, ⟨1, [(10, 1)], [], 0⟩, ⟨1, [(11, 1)], [], 0⟩, ⟨1, [(12, 1)],
      [], 0⟩, ⟨1, [(13, 1)], [], 0⟩, ⟨1, [(14, 1)], [], 0⟩, ⟨1, [(15, 1)], [], 0⟩])

/-- Chamber subtree for row 096, first splitting on `length[0] - length[3] - length[7] - length[8]
≥ 0`, then citing earlier subtree indices 2, 11. The other branch uses the integer complement
of the split inequality. -/
def sub12 : PTree :=
  .split [0, 1, 0, 0, -1, 0, 0, 0, -1, -1]
    (.split [0, 0, 0, 0, 0, -1, 1]
      (.use 11 [⟨1, [(9, 1)], [], 0⟩, ⟨1, [(10, 1)], [], 0⟩, ⟨1, [(11, 1)], [], 0⟩, ⟨1, [(12, 1)],
        [], 0⟩, ⟨1, [(13, 1)], [], 0⟩, ⟨1, [(14, 1)], [], 0⟩])
      (.auto { vertex := [0, 1, 2, 3, 4, 5], vertexInv := [0, 1, 2, 3, 4, 5], slot := [0, 1, 2, 3,
        5, 4, 6, 7, 8], slotInv := [0, 1, 2, 3, 5, 4, 6, 7, 8], reversed := [false, false, false,
        false, false, false, false, false, false] }
        (.use 11 [⟨1, [(9, 1)], [], 0⟩, ⟨1, [(10, 1)], [], 0⟩, ⟨1, [(11, 1)], [], 0⟩, ⟨1, [(12,
          1)], [], 0⟩, ⟨1, [(13, 1)], [], 0⟩, ⟨1, [(14, 1)], [], 1⟩])))
    (.use 2 [⟨1, [(9, 1)], [], 0⟩, ⟨1, [(10, 1)], [], 0⟩, ⟨1, [(11, 1)], [], 0⟩, ⟨1, [(13, 1)], [],
      0⟩, ⟨1, [(12, 1)], [], 0⟩])

/-- Chamber subtree for row 096, first splitting on `-length[0] + length[3] + length[8] ≥ 0`, then
citing earlier subtree indices 0, 1, 12. The other branch uses the integer complement of the
split inequality. -/
def sub13 : PTree :=
  .split [0, -1, 0, 0, 1, 0, 0, 0, 0, 1]
    (.split [-1, -1, 0, 0, 1, 0, 0, 0, 0, 1]
      (.use 0 [⟨1, [(9, 1)], [], 0⟩, ⟨1, [(10, 1)], [], 0⟩, ⟨1, [(12, 1)], [], 0⟩])
      (.use 1 [⟨1, [(9, 1)], [], 0⟩, ⟨1, [(10, 1)], [], 0⟩, ⟨1, [(11, 1)], [], 0⟩, ⟨1, [(12, 1)],
        [], 0⟩]))
    (.split [0, 0, 0, 0, 0, 0, 0, 1, -1]
      (.use 12 [⟨1, [(9, 1)], [], 0⟩, ⟨1, [(10, 1)], [], 0⟩, ⟨1, [(11, 1)], [], 0⟩, ⟨1, [(12, 1)],
        [], 0⟩])
      (.auto { vertex := [0, 1, 2, 3, 4, 5], vertexInv := [0, 1, 2, 3, 4, 5], slot := [0, 1, 2, 3,
        4, 5, 7, 6, 8], slotInv := [0, 1, 2, 3, 4, 5, 7, 6, 8], reversed := [false, false, false,
        false, false, false, false, false, false] }
        (.use 12 [⟨1, [(9, 1)], [], 0⟩, ⟨1, [(10, 1)], [], 0⟩, ⟨1, [(11, 1)], [], 0⟩, ⟨1, [(12,
          1)], [], 1⟩])))

/-- The proof of the `.rpf`, verbatim: the named subtrees with their entry
contexts, in declaration order, and the main tree.  A `use` node carries one
entailment certificate per entry form of the subtree it cites. -/
def proof : PProof where
  subs :=
    [([[0, 1, 0, 0, -1], [0, 1, 0, 0, 0, 0, 0, 0, 0, -1], [-1, -1, 0, 0, 1, 0, 0, 0, 0, 1]], sub0),
     ([[0, 1, 0, 0, -1], [0, 1, 0, 0, 0, 0, 0, 0, 0, -1], [0, -1, 0, 0, 1, 0, 0, 0, 0, 1], [0, 1,
       0, 0, -1, 0, 0, 0, 0, -1]], sub1),
     ([[0, 1, 0, 0, -1], [0, 1, 0, 0, 0, 0, 0, 0, 0, -1], [-1, 1, 0, 0, -1, 0, 0, 0, 0, -1], [-1,
       -1, 0, 0, 1, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 1, -1]], sub2),
     ([[0, 1, 0, 0, -1], [0, 1, 0, 0, 0, 0, 0, 0, 0, -1], [-1, 1, 0, 0, -1, 0, 0, 0, 0, -1], [0, 0,
       0, 0, 0, 0, 0, 1, -1], [0, 1, 0, 0, -1, 0, 0, 0, -1, -1], [0, -1, 0, 0, 2, 0, 0, 0, 1, 1],
       [-1, 0, 0, 0, 0, 0, 0, 0, 1]], sub3),
     ([[0, 1, 0, 0, -1], [0, 1, 0, 0, 0, 0, 0, 0, 0, -1], [-1, 1, 0, 0, -1, 0, 0, 0, 0, -1], [0, 0,
       0, 0, 0, 0, 0, 1, -1], [0, 1, 0, 0, -2, 0, 0, 0, -1, -1], [0, -1, 0, 0, 2, 1, 0, 0, 1, 1],
       [0, 0, 0, 0, 0, -1, 1], [-1, 0, 0, 0, 0, 0, 0, 0, 1]], sub4),
     ([[0, 1, 0, 0, -1], [0, 1, 0, 0, 0, 0, 0, 0, 0, -1], [-1, 1, 0, 0, -1, 0, 0, 0, 0, -1], [0, 0,
       0, 0, 0, 0, 0, 1, -1], [0, 1, 0, 0, -2, -1, 0, 0, -1, -1], [0, 0, 0, 0, 0, -1, 1], [-1, 0,
       0, 0, 0, 0, 0, 0, 1]], sub5),
     ([[0, 1, 0, 0, -1], [0, 1, 0, 0, 0, 0, 0, 0, 0, -1], [-1, 1, 0, 0, -1, 0, 0, 0, 0, -1], [0, 0,
       0, 0, 0, 0, 0, 1, -1], [0, 1, 0, 0, -1, 0, 0, 0, -1, -1], [0, -1, 0, 0, 2, 0, 0, 0, 1, 1],
       [0, 0, 0, 0, 0, 0, 0, 0, -1]], sub6),
     ([[0, 1, 0, 0, -1], [0, 1, 0, 0, 0, 0, 0, 0, 0, -1], [-1, 1, 0, 0, -1, 0, 0, 0, 0, -1], [0, 0,
       0, 0, 0, 0, 0, 1, -1], [0, 1, 0, 0, -2, 0, 0, 0, -1, -1], [0, -1, 0, 0, 2, 1, 0, 0, 1, 1],
       [0, 0, 0, 0, 0, -1, 1], [0, 0, 0, 0, 0, 0, 0, 0, -1]], sub7),
     ([[0, 1, 0, 0, -1], [0, 1, 0, 0, 0, 0, 0, 0, 0, -1], [-1, 1, 0, 0, -1, 0, 0, 0, 0, -1], [0, 0,
       0, 0, 0, 0, 0, 1, -1], [0, 1, 0, 0, -2, -1, 0, 0, -1, -1], [0, 0, 0, 0, 0, -1, 1], [0, 0, 0,
       0, 0, 0, 0, 0, -1]], sub8),
     ([[0, 1, 0, 0, -1], [0, 1, 0, 0, 0, 0, 0, 0, 0, -1], [-1, 1, 0, 0, -1, 0, 0, 0, 0, -1], [0, 0,
       0, 0, 0, 0, 0, 1, -1], [0, 1, 0, 0, -1, 0, 0, 0, -1, -1], [0, 0, 0, 0, 0, -1, 1], [-1, 0, 0,
       0, 0, 0, 0, 0, 1]], sub9),
     ([[0, 1, 0, 0, -1], [0, 1, 0, 0, 0, 0, 0, 0, 0, -1], [-1, 1, 0, 0, -1, 0, 0, 0, 0, -1], [0, 0,
       0, 0, 0, 0, 0, 1, -1], [0, 1, 0, 0, -1, 0, 0, 0, -1, -1], [0, 0, 0, 0, 0, -1, 1], [0, 0, 0,
       0, 0, 0, 0, 0, -1]], sub10),
     ([[0, 1, 0, 0, -1], [0, 1, 0, 0, 0, 0, 0, 0, 0, -1], [-1, 1, 0, 0, -1, 0, 0, 0, 0, -1], [0, 0,
       0, 0, 0, 0, 0, 1, -1], [0, 1, 0, 0, -1, 0, 0, 0, -1, -1], [0, 0, 0, 0, 0, -1, 1]], sub11),
     ([[0, 1, 0, 0, -1], [0, 1, 0, 0, 0, 0, 0, 0, 0, -1], [-1, 1, 0, 0, -1, 0, 0, 0, 0, -1], [0, 0,
       0, 0, 0, 0, 0, 1, -1]], sub12),
     ([[0, 1, 0, 0, -1], [0, 1, 0, 0, 0, 0, 0, 0, 0, -1]], sub13)]
  main :=
  .split [0, 1, 0, 0, -1]
    (.split [0, 1, 0, 0, 0, 0, 0, 0, 0, -1]
      (.use 13 [⟨1, [(9, 1)], [], 0⟩, ⟨1, [(10, 1)], [], 0⟩])
      (.auto { vertex := [2, 0, 1, 4, 5, 3], vertexInv := [1, 2, 0, 5, 3, 4], slot := [8, 6, 7, 0,
        1, 2, 4, 5, 3], slotInv := [3, 4, 5, 8, 6, 7, 1, 2, 0], reversed := [false, false, false,
        false, false, false, false, false, false] }
        (.auto { vertex := [2, 0, 1, 4, 5, 3], vertexInv := [1, 2, 0, 5, 3, 4], slot := [8, 6, 7,
          0, 1, 2, 4, 5, 3], slotInv := [3, 4, 5, 8, 6, 7, 1, 2, 0], reversed := [false, false,
          false, false, false, false, false, false, false] }
          (.use 13 [⟨1, [(10, 1)], [], 1⟩, ⟨1, [(9, 1), (10, 1)], [], 1⟩]))))
    (.split [0, 0, 0, 0, 1, 0, 0, 0, 0, -1]
      (.auto { vertex := [2, 0, 1, 4, 5, 3], vertexInv := [1, 2, 0, 5, 3, 4], slot := [8, 6, 7, 0,
        1, 2, 4, 5, 3], slotInv := [3, 4, 5, 8, 6, 7, 1, 2, 0], reversed := [false, false, false,
        false, false, false, false, false, false] }
        (.use 13 [⟨1, [(10, 1)], [], 0⟩, ⟨1, [(9, 1)], [], 1⟩]))
      (.auto { vertex := [2, 0, 1, 4, 5, 3], vertexInv := [1, 2, 0, 5, 3, 4], slot := [8, 6, 7, 0,
        1, 2, 4, 5, 3], slotInv := [3, 4, 5, 8, 6, 7, 1, 2, 0], reversed := [false, false, false,
        false, false, false, false, false, false] }
        (.auto { vertex := [2, 0, 1, 4, 5, 3], vertexInv := [1, 2, 0, 5, 3, 4], slot := [8, 6, 7,
          0, 1, 2, 4, 5, 3], slotInv := [3, 4, 5, 8, 6, 7, 1, 2, 0], reversed := [false, false,
          false, false, false, false, false, false, false] }
          (.use 13 [⟨1, [(9, 1), (10, 1)], [], 2⟩, ⟨1, [(10, 1)], [], 1⟩]))))

private theorem subsCheck_append {vertices edges : ℕ}
    (dimension : ℕ) (core : ExplicitPotential.Core vertices edges) (degree : ℤ)
    (earlier : List (List Form)) (front back : List (List Form × PTree)) :
    subsCheck dimension core degree earlier (front ++ back) =
      (subsCheck dimension core degree earlier front &&
        subsCheck dimension core degree (earlier ++ front.map Prod.fst) back) := by
  induction front generalizing earlier with
  | nil => simp only [List.nil_append, List.map_nil, List.append_nil, subsCheck, Bool.true_and]
  | cons subtree front ih =>
    obtain ⟨entry, tree⟩ := subtree
    simp only [List.cons_append, subsCheck, List.map_cons, ih, Bool.and_assoc,
      List.append_assoc, List.nil_append]

private theorem frontChecked :
    subsCheck 9 core 3 [] (proof.subs.take 4) = true := by
  decide +kernel

private theorem middleChecked :
    subsCheck 9 core 3 ((proof.subs.take 4).map Prod.fst)
      ((proof.subs.drop 4).take 5) = true := by
  decide +kernel

private theorem lastChecked :
    subsCheck 9 core 3
      ((proof.subs.take 4).map Prod.fst ++ ((proof.subs.drop 4).take 5).map Prod.fst)
      ((proof.subs.drop 4).drop 5) = true := by
  decide +kernel

private theorem backChecked :
    subsCheck 9 core 3 ((proof.subs.take 4).map Prod.fst) (proof.subs.drop 4) = true := by
  as_aux_lemma =>
    have split := subsCheck_append 9 core 3 ((proof.subs.take 4).map Prod.fst)
      ((proof.subs.drop 4).take 5) ((proof.subs.drop 4).drop 5)
    rw [List.take_append_drop, middleChecked, lastChecked] at split
    exact split

private theorem mainChecked :
    PTree.checksIn 9 core 3 (proof.subs.map Prod.fst) (rootContextClosed 9) proof.main = true := by
  decide +kernel

/-- The deep-embedded checker accepts. Check the groups of named subtrees and the main
tree separately to bound the kernel's working set. -/
theorem checks :
    PProof.checks 9 core 3 (rootContextClosed 9) proof = true := by
  as_aux_lemma =>
    apply Bool.and_eq_true_iff.mpr
    refine ⟨?_, mainChecked⟩
    have split := subsCheck_append 9 core 3 [] (proof.subs.take 4) (proof.subs.drop 4)
    rw [List.take_append_drop, List.nil_append, frontChecked, backChecked] at split
    exact split

/-- **`BNExists … 1 3` for catalog row `g4row096`, from its `.rpf` and nothing
else.**  Quantified over every length vector whose vanishing set is a non-loopy
forest -- every subdivision of the core, and every equal-genus contraction of
one. -/
theorem bnExists (ℓ : Fin 9 → ℕ)
    (hForest : IsForest core (zeroSet ℓ))
    (hNotLoopy : ¬ IsLoopy core (zeroSet ℓ)) :
    BNExists (censusSpec core (by norm_num) ℓ hForest hNotLoopy).graph 1 3 :=
  proof_sound_closed_root core proof 3 (by norm_num) checks ℓ hForest hNotLoopy

/-- The object the conclusion speaks about has the row's genus at every face. -/
theorem genus_eq (ℓ : Fin 9 → ℕ)
    (hForest : IsForest core (zeroSet ℓ))
    (hNotLoopy : ¬ IsLoopy core (zeroSet ℓ)) :
    CFGraph.genus (censusSpec core (by norm_num) ℓ hForest hNotLoopy).graph = 4 := by
  rw [Utilities.Certificate.DegenerateSpec.DegSpec.genus_graph]
  norm_num

end AtanasovRanganathan.GenusFourGeneratedRows.G4Row096
