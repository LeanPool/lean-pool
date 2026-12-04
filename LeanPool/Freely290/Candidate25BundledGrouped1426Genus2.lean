/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25BundledGrouped1426Genus2ExceptionalSignature3

public import LeanPool.Freely290.Candidate25BundledGrouped1426Genus2ExceptionalSignature2

public import LeanPool.Freely290.Candidate25BundledGrouped1426Genus2ExceptionalSignature1

public import LeanPool.Freely290.Candidate25BundledGrouped1426Genus2ExceptionalSignature0

public import LeanPool.Freely290.Candidate25BundledGrouped1426Genus2Part0
public import LeanPool.Freely290.GroupedCosetCommonMask
public import LeanPool.Freely290.TiledFiniteBool
public import LeanPool.Freely290.Candidate25BundledGrouped1426Genus2Part1
public import LeanPool.Freely290.Candidate25BundledGrouped1426Genus2Part2

/-! # Candidate 25 bundled grouped 1426 genus 2

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 sigs genus
certificate.
-/
def candidate25BundledGrouped1426Genus2Sigs : Fin 4 → ℕ × ℕ × ℕ :=
  ![(0, 0, 0), (0, 2, 1), (0, 0, 1), (0, 2, 0)]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 sig index
part 0 genus certificate.
-/
def candidate25BundledGrouped1426Genus2SigIndexPart0 : Array ℕ :=
  #[0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1,
    0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0,
    0, 0, 0, 0, 0, 1]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 sig index
part 1 genus certificate.
-/
def candidate25BundledGrouped1426Genus2SigIndexPart1 : Array ℕ :=
  #[0, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0,
    0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1, 1, 0]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 sig index
part 2 genus certificate.
-/
def candidate25BundledGrouped1426Genus2SigIndexPart2 : Array ℕ :=
  #[0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 3, 0,
    1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0,
    0, 0, 0, 0, 0, 1]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 sig index
part 3 genus certificate.
-/
def candidate25BundledGrouped1426Genus2SigIndexPart3 : Array ℕ :=
  #[0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 0,
    1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1,
    1, 0, 1, 2, 0, 0]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 sig index
part 4 genus certificate.
-/
def candidate25BundledGrouped1426Genus2SigIndexPart4 : Array ℕ :=
  #[0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 1, 0, 1, 0,
    0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 0,
    1, 0, 0, 0, 1, 1]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 sig index
part 5 genus certificate.
-/
def candidate25BundledGrouped1426Genus2SigIndexPart5 : Array ℕ :=
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 1, 0, 2, 0, 0, 0,
    0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0,
    0, 1, 0, 0, 1, 0]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 sig index
part 6 genus certificate.
-/
def candidate25BundledGrouped1426Genus2SigIndexPart6 : Array ℕ :=
  #[0, 0, 0, 0, 1, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1,
    1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 0, 0,
    1, 0, 1, 0, 0, 0]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 sig index
part 7 genus certificate.
-/
def candidate25BundledGrouped1426Genus2SigIndexPart7 : Array ℕ :=
  #[1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0,
    0, 0, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1,
    2, 0, 0, 0, 0, 0]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 sig index
part 8 genus certificate.
-/
def candidate25BundledGrouped1426Genus2SigIndexPart8 : Array ℕ :=
  #[0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 3, 1, 2, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0,
    0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0,
    0, 0, 1, 0, 1, 0]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 sig index
part 9 genus certificate.
-/
def candidate25BundledGrouped1426Genus2SigIndexPart9 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 0, 0, 1, 0, 1, 1, 2, 0, 0, 0, 0, 1, 0,
    1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
    0, 0, 1, 0, 1, 0]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 sig index
part 10 genus certificate.
-/
def candidate25BundledGrouped1426Genus2SigIndexPart10 : Array ℕ :=
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 2, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 1, 0, 1, 1, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 1, 1, 0, 0]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 sig index
part 11 genus certificate.
-/
def candidate25BundledGrouped1426Genus2SigIndexPart11 : Array ℕ :=
  #[0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1,
    1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0,
    0, 0, 1, 0, 0, 0]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 sig index
part 12 genus certificate.
-/
def candidate25BundledGrouped1426Genus2SigIndexPart12 : Array ℕ :=
  #[0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1,
    1, 0, 0, 0, 0, 0]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 sig index
part 13 genus certificate.
-/
def candidate25BundledGrouped1426Genus2SigIndexPart13 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0,
    0, 1, 0, 0, 1, 0, 0, 3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0,
    0, 0, 0, 1, 0, 0]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 sig index
part 14 genus certificate.
-/
def candidate25BundledGrouped1426Genus2SigIndexPart14 : Array ℕ :=
  #[1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0,
    0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0,
    0, 0, 0, 0, 1, 0]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 sig index
part 15 genus certificate.
-/
def candidate25BundledGrouped1426Genus2SigIndexPart15 : Array ℕ :=
  #[0, 0, 1, 1, 0, 1, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0,
    2, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 2, 0, 0, 0, 0, 1,
    0, 0, 0, 0, 0, 3]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 sig index
part 16 genus certificate.
-/
def candidate25BundledGrouped1426Genus2SigIndexPart16 : Array ℕ :=
  #[0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 3, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0,
    0, 0, 0, 0, 1, 0]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 sig index
part 17 genus certificate.
-/
def candidate25BundledGrouped1426Genus2SigIndexPart17 : Array ℕ :=
  #[0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0,
    0, 3, 1, 1, 0, 0]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 sig index
part 18 genus certificate.
-/
def candidate25BundledGrouped1426Genus2SigIndexPart18 : Array ℕ :=
  #[0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 1,
    0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0,
    1, 1, 0, 1, 0, 0]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 sig index
part 19 genus certificate.
-/
def candidate25BundledGrouped1426Genus2SigIndexPart19 : Array ℕ :=
  #[1, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 3, 1, 2, 0, 0,
    0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0,
    0, 1, 1, 0, 0, 1]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 sig index
part 20 genus certificate.
-/
def candidate25BundledGrouped1426Genus2SigIndexPart20 : Array ℕ :=
  #[1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 0, 0, 1, 0,
    1, 1, 2, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 2, 0, 0, 0,
    0, 0, 0, 1, 0, 0]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 sig index
part 21 genus certificate.
-/
def candidate25BundledGrouped1426Genus2SigIndexPart21 : Array ℕ :=
  #[0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 1, 1,
    0, 1, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 1, 0, 1, 1, 0,
    1, 2, 0, 0, 0, 0]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 sig index
part 22 genus certificate.
-/
def candidate25BundledGrouped1426Genus2SigIndexPart22 : Array ℕ :=
  #[0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0]

/-- The residue classes or their indices for candidate 25 bundled grouped 1426 genus 2 sig index.
-/
def candidate25BundledGrouped1426Genus2SigIndex (j : ℕ) : ℕ :=
  let part :=
    match j / 64 with
    | 0 => candidate25BundledGrouped1426Genus2SigIndexPart0
    | 1 => candidate25BundledGrouped1426Genus2SigIndexPart1
    | 2 => candidate25BundledGrouped1426Genus2SigIndexPart2
    | 3 => candidate25BundledGrouped1426Genus2SigIndexPart3
    | 4 => candidate25BundledGrouped1426Genus2SigIndexPart4
    | 5 => candidate25BundledGrouped1426Genus2SigIndexPart5
    | 6 => candidate25BundledGrouped1426Genus2SigIndexPart6
    | 7 => candidate25BundledGrouped1426Genus2SigIndexPart7
    | 8 => candidate25BundledGrouped1426Genus2SigIndexPart8
    | 9 => candidate25BundledGrouped1426Genus2SigIndexPart9
    | 10 => candidate25BundledGrouped1426Genus2SigIndexPart10
    | 11 => candidate25BundledGrouped1426Genus2SigIndexPart11
    | 12 => candidate25BundledGrouped1426Genus2SigIndexPart12
    | 13 => candidate25BundledGrouped1426Genus2SigIndexPart13
    | 14 => candidate25BundledGrouped1426Genus2SigIndexPart14
    | 15 => candidate25BundledGrouped1426Genus2SigIndexPart15
    | 16 => candidate25BundledGrouped1426Genus2SigIndexPart16
    | 17 => candidate25BundledGrouped1426Genus2SigIndexPart17
    | 18 => candidate25BundledGrouped1426Genus2SigIndexPart18
    | 19 => candidate25BundledGrouped1426Genus2SigIndexPart19
    | 20 => candidate25BundledGrouped1426Genus2SigIndexPart20
    | 21 => candidate25BundledGrouped1426Genus2SigIndexPart21
    | 22 => candidate25BundledGrouped1426Genus2SigIndexPart22
    | _ => #[]
  part.getD (j % 64) 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 sig genus
certificate.
-/
def candidate25BundledGrouped1426Genus2Sig (r : Fin 1426) : Fin 4 :=
  ⟨candidate25BundledGrouped1426Genus2SigIndex r.val % 4, Nat.mod_lt _ (by decide)⟩

private def candidate25BundledGrouped1426Genus2MatchCheck (r : Fin 1426) : Bool :=
  decide (
      ([0, 5, 7, 10, 14, 19, 20, 28, 33, 38, 40, 45, 51, 56, 63, 66, 67, 69, 76, 80, 90,
                  97, 102, 103, 107, 109, 111, 112, 113, 125, 126, 129, 132, 134, 138,
                  143, 149, 152, 155, 157, 159, 160, 171, 175, 180, 183, 191, 194, 195,
                  204, 205, 206, 214, 217, 218, 221, 222, 224, 226, 227, 235, 237, 245,
                  249, 250, 252, 253, 258, 264, 267, 268, 273, 276, 281, 283, 286, 287,
                  293, 295, 297, 298, 299, 304, 310, 314, 318, 319, 320, 329, 341, 342,
                  343, 345, 350, 355, 359, 360, 366, 373, 379, 382, 388, 390, 391, 405,
                  408, 410, 411, 412, 413, 419, 421, 428, 431, 434, 435, 436, 442, 444,
                  448, 452, 454, 459, 465, 467, 470, 474, 475, 479, 481, 483, 490, 493,
                  497, 498, 500, 503, 504, 505, 506, 516, 521, 527, 528, 529, 534, 536,
                  543, 546, 552, 559, 562, 563, 566, 567, 572, 574, 586, 589, 590, 594,
                  596, 597, 598, 603, 605, 608, 609, 617, 620, 621, 628, 636, 638, 640,
                  651, 655, 658, 659, 661, 665, 667, 682, 684, 686, 687, 689, 690, 700,
                  701, 707, 710] :
                List ℕ).contains
            (r.val % 713) =
          true →
        (candidate25BundledGrouped1426Genus2Q2Code (r.val % 2),
            candidate25BundledGrouped1426Genus2Q23Code (r.val % 23),
            candidate25BundledGrouped1426Genus2Q31Code (r.val % 31)) =
          candidate25BundledGrouped1426Genus2Sigs
            (candidate25BundledGrouped1426Genus2Sig r)
  )

private theorem candidate25BundledGrouped1426Genus2MatchTile00 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 0 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile01 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 32 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile02 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 64 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile03 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 96 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile04 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 128 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile05 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 160 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile06 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 192 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile07 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 224 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile08 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 256 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile09 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 288 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile10 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 320 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile11 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 352 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile12 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 384 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile13 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 416 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile14 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 448 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile15 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 480 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile16 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 512 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile17 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 544 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile18 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 576 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile19 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 608 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile20 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 640 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile21 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 672 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile22 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 704 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile23 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 736 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile24 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 768 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile25 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 800 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile26 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 832 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile27 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 864 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile28 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 896 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile29 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 928 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile30 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 960 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile31 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 992 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile32 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 1024 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile33 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 1056 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile34 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 1088 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile35 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 1120 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile36 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 1152 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile37 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 1184 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile38 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 1216 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile39 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 1248 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile40 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 1280 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile41 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 1312 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile42 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 1344 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile43 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 1376 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTile44 :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 1408 = true := by
  decide +kernel

private theorem candidate25BundledGrouped1426Genus2MatchTiles (i : Fin 45) :
    finiteBoolTile candidate25BundledGrouped1426Genus2MatchCheck 5 (32 * i.val) = true := by
  fin_cases i
  · exact candidate25BundledGrouped1426Genus2MatchTile00
  · exact candidate25BundledGrouped1426Genus2MatchTile01
  · exact candidate25BundledGrouped1426Genus2MatchTile02
  · exact candidate25BundledGrouped1426Genus2MatchTile03
  · exact candidate25BundledGrouped1426Genus2MatchTile04
  · exact candidate25BundledGrouped1426Genus2MatchTile05
  · exact candidate25BundledGrouped1426Genus2MatchTile06
  · exact candidate25BundledGrouped1426Genus2MatchTile07
  · exact candidate25BundledGrouped1426Genus2MatchTile08
  · exact candidate25BundledGrouped1426Genus2MatchTile09
  · exact candidate25BundledGrouped1426Genus2MatchTile10
  · exact candidate25BundledGrouped1426Genus2MatchTile11
  · exact candidate25BundledGrouped1426Genus2MatchTile12
  · exact candidate25BundledGrouped1426Genus2MatchTile13
  · exact candidate25BundledGrouped1426Genus2MatchTile14
  · exact candidate25BundledGrouped1426Genus2MatchTile15
  · exact candidate25BundledGrouped1426Genus2MatchTile16
  · exact candidate25BundledGrouped1426Genus2MatchTile17
  · exact candidate25BundledGrouped1426Genus2MatchTile18
  · exact candidate25BundledGrouped1426Genus2MatchTile19
  · exact candidate25BundledGrouped1426Genus2MatchTile20
  · exact candidate25BundledGrouped1426Genus2MatchTile21
  · exact candidate25BundledGrouped1426Genus2MatchTile22
  · exact candidate25BundledGrouped1426Genus2MatchTile23
  · exact candidate25BundledGrouped1426Genus2MatchTile24
  · exact candidate25BundledGrouped1426Genus2MatchTile25
  · exact candidate25BundledGrouped1426Genus2MatchTile26
  · exact candidate25BundledGrouped1426Genus2MatchTile27
  · exact candidate25BundledGrouped1426Genus2MatchTile28
  · exact candidate25BundledGrouped1426Genus2MatchTile29
  · exact candidate25BundledGrouped1426Genus2MatchTile30
  · exact candidate25BundledGrouped1426Genus2MatchTile31
  · exact candidate25BundledGrouped1426Genus2MatchTile32
  · exact candidate25BundledGrouped1426Genus2MatchTile33
  · exact candidate25BundledGrouped1426Genus2MatchTile34
  · exact candidate25BundledGrouped1426Genus2MatchTile35
  · exact candidate25BundledGrouped1426Genus2MatchTile36
  · exact candidate25BundledGrouped1426Genus2MatchTile37
  · exact candidate25BundledGrouped1426Genus2MatchTile38
  · exact candidate25BundledGrouped1426Genus2MatchTile39
  · exact candidate25BundledGrouped1426Genus2MatchTile40
  · exact candidate25BundledGrouped1426Genus2MatchTile41
  · exact candidate25BundledGrouped1426Genus2MatchTile42
  · exact candidate25BundledGrouped1426Genus2MatchTile43
  · exact candidate25BundledGrouped1426Genus2MatchTile44

theorem candidate25BundledGrouped1426Genus2Matches :
    ∀ r : Fin 1426,
      ([0, 5, 7, 10, 14, 19, 20, 28, 33, 38, 40, 45, 51, 56, 63, 66, 67, 69, 76, 80, 90,
                  97, 102, 103, 107, 109, 111, 112, 113, 125, 126, 129, 132, 134, 138,
                  143, 149, 152, 155, 157, 159, 160, 171, 175, 180, 183, 191, 194, 195,
                  204, 205, 206, 214, 217, 218, 221, 222, 224, 226, 227, 235, 237, 245,
                  249, 250, 252, 253, 258, 264, 267, 268, 273, 276, 281, 283, 286, 287,
                  293, 295, 297, 298, 299, 304, 310, 314, 318, 319, 320, 329, 341, 342,
                  343, 345, 350, 355, 359, 360, 366, 373, 379, 382, 388, 390, 391, 405,
                  408, 410, 411, 412, 413, 419, 421, 428, 431, 434, 435, 436, 442, 444,
                  448, 452, 454, 459, 465, 467, 470, 474, 475, 479, 481, 483, 490, 493,
                  497, 498, 500, 503, 504, 505, 506, 516, 521, 527, 528, 529, 534, 536,
                  543, 546, 552, 559, 562, 563, 566, 567, 572, 574, 586, 589, 590, 594,
                  596, 597, 598, 603, 605, 608, 609, 617, 620, 621, 628, 636, 638, 640,
                  651, 655, 658, 659, 661, 665, 667, 682, 684, 686, 687, 689, 690, 700,
                  701, 707, 710] :
                List ℕ).contains
            (r.val % 713) =
          true →
        (candidate25BundledGrouped1426Genus2Q2Code (r.val % 2),
            candidate25BundledGrouped1426Genus2Q23Code (r.val % 23),
            candidate25BundledGrouped1426Genus2Q31Code (r.val % 31)) =
          candidate25BundledGrouped1426Genus2Sigs
            (candidate25BundledGrouped1426Genus2Sig r) := by
  intro r
  exact of_decide_eq_true (forall_fin_of_bool_tiles (depth := 5) (by decide)
    candidate25BundledGrouped1426Genus2MatchCheck candidate25BundledGrouped1426Genus2MatchTiles r)


theorem candidate25BundledGrouped1426Genus2Joint0 :
    (candidate25BundledGrouped1426Genus2Q2Set 0).all
        (fun a ↦
          (candidate25BundledGrouped1426Genus2Q23Set 0).all fun b ↦
            (candidate25BundledGrouped1426Genus2Q31Set 0).all fun v ↦
              groupedCosetCommonCheck 63 a b v) =
      true :=
  candidate25BundledGrouped1426Genus2ExceptionalSignature0

theorem candidate25BundledGrouped1426Genus2Joint1 :
    (candidate25BundledGrouped1426Genus2Q2Set 0).all
        (fun a ↦
          (candidate25BundledGrouped1426Genus2Q23Set 2).all fun b ↦
            (candidate25BundledGrouped1426Genus2Q31Set 1).all fun v ↦
              groupedCosetCommonCheck 63 a b v) =
      true :=
  candidate25BundledGrouped1426Genus2ExceptionalSignature1

theorem candidate25BundledGrouped1426Genus2Joint2 :
    (candidate25BundledGrouped1426Genus2Q2Set 0).all
        (fun a ↦
          (candidate25BundledGrouped1426Genus2Q23Set 0).all fun b ↦
            (candidate25BundledGrouped1426Genus2Q31Set 1).all fun v ↦
              groupedCosetCommonCheck 63 a b v) =
      true :=
  candidate25BundledGrouped1426Genus2ExceptionalSignature2

theorem candidate25BundledGrouped1426Genus2Joint3 :
    (candidate25BundledGrouped1426Genus2Q2Set 0).all
        (fun a ↦
          (candidate25BundledGrouped1426Genus2Q23Set 2).all fun b ↦
            (candidate25BundledGrouped1426Genus2Q31Set 0).all fun v ↦
              groupedCosetCommonCheck 63 a b v) =
      true :=
  candidate25BundledGrouped1426Genus2ExceptionalSignature3

theorem candidate25BundledGrouped1426Genus2_represents {n : ℕ}
    (hg :
      PrimeCosetLocalGood
          [0, 5, 7, 10, 14, 19, 20, 28, 33, 38, 40, 45, 51, 56, 63, 66, 67, 69, 76, 80,
            90, 97, 102, 103, 107, 109, 111, 112, 113, 125, 126, 129, 132, 134, 138, 143,
            149, 152, 155, 157, 159, 160, 171, 175, 180, 183, 191, 194, 195, 204, 205,
            206, 214, 217, 218, 221, 222, 224, 226, 227, 235, 237, 245, 249, 250, 252,
            253, 258, 264, 267, 268, 273, 276, 281, 283, 286, 287, 293, 295, 297, 298,
            299, 304, 310, 314, 318, 319, 320, 329, 341, 342, 343, 345, 350, 355, 359,
            360, 366, 373, 379, 382, 388, 390, 391, 405, 408, 410, 411, 412, 413, 419,
            421, 428, 431, 434, 435, 436, 442, 444, 448, 452, 454, 459, 465, 467, 470,
            474, 475, 479, 481, 483, 490, 493, 497, 498, 500, 503, 504, 505, 506, 516,
            521, 527, 528, 529, 534, 536, 543, 546, 552, 559, 562, 563, 566, 567, 572,
            574, 586, 589, 590, 594, 596, 597, 598, 603, 605, 608, 609, 617, 620, 621,
            628, 636, 638, 640, 651, 655, 658, 659, 661, 665, 667, 682, 684, 686, 687,
            689, 690, 700, 701, 707, 710]
          713 (n : ℤ) =
        true)
    (hn : Represents (detFiftyEightFamilySources 2).toQuadraticForm' n) :
    Represents (detFiftyEightFamilySources 0).toQuadraticForm' n :=
  by
  apply
    groupedCoset_represents (q₀ := 2) (q₁ := 23) (q₂ := 31) (by decide) (by decide)
      (by decide) (by decide)
      [0, 5, 7, 10, 14, 19, 20, 28, 33, 38, 40, 45, 51, 56, 63, 66, 67, 69, 76, 80, 90,
        97, 102, 103, 107, 109, 111, 112, 113, 125, 126, 129, 132, 134, 138, 143, 149,
        152, 155, 157, 159, 160, 171, 175, 180, 183, 191, 194, 195, 204, 205, 206, 214,
        217, 218, 221, 222, 224, 226, 227, 235, 237, 245, 249, 250, 252, 253, 258, 264,
        267, 268, 273, 276, 281, 283, 286, 287, 293, 295, 297, 298, 299, 304, 310, 314,
        318, 319, 320, 329, 341, 342, 343, 345, 350, 355, 359, 360, 366, 373, 379, 382,
        388, 390, 391, 405, 408, 410, 411, 412, 413, 419, 421, 428, 431, 434, 435, 436,
        442, 444, 448, 452, 454, 459, 465, 467, 470, 474, 475, 479, 481, 483, 490, 493,
        497, 498, 500, 503, 504, 505, 506, 516, 521, 527, 528, 529, 534, 536, 543, 546,
        552, 559, 562, 563, 566, 567, 572, 574, 586, 589, 590, 594, 596, 597, 598, 603,
        605, 608, 609, 617, 620, 621, 628, 636, 638, 640, 651, 655, 658, 659, 661, 665,
        667, 682, 684, 686, 687, 689, 690, 700, 701, 707, 710]
      (detFiftyEightFamilySources 0) (detFiftyEightFamilySources 2)
      candidate25BundledGrouped1426Genus2Frames candidate25BundledGrouped1426Genus2Gram
      candidate25BundledGrouped1426Genus2Q2Classes
      candidate25BundledGrouped1426Genus2Q23Classes
      candidate25BundledGrouped1426Genus2Q31Classes
      candidate25BundledGrouped1426Genus2Q2Supports
      candidate25BundledGrouped1426Genus2Q23Supports
      candidate25BundledGrouped1426Genus2Q31Supports _ hg hn
  apply
    groupedJoint_of_signatures
      [0, 5, 7, 10, 14, 19, 20, 28, 33, 38, 40, 45, 51, 56, 63, 66, 67, 69, 76, 80, 90,
        97, 102, 103, 107, 109, 111, 112, 113, 125, 126, 129, 132, 134, 138, 143, 149,
        152, 155, 157, 159, 160, 171, 175, 180, 183, 191, 194, 195, 204, 205, 206, 214,
        217, 218, 221, 222, 224, 226, 227, 235, 237, 245, 249, 250, 252, 253, 258, 264,
        267, 268, 273, 276, 281, 283, 286, 287, 293, 295, 297, 298, 299, 304, 310, 314,
        318, 319, 320, 329, 341, 342, 343, 345, 350, 355, 359, 360, 366, 373, 379, 382,
        388, 390, 391, 405, 408, 410, 411, 412, 413, 419, 421, 428, 431, 434, 435, 436,
        442, 444, 448, 452, 454, 459, 465, 467, 470, 474, 475, 479, 481, 483, 490, 493,
        497, 498, 500, 503, 504, 505, 506, 516, 521, 527, 528, 529, 534, 536, 543, 546,
        552, 559, 562, 563, 566, 567, 572, 574, 586, 589, 590, 594, 596, 597, 598, 603,
        605, 608, 609, 617, 620, 621, 628, 636, 638, 640, 651, 655, 658, 659, 661, 665,
        667, 682, 684, 686, 687, 689, 690, 700, 701, 707, 710]
      candidate25BundledGrouped1426Genus2Q2Set candidate25BundledGrouped1426Genus2Q23Set
      candidate25BundledGrouped1426Genus2Q31Set candidate25BundledGrouped1426Genus2Q2Code
      candidate25BundledGrouped1426Genus2Q23Code
      candidate25BundledGrouped1426Genus2Q31Code candidate25BundledGrouped1426Genus2Sigs
      candidate25BundledGrouped1426Genus2Sig candidate25BundledGrouped1426Genus2Matches
  intro i
  fin_cases i
  · exact candidate25BundledGrouped1426Genus2Joint0
  · exact candidate25BundledGrouped1426Genus2Joint1
  · exact candidate25BundledGrouped1426Genus2Joint2
  · exact candidate25BundledGrouped1426Genus2Joint3

end Freely290
