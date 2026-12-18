/-
Copyright (c) 2026 Egor Lyfar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Egor Lyfar
-/
module

public import LeanPool.HadwigerNelsonBounds.PartsGadgetCertificate

/-!
# Bitset replay of Parts gadget certificates

Each bit records one vertex-color pair on the path. A branch or forced assignment
adds one bit, so testing a neighbor or the endpoints of a triple takes a bit
lookup. The replay agrees with the list-based checker on every certificate.
-/

namespace HadwigerNelsonBounds

private def gadgetColorBit (vertex : Fin 73) (color : Fin 4) : Nat :=
  4 * vertex.val + color.val

private def gadgetInsert (mask : Nat) (vertex : Fin 73) (color : Fin 4) : Nat :=
  2 ^ gadgetColorBit vertex color ||| mask

private def gadgetMask : List PartsGadgetAssignment → Nat
  | [] => 0
  | assignment :: path => gadgetInsert (gadgetMask path) assignment.vertex assignment.color

private theorem gadgetMask_testBit (path : List PartsGadgetAssignment) (vertex : Fin 73)
    (color : Fin 4) :
    (gadgetMask path).testBit (gadgetColorBit vertex color) =
      PartsGadgetHasColorB path vertex color := by
  induction path with
  | nil => simp [gadgetMask, PartsGadgetHasColorB]
  | cons assignment path ih =>
    have bit_eq : gadgetColorBit assignment.vertex assignment.color = gadgetColorBit vertex color ↔
        assignment.vertex = vertex ∧ assignment.color = color := by
      constructor
      · intro h
        have hv : vertex.val = assignment.vertex.val := by
          unfold gadgetColorBit at h
          have := assignment.color.isLt
          have := color.isLt
          omega
        have hc : color.val = assignment.color.val := by
          unfold gadgetColorBit at h
          omega
        exact ⟨Fin.ext hv.symm, Fin.ext hc.symm⟩
      · rintro ⟨rfl, rfl⟩
        rfl
    have test : decide (gadgetColorBit assignment.vertex assignment.color =
        gadgetColorBit vertex color) =
          (assignment.vertex == vertex && assignment.color == color) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, bit_eq, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
    simp only [gadgetMask, gadgetInsert, Nat.testBit_or, Nat.testBit_two_pow, ih,
      PartsGadgetHasColorB, List.any_cons, test]

private def gadgetMaskBlocks (mask : Nat) (vertex : Fin 73) (color : Fin 4) : Bool :=
  (partsGadgetNeighbors vertex).any (fun neighbor =>
      mask.testBit (gadgetColorBit neighbor color)) ||
    (partsGadgetTriplePairs vertex).any fun pair =>
      mask.testBit (gadgetColorBit pair.1 color) && mask.testBit (gadgetColorBit pair.2 color)

private theorem gadgetMaskBlocks_eq (path : List PartsGadgetAssignment) (vertex : Fin 73)
    (color : Fin 4) :
    gadgetMaskBlocks (gadgetMask path) vertex color = PartsGadgetBlocksB path vertex color := by
  unfold gadgetMaskBlocks PartsGadgetBlocksB
  simp only [gadgetMask_testBit]
  congr 1
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨neighbor, hneighbor, hcolor⟩
    rcases partsGadgetHasColorB_eq_true.mp hcolor with ⟨assignment, hmem, rfl, rfl⟩
    exact ⟨assignment, hmem, by simp [hneighbor]⟩
  · rintro ⟨assignment, hmem, hblocked⟩
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hblocked
    exact ⟨assignment.vertex, hblocked.2,
      partsGadgetHasColorB_eq_true.mpr ⟨assignment, hmem, rfl, hblocked.1⟩⟩

private def gadgetMaskForced (mask : Nat) (assignment : PartsGadgetAssignment) : Bool :=
  partsGadgetColors.all fun color =>
    color == assignment.color || gadgetMaskBlocks mask assignment.vertex color

private def gadgetMaskRunStem : List PartsGadgetAssignment → Nat → Option Nat
  | [], mask => some mask
  | assignment :: stem, mask =>
    if gadgetMaskForced mask assignment then
      gadgetMaskRunStem stem (gadgetInsert mask assignment.vertex assignment.color)
    else
      none

private theorem gadgetMaskRunStem_eq (stem path : List PartsGadgetAssignment) :
    gadgetMaskRunStem stem (gadgetMask path) = (PartsGadgetRunStemB stem path).map gadgetMask := by
  induction stem generalizing path with
  | nil => rfl
  | cons assignment stem ih =>
    have hforced : gadgetMaskForced (gadgetMask path) assignment =
        PartsGadgetForcedB path assignment := by
      simp only [gadgetMaskForced, gadgetMaskBlocks_eq, PartsGadgetForcedB]
    cases h : PartsGadgetForcedB path assignment <;>
      simp only [gadgetMaskRunStem, PartsGadgetRunStemB, hforced, h, Bool.false_eq_true,
        ite_false, ite_true, Option.map_none]
    exact ih (assignment :: path)

private def gadgetMaskVerify (nodes : Array (Array PartsGadgetTreeNode)) :
    Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, mask, index =>
    match partsGadgetTreeNodeAt nodes index with
    | none => false
    | some node =>
      match gadgetMaskRunStem node.stem mask with
      | none => false
      | some extended =>
        partsGadgetColors.all fun color =>
          gadgetMaskBlocks extended node.vertex color ||
            match node.child color with
            | none => false
            | some child =>
              gadgetMaskVerify nodes fuel (gadgetInsert extended node.vertex color) child

private theorem gadgetMaskVerify_eq (nodes : Array (Array PartsGadgetTreeNode))
    (fuel : Nat) (path : List PartsGadgetAssignment) (index : Nat) :
    gadgetMaskVerify nodes fuel (gadgetMask path) index = PartsGadgetVerifiesNodeB nodes fuel
      path index := by
  induction fuel generalizing path index with
  | zero => rfl
  | succ fuel ih =>
    simp only [gadgetMaskVerify, PartsGadgetVerifiesNodeB, gadgetMaskRunStem_eq]
    cases partsGadgetTreeNodeAt nodes index with
    | none => rfl
    | some node =>
      cases h : PartsGadgetRunStemB node.stem path with
      | none => simp only [h, Option.map_none]
      | some extended =>
        simp only [h, Option.map_some, gadgetMaskBlocks_eq]
        congr 1
        funext color
        cases node.child color with
        | none => rfl
        | some child =>
          exact congrArg (fun accepted => PartsGadgetBlocksB extended node.vertex color || accepted)
            (ih (⟨node.vertex, color⟩ :: extended) child)

/-- Replay a certificate using bit lookups for the colors of assigned vertices. -/
public def partsGadgetReplay (certificate : PartsGadgetCertificate) : Bool :=
  gadgetMaskVerify certificate.nodes (certificate.nodeCount + 1) (gadgetMask certificate.roots) 0

/-- Successful bitset replay establishes the original checker proposition. -/
public theorem PartsGadgetCertificate.verifies_of_replay (certificate : PartsGadgetCertificate)
    (checked : partsGadgetReplay certificate = true) : certificate.Verifies := by
  simpa only [PartsGadgetCertificate.Verifies, partsGadgetReplay, gadgetMaskVerify_eq] using checked

end HadwigerNelsonBounds
