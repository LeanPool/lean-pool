/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32CompactAuxiliary2562Signatures
public import LeanPool.Freely290.GroupedCosetResidualMasks

/-! # Candidate 32 compact auxiliary 2562 residual signature 1

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

private def candidate32CompactAuxiliary2562Residual1Escapes : List ℕ :=
  [0x111888888111221488448488848412995a699559a99aa600000,
    0x22244444422211284488484448482166a5966aa656655900000,
    0x48811112188888412212211111228866a5966aa656655900000,
    0x844222212444448211211222221144995a699559a99aa600000]

private theorem candidate32CompactAuxiliary2562Residual1Part00 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part0.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part01 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part1.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part02 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part2.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part03 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part3.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part04 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part4.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part05 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part5.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part06 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part6.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part07 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part7.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part08 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part8.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part09 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part9.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part10 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part10.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part11 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part11.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part12 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part12.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part13 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part13.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part14 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part14.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part15 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part15.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part16 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part16.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part17 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part17.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part18 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part18.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part19 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part19.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part20 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part20.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part21 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part21.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part22 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part22.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part23 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part23.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part24 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part24.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part25 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part25.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part26 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part26.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part27 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part27.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part28 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part28.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part29 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part29.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part30 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part30.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part31 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part31.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part32 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part32.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part33 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part33.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part34 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part34.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part35 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part35.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part36 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part36.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part37 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part37.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part38 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part38.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part39 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part39.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part40 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part40.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part41 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part41.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part42 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part42.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part43 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part43.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part44 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part44.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part45 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part45.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part46 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part46.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part47 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part47.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part48 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part48.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part49 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part49.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part50 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part50.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part51 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part51.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part52 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part52.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part53 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part53.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part54 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part54.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part55 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part55.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part56 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part56.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part57 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part57.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part58 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part58.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel
private theorem candidate32CompactAuxiliary2562Residual1Part59 :
    candidate32CompactAuxiliary2562Q61MaskSet1Part59.toList.all
        (fun c ↦
          (0xfffff &&& c == 0xfffff) &&
            candidate32CompactAuxiliary2562Residual1Escapes.all (fun p ↦ p &&& c != 0)) =
      true :=
  by decide +kernel

theorem candidate32CompactAuxiliary2562Residual1Joint :
    (candidate32CompactAuxiliary2562Q6Set 0).all
        (fun a ↦
          (candidate32CompactAuxiliary2562Q7Set 0).all fun b ↦
            (candidate32CompactAuxiliary2562Q61Set 1).all fun c ↦
              groupedCosetCommonCheck 204 a b c) =
      true :=
  by
  apply
    groupedJointSet_of_residual_masks (base := 0xfffff) _ _ _
      candidate32CompactAuxiliary2562Residual1Escapes
  · decide +kernel
  · decide +kernel
  · apply
      groupedResidualMasks_of_chunks (base := 0xfffff)
        candidate32CompactAuxiliary2562Residual1Escapes
        candidate32CompactAuxiliary2562Q61MaskSet1Chunks
    intro i
    change Fin 60 at i
    fin_cases i
    · exact candidate32CompactAuxiliary2562Residual1Part00
    · exact candidate32CompactAuxiliary2562Residual1Part01
    · exact candidate32CompactAuxiliary2562Residual1Part02
    · exact candidate32CompactAuxiliary2562Residual1Part03
    · exact candidate32CompactAuxiliary2562Residual1Part04
    · exact candidate32CompactAuxiliary2562Residual1Part05
    · exact candidate32CompactAuxiliary2562Residual1Part06
    · exact candidate32CompactAuxiliary2562Residual1Part07
    · exact candidate32CompactAuxiliary2562Residual1Part08
    · exact candidate32CompactAuxiliary2562Residual1Part09
    · exact candidate32CompactAuxiliary2562Residual1Part10
    · exact candidate32CompactAuxiliary2562Residual1Part11
    · exact candidate32CompactAuxiliary2562Residual1Part12
    · exact candidate32CompactAuxiliary2562Residual1Part13
    · exact candidate32CompactAuxiliary2562Residual1Part14
    · exact candidate32CompactAuxiliary2562Residual1Part15
    · exact candidate32CompactAuxiliary2562Residual1Part16
    · exact candidate32CompactAuxiliary2562Residual1Part17
    · exact candidate32CompactAuxiliary2562Residual1Part18
    · exact candidate32CompactAuxiliary2562Residual1Part19
    · exact candidate32CompactAuxiliary2562Residual1Part20
    · exact candidate32CompactAuxiliary2562Residual1Part21
    · exact candidate32CompactAuxiliary2562Residual1Part22
    · exact candidate32CompactAuxiliary2562Residual1Part23
    · exact candidate32CompactAuxiliary2562Residual1Part24
    · exact candidate32CompactAuxiliary2562Residual1Part25
    · exact candidate32CompactAuxiliary2562Residual1Part26
    · exact candidate32CompactAuxiliary2562Residual1Part27
    · exact candidate32CompactAuxiliary2562Residual1Part28
    · exact candidate32CompactAuxiliary2562Residual1Part29
    · exact candidate32CompactAuxiliary2562Residual1Part30
    · exact candidate32CompactAuxiliary2562Residual1Part31
    · exact candidate32CompactAuxiliary2562Residual1Part32
    · exact candidate32CompactAuxiliary2562Residual1Part33
    · exact candidate32CompactAuxiliary2562Residual1Part34
    · exact candidate32CompactAuxiliary2562Residual1Part35
    · exact candidate32CompactAuxiliary2562Residual1Part36
    · exact candidate32CompactAuxiliary2562Residual1Part37
    · exact candidate32CompactAuxiliary2562Residual1Part38
    · exact candidate32CompactAuxiliary2562Residual1Part39
    · exact candidate32CompactAuxiliary2562Residual1Part40
    · exact candidate32CompactAuxiliary2562Residual1Part41
    · exact candidate32CompactAuxiliary2562Residual1Part42
    · exact candidate32CompactAuxiliary2562Residual1Part43
    · exact candidate32CompactAuxiliary2562Residual1Part44
    · exact candidate32CompactAuxiliary2562Residual1Part45
    · exact candidate32CompactAuxiliary2562Residual1Part46
    · exact candidate32CompactAuxiliary2562Residual1Part47
    · exact candidate32CompactAuxiliary2562Residual1Part48
    · exact candidate32CompactAuxiliary2562Residual1Part49
    · exact candidate32CompactAuxiliary2562Residual1Part50
    · exact candidate32CompactAuxiliary2562Residual1Part51
    · exact candidate32CompactAuxiliary2562Residual1Part52
    · exact candidate32CompactAuxiliary2562Residual1Part53
    · exact candidate32CompactAuxiliary2562Residual1Part54
    · exact candidate32CompactAuxiliary2562Residual1Part55
    · exact candidate32CompactAuxiliary2562Residual1Part56
    · exact candidate32CompactAuxiliary2562Residual1Part57
    · exact candidate32CompactAuxiliary2562Residual1Part58
    · exact candidate32CompactAuxiliary2562Residual1Part59

end Freely290
