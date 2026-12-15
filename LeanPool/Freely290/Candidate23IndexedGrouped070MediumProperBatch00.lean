/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23ProperQuaternaryInclusions
public import LeanPool.Freely290.Candidate23IndexedGrouped070MediumPublic

/-! # Candidate 23 indexed grouped 070 medium proper batch 00

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23IndexedGrouped070MediumProperBatch00Target032 {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 32).toQuadraticForm') :
    Universal Q :=
  by
  have sourceMatches : candidate23ProperQuaternaryInclusionsSource 0 = 32 := by
    decide +kernel
  have sourceTransfer : Q.comp f =
      (candidate23FullUpgradeQuadTarget
        (candidate23ProperQuaternaryInclusionsSource 0)).toQuadraticForm' := by
    rw [sourceMatches]
    exact hf
  apply candidate23ProperQuaternaryInclusions_of_anchor 0 _ f sourceTransfer
  intro g hg
  apply candidate23IndexedGrouped070Medium_universal_of_comp 40 hc g
  have targetMatches : (candidate23IndexedGrouped070MediumEntry 40).target =
      candidate23ProperQuaternaryInclusionsDest 0 := by decide +kernel
  rw [targetMatches]
  exact hg

theorem candidate23IndexedGrouped070MediumProperBatch00Target052 {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 52).toQuadraticForm') :
    Universal Q :=
  by
  have sourceMatches : candidate23ProperQuaternaryInclusionsSource 4 = 52 := by
    decide +kernel
  have sourceTransfer : Q.comp f =
      (candidate23FullUpgradeQuadTarget
        (candidate23ProperQuaternaryInclusionsSource 4)).toQuadraticForm' := by
    rw [sourceMatches]
    exact hf
  apply candidate23ProperQuaternaryInclusions_of_anchor 4 _ f sourceTransfer
  intro g hg
  apply candidate23IndexedGrouped070Medium_universal_of_comp 80 hc g
  have targetMatches : (candidate23IndexedGrouped070MediumEntry 80).target =
      candidate23ProperQuaternaryInclusionsDest 4 := by decide +kernel
  rw [targetMatches]
  exact hg

theorem candidate23IndexedGrouped070MediumProperBatch00Target088 {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 88).toQuadraticForm') :
    Universal Q :=
  by
  have sourceMatches : candidate23ProperQuaternaryInclusionsSource 13 = 88 := by
    decide +kernel
  have sourceTransfer : Q.comp f =
      (candidate23FullUpgradeQuadTarget
        (candidate23ProperQuaternaryInclusionsSource 13)).toQuadraticForm' := by
    rw [sourceMatches]
    exact hf
  apply candidate23ProperQuaternaryInclusions_of_anchor 13 _ f sourceTransfer
  intro g hg
  apply candidate23IndexedGrouped070Medium_universal_of_comp 160 hc g
  have targetMatches : (candidate23IndexedGrouped070MediumEntry 160).target =
      candidate23ProperQuaternaryInclusionsDest 13 := by decide +kernel
  rw [targetMatches]
  exact hg

theorem candidate23IndexedGrouped070MediumProperBatch00Target090 {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 90).toQuadraticForm') :
    Universal Q :=
  by
  have sourceMatches : candidate23ProperQuaternaryInclusionsSource 15 = 90 := by
    decide +kernel
  have sourceTransfer : Q.comp f =
      (candidate23FullUpgradeQuadTarget
        (candidate23ProperQuaternaryInclusionsSource 15)).toQuadraticForm' := by
    rw [sourceMatches]
    exact hf
  apply candidate23ProperQuaternaryInclusions_of_anchor 15 _ f sourceTransfer
  intro g hg
  apply candidate23IndexedGrouped070Medium_universal_of_comp 50 hc g
  have targetMatches : (candidate23IndexedGrouped070MediumEntry 50).target =
      candidate23ProperQuaternaryInclusionsDest 15 := by decide +kernel
  rw [targetMatches]
  exact hg

theorem candidate23IndexedGrouped070MediumProperBatch00Target095 {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 95).toQuadraticForm') :
    Universal Q :=
  by
  have sourceMatches : candidate23ProperQuaternaryInclusionsSource 17 = 95 := by
    decide +kernel
  have sourceTransfer : Q.comp f =
      (candidate23FullUpgradeQuadTarget
        (candidate23ProperQuaternaryInclusionsSource 17)).toQuadraticForm' := by
    rw [sourceMatches]
    exact hf
  apply candidate23ProperQuaternaryInclusions_of_anchor 17 _ f sourceTransfer
  intro g hg
  apply candidate23IndexedGrouped070Medium_universal_of_comp 53 hc g
  have targetMatches : (candidate23IndexedGrouped070MediumEntry 53).target =
      candidate23ProperQuaternaryInclusionsDest 17 := by decide +kernel
  rw [targetMatches]
  exact hg

theorem candidate23IndexedGrouped070MediumProperBatch00Target098 {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 98).toQuadraticForm') :
    Universal Q :=
  by
  have sourceMatches : candidate23ProperQuaternaryInclusionsSource 20 = 98 := by
    decide +kernel
  have sourceTransfer : Q.comp f =
      (candidate23FullUpgradeQuadTarget
        (candidate23ProperQuaternaryInclusionsSource 20)).toQuadraticForm' := by
    rw [sourceMatches]
    exact hf
  apply candidate23ProperQuaternaryInclusions_of_anchor 20 _ f sourceTransfer
  intro g hg
  apply candidate23IndexedGrouped070Medium_universal_of_comp 55 hc g
  have targetMatches : (candidate23IndexedGrouped070MediumEntry 55).target =
      candidate23ProperQuaternaryInclusionsDest 20 := by decide +kernel
  rw [targetMatches]
  exact hg

theorem candidate23IndexedGrouped070MediumProperBatch00Target100 {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 100).toQuadraticForm') :
    Universal Q :=
  by
  have sourceMatches : candidate23ProperQuaternaryInclusionsSource 21 = 100 := by
    decide +kernel
  have sourceTransfer : Q.comp f =
      (candidate23FullUpgradeQuadTarget
        (candidate23ProperQuaternaryInclusionsSource 21)).toQuadraticForm' := by
    rw [sourceMatches]
    exact hf
  apply candidate23ProperQuaternaryInclusions_of_anchor 21 _ f sourceTransfer
  intro g hg
  apply candidate23IndexedGrouped070Medium_universal_of_comp 58 hc g
  have targetMatches : (candidate23IndexedGrouped070MediumEntry 58).target =
      candidate23ProperQuaternaryInclusionsDest 21 := by decide +kernel
  rw [targetMatches]
  exact hg

theorem candidate23IndexedGrouped070MediumProperBatch00Target102 {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 102).toQuadraticForm') :
    Universal Q :=
  by
  have sourceMatches : candidate23ProperQuaternaryInclusionsSource 23 = 102 := by
    decide +kernel
  have sourceTransfer : Q.comp f =
      (candidate23FullUpgradeQuadTarget
        (candidate23ProperQuaternaryInclusionsSource 23)).toQuadraticForm' := by
    rw [sourceMatches]
    exact hf
  apply candidate23ProperQuaternaryInclusions_of_anchor 23 _ f sourceTransfer
  intro g hg
  apply candidate23IndexedGrouped070Medium_universal_of_comp 63 hc g
  have targetMatches : (candidate23IndexedGrouped070MediumEntry 63).target =
      candidate23ProperQuaternaryInclusionsDest 23 := by decide +kernel
  rw [targetMatches]
  exact hg

theorem candidate23IndexedGrouped070MediumProperBatch00Target106 {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 106).toQuadraticForm') :
    Universal Q :=
  by
  have sourceMatches : candidate23ProperQuaternaryInclusionsSource 25 = 106 := by
    decide +kernel
  have sourceTransfer : Q.comp f =
      (candidate23FullUpgradeQuadTarget
        (candidate23ProperQuaternaryInclusionsSource 25)).toQuadraticForm' := by
    rw [sourceMatches]
    exact hf
  apply candidate23ProperQuaternaryInclusions_of_anchor 25 _ f sourceTransfer
  intro g hg
  apply candidate23IndexedGrouped070Medium_universal_of_comp 67 hc g
  have targetMatches : (candidate23IndexedGrouped070MediumEntry 67).target =
      candidate23ProperQuaternaryInclusionsDest 25 := by decide +kernel
  rw [targetMatches]
  exact hg

theorem candidate23IndexedGrouped070MediumProperBatch00Target113 {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 113).toQuadraticForm') :
    Universal Q :=
  by
  have sourceMatches : candidate23ProperQuaternaryInclusionsSource 32 = 113 := by
    decide +kernel
  have sourceTransfer : Q.comp f =
      (candidate23FullUpgradeQuadTarget
        (candidate23ProperQuaternaryInclusionsSource 32)).toQuadraticForm' := by
    rw [sourceMatches]
    exact hf
  apply candidate23ProperQuaternaryInclusions_of_anchor 32 _ f sourceTransfer
  intro g hg
  apply candidate23IndexedGrouped070Medium_universal_of_comp 74 hc g
  have targetMatches : (candidate23IndexedGrouped070MediumEntry 74).target =
      candidate23ProperQuaternaryInclusionsDest 32 := by decide +kernel
  rw [targetMatches]
  exact hg

theorem candidate23IndexedGrouped070MediumProperBatch00Target116 {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 116).toQuadraticForm') :
    Universal Q :=
  by
  have sourceMatches : candidate23ProperQuaternaryInclusionsSource 34 = 116 := by
    decide +kernel
  have sourceTransfer : Q.comp f =
      (candidate23FullUpgradeQuadTarget
        (candidate23ProperQuaternaryInclusionsSource 34)).toQuadraticForm' := by
    rw [sourceMatches]
    exact hf
  apply candidate23ProperQuaternaryInclusions_of_anchor 34 _ f sourceTransfer
  intro g hg
  apply candidate23IndexedGrouped070Medium_universal_of_comp 75 hc g
  have targetMatches : (candidate23IndexedGrouped070MediumEntry 75).target =
      candidate23ProperQuaternaryInclusionsDest 34 := by decide +kernel
  rw [targetMatches]
  exact hg

theorem candidate23IndexedGrouped070MediumProperBatch00Target121 {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 121).toQuadraticForm') :
    Universal Q :=
  by
  have sourceMatches : candidate23ProperQuaternaryInclusionsSource 38 = 121 := by
    decide +kernel
  have sourceTransfer : Q.comp f =
      (candidate23FullUpgradeQuadTarget
        (candidate23ProperQuaternaryInclusionsSource 38)).toQuadraticForm' := by
    rw [sourceMatches]
    exact hf
  apply candidate23ProperQuaternaryInclusions_of_anchor 38 _ f sourceTransfer
  intro g hg
  apply candidate23IndexedGrouped070Medium_universal_of_comp 80 hc g
  have targetMatches : (candidate23IndexedGrouped070MediumEntry 80).target =
      candidate23ProperQuaternaryInclusionsDest 38 := by decide +kernel
  rw [targetMatches]
  exact hg

theorem candidate23IndexedGrouped070MediumProperBatch00Target124 {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 124).toQuadraticForm') :
    Universal Q :=
  by
  have sourceMatches : candidate23ProperQuaternaryInclusionsSource 40 = 124 := by
    decide +kernel
  have sourceTransfer : Q.comp f =
      (candidate23FullUpgradeQuadTarget
        (candidate23ProperQuaternaryInclusionsSource 40)).toQuadraticForm' := by
    rw [sourceMatches]
    exact hf
  apply candidate23ProperQuaternaryInclusions_of_anchor 40 _ f sourceTransfer
  intro g hg
  apply candidate23IndexedGrouped070Medium_universal_of_comp 83 hc g
  have targetMatches : (candidate23IndexedGrouped070MediumEntry 83).target =
      candidate23ProperQuaternaryInclusionsDest 40 := by decide +kernel
  rw [targetMatches]
  exact hg

theorem candidate23IndexedGrouped070MediumProperBatch00Target128 {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 128).toQuadraticForm') :
    Universal Q :=
  by
  have sourceMatches : candidate23ProperQuaternaryInclusionsSource 41 = 128 := by
    decide +kernel
  have sourceTransfer : Q.comp f =
      (candidate23FullUpgradeQuadTarget
        (candidate23ProperQuaternaryInclusionsSource 41)).toQuadraticForm' := by
    rw [sourceMatches]
    exact hf
  apply candidate23ProperQuaternaryInclusions_of_anchor 41 _ f sourceTransfer
  intro g hg
  apply candidate23IndexedGrouped070Medium_universal_of_comp 89 hc g
  have targetMatches : (candidate23IndexedGrouped070MediumEntry 89).target =
      candidate23ProperQuaternaryInclusionsDest 41 := by decide +kernel
  rw [targetMatches]
  exact hg

theorem candidate23IndexedGrouped070MediumProperBatch00Target129 {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 129).toQuadraticForm') :
    Universal Q :=
  by
  have sourceMatches : candidate23ProperQuaternaryInclusionsSource 42 = 129 := by
    decide +kernel
  have sourceTransfer : Q.comp f =
      (candidate23FullUpgradeQuadTarget
        (candidate23ProperQuaternaryInclusionsSource 42)).toQuadraticForm' := by
    rw [sourceMatches]
    exact hf
  apply candidate23ProperQuaternaryInclusions_of_anchor 42 _ f sourceTransfer
  intro g hg
  apply candidate23IndexedGrouped070Medium_universal_of_comp 91 hc g
  have targetMatches : (candidate23IndexedGrouped070MediumEntry 91).target =
      candidate23ProperQuaternaryInclusionsDest 42 := by decide +kernel
  rw [targetMatches]
  exact hg

theorem candidate23IndexedGrouped070MediumProperBatch00Target137 {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 137).toQuadraticForm') :
    Universal Q :=
  by
  have sourceMatches : candidate23ProperQuaternaryInclusionsSource 47 = 137 := by
    decide +kernel
  have sourceTransfer : Q.comp f =
      (candidate23FullUpgradeQuadTarget
        (candidate23ProperQuaternaryInclusionsSource 47)).toQuadraticForm' := by
    rw [sourceMatches]
    exact hf
  apply candidate23ProperQuaternaryInclusions_of_anchor 47 _ f sourceTransfer
  intro g hg
  apply candidate23IndexedGrouped070Medium_universal_of_comp 101 hc g
  have targetMatches : (candidate23IndexedGrouped070MediumEntry 101).target =
      candidate23ProperQuaternaryInclusionsDest 47 := by decide +kernel
  rw [targetMatches]
  exact hg

theorem candidate23IndexedGrouped070MediumProperBatch00Target141 {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 141).toQuadraticForm') :
    Universal Q :=
  by
  have sourceMatches : candidate23ProperQuaternaryInclusionsSource 50 = 141 := by
    decide +kernel
  have sourceTransfer : Q.comp f =
      (candidate23FullUpgradeQuadTarget
        (candidate23ProperQuaternaryInclusionsSource 50)).toQuadraticForm' := by
    rw [sourceMatches]
    exact hf
  apply candidate23ProperQuaternaryInclusions_of_anchor 50 _ f sourceTransfer
  intro g hg
  apply candidate23IndexedGrouped070Medium_universal_of_comp 104 hc g
  have targetMatches : (candidate23IndexedGrouped070MediumEntry 104).target =
      candidate23ProperQuaternaryInclusionsDest 50 := by decide +kernel
  rw [targetMatches]
  exact hg

theorem candidate23IndexedGrouped070MediumProperBatch00Target142 {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 142).toQuadraticForm') :
    Universal Q :=
  by
  have sourceMatches : candidate23ProperQuaternaryInclusionsSource 51 = 142 := by
    decide +kernel
  have sourceTransfer : Q.comp f =
      (candidate23FullUpgradeQuadTarget
        (candidate23ProperQuaternaryInclusionsSource 51)).toQuadraticForm' := by
    rw [sourceMatches]
    exact hf
  apply candidate23ProperQuaternaryInclusions_of_anchor 51 _ f sourceTransfer
  intro g hg
  apply candidate23IndexedGrouped070Medium_universal_of_comp 106 hc g
  have targetMatches : (candidate23IndexedGrouped070MediumEntry 106).target =
      candidate23ProperQuaternaryInclusionsDest 51 := by decide +kernel
  rw [targetMatches]
  exact hg

theorem candidate23IndexedGrouped070MediumProperBatch00Target143 {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 143).toQuadraticForm') :
    Universal Q :=
  by
  have sourceMatches : candidate23ProperQuaternaryInclusionsSource 52 = 143 := by
    decide +kernel
  have sourceTransfer : Q.comp f =
      (candidate23FullUpgradeQuadTarget
        (candidate23ProperQuaternaryInclusionsSource 52)).toQuadraticForm' := by
    rw [sourceMatches]
    exact hf
  apply candidate23ProperQuaternaryInclusions_of_anchor 52 _ f sourceTransfer
  intro g hg
  apply candidate23IndexedGrouped070Medium_universal_of_comp 107 hc g
  have targetMatches : (candidate23IndexedGrouped070MediumEntry 107).target =
      candidate23ProperQuaternaryInclusionsDest 52 := by decide +kernel
  rw [targetMatches]
  exact hg

theorem candidate23IndexedGrouped070MediumProperBatch00Target147 {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 147).toQuadraticForm') :
    Universal Q :=
  by
  have sourceMatches : candidate23ProperQuaternaryInclusionsSource 56 = 147 := by
    decide +kernel
  have sourceTransfer : Q.comp f =
      (candidate23FullUpgradeQuadTarget
        (candidate23ProperQuaternaryInclusionsSource 56)).toQuadraticForm' := by
    rw [sourceMatches]
    exact hf
  apply candidate23ProperQuaternaryInclusions_of_anchor 56 _ f sourceTransfer
  intro g hg
  apply candidate23IndexedGrouped070Medium_universal_of_comp 112 hc g
  have targetMatches : (candidate23IndexedGrouped070MediumEntry 112).target =
      candidate23ProperQuaternaryInclusionsDest 56 := by decide +kernel
  rw [targetMatches]
  exact hg

theorem candidate23IndexedGrouped070MediumProperBatch00Target161 {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 161).toQuadraticForm') :
    Universal Q :=
  by
  have sourceMatches : candidate23ProperQuaternaryInclusionsSource 67 = 161 := by
    decide +kernel
  have sourceTransfer : Q.comp f =
      (candidate23FullUpgradeQuadTarget
        (candidate23ProperQuaternaryInclusionsSource 67)).toQuadraticForm' := by
    rw [sourceMatches]
    exact hf
  apply candidate23ProperQuaternaryInclusions_of_anchor 67 _ f sourceTransfer
  intro g hg
  apply candidate23IndexedGrouped070Medium_universal_of_comp 124 hc g
  have targetMatches : (candidate23IndexedGrouped070MediumEntry 124).target =
      candidate23ProperQuaternaryInclusionsDest 67 := by decide +kernel
  rw [targetMatches]
  exact hg

theorem candidate23IndexedGrouped070MediumProperBatch00Target171 {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 171).toQuadraticForm') :
    Universal Q :=
  by
  have sourceMatches : candidate23ProperQuaternaryInclusionsSource 77 = 171 := by
    decide +kernel
  have sourceTransfer : Q.comp f =
      (candidate23FullUpgradeQuadTarget
        (candidate23ProperQuaternaryInclusionsSource 77)).toQuadraticForm' := by
    rw [sourceMatches]
    exact hf
  apply candidate23ProperQuaternaryInclusions_of_anchor 77 _ f sourceTransfer
  intro g hg
  apply candidate23IndexedGrouped070Medium_universal_of_comp 132 hc g
  have targetMatches : (candidate23IndexedGrouped070MediumEntry 132).target =
      candidate23ProperQuaternaryInclusionsDest 77 := by decide +kernel
  rw [targetMatches]
  exact hg

theorem candidate23IndexedGrouped070MediumProperBatch00Target176 {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 176).toQuadraticForm') :
    Universal Q :=
  by
  have sourceMatches : candidate23ProperQuaternaryInclusionsSource 82 = 176 := by
    decide +kernel
  have sourceTransfer : Q.comp f =
      (candidate23FullUpgradeQuadTarget
        (candidate23ProperQuaternaryInclusionsSource 82)).toQuadraticForm' := by
    rw [sourceMatches]
    exact hf
  apply candidate23ProperQuaternaryInclusions_of_anchor 82 _ f sourceTransfer
  intro g hg
  apply candidate23IndexedGrouped070Medium_universal_of_comp 138 hc g
  have targetMatches : (candidate23IndexedGrouped070MediumEntry 138).target =
      candidate23ProperQuaternaryInclusionsDest 82 := by decide +kernel
  rw [targetMatches]
  exact hg

theorem candidate23IndexedGrouped070MediumProperBatch00Target182 {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 182).toQuadraticForm') :
    Universal Q :=
  by
  have sourceMatches : candidate23ProperQuaternaryInclusionsSource 87 = 182 := by
    decide +kernel
  have sourceTransfer : Q.comp f =
      (candidate23FullUpgradeQuadTarget
        (candidate23ProperQuaternaryInclusionsSource 87)).toQuadraticForm' := by
    rw [sourceMatches]
    exact hf
  apply candidate23ProperQuaternaryInclusions_of_anchor 87 _ f sourceTransfer
  intro g hg
  apply candidate23IndexedGrouped070Medium_universal_of_comp 140 hc g
  have targetMatches : (candidate23IndexedGrouped070MediumEntry 140).target =
      candidate23ProperQuaternaryInclusionsDest 87 := by decide +kernel
  rw [targetMatches]
  exact hg

theorem candidate23IndexedGrouped070MediumProperBatch00Target204 {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 204).toQuadraticForm') :
    Universal Q :=
  by
  have sourceMatches : candidate23ProperQuaternaryInclusionsSource 109 = 204 := by
    decide +kernel
  have sourceTransfer : Q.comp f =
      (candidate23FullUpgradeQuadTarget
        (candidate23ProperQuaternaryInclusionsSource 109)).toQuadraticForm' := by
    rw [sourceMatches]
    exact hf
  apply candidate23ProperQuaternaryInclusions_of_anchor 109 _ f sourceTransfer
  intro g hg
  apply candidate23IndexedGrouped070Medium_universal_of_comp 164 hc g
  have targetMatches : (candidate23IndexedGrouped070MediumEntry 164).target =
      candidate23ProperQuaternaryInclusionsDest 109 := by decide +kernel
  rw [targetMatches]
  exact hg

theorem candidate23IndexedGrouped070MediumProperBatch00Target207 {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 207).toQuadraticForm') :
    Universal Q :=
  by
  have sourceMatches : candidate23ProperQuaternaryInclusionsSource 112 = 207 := by
    decide +kernel
  have sourceTransfer : Q.comp f =
      (candidate23FullUpgradeQuadTarget
        (candidate23ProperQuaternaryInclusionsSource 112)).toQuadraticForm' := by
    rw [sourceMatches]
    exact hf
  apply candidate23ProperQuaternaryInclusions_of_anchor 112 _ f sourceTransfer
  intro g hg
  apply candidate23IndexedGrouped070Medium_universal_of_comp 167 hc g
  have targetMatches : (candidate23IndexedGrouped070MediumEntry 167).target =
      candidate23ProperQuaternaryInclusionsDest 112 := by decide +kernel
  rw [targetMatches]
  exact hg

theorem candidate23IndexedGrouped070MediumProperBatch00Target216 {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 216).toQuadraticForm') :
    Universal Q :=
  by
  have sourceMatches : candidate23ProperQuaternaryInclusionsSource 121 = 216 := by
    decide +kernel
  have sourceTransfer : Q.comp f =
      (candidate23FullUpgradeQuadTarget
        (candidate23ProperQuaternaryInclusionsSource 121)).toQuadraticForm' := by
    rw [sourceMatches]
    exact hf
  apply candidate23ProperQuaternaryInclusions_of_anchor 121 _ f sourceTransfer
  intro g hg
  apply candidate23IndexedGrouped070Medium_universal_of_comp 174 hc g
  have targetMatches : (candidate23IndexedGrouped070MediumEntry 174).target =
      candidate23ProperQuaternaryInclusionsDest 121 := by decide +kernel
  rw [targetMatches]
  exact hg

theorem candidate23IndexedGrouped070MediumProperBatch00Target232 {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 232).toQuadraticForm') :
    Universal Q :=
  by
  have sourceMatches : candidate23ProperQuaternaryInclusionsSource 137 = 232 := by
    decide +kernel
  have sourceTransfer : Q.comp f =
      (candidate23FullUpgradeQuadTarget
        (candidate23ProperQuaternaryInclusionsSource 137)).toQuadraticForm' := by
    rw [sourceMatches]
    exact hf
  apply candidate23ProperQuaternaryInclusions_of_anchor 137 _ f sourceTransfer
  intro g hg
  apply candidate23IndexedGrouped070Medium_universal_of_comp 194 hc g
  have targetMatches : (candidate23IndexedGrouped070MediumEntry 194).target =
      candidate23ProperQuaternaryInclusionsDest 137 := by decide +kernel
  rw [targetMatches]
  exact hg

theorem candidate23IndexedGrouped070MediumProperBatch00Target242 {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 242).toQuadraticForm') :
    Universal Q :=
  by
  have sourceMatches : candidate23ProperQuaternaryInclusionsSource 146 = 242 := by
    decide +kernel
  have sourceTransfer : Q.comp f =
      (candidate23FullUpgradeQuadTarget
        (candidate23ProperQuaternaryInclusionsSource 146)).toQuadraticForm' := by
    rw [sourceMatches]
    exact hf
  apply candidate23ProperQuaternaryInclusions_of_anchor 146 _ f sourceTransfer
  intro g hg
  apply candidate23IndexedGrouped070Medium_universal_of_comp 206 hc g
  have targetMatches : (candidate23IndexedGrouped070MediumEntry 206).target =
      candidate23ProperQuaternaryInclusionsDest 146 := by decide +kernel
  rw [targetMatches]
  exact hg

end Freely290
