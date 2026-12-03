/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23FullUpgradeTargets
public import LeanPool.Freely290.Candidate25IndexedFivePublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MicroPublic

/-! # Candidate 23 checked c25 anchors

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

/-- The candidate 23 via checked 25 084 map data used in the quadratic-form certificates. -/
def candidate23ViaChecked25At084Map : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -4, -6], ![0, -1, -2, 0], ![0, 0, 0, -1], ![0, 0, -1, 0]]

theorem candidate23ViaChecked25_084_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 84).toQuadraticForm') :
    Universal Q :=
  by
  have chk :
    matrixSubformCheck (candidate23FullUpgradeQuadTarget 84)
        (candidate25FullUpgradeQuadTarget 86) candidate23ViaChecked25At084Map =
      true :=
    by decide +kernel
  have transfer :
    Q.comp (f.comp candidate23ViaChecked25At084Map.toLin') =
      (candidate25FullUpgradeQuadTarget 86).toQuadraticForm' :=
    by
    apply QuadraticMap.ext
    intro x
    exact
      (congrArg
            (fun H : QuadraticForm ℤ (Fin 4 → ℤ) ↦
              H (candidate23ViaChecked25At084Map.toLin' x))
            hf).trans
        (congrArg (fun H : QuadraticForm ℤ (Fin 4 → ℤ) ↦ H x)
          (matrixSubformCheck_sound chk))
  apply candidate25IndexedGrouped030Micro_universal_of_comp 19 hc
    (f.comp candidate23ViaChecked25At084Map.toLin')
  have targetMatches : (candidate25IndexedGrouped030MicroEntry 19).target = 86 := by
    decide +kernel
  rw [targetMatches]
  exact transfer

/-- The candidate 23 via checked 25 097 map data used in the quadratic-form certificates. -/
def candidate23ViaChecked25At097Map : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -6, -6], ![0, -1, 0, 0], ![0, 0, -1, -1], ![0, 0, -1, 0]]

theorem candidate23ViaChecked25_097_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 97).toQuadraticForm') :
    Universal Q :=
  by
  have chk :
    matrixSubformCheck (candidate23FullUpgradeQuadTarget 97)
        (candidate25FullUpgradeQuadTarget 98) candidate23ViaChecked25At097Map =
      true :=
    by decide +kernel
  have transfer :
    Q.comp (f.comp candidate23ViaChecked25At097Map.toLin') =
      (candidate25FullUpgradeQuadTarget 98).toQuadraticForm' :=
    by
    apply QuadraticMap.ext
    intro x
    exact
      (congrArg
            (fun H : QuadraticForm ℤ (Fin 4 → ℤ) ↦
              H (candidate23ViaChecked25At097Map.toLin' x))
            hf).trans
        (congrArg (fun H : QuadraticForm ℤ (Fin 4 → ℤ) ↦ H x)
          (matrixSubformCheck_sound chk))
  apply candidate25IndexedFive_universal_of_comp 35 hc
    (f.comp candidate23ViaChecked25At097Map.toLin')
  have targetMatches : (candidate25IndexedFiveEntry 35).target = 98 := by
    decide +kernel
  rw [targetMatches]
  exact transfer

/-- The candidate 23 via checked 25 101 map data used in the quadratic-form certificates. -/
def candidate23ViaChecked25At101Map : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -4, -6], ![0, -1, -2, 0], ![0, 0, 0, -1], ![0, 0, -1, 0]]

theorem candidate23ViaChecked25_101_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 101).toQuadraticForm') :
    Universal Q :=
  by
  have chk :
    matrixSubformCheck (candidate23FullUpgradeQuadTarget 101)
        (candidate25FullUpgradeQuadTarget 103) candidate23ViaChecked25At101Map =
      true :=
    by decide +kernel
  have transfer :
    Q.comp (f.comp candidate23ViaChecked25At101Map.toLin') =
      (candidate25FullUpgradeQuadTarget 103).toQuadraticForm' :=
    by
    apply QuadraticMap.ext
    intro x
    exact
      (congrArg
            (fun H : QuadraticForm ℤ (Fin 4 → ℤ) ↦
              H (candidate23ViaChecked25At101Map.toLin' x))
            hf).trans
        (congrArg (fun H : QuadraticForm ℤ (Fin 4 → ℤ) ↦ H x)
          (matrixSubformCheck_sound chk))
  apply candidate25IndexedFive_universal_of_comp 38 hc
    (f.comp candidate23ViaChecked25At101Map.toLin')
  have targetMatches : (candidate25IndexedFiveEntry 38).target = 103 := by
    decide +kernel
  rw [targetMatches]
  exact transfer

/-- The candidate 23 via checked 25 109 map data used in the quadratic-form certificates. -/
def candidate23ViaChecked25At109Map : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -6, -6], ![0, -1, -1, 0], ![0, 0, -1, -1], ![0, 0, -1, 0]]

theorem candidate23ViaChecked25_109_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 109).toQuadraticForm') :
    Universal Q :=
  by
  have chk :
    matrixSubformCheck (candidate23FullUpgradeQuadTarget 109)
        (candidate25FullUpgradeQuadTarget 111) candidate23ViaChecked25At109Map =
      true :=
    by decide +kernel
  have transfer :
    Q.comp (f.comp candidate23ViaChecked25At109Map.toLin') =
      (candidate25FullUpgradeQuadTarget 111).toQuadraticForm' :=
    by
    apply QuadraticMap.ext
    intro x
    exact
      (congrArg
            (fun H : QuadraticForm ℤ (Fin 4 → ℤ) ↦
              H (candidate23ViaChecked25At109Map.toLin' x))
            hf).trans
        (congrArg (fun H : QuadraticForm ℤ (Fin 4 → ℤ) ↦ H x)
          (matrixSubformCheck_sound chk))
  apply candidate25IndexedGrouped030Micro_universal_of_comp 23 hc
    (f.comp candidate23ViaChecked25At109Map.toLin')
  have targetMatches : (candidate25IndexedGrouped030MicroEntry 23).target = 111 := by
    decide +kernel
  rw [targetMatches]
  exact transfer

/-- The candidate 23 via checked 25 112 map data used in the quadratic-form certificates. -/
def candidate23ViaChecked25At112Map : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -4, -6], ![0, -1, -2, 0], ![0, 0, 0, -1], ![0, 0, -1, 0]]

theorem candidate23ViaChecked25_112_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 112).toQuadraticForm') :
    Universal Q :=
  by
  have chk :
    matrixSubformCheck (candidate23FullUpgradeQuadTarget 112)
        (candidate25FullUpgradeQuadTarget 113) candidate23ViaChecked25At112Map =
      true :=
    by decide +kernel
  have transfer :
    Q.comp (f.comp candidate23ViaChecked25At112Map.toLin') =
      (candidate25FullUpgradeQuadTarget 113).toQuadraticForm' :=
    by
    apply QuadraticMap.ext
    intro x
    exact
      (congrArg
            (fun H : QuadraticForm ℤ (Fin 4 → ℤ) ↦
              H (candidate23ViaChecked25At112Map.toLin' x))
            hf).trans
        (congrArg (fun H : QuadraticForm ℤ (Fin 4 → ℤ) ↦ H x)
          (matrixSubformCheck_sound chk))
  apply candidate25IndexedFive_universal_of_comp 42 hc
    (f.comp candidate23ViaChecked25At112Map.toLin')
  have targetMatches : (candidate25IndexedFiveEntry 42).target = 113 := by
    decide +kernel
  rw [targetMatches]
  exact transfer

end Freely290
