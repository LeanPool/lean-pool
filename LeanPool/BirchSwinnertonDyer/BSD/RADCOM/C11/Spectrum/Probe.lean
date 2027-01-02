/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.Probe

/-!
# Polar plane probes in a column direction

`fstProbe x`, `sndProbe x`, `bothProbe x` as `colProbe x z` at
the three directions z. Plane chart phase always `probePhase x`, real
coordinates `probeVec x z`.
-/

@[expose] public section

open scoped Quaternion
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

open scoped Classical in
/-- The unit quaternion `x / ‖x‖`, taken to be 1 when `x = 0`. -/
def polarQ (x : ℍ) : UQuat :=
  if h : x = 0 then 1 else ⟨‖x‖⁻¹ • x, by simp [norm_smul, h]⟩

open scoped Classical in
@[simp] lemma polarQ_zero : polarQ 0 = 1 := by simp [polarQ]
open scoped Classical in
@[simp] lemma polarQ_one : polarQ 1 = 1 := by simp [polarQ]; rfl

open scoped Classical in
@[simp] lemma norm_smul_polarQ (x : ℍ) : ‖x‖ • (polarQ x : ℍ) = x := by
  by_cases h : x = 0
  · simp [h]
  simp [polarQ, h, smul_smul]

open scoped Classical in
/-- The first coordinate direction `![1,0]`. -/
def fstDir : Fin 2 → ℤ := ![1,0]
open scoped Classical in
/-- The second coordinate direction `![0,1]`. -/
def sndDir : Fin 2 → ℤ := ![0,1]
open scoped Classical in
/-- The diagonal direction `![1,1]`. -/
def bothDir : Fin 2 → ℤ := ![1,1]

open scoped Classical in
lemma bothDir_eq : bothDir = fstDir + sndDir := by
  funext i; fin_cases i <;> simp [bothDir, fstDir, sndDir]

open scoped Classical in
@[simp] lemma fstDir_zero : fstDir 0 = 1 := rfl
open scoped Classical in
@[simp] lemma fstDir_one : fstDir 1 = 0 := rfl
open scoped Classical in
@[simp] lemma sndDir_zero : sndDir 0 = 0 := rfl
open scoped Classical in
@[simp] lemma sndDir_one : sndDir 1 = 1 := rfl
open scoped Classical in
@[simp] lemma bothDir_apply (i) : bothDir i = 1 := by fin_cases i <;> rfl

variable {I : Type}

open scoped Classical in
/-- The unit quaternion phase of the `i`-th entry of the column `x`. -/
def probePhase (x : QCol I) (i : I) : UQuat := polarQ (x i ())

open scoped Classical in
/-- The real vector with `(i,j)` entry `z j` times the norm of the `i`-th entry of `x`. -/
def probeVec (x : QCol I) (z : Fin 2 → ℤ) (ij : I × Fin 2) : ℝ :=
  z ij.2 * ‖x ij.1 ()‖

open scoped Classical in
/-- The family of plane probes with the phases of `x` and real coordinates `probeVec x z`. -/
def colProbe (x : QCol I) (z : Fin 2 → ℤ) : I → PProbe :=
  PProbe.arr (probePhase x) (probeVec x z)

open scoped Classical in
/-- The column probe along the first direction. -/
abbrev fstProbe (x : QCol I) := colProbe x fstDir
open scoped Classical in
/-- The column probe along the second direction. -/
abbrev sndProbe (x : QCol I) := colProbe x sndDir
open scoped Classical in
/-- The column probe along the diagonal direction. -/
abbrev bothProbe (x : QCol I) := colProbe x bothDir

open scoped Classical in
@[simp]
lemma colProbe_qs (x : QCol I) (z) :
    PProbe.qs (colProbe x z) = probePhase x := rfl
open scoped Classical in
@[simp]
lemma colProbe_xs (x : QCol I) (z) :
    PProbe.xs (colProbe x z) = probeVec x z := rfl

open scoped Classical in
lemma probeVec_bothDir (x : QCol I) :
    probeVec x bothDir = probeVec x fstDir + probeVec x sndDir := by
  funext ij; simp [probeVec, bothDir_eq, add_mul]

open scoped Classical in
lemma col_probeVec [Finite I] (x : QCol I) (z) (ij) :
    PProbe.col (probePhase x) (probeVec x z) ij () = (z ij.2 : ℝ) • x ij.1 () := by
  simp only [PProbe.col_apply, probeVec, probePhase, mul_smul, norm_smul_polarQ]

end OAI.NumberTheory.BSD.RADCOM.C11
