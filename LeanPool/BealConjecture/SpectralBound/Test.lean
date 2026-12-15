/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Calibration.Calibrated
public import LeanPool.BealConjecture.Calibration.Primed
public import LeanPool.BealConjecture.NeutralSubstitution.Syntax

/-! # Test in the Spectral Bound development -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration.State

open WindowPrice Spectral NumberField OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type}
  [Fintype A] (S : State s q A)

open scoped Classical in
/-- Neutral signals with common increment t. -/
def signals (t : ℝ) : NeutralSubstitution.Signals K S.P.env (A × Fin q) where
  cut := S.P.angle.cut
  y j x i := S.X j x (.inr i)
  typed _ := S.P.typed _
  t j := S.d j.1 + t

open scoped Classical in
/-- The lock test of type `Test K S.P.env` used in the spectral bound. -/
def lockTest (U : ℝ) : Test K S.P.env :=
  (∑ j : A × Fin q, ∑ i, S.ask (fun x => cipherVal s (S.X j x) i) (S.d j.1 + U)) +
  (∑ j : A × Fin q, ∑ i, S.ask (fun x => S.Z j x i) (S.d j.1))

open scoped Classical in
/-- Test with markers, cipher and Z. -/
def neutralTest (U : ℝ) : Test K S.P.env :=
  S.marks + S.lockTest U

open scoped Classical in
/-- With exact flag taps on X. -/
def flagTest (U t : ℝ) (v : FinPlace K) : Test K S.P.env :=
  S.neutralTest U + (S.signals t).flagTaps (s.flag v)

open scoped Classical in
/-- Archive: only old markers and basal taps. -/
def archive : Test K S.P.env :=
  S.oldMarks + S.taps .idle

open scoped Classical in
/-- Archive with reserve. -/
def archivePlus (m : ℕ) (H : ℝ) : Test K S.P.env :=
  S.archive + S.reserve .idle m H

open scoped Classical in
theorem neutralTest_add (U t c : ℝ) :
    S.neutralTest U + (S.signals t).taps c = S.pureTest U (t-c) := by
  rw [neutralTest, pureTest, add_assoc]
  congr 1
  rw [lockTest, add_right_comm, taps_eq]
  rw [NeutralSubstitution.Signals.taps, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs =>
    rw [Fintype.sum_sum_type]
    lhs; rw [Fintype.sum_sum_type]
  simp only [resp_pure]
  simp only [Act.pure, Act.xOnly, pureH, Sum.elim_inl, Sum.elim_inr, add_zero,
    ← add_sub_assoc]
  rfl

open scoped Classical in
theorem flagTaps_eq (U t : ℝ) (v : FinPlace K) :
    (S.signals t).flagTaps (s.flag v) =
      ∑ j : A × Fin q, ∑ i, S.ask (fun x => flagVal s v (S.X j x) i)
        (S.d j.1 + flagH s U t v (.inr i)) := by
  unfold NeutralSubstitution.Signals.flagTaps
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [flagVal, zsmul_eq_mul]
  refine congrArg (Test.tap _) ?_
  fin_cases i <;> simp [signals, flagH] <;> ring

open scoped Classical in
theorem lockTest_taps (U : ℝ) : (S.lockTest U).Taps := by
  simp [lockTest, ask, Test.Taps]

open scoped Classical in
theorem neutralTest_pure (U : ℝ) : (S.neutralTest U).Pure :=
  (Test.all_add ..).mpr ⟨S.marks_pure, (S.lockTest_taps U).pure⟩

open scoped Classical in
theorem fee_neutralTest (U : ℝ) : (S.neutralTest U).fee = S.marks.fee := by
  rw [neutralTest, map_add, (S.lockTest_taps U).fee, add_zero]

open scoped Classical in
theorem archive_pure : S.archive.Pure :=
  (Test.all_add ..).mpr ⟨S.oldMarks_pure, (S.taps_taps _).pure⟩

open scoped Classical in
theorem archivePlus_pure (m : ℕ) (H : ℝ) : (S.archivePlus m H).Pure :=
  (Test.all_add ..).mpr ⟨S.archive_pure, (S.reserve_taps _ _ _).pure⟩

open scoped Classical in
theorem fee_archivePlus (m : ℕ) (H : ℝ) : (S.archivePlus m H).fee = S.oldMarks.fee := by
  rw [archivePlus, archive, map_add, map_add, (S.taps_taps _).fee,
    (S.reserve_taps _ _ _).fee, add_zero, add_zero]

section Splice

open Cone

open scoped Classical in
/-- Take X-side from the first assignment and Z-side from the second. -/
def splice (x y : S.P.Assign) : S.P.Assign
  | (a, .inl i) => x (a,.inl i)
  | (a, .inr i) => y (a,.inr i)

omit [Fintype A] in
@[simp] theorem splice_splice (x y : S.P.Assign) :
    S.splice (S.splice x y) (S.splice y x) = x := by
  funext ⟨a, i⟩
  cases i <;> rfl

open scoped Classical in
/-- Swap Z-sides between paired assignments. -/
def swapZ : Equiv.Perm (S.P.Assign × S.P.Assign) where
  toFun p := (S.splice p.1 p.2, S.splice p.2 p.1)
  invFun p := (S.splice p.1 p.2, S.splice p.2 p.1)
  left_inv p := by simp
  right_inv p := by simp

open scoped Classical in
omit [Fintype A] in
theorem splice_rel [Finite A] {I : Sector} {x x' y y' : S.P.Assign}
    (hx : S.P.env.rel I x x') (hy : S.P.env.rel I y y') :
    S.P.env.rel I (S.splice x y) (S.splice x' y') := by
  rintro ⟨a, i|i⟩
  · exact hx (a,.inl i)
  · exact hy (a,.inr i)

open scoped Classical in
omit [Fintype A] in
theorem swapZ_isIso [Finite A] :
    (S.P.env.prod S.P.env).IsIso (S.P.env.prod S.P.env) S.swapZ := by
  rw [Env.isIso_iff]
  constructor <;> exact fun _ _ _ h => ⟨S.splice_rel h.1 h.2, S.splice_rel h.2 h.1⟩

open scoped Classical in
@[simp] theorem X_splice (j : A × Fin q) (x y : S.P.Assign) :
    S.X j (S.splice x y) = S.X j x := rfl

open scoped Classical in
@[simp] theorem Z_splice (j : A × Fin q) (x y : S.P.Assign) :
    S.Z j (S.splice x y) = S.Z j y := rfl

end Splice

end OAI.NumberTheory.Beal.Calibration.State
