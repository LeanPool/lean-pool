/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Calibration.StateIdentities
public import LeanPool.BealConjecture.Packet.Laws
public import Mathlib.Data.Multiset.Fintype

/-! # State Bounds in the Calibration development -/

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration.State
open WindowPrice Spectral
open Real NumberField
open scoped Kronecker BigOperators

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type}
variable [Fintype A] (S : State s q A)

open Classical in
theorem oldMarks_eq_sum :
    S.oldMarks =
      ∑ x : A, ∑ z : S.old x, ∑ i : Letter s.m, S.P.marker (x,i) z S.top := by
  unfold oldMarks Packet.markers
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => congrArg Multiset.sum
    (Multiset.map_univ (S.old x) (fun z => S.P.marker (x,i) z S.top)).symm

open Classical in
theorem oldMarks_pure : S.oldMarks.Pure := S.P.markers_pure _ _
open Classical in
theorem newMarks_pure : S.newMarks.Pure := S.P.markers_pure _ _
open Classical in
theorem marks_pure : S.marks.Pure := (Test.all_add ..).mpr ⟨S.oldMarks_pure,S.newMarks_pure⟩

open Classical in
theorem taps_taps (a : Act K s.m) : (S.taps a).Taps := S.P.taps_taps _ _ _
open Classical in
theorem reserve_taps (a : Act K s.m) (m : ℕ) (H : ℝ) :
    (S.reserve a m H).Taps := S.P.taps_taps _ _ _

open Classical in
/-- Change normalization. -/
theorem sum_eq_denom (f : A → ℝ) :
    (∑ x, S.P.angle.ω * q * f x) = S.denom * 𝔼 x, f x := by
  rw [← Finset.mul_sum, ← Fintype.card_mul_expect, ← mul_assoc]
  rfl

open Classical in
theorem h_nonneg : 0 ≤ S.h :=
  Finset.expect_nonneg fun _ _ => Nat.cast_nonneg _

open Classical in
theorem width_nonneg : 0 ≤ S.width := Finset.expect_nonneg fun _ _ => Leaf.width_nonneg _

namespace Regular

variable {S} {g : Rate} {ε : ℝ} (hr : S.Regular g ε)
include hr

omit [Fintype A] in
theorem q_pos : 0 < q := (g.n_pos _).trans_le hr.q_lo
omit [Fintype A] in
theorem top_pos : 0 < S.top := hr.top ▸ g.r_pos _
open Classical in
theorem denom_pos [Nonempty A] : 0 < S.denom := S.denom_pos hr.q_pos

open Classical in
theorem h_le [Nonempty A] : S.h ≤ g.r 12000 := by
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  exact (Nat.cast_le.mpr (hr.count x)).trans_eq (g.cast_n _)

open Classical in
theorem avg_width_le [Nonempty A] : S.width ≤ g.r 510000 :=
  Finset.expect_le Finset.univ_nonempty fun _ _ => hr.width_le _

end Regular

end OAI.NumberTheory.Beal.Calibration.State
