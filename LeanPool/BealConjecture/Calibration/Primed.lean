/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Calibration.StateBounds

/-! # Primed in the Calibration development -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration

open WindowPrice Spectral Matrix NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Kronecker BigOperators

variable {K : Type} [Field K] [NumberField K]

section Forms

variable (s : Input K) {M : Type*} [AddCommGroup M]

open Classical in
/-- The cipher val for the calibration of local costs, given by `x (.inl i) - ∑ j, s.L i j • x
  (.inr j)`. -/
def cipherVal [Module (𝓞 K) M] (x : Coord s.m → M) (i : XCoord s.m) : M :=
  x (.inl i) - ∑ j, s.L i j • x (.inr j)

open Classical in
/-- The flag val for the calibration of local costs, given by `∑ j, (s.flag v).mat i j • x
  (.inr j)`. -/
def flagVal (v : FinPlace K) (x : Coord s.m → M) (i : Fin 2) : M :=
  ∑ j, (s.flag v).mat i j • x (.inr j)

open Classical in
theorem cipher_mulVec (x : Coord s.m → 𝓞 K) :
    cipher s *ᵥ x = Sum.elim (cipherVal s x) (fun i => x (.inr i)) := by
  rw [cipher, fromBlocks_mulVec, one_mulVec, one_mulVec, zero_mulVec, zero_add, neg_mulVec,
    ← sub_eq_add_neg]
  rfl

open Classical in
theorem cipherFlag_mulVec (v : FinPlace K) (x : Coord s.m → 𝓞 K) :
    cipherFlag s v *ᵥ x = Sum.elim (cipherVal s x) (flagVal s v x) := by
  rw [cipherFlag, fromBlocks_mulVec, one_mulVec, zero_mulVec, zero_add, neg_mulVec,
    ← sub_eq_add_neg]
  refine congrArg (Sum.elim (cipherVal s x)) (funext fun i => ?_)
  simp [mulVec, dotProduct, flagVal]

end Forms

namespace State

variable {s : Input K} {q : ℕ} {A : Type} [Fintype A] (S : State s q A)

open Classical in
/-- Vector of primed outputs. -/
def primed (j : A × Fin q) (x : S.P.Assign) (i : Letter s.m) : 𝓞 K :=
  ∑ x', S.B j.1 x' * S.P.out (x', i) j.2 x

open Classical in
/-- The underlying type for the calibration of local costs, given by `S.primed j x (.inl i)`. -/
def X (j : A × Fin q) (x : S.P.Assign) (i : Coord s.m) : 𝓞 K :=
  S.primed j x (.inl i)

open Classical in
/-- The z for the calibration of local costs, given by `S.primed j x (.inr i)`. -/
def Z (j : A × Fin q) (x : S.P.Assign) (i : Coord s.m) : 𝓞 K :=
  S.primed j x (.inr i)

open Classical in
/-- Primed outputs in move basis. -/
def resp (a : Act K s.m) (j : A × Fin q) (x : S.P.Assign) : Letter s.m → 𝓞 K :=
  a.mat *ᵥ S.primed j x

open Classical in
/-- Ask for one tap on a signal in the angle, focused on the middle. -/
def ask (f : S.P.Assign → 𝓞 K) (h : ℝ) (m : ℕ := 0) : Test K S.P.env :=
  Test.tap ⟨S.P.angle.cut, f, S.P.typed _, m⟩ h

open Classical in
theorem ask_taps (f : S.P.Assign → 𝓞 K) (h : ℝ) (m : ℕ) : (S.ask f h m).Taps := by
  simp [ask, Test.Taps]

open Classical in
@[simp] theorem scale_ask (f : S.P.Assign → 𝓞 K) (h : ℝ) (m : ℕ) (b : ℝ) :
    (S.ask f h m).scale b = S.ask f (b*h) m := Test.scale_run ..

open Classical in
theorem row_eq_resp (a : Act K s.m) (j : A × Fin q) (x : S.P.Assign) (i : Letter s.m) :
    S.P.row ((S.B ⊗ₖ a.mat) (j.1,i)) j.2 x = S.resp a j x i := by
  rw [Packet.row, Fintype.sum_prod_type_right]
  simp only [kroneckerMap_apply, resp, mulVec, dotProduct, primed, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x' _ => by
    rw [mul_comm (S.B _ _), mul_assoc]

open Classical in
theorem packet_taps_eq (a : Act K s.m) (h : A × Letter s.m → ℝ) (m : ℕ) :
    S.P.taps (S.B ⊗ₖ a.mat) h m =
      ∑ j : A × Fin q, ∑ i, S.ask (fun x => S.resp a j x i) (h (j.1,i)) m := by
  rw [Packet.taps, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold Packet.tap
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [← S.row_eq_resp]
  rfl

open Classical in
theorem taps_eq (a : Act K s.m) :
    S.taps a = ∑ j : A × Fin q, ∑ i, S.ask (fun x => S.resp a j x i) (S.d j.1 + a.h i) :=
  S.packet_taps_eq ..

open Classical in
theorem reserve_eq (a : Act K s.m) (m : ℕ) (H : ℝ) :
    S.reserve a m H = ∑ j : A × Fin q, ∑ i, S.ask (fun x => S.resp a j x i) H m :=
  S.packet_taps_eq ..

section
variable (j : A × Fin q) (x : S.P.Assign)

open Classical in
theorem resp_idle : S.resp .idle j x = S.primed j x := one_mulVec _

open Classical in
theorem resp_xOnly (M : Matrix (Coord s.m) (Coord s.m) (𝓞 K))
    (h : Coord s.m → ℝ) :
    S.resp (.xOnly M h) j x = Sum.elim (M *ᵥ S.X j x) (S.Z j x) := by
  simp only [resp, Act.xOnly, fromBlocks_mulVec, zero_mulVec, one_mulVec, add_zero, zero_add]
  rfl

open Classical in
theorem resp_pure (U t : ℝ) :
    S.resp (.pure s U t) j x =
      Sum.elim
        (Sum.elim (cipherVal s (S.X j x)) (fun i => S.X j x (.inr i)))
        (S.Z j x) := by
  rw [Act.pure, resp_xOnly, cipher_mulVec]

open Classical in
theorem resp_mix (U t : ℝ) (v : FinPlace K) :
    S.resp (.mix s U t v) j x =
      Sum.elim
        (Sum.elim
          (cipherVal s (S.X j x + S.Z j x))
          (flagVal s v (S.X j x + S.Z j x)))
        (S.Z j x) := by
  simp only [resp, Act.mix, fromBlocks_mulVec, zero_mulVec, one_mulVec, zero_add]
  rw [← mulVec_add, cipherFlag_mulVec]
  rfl

end

open Classical in
/-- Convert from system-normalized price. -/
theorem sum_j_denom (f : A → ℝ) :
    (∑ j : A × Fin q, S.P.angle.ω * f j.1) = S.denom * 𝔼 x, f x := by
  rw [← S.sum_eq_denom, Fintype.sum_prod_type]
  simp [mul_assoc, mul_left_comm S.P.angle.ω]

open Classical in
theorem sum_j_const [Nonempty A] (c : ℝ) :
    (∑ _ : A × Fin q, S.P.angle.ω * c) = S.denom * c := by
  simpa only [Finset.expect_const Finset.univ_nonempty] using S.sum_j_denom (fun _ => c)

open Classical in
theorem denom_mul_resCost (a : Act K s.m) (m : ℕ) (H : ℝ) :
    S.denom * S.resCost a m H =
      ∑ j : A × Fin q, ∑ i,
        S.P.angle.ω * ((H - (S.d j.1 + a.h i)) * (Module.finrank ℚ K * Real.log m)) := by
  rw [resCost, ← sum_j_denom]
  simp only [Finset.mul_sum]

end State
end OAI.NumberTheory.Beal.Calibration
