/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Prefix.Basic
public import LeanPool.OrdinaryChowla.Entropy.Period
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Mass of the prefix weights

Multiplication invariance of the extra factor suffices for the marked mass
calculation. This avoids an additional coprimality requirement when using a
common period containing the initial divisor data.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Entropy.Haar

variable {α : Type*} [Fintype α]

theorem bdd_weighted (w : α → ℝ) (G : α → Obs) (hG : ∀ i, Bdd (G i)) :
    Bdd (fun X n => ∑ i, w i * G i X n) :=
  bdd_sum univ (fun i X n => w i * G i X n) (fun i _ => (bdd_const _).mul (hG i))

theorem I_weighted (u : Cut) (k : ℕ) (w : α → ℝ) (G : α → Obs) (hG : ∀ i, Bdd (G i)) :
    I u k (fun X n => ∑ i, w i * G i X n) = ∑ i, w i * I u k (G i) := by
  rw [I_sum u k univ (fun i X n => w i * G i X n) (fun i _ => (bdd_const _).mul (hG i))]
  exact sum_congr rfl fun i _ => I_const_mul u k (w i) (hG i)

/-- The mark and the extra factor have the same total mass as the extra
factor alone, even when the modulus of that factor is not minimal. -/
theorem I_mark_inv (u : Cut) (k : ℕ) {d M : ℕ} [NeZero M] {U : ℕ → ℝ}
    (hd : 0 < d) (hU : Depends M U) (h : ∀ n, U (d * n) = U n) :
    I u k (fun _ n => Erase.mark d n * U n) = k * Haar.mean M U := by
  let : NeZero d := ⟨hd.ne'⟩
  have hmod : Depends (d * M) (fun n => Erase.mark d n * U n) :=
    ((Depends.mark d).of_dvd (dvd_mul_right d M)).mul (hU.of_dvd (dvd_mul_left M d))
  rw [I_eq_mean u k (d * M) hmod]
  have hs := I_eq_mean u (d * 1) (d * M) hmod
  have he :
      I u (d * 1) (fun _ n => Erase.mark d n * U n) = (d : ℝ) * Haar.mean M U := by
    simp only [Erase.mark, ite_mul, zero_mul]
    rw [I_dilate u 1 (fun _ n => (d : ℝ) * U n) hd]
    simp only [h, I_const_mul u 1 _ hU.bdd, I_eq_mean u 1 M hU, Nat.cast_one, one_mul]
  rw [he, mul_one] at hs
  exact congrArg ((k : ℝ) * ·) (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd.ne') hs.symm)

namespace Family

variable {B : Type*} {ι : B → Type*} [Fintype B] [∀ b, Fintype (ι b)]
  {P : ℕ} (A : Family B ι P)

instance : NeZero A.M := ⟨A.hM.ne'⟩

theorem R_mod : Depends A.M A.R := by
  intro x y hxy
  unfold R
  simp only [fun b i => A.U_mod b i x y hxy]

theorem full_mass (u : Cut) (k : ℕ) (b : B)
    (hU : ∀ b i, Haar.mean A.M (A.U b i) = 1) : I u k (fun _ n => A.full b n) = k := by
  have hb (i : ι b) : Bdd (fun _ n => Erase.mark (A.d b i) n * A.U b i n) :=
    (bdd_mark _ 0).mul (A.U_bdd b i)
  unfold full
  rw [I_weighted u k (A.w b) _ hb]
  have hm (i : ι b) := I_mark_inv u k (A.d_pos b i) (U := A.U b i) (M := A.M)
    (A.U_mod b i) (A.U_d b i)
  simp only [hm, hU, mul_one, ← sum_mul, A.w_sum b, one_mul]

/-- A coarse uniform bound depending only on the period suffices because
the fitting tolerance can be chosen after the period. -/
theorem U_cap (hU : ∀ b i, Haar.mean A.M (A.U b i) = 1) (b : B) (i : ι b) (n : ℕ) :
    A.U b i n ≤ (A.M : ℝ) := by
  have he := hU b i
  rw [Haar.mean, Fintype.expect_eq_sum_div_card, ZMod.card,
    div_eq_iff (Nat.cast_ne_zero.mpr A.hM.ne'), one_mul] at he
  have hn : A.U b i n = A.U b i (n : ZMod A.M).val :=
    A.U_mod b i _ _ (by simp [Nat.ModEq, ZMod.val_natCast])
  rw [hn]
  exact (single_le_sum (f := fun z : ZMod A.M => A.U b i z.val)
    (fun _ _ => A.U_nonneg b i _) (mem_univ (n : ZMod A.M))).trans_eq he

theorem R_distance (u : Cut) {ε : ℝ} (hε : 0 ≤ ε)
    (hm : Haar.mean A.M (fun n => (A.R n - 1) ^ 2) ≤ ε ^ 2) :
    I u 2 (fun _ n => |A.R n - 1|) ≤ 2 * ε := by
  have h := I_dist_sq_le u 2 A.R_bdd (bdd_const 1)
  unfold sqerr at h
  rw [I_eq_mean u 2 A.M (A.R_mod.map fun x => (x - 1) ^ 2), Nat.cast_ofNat] at h
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [h, hm]

/-- The total cost of restoring the truncated weight is controlled by its
mass deficit. This statement allows every bounded error, including errors
depending on the entire prefix observation. -/
theorem restore (u : Cut) (b : B) {ε : ℝ}
    (hU : ∀ b i, Haar.mean A.M (A.U b i) = 1)
    (hmod : Depends A.M (A.W b)) (hW : 1 - ε ≤ Haar.mean A.M (A.W b))
    {e : Obs} (he : Bdd e) (he' : ∀ X n, e X n ≤ 2) :
    I u (16 * A.T b) (fun X n => A.full b n * e X n) / (A.T b : ℝ) ≤
      I u (16 * A.T b) (fun X n => A.W b n * e X n) / (A.T b : ℝ) + 32 * ε := by
  have hT : (0 : ℝ) < A.T b := Nat.cast_pos.mpr (A.T_pos b)
  rw [add_comm, ← sub_le_iff_le_add, ← sub_div, div_le_iff₀ hT,
    ← I_sub u _ ((A.full_bdd b).mul he) ((A.W_bdd b).mul he)]
  have hg := (A.full_bdd b).sub (A.W_bdd b)
  refine (I_mono u _ (((A.full_bdd b).mul he).sub ((A.W_bdd b).mul he))
    (hg.mul (bdd_const 2)) ?_).trans ?_
  · intro X n
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_left (he' X n) (sub_nonneg.mpr (A.W_le b n))
  · rw [I_mul_const u _ hg, I_sub u _ (A.full_bdd b) (A.W_bdd b), A.full_mass u _ b hU,
      I_eq_mean u _ A.M hmod]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hW hT.le]

end Family

end Chowla.Prefix
