/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.Volume.Gibbs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.Bridge.Gate
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.Bridge.Debt
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Place.Product

/-!
# Dyadic rebate
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis (soft logBot)

variable {K : Type} [Field K] [NumberField K]
variable {t : ℝ}

open Gen

variable {S : Finset (Place K)} {d : ℝ}

namespace Shuttle

open scoped Classical in
/-- Saving (as a signed cost) plus a quadratic cushion. -/
def rebate (d u : ℝ) := -u + u ^ 2 / d

open scoped Classical in
/-- Select the places above 2. -/
def coldBit := some (⟨2, Nat.prime_two⟩ : Nat.Primes)

open scoped Classical in
/-- Mask to dyadic places. -/
def over (v : Place K) (t : ℝ) := if v.base = coldBit then t else 0

open scoped Classical in
/-- Local correction combining dyadic rebate and archimedean charge. -/
def coupon (v : Place K) (d t : ℝ) :=
  (if v.base = none then t / 2 else 0) + over v (rebate d t)

open scoped Classical in
lemma weight_if {b : Option Nat.Primes} (h : ∀ v : Place K, v.base = b → v ∈ S) (x : ℝ) :
    ∑ v ∈ S, v.weight * (if v.base = b then x else 0) = x := by
  have p := Place.sum_weight_base K b
  rw [finsum_eq_sum_of_support_subset _ (s := S)] at p
  · conv_rhs => rw [← one_mul x, ← p]
    simp [Finset.sum_mul]
  · intro v hv; apply h; by_contra e; simp [Function.mem_support, e] at hv

open scoped Classical in
lemma base_inf (v : Place K) : v.base = none ↔ v.IsInf := by cases v <;> simp [Place.base]

open scoped Classical in
lemma inf_in (hS : Admissible S) (v : Place K) : v.base = none → v ∈ S := by
  intro e; by_contra o; exact hS.finite o ((base_inf v).mp e)

open scoped Classical in
lemma dyadic {v : FinPlace K} (h : (Place.fin v).base = coldBit) : v.resPrime.val = 2 :=
  congrArg Subtype.val (Option.some.inj h)

open scoped Classical in
lemma sum_coupon (hS : Admissible S) (d t : ℝ) :
    ∑ v ∈ S, v.weight * coupon v d t = - t / 2 + t ^ 2 / d := by
  simp only [coupon, over, mul_add, Finset.sum_add_distrib, weight_if (inf_in hS)]
  have h := weight_if (S := S) (b := coldBit) ?_ (rebate d t)
  · refine (congrArg (t / 2 + ·) (Eq.trans ?_ h)).trans ?_
    · refine Finset.sum_congr rfl fun v _ => ?_
      congr
    · unfold rebate; ring
  · rintro (v | v) h
    · exact hS.1 _
    · exact hS.2 _ (dyadic h)

open scoped Classical in
lemma one_le_weight (hS : Admissible S) : 1 ≤ weight S := by
  rw [← weight_if (inf_in hS) 1]
  exact Finset.sum_le_sum fun v _ => mul_le_of_le_one_right v.weight_pos.le (by split <;> simp)

open scoped Classical in
lemma sum_c (hS : Admissible S) (ht : 0 < t) :
    ∑ v ∈ S, v.weight * (localTariff v ht).c = t / 2 := by
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) (weight_if (inf_in hS) (t / 2))
  exact congrArg (v.weight * ·) (if_congr (base_inf v).symm rfl rfl)

open scoped Classical in
lemma coupon_inf {v : Place K} (hv : v.IsInf) : coupon v d t = t / 2 := by
  simp [coupon, (base_inf v).mpr hv, over, coldBit]

open scoped Classical in
lemma coupon_fin {v : Place K} (hv : ¬ v.IsInf) : coupon v d t = rebate d (over v t) := by
  simp only [coupon, base_inf, hv, ite_false, zero_add, over]
  split
  · rfl
  · simp [rebate]

open scoped Classical in
lemma two_cost {v : Place K} (hv : ¬ v.IsInf) (ht : 0 < t) :
    (localTariff v ht).scalar 2 ≤ ↑(-over v t * Real.log 2) := by
  have eq : ‖(2 : Kv v)‖ = v.abv 2 := by simpa only [map_ofNat] using norm_emb v 2
  rw [over]
  split
  next dy =>
    have a : v.abv 2 = 2⁻¹ := by
      cases v with
      | inf _ => simp at hv
      | fin p =>
          change p.abv 2 = _
          simpa [dyadic dy] using p.abv_resPrime
    rw [Tariff.scalar, localTariff_abv, eq, a, Tariff.charge, localTariff_lam,
      OAI.NumberTheory.ExtendedRiemannHypothesis.logBot,
      ite_eq_right (by norm_num), OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe,
        Real.log_inv]
    exact le_of_eq (by rw [mul_neg, neg_mul])
  · rw [neg_zero, zero_mul, WithBot.coe_zero, Tariff.scalar_nonpos, localTariff_abv, eq]
    rw [show (2 : K) = 1 + 1 by ring]
    exact (v.isNonarchimedean hv ..).trans (by simp)

open scoped Classical in
open Real in
lemma soft_binary (hd : 0 < d) (u : ℝ) :
    soft (d / 2) (fun i : Bool => ↑(if i then -u * log 2 else 0)) ≤
      ↑((d + rebate d u) * log 2 / 2) := by
  let z := u * log 2 / d
  have eq : exp (-u * log 2 / (d / 2)) + 1 = exp (-z) * (2 * cosh z) := by
    rw [cosh_eq, mul_div_cancel₀ _ (by norm_num), mul_add, ← exp_add, ← exp_add,
      neg_add_cancel, exp_zero]
    rw [show -u * log 2 / (d / 2) = -z + -z by unfold z; ring, add_comm]
  rw [Gibbs.soft_real (half_pos hd), WithBot.coe_le_coe, Fintype.sum_bool, ite_eq_left rfl,
    ite_eq_right (by decide), zero_div, exp_zero, eq, log_mul (by positivity)
      (mul_ne_zero (by norm_num) (cosh_pos _).ne'), log_exp,
    log_mul (by norm_num) (cosh_pos _).ne']
  have lh : log (cosh z) ≤ z ^ 2 / 2 :=
    (log_le_iff_le_exp (cosh_pos z)).mpr (cosh_le_exp_half_sq _)
  calc
    _ ≤ d / 2 * (-z + (log 2 + z ^ 2 / 2)) := by gcongr
    _ = (d - u) * log 2 / 2 + (u ^ 2 / d) * (log 2 ^ 2 / 2) / 2 := by
      unfold z; field_simp; ring
    _ ≤ (d - u) * log 2 / 2 + (u ^ 2 / d) * (log 2) / 2 := by
      gcongr; nlinarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
        log_pos (by norm_num : (1 : ℝ) < 2)]
    _ = _ := by unfold rebate; ring

variable {a b : Site}

open scoped Classical in
lemma gate_price {F : Type} [Field F] {C : Tariff F} [C.Full]
    (P : Price Site C) (hc : ¬ C.arch) (hd : 0 < d) (hab : dist a b = d)
    {u : ℝ} (h : C.scalar 2 ≤ ↑(-u * Real.log 2)) :
    P.choi (pair a b).view (triple a b).view (gate F) ≤
      ↑((d + rebate d u) * Real.log 2) := by
  refine (gate_choi a b P).trans ((add_le_add (half_price _ _ P hc)
    (half_price _ _ P hc)).trans ?_)
  rw [left, right, hab]
  have l : soft (d / 2) (fun i : Bool => if i then C.scalar 2 else 0) ≤
      ↑((d + rebate d u) * Real.log 2 / 2) := by
    refine le_trans (OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono (half_pos hd).le ?_)
      (soft_binary hd u)
    intro i; split
    · exact h
    · exact le_rfl
  refine (add_le_add l l).trans ?_
  rw [← WithBot.coe_add, add_halves]

open scoped Classical in
lemma gate_cold (P : Price Site (Tariff.cold K)) (hd : 0 < d) (hab : dist a b = d) :
    P.choi (pair a b).view (triple a b).view (gate K) ≤ ↑(d * Real.log 2) := by
  simpa [rebate] using gate_price P not_false hd hab (u := 0)
    (by simp [Tariff.cold_scalar (by norm_num : (2 : K) ≠ 0)])

end Shuttle

end OAI.NumberTheory.HeckeWeil.T
