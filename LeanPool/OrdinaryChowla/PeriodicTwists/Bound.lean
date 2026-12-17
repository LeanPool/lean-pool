/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PeriodicTwists.Classes
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Periodic
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform periodic twists from the character estimate

Divide each residue class by its greatest common divisor with its
period. Orthogonality gives the same bound on each class. The only
loss is the sum over possible moduli and residues.
-/

@[expose] public section
noncomputable section

/-! ## Summing over the possible periods and residues

The selected period and even the multiplier may depend arbitrarily on
the individual interval. All choices are dominated by a single finite
sum of absolute values of residue class sums.
-/

section

open Finset
open scoped BigOperators

namespace Chowla.PeriodicTwists

variable {ι : Type*} {A : Finset ι} {B : ι → Finset ℕ}
  {K R : ℝ} {q : ℕ} {ψ : ℕ → ℂ} {f : ℕ → ℂ}

theorem periodic_sum (D : Finset ℕ) (f : ℕ → ℂ) (hq : 0 < q)
    (hψ : Function.Periodic ψ q) :
    (∑ n ∈ D, f n * ψ n) = ∑ a ∈ range q, residueSum D q a f * ψ a := by
  simp only [residueSum, sum_mul, ite_mul, zero_mul]
  rw [sum_comm (s := range q)]
  refine sum_congr rfl fun n _ => ?_
  have ha (a : ℕ) (h : a ∈ range q) : a ≡ n [MOD q] ↔ n % q = a := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp h), eq_comm]
  symm
  calc
    _ = ∑ a ∈ range q, if n % q = a then f n * ψ a else 0 := by
      refine sum_congr rfl fun a h => ?_
      simp only [ha _ h]
    _ = _ := by rw [sum_ite_eq, ite_eq_left (mem_range.mpr (Nat.mod_lt n hq)), hψ.map_mod_nat]

theorem periodic_sum_le (D : Finset ℕ) (f : ℕ → ℂ) (hq : 0 < q)
    (hψ : Function.Periodic ψ q) (hb : ∀ n, ‖ψ n‖ ≤ 1) :
    ‖∑ n ∈ D, f n * ψ n‖ ≤ ∑ a ∈ range q, ‖residueSum D q a f‖ := by
  rw [periodic_sum D f hq hψ]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hb a)

theorem aggregate_periods (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hclass : ∀ q : ℕ, 0 < q → (q : ℝ) ≤ K → ∀ a : ℕ,
      ∑ i ∈ A, ‖residueSum (B i) q a f‖ ≤ R)
    (q : ι → ℕ) (ψ : ι → ℕ → ℂ)
    (hq : ∀ i ∈ A, 0 < q i ∧ (q i : ℝ) ≤ K)
    (hψ : ∀ i ∈ A, Function.Periodic (ψ i) (q i))
    (hb : ∀ i ∈ A, ∀ n, ‖ψ i n‖ ≤ 1) :
    ∑ i ∈ A, ‖∑ n ∈ B i, f n * ψ i n‖ ≤ R * K ^ 2 := by
  let M := ⌊K⌋₊
  let J := Icc 1 M
  let F (i : ι) (q a : ℕ) := ‖residueSum (B i) q a f‖
  have hj (i : ι) (hi : i ∈ A) : q i ∈ J :=
    mem_Icc.mpr ⟨(hq i hi).1, Nat.le_floor (hq i hi).2⟩
  calc
    _ ≤ ∑ i ∈ A, ∑ r ∈ J, ∑ a ∈ range M, F i r a := by
      refine sum_le_sum fun i hi => ?_
      refine (periodic_sum_le _ _ (hq i hi).1 (hψ i hi) (hb i hi)).trans ?_
      have hn (r a : ℕ) : 0 ≤ F i r a := norm_nonneg _
      exact (sum_le_sum_of_subset_of_nonneg (range_mono (mem_Icc.mp (hj i hi)).2)
        (fun a _ _ => hn (q i) a)).trans (single_le_sum
          (fun r _ => sum_nonneg fun a _ => hn r a) (hj i hi))
    _ ≤ ∑ _r ∈ J, ∑ _a ∈ range M, R := by
      rw [sum_comm]
      refine sum_le_sum fun r hr => ?_
      rw [sum_comm]
      exact sum_le_sum fun a _ => hclass r (mem_Icc.mp hr).1
        ((Nat.cast_le.mpr (mem_Icc.mp hr).2).trans (Nat.floor_le hK)) a
    _ = R * (M : ℝ) ^ 2 := by
      have hc : J.card = M := by rw [show J = Icc 1 M from rfl, Nat.card_Icc]; omega
      rw [sum_const, sum_const, hc, card_range, nsmul_eq_mul, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hK) _) hR

end Chowla.PeriodicTwists

end

/-! ## The effect of dividing by a small common divisor

The marks on the prime bands are unchanged. Both the Liouville factor
and the imaginary power change by unit scalars.
-/

section

open Finset
open scoped BigOperators

namespace Chowla.PeriodicTwists
open Mellin Levels.Band

variable {S T : Finset ℕ} {g : ℕ} {K : ℝ}

/-- All elements of `S` are primes exceeding `K`. -/
def LargePrimes (S : Finset ℕ) (K : ℝ) : Prop :=
  ∀ p ∈ S, p.Prime ∧ K < p

theorem LargePrimes.coprime (h : LargePrimes S K) (hg : 0 < g) (hg' : (g : ℝ) ≤ K)
    {p : ℕ} (hp : p ∈ S) : Nat.Coprime p g := by
  obtain ⟨hprime, hgt⟩ := h p hp
  have hpg : g < p := by exact_mod_cast hg'.trans_lt hgt
  exact hprime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hg hpg)

theorem LargePrimes.mark_eq (h : LargePrimes S K) (hg : 0 < g) (hg' : (g : ℝ) ≤ K)
    (n : ℕ) : mark S (g * n) = mark S n := by
  unfold mark
  congr 1
  refine sum_congr rfl fun p hp => ?_
  simp only [(h.coprime hg hg' hp).dvd_mul_left]

theorem LargePrimes.nu_eq (h : LargePrimes S K) (hg : 0 < g) (hg' : (g : ℝ) ≤ K)
    (j n : ℕ) : ν S j (g * n) = ν S j n := by
  unfold ν Levels.Band.count
  congr 1
  refine sum_congr rfl fun v _ => ?_
  have hc : Nat.Coprime (∏ i, (v i : ℕ)) g :=
    Nat.Coprime.prod_left fun i _ => h.coprime hg hg' (v i).property
  simp only [hc.dvd_mul_left]

/-- Tagged weight twisted by a multiplicative phase. -/
def wave (S T : Finset ℕ) (j : ℕ) (τ : ℝ) (n : ℕ) : ℂ :=
  tagged S T j n * (n : ℂ) ^ ((τ : ℂ) * Complex.I)

private def factor (g : ℕ) (τ : ℝ) : ℂ := (L g : ℂ) * (g : ℂ) ^ ((τ : ℂ) * Complex.I)

private theorem factor_norm (hg : 0 < g) (τ : ℝ) : ‖factor g τ‖ = 1 := by
  have hg' : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  have hu : |L g| = 1 := by simp [L, ArithmeticFunction.liouville_apply hg.ne', abs_pow]
  rw [factor, norm_mul, Complex.norm_real, Real.norm_eq_abs, hu, one_mul,
    ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hg']
  simp

private theorem wave_mul (hS : LargePrimes S K) (hT : LargePrimes T K) (hg : 0 < g)
    (hg' : (g : ℝ) ≤ K) (j : ℕ) (τ : ℝ) (n : ℕ) :
    wave S T j τ (g * n) = factor g τ * wave S T j τ n := by
  have he : L (g * n) = L g * L n := by simp [L, ArithmeticFunction.liouville_apply_mul]
  have hp := Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg (α := ℝ) g)
    (Nat.cast_nonneg (α := ℝ) n) ((τ : ℂ) * Complex.I)
  simp only [Complex.ofReal_natCast] at hp
  simp only [wave, factor, tagged, he, hS.nu_eq hg hg', hT.mark_eq hg hg',
    Complex.ofReal_mul, Nat.cast_mul, hp]
  ring

theorem residue_wave_norm (hS : LargePrimes S K) (hT : LargePrimes T K) (hg : 0 < g)
    (hg' : (g : ℝ) ≤ K) (D : Finset ℕ) (m r j : ℕ) (τ : ℝ) :
    ‖residueSum D (g * m) (g * r) (wave S T j τ)‖ =
      ‖residueSum (scaled g D) m r (wave S T j τ)‖ := by
  rw [residue_scale D hg]
  have he : residueSum (scaled g D) m r (fun n => wave S T j τ (g * n)) =
      factor g τ * residueSum (scaled g D) m r (wave S T j τ) := by
    simp only [residueSum, mul_sum, mul_ite, mul_zero, wave_mul hS hT hg hg']
  rw [he, norm_mul, factor_norm hg, one_mul]

end Chowla.PeriodicTwists

end

/-! ## Uniform bounds for a fixed reduced residue

Multiply by the number of characters before taking absolute values.
After summing over all blocks, orthogonality costs no factor of the
modulus or of the number of characters.
-/

section

open Finset
open scoped BigOperators

namespace Chowla.PeriodicTwists

variable {ι : Type*} {A : Finset ι} {B : ι → Finset ℕ}
  {m r : ℕ} [NeZero m] {f : ℕ → ℂ} {R : ℝ}

theorem character_expansion (D : Finset ℕ) (hr : Nat.Coprime r m) (f : ℕ → ℂ) :
    (m.totient : ℂ) * residueSum D m r f =
      ∑ χ : DirichletCharacter ℂ m, χ (r : ZMod m)⁻¹ * ∑ n ∈ D, f n * χ n := by
  have hu := (ZMod.isUnit_iff_coprime r m).mpr hr
  unfold residueSum
  simp only [mul_sum]
  rw [sum_comm (t := D)]
  refine sum_congr rfl fun n _ => ?_
  calc
    _ = (if (r : ZMod m) = (n : ZMod m) then (m.totient : ℂ) else 0) * f n := by
      simp only [ZMod.natCast_eq_natCast_iff]
      split <;> simp
    _ = _ := by
      rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu, sum_mul]
      exact sum_congr rfl fun χ _ => by ring

theorem residue_norm_sum_le (hr : Nat.Coprime r m)
    (hχ : ∀ χ : DirichletCharacter ℂ m,
      ∑ i ∈ A, ‖∑ n ∈ B i, f n * χ n‖ ≤ R) :
    ∑ i ∈ A, ‖residueSum (B i) m r f‖ ≤ R := by
  have hφ : (0 : ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos m))
  have hc : Fintype.card (DirichletCharacter ℂ m) = m.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m
  apply (mul_le_mul_iff_right₀ hφ).mp
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ A, ∑ χ : DirichletCharacter ℂ m, ‖∑ n ∈ B i, f n * χ n‖ := by
      refine sum_le_sum fun i _ => ?_
      rw [← Complex.norm_natCast, ← norm_mul, character_expansion _ hr]
      refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
    _ ≤ ∑ _χ : DirichletCharacter ℂ m, R := by
      rw [sum_comm]
      exact sum_le_sum fun χ _ => hχ χ
    _ = _ := by rw [sum_const, card_univ, hc, nsmul_eq_mul]

end Chowla.PeriodicTwists

end

open Finset
open scoped BigOperators

namespace Chowla.PeriodicTwists
open Mellin

variable {ι : Type*} {A : Finset ι} {B : ι → Finset ℕ} {S T : Finset ℕ} {j : ℕ}
  {X Q K E τ : ℝ}

theorem single_class_bound (hS : LargePrimes S K) (hT : LargePrimes T K)
    (hQ : 0 ≤ Q) (hE : 0 ≤ E) (hW : Windows A B X)
    (hsize : A.card * Q ^ 5 * K ≤ X)
    (hχ : ∀ g : ℕ, 1 ≤ g → (g : ℝ) ≤ K → CharBound ι S T j (X / g) Q K τ E)
    (q : ℕ) (hq : 0 < q) (hq' : (q : ℝ) ≤ K) (a : ℕ) :
    ∑ i ∈ A, ‖residueSum (B i) q a (wave S T j τ)‖ ≤ X * E := by
  obtain ⟨g, m, r, hg, hgq, hm, hmq, hr, he, ha⟩ := reduced_class hq a
  have hg' : (g : ℝ) ≤ K := (Nat.cast_le.mpr hgq).trans hq'
  have hm' : (m : ℝ) ≤ K := (Nat.cast_le.mpr hmq).trans hq'
  have hp : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  have hcnt : (A.card : ℝ) * Q ^ 5 ≤ X / g :=
    (le_div_iff₀ hp).mpr ((mul_le_mul_of_nonneg_left hg' (by positivity)).trans hsize)
  have hx : 0 ≤ X := (mul_nonneg (by positivity) (hp.le.trans hg')).trans hsize
  let : NeZero m := ⟨hm.ne'⟩
  simp only [he, ha, residue_wave_norm hS hT hg hg']
  refine (residue_norm_sum_le (R := X / g * E) hr ?_).trans ?_
  · intro χ
    have h := hχ g hg hg' A _ (scaled_windows hg hW) hcnt m hm' χ
    simpa only [wave, mul_right_comm (tagged S T j _) _ (χ _)] using h
  · exact mul_le_mul_of_nonneg_right (div_le_self hx (by exact_mod_cast hg)) hE

/-- The periodic multiplier may be selected separately on each window.
In particular this covers all choices of subintervals and periods made
after inspecting a given family of exponential sums. -/
theorem periodic_bound (hS : LargePrimes S K) (hT : LargePrimes T K)
    (hK : 1 ≤ K) (hQ : 0 ≤ Q) (hE : 0 ≤ E) (hW : Windows A B X)
    (hsize : A.card * Q ^ 5 * K ≤ X)
    (hχ : ∀ g : ℕ, 1 ≤ g → (g : ℝ) ≤ K → CharBound ι S T j (X / g) Q K τ E)
    (q : ι → ℕ) (ψ : ι → ℕ → ℂ)
    (hq : ∀ i ∈ A, 0 < q i ∧ (q i : ℝ) ≤ K)
    (hψ : ∀ i ∈ A, Function.Periodic (ψ i) (q i))
    (hb : ∀ i ∈ A, ∀ n, ‖ψ i n‖ ≤ 1) :
    ∑ i ∈ A, ‖∑ n ∈ B i, tagged S T j n * ψ i n * (n : ℂ) ^ ((τ : ℂ) * Complex.I)‖ ≤
      X * E * K ^ 2 := by
  have hk := zero_le_one.trans hK
  have hx : 0 ≤ X := (show 0 ≤ (A.card : ℝ) * Q ^ 5 * K by positivity).trans hsize
  have h := aggregate_periods hk (mul_nonneg hx hE)
    (single_class_bound hS hT hQ hE hW hsize hχ) q ψ hq hψ hb
  simpa only [wave, mul_right_comm (tagged S T j _) _ (ψ _ _)] using h

end Chowla.PeriodicTwists
