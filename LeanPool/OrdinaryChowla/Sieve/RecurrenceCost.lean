/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Progressions.Polynomial.WeylStepScales
public import LeanPool.OrdinaryChowla.Sieve.Distribution
public import LeanPool.OrdinaryChowla.Sieve.Fejer
public import LeanPool.OrdinaryChowla.Sieve.Harmonic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One polynomial bounding all recurrence costs -/

@[expose] public section
noncomputable section

/-! ## Sharpening a coarse denominator to the original tolerance

Sort the visits according to their nearest lifted integer. One fiber
has a large diameter by interval distribution. On that fiber the
difference between two lifted phase values is at most twice the
tolerance, without an integer error.
-/

section

open Finset
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

variable {P U D B j : ℕ} {η α : ℝ} {W : ℕ → ℝ}

lemma Near.round_bound {x : ℝ} (h : Near η x) : |x - round x| ≤ η := by
  obtain ⟨a, ha⟩ := h
  exact (round_le x a).trans ha

lemma Near.rescale (h : Near η (α * (P : ℝ) ^ j))
    {b : ℕ} (hb : b ≤ B) (a : ℤ) :
    Near (B * η) (((b : ℝ) * α - a) * (P : ℝ) ^ j) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨b * m - a * (P : ℤ) ^ j, ?_⟩
  push_cast
  rw [show ((b : ℝ) * α - a) * (P : ℝ) ^ j - (b * (m : ℝ) - a * (P : ℝ) ^ j) =
      b * (α * (P : ℝ) ^ j - m) by ring, abs_mul, Nat.abs_cast]
  exact mul_le_mul (Nat.cast_le.mpr hb) hm (abs_nonneg _) (Nat.cast_nonneg _)

private lemma heavy_fiber {S : Finset ℕ} (T : Finset ℤ) (ht : T.Nonempty)
    (f : ℕ → ℤ) (hf : ∀ n ∈ S, f n ∈ T) (W : ℕ → ℝ) :
    ∃ r ∈ T, (∑ n ∈ S, W n) ≤ T.card * ∑ n ∈ S with f n = r, W n := by
  let g (r : ℤ) := ∑ n ∈ S with f n = r, W n
  obtain ⟨r, hr, hmax⟩ := exists_max_image T g ht
  refine ⟨r, hr, ?_⟩
  rw [← sum_fiberwise_of_maps_to hf]
  exact (sum_le_sum hmax).trans_eq (by rw [sum_const, nsmul_eq_mul])

private lemma power_gap {p q L : ℕ} (hj : 0 < j) (hp : P ≤ p) (hq : p ≤ q)
    (hgap : P ≤ L * (q - p)) : (P : ℝ) ^ j ≤ (L : ℝ) * ((q : ℝ) ^ j - (p : ℝ) ^ j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hq' : (p : ℝ) ≤ q := Nat.cast_le.mpr hq
  have hp' : (P : ℝ) ≤ p := Nat.cast_le.mpr hp
  have hh := (Nat.cast_le.mpr hgap : (P : ℝ) ≤ (↑(L * (q - p)) : ℝ))
  rw [Nat.cast_mul, Nat.cast_sub hq] at hh
  calc
    _ = (P : ℝ) ^ k * P := pow_succ _ _
    _ ≤ (P : ℝ) ^ k * (L * (q - (p : ℝ))) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = L * ((P : ℝ) ^ k * (q - (p : ℝ))) := by ring
    _ ≤ L * ((p : ℝ) ^ k * (q - (p : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hp' _) (sub_nonneg.mpr hq')) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [pow_succ, pow_succ]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [mul_sub]
      exact sub_le_sub (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hq' _) (Nat.cast_nonneg _)) le_rfl

/-- Number of possible nearest integers when the scaled leading
coefficient has magnitude at most B. -/
def slots (j B : ℕ) := 2 * (2 ^ j * B + 1) + 1

theorem Accurate.sharpen (h : Accurate j P U W) (hp : 0 < P) (hj : 0 < j)
    (hU : 4 * (D * slots j B) ≤ U) (hP : 4 * (D * slots j B) ≤ P)
    (S : Finset ℕ) (hs : S ⊆ primes P) (hm : (P : ℝ) ≤ D * ∑ n ∈ S, W n)
    (hη : η ≤ 1) (hnear : ∀ n ∈ S, Near η (α * (n : ℝ) ^ j))
    (hcoarse : |α| * (P : ℝ) ^ j ≤ B) :
    |α| * (P : ℝ) ^ j ≤ 8 * (D * (slots j B : ℝ)) * η := by
  let r := 2 ^ j * B + 1
  let T := Icc (-(r : ℤ)) (r : ℤ)
  let f (n : ℕ) := round (α * (n : ℝ) ^ j)
  have ht : T.Nonempty := ⟨0, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hc : T.card = slots j B := by
    unfold T slots r
    rw [Int.card_Icc]
    omega
  have hf (n : ℕ) (hn : n ∈ S) : f n ∈ T := by
    have hn' : (n : ℝ) ≤ 2 * P := by exact_mod_cast (mem_primes.mp (hs hn)).1.2.le
    have hb : |α * (n : ℝ) ^ j| ≤ (2 : ℝ) ^ j * B := by
      rw [abs_mul, abs_pow, Nat.abs_cast]
      apply (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hn' j) (abs_nonneg α)).trans
      rw [mul_pow, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hcoarse (by positivity)
    have hn0 : |α * (n : ℝ) ^ j - f n| ≤ 1 := (hnear n hn).round_bound.trans hη
    have hreal : |(f n : ℝ)| ≤ (r : ℝ) := by
      unfold r
      push_cast
      rw [abs_le] at hn0 hb ⊢
      constructor <;> linarith
    have hint : |f n| ≤ (r : ℤ) := by exact_mod_cast hreal
    exact mem_Icc.mpr (abs_le.mp hint)
  obtain ⟨a, _, ha⟩ := heavy_fiber T ht f hf W
  rw [hc] at ha
  let V := S.filter fun n => f n = a
  have hvm : (P : ℝ) ≤ (↑(D * slots j B) : ℝ) * ∑ n ∈ V, W n := by
    rw [Nat.cast_mul, mul_assoc]
    exact hm.trans (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg D))
  have hvs : V ⊆ range (2 * P) := fun n hn => mem_range.mpr
    (mem_primes.mp (hs (mem_filter.mp hn).1)).1.2
  obtain ⟨p, hpv, q, hqv, hpq, hgap⟩ := h.separated hp hU hP V hvs hvm
  have hclose (n : ℕ) (hn : n ∈ V) : |α * (n : ℝ) ^ j - a| ≤ η := by
    rw [← (mem_filter.mp hn).2]
    exact (hnear n (mem_filter.mp hn).1).round_bound
  have hd : |α| * ((q : ℝ) ^ j - (p : ℝ) ^ j) ≤ 2 * η := by
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) p) (Nat.cast_le.mpr hpq) j
    rw [← abs_of_nonneg (sub_nonneg.mpr hpow), ← abs_mul, mul_sub, abs_le]
    have h1 := abs_le.mp (hclose p hpv)
    have h2 := abs_le.mp (hclose q hqv)
    constructor <;> linarith
  have hpow := power_gap hj (mem_primes.mp (hs (mem_filter.mp hpv).1)).1.1 hpq hgap
  refine (mul_le_mul_of_nonneg_left hpow (abs_nonneg α)).trans ?_
  rw [mul_left_comm, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by ring)

end Chowla.Sieve

end

/-! ## Finite polynomial recurrence with a single cost bound -/

section

open Finset
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

/-- Cost of the harmonic selection and the subsequent sharpening. Here
A is the denominator budget in an ordinary integer Weyl estimate. -/
def recurrenceCost (j D A : ℕ) : ℕ :=
  let B := 32 * D * A
  let F := D * slots j B
  A + 512 * D + B + 4 * F + 8 * F * B

/-- Visits at relative density 1/T in the dyadic prime band force
a rational approximation at the scale η/P^j. -/
def Recurs (j P T U : ℕ) : Prop :=
  ∀ α η : ℝ, 0 ≤ η → (U : ℝ) * η ≤ 1 → ∀ S ⊆ primes P, (primes P).card ≤ T * S.card →
    (∀ n ∈ S, Near η (α * (n : ℝ) ^ j)) →
      ∃ b : ℕ, 0 < b ∧ b ≤ U ∧ Near (U * η / (P : ℝ) ^ j) (b * α)

variable {j P T U D A : ℕ} {W : ℕ → ℝ}

theorem Accurate.recurs (h : Accurate j P U W) (hp : 0 < P)
    (hj : 0 < j) (hd : 0 < D) (hU : U ≤ P) (hc : recurrenceCost j D A ≤ U)
    (hw : MonomialBound j P D A)
    (hm : ∀ S ⊆ primes P, (primes P).card ≤ T * S.card →
      (P : ℝ) ≤ D * ∑ n ∈ S, W n) : Recurs j P T U := by
  intro α η hη hu S hs hcount hnear
  let B := 32 * D * A
  have hc' : A + 512 * D + B + 4 * (D * slots j B) + 8 * (D * slots j B) * B ≤ U := hc
  have hb : B ≤ U := by omega
  have hf : 4 * (D * slots j B) ≤ U := by omega
  have hbη := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) hη).trans hu
  have hdη : 512 * (D : ℝ) * η ≤ 1 := (mul_le_mul_of_nonneg_right
    (show 512 * (D : ℝ) ≤ U by exact_mod_cast (show 512 * D ≤ U by omega)) hη).trans hu
  obtain ⟨b, hpos, hbound, a, hcoarse⟩ :=
    h.coarse hp hd (by omega) S hs (hm S hs hcount) hnear hdη hw
  have hclose (n : ℕ) (hn : n ∈ S) : Near (B * η) ((b * α - a) * (n : ℝ) ^ j) :=
    (hnear n hn).rescale hbound a
  have hsharp := h.sharpen hp hj hf (hf.trans hU) S hs (hm S hs hcount)
    hbη hclose hcoarse
  refine ⟨b, hpos, hbound.trans hb, a, (le_div_iff₀ (by positivity)).mpr ?_⟩
  refine hsharp.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show 8 * (D * slots j B) * B ≤ U by omega)) hη

theorem sieve_recurs {R : ℕ} (hj : 0 < j) (hr : 0 < R) (hd : 0 < D)
    (hp : threshold (j + 1) R ≤ P) (hP : 200 ^ 4 ≤ P)
    (hU : U ≤ P) (hc : recurrenceCost j D A ≤ U)
    (hm : 8 * T * loss (j + 1) R ≤ (D : ℝ))
    (h : Accurate j P U (weight (j + 1) R P))
    (hw : MonomialBound j P D A) : Recurs j P T U :=
  h.recurs (by omega) hj hd hU hc hw (sieve_mass hr hp (prime_count hP) hm)

end Chowla.Sieve

end

/-! ## Polynomial accuracy in the depth parameter -/

section

open Filter OAI.Erdos3
open scoped Topology

namespace Chowla.Sieve

theorem eventual_accuracy (j d : ℕ) :
    ∀ᶠ R : ℕ in atTop, ∀ {P : ℕ}, threshold (j + 1) R ≤ P →
      Accurate j P (R ^ d) (weight (j + 1) R P) := by
  let C := 4 ^ (2 ^ (j + 1)) * uniformityConstant (j + 1)
  have hl : Tendsto (fun R : ℕ => C *
      ((R : ℝ) ^ (d * 2 ^ (j + 1)) * (2⁻¹ : ℝ) ^ R)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one (d * 2 ^ (j + 1))
        (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).const_mul C
  filter_upwards [eventually_gt_atTop 0, hl.eventually (gt_mem_nhds zero_lt_one)] with R hr herr
  intro P hp
  have hP : 0 < P := (Nat.zero_lt_one.trans (threshold_gt (j + 1) hr)).trans_le hp
  have : NeZero (4 * P) := ⟨(show 0 < 4 * P by positivity).ne'⟩
  refine accurate_sieve fun a b => ?_
  apply le_of_pow_le_pow_left₀ (by positivity : (2 : ℕ) ^ (j + 1) ≠ 0) zero_le_one
  rw [one_pow, Nat.cast_pow, mul_pow, mul_pow, ← pow_mul]
  refine (mul_le_mul_of_nonneg_left
    (uniformity (Nat.succ_pos j) hr hp (show P ≤ 4 * P by omega) a b) (by positivity)).trans ?_
  exact le_trans (le_of_eq (by unfold C; ring)) herr.le

/-- The price of extracting density 1/T is at most T¹² at depth T. -/
theorem eventual_mass_cost (s : ℕ) :
    ∀ᶠ T : ℕ in atTop, 8 * T * loss s T ≤ ((↑(T ^ 12 : ℕ)) : ℝ) := by
  have hl : Tendsto (fun T : ℕ => (T : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,
    hl.eventually (eventually_ge_atTop (8 * lossConstant s))] with T ht hc
  have ht' : (1 : ℝ) ≤ T := by exact_mod_cast ht
  have hc' : 8 * lossConstant s ≤ (T : ℝ) ^ 2 :=
    hc.trans (by nlinarith only [ht'])
  rw [Nat.cast_pow]
  calc
    _ ≤ 8 * T * (lossConstant s * (T : ℝ) ^ 9) :=
      mul_le_mul_of_nonneg_left (loss_le s ht) (by positivity)
    _ = (8 * lossConstant s) * (T : ℝ) ^ 10 := by ring
    _ ≤ (T : ℝ) ^ 2 * (T : ℝ) ^ 10 := mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = _ := by ring

end Chowla.Sieve

end

open Finset Filter OAI.Erdos3 Polynomial
open scoped BigOperators

namespace Chowla.Sieve

/-- Polynomial collecting the costs of one step of the recurrence argument. -/
def recurrencePolynomial (j : ℕ) : Polynomial ℕ :=
  let D : Polynomial ℕ := X ^ 12
  let A := (weylBudgetPolynomial (j - 1)).comp (C 32 * D)
  let B := C 32 * D * A
  let F := D * (C 2 * (C (2 ^ j) * B + 1) + 1)
  let L := C 26 * (X + 1) * C (2 ^ (j + 1)) + 1
  C (200 ^ 4) + X * L + (A + C 512 * D + B + C 4 * F + C 8 * F * B)

theorem recurrencePolynomial_eval (j T : ℕ) :
    (recurrencePolynomial j).eval T =
      200 ^ 4 + T * level (j + 1) T +
      recurrenceCost j (T ^ 12) (weylBudget (j - 1) (32 * T ^ 12)) := by
  simp only [recurrencePolynomial, recurrenceCost, level, slots, eval_add, eval_mul, eval_pow,
    eval_C, eval_X, eval_one, eval_comp, weylBudgetPolynomial_eval]

theorem eventual_recurrence_cost (j : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ T : ℕ in atTop,
      200 ^ 4 + T * level (j + 1) T +
        recurrenceCost j (T ^ 12) (weylBudget (j - 1) (32 * T ^ 12)) ≤ T ^ d := by
  let B := recurrencePolynomial j
  refine ⟨B.natDegree + 1, Nat.succ_pos _, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (B.eval 1)] with T ht hb
  rw [← recurrencePolynomial_eval, pow_succ, mul_comm _ T]
  exact (natPolynomial_eval_le_one_mul_pow B ht).trans (Nat.mul_le_mul_right _ hb)

/-- Arbitrary inverse Weyl bounds with this cost suffice. -/
theorem recurrence_of_monomial (j : ℕ) (hj : 0 < j)
    (hweyl : ∀ {P D : ℕ}, 0 < D → 0 < P → weylBudget (j - 1) (32 * D) ≤ P →
      MonomialBound j P D (weylBudget (j - 1) (32 * D))) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ T : ℕ in atTop, ∀ P : ℕ,
      2 ^ (T ^ d) ≤ P → Recurs j P T (T ^ d) := by
  obtain ⟨d, hd, hcost⟩ := eventual_recurrence_cost j
  refine ⟨d, hd, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hcost, eventual_accuracy j d,
    eventual_mass_cost (j + 1)] with T ht hc ha hm
  intro P hp
  have hu : T ^ d ≤ P := Nat.lt_two_pow_self.le.trans hp
  have hc' : recurrenceCost j (T ^ 12) (weylBudget (j - 1) (32 * T ^ 12)) ≤ T ^ d := by omega
  have hbudget : weylBudget (j - 1) (32 * T ^ 12) ≤ P := by
    unfold recurrenceCost at hc'
    dsimp only at hc'
    omega
  have hthr : threshold (j + 1) T ≤ P :=
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show T * level (j + 1) T ≤ T ^ d by omega)).trans hp
  exact sieve_recurs hj ht (by positivity : 0 < T ^ 12) hthr (by omega) hu hc' hm
    (ha hthr) (hweyl (by positivity) (by omega) hbudget)

end Chowla.Sieve
