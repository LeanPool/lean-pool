/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Gram.Four
public import LeanPool.OrdinaryChowla.Ladder.Norm
public import LeanPool.OrdinaryChowla.Waves.Prefix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The old mark as a density in the harmonic pairing -/

@[expose] public section
noncomputable section

/-! ## The external mark in the ordinary-law problem

It uses an unweighted average of prime kernels, not the reciprocal-mass
normalization used in the auxiliary bands. Its first moment is exactly
one, and its diagonal variance costs at most twice the lower endpoint
divided by the number of primes.
-/

section

open Finset Function
open scoped BigOperators ComplexConjugate

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos dvd_modulus)
open Levels Levels.Band Levels.Harmonic
open Law (primes markMean markMean_nonneg mem_primes)

variable {H p q : ℕ}

/-- Common period for the marks at the original prime scale. -/
def oldPeriod (H : ℕ) := modulus (primes H)

/-- Second moment allowance for the original prime marks. -/
def oldBound (H : ℕ) : ℝ := 1 + 2 * (H : ℝ) / (primes H).card

lemma old_prime (H p : ℕ) (hp : p ∈ primes H) : p.Prime := (mem_primes.mp hp).2

lemma old_pos (H : ℕ) : 0 < oldPeriod H := modulus_pos (old_prime H)

lemma old_periodic (H : ℕ) : Periodic (markMean H 0) (oldPeriod H) := by
  intro z
  simp only [markMean, expect_eq_sum_div_card]
  congr 1
  exact sum_congr rfl fun p h => by
    simp [Erase.mark, oldPeriod, ← Nat.dvd_add_iff_left (dvd_modulus h)]

lemma mark_as_hit (p z : ℕ) : Erase.mark p z = p * hit p z := by
  simp only [Erase.mark, hit]
  split <;> simp

lemma pm_kernel (hp : 0 < p) : periodMean p (Erase.mark p) = 1 := by
  have he : Erase.mark p = fun z => p * hit p z := funext (mark_as_hit p)
  rw [he, pm_mul, pm_hit hp, mul_one_div, div_self (by positivity)]

lemma kernel_periodic (p : ℕ) : Periodic (Erase.mark p) p := by
  intro n
  simp [Erase.mark]

lemma old_mean (hs : (primes H).Nonempty) : periodMean (oldPeriod H) (markMean H 0) = 1 := by
  have hc : 0 < (primes H).card := card_pos.mpr hs
  have hh (p : ℕ) (h : p ∈ primes H) : periodMean (oldPeriod H) (Erase.mark p) = 1 :=
    (pm_multiple (old_pos H) (dvd_modulus h) (kernel_periodic p)).trans
      (pm_kernel (old_prime H p h).pos)
  have he : markMean H 0 = fun z => (∑ p ∈ primes H, Erase.mark p z) *
      ((primes H).card : ℝ)⁻¹ := by
    funext z
    simp only [markMean, expect_eq_sum_div_card, div_eq_mul_inv]
  rw [he, pm_mul', pm_sum _ _ Erase.mark, sum_congr rfl hh, sum_const, nsmul_eq_mul,
    mul_one, mul_inv_cancel₀ (by positivity)]

private lemma old_pair (h : p ∈ primes H) (k : q ∈ primes H) :
    periodMean (oldPeriod H) (fun z => Erase.mark p z * Erase.mark q z) ≤
      1 + (if p = q then 2 * (H : ℝ) else 0) := by
  have hp := old_prime H p h
  have hq := old_prime H q k
  by_cases he : p = q
  · subst q
    have heq : (fun z => Erase.mark p z * Erase.mark p z) =
        fun z => (p : ℝ) * Erase.mark p z := by
      funext z
      simp only [Erase.mark]
      split <;> simp
    rw [heq, pm_mul, pm_multiple (old_pos H) (dvd_modulus h) (kernel_periodic p),
      pm_kernel hp.pos, ite_eq_left rfl]
    have he : (p : ℝ) < 2 * H := by exact_mod_cast (mem_primes.mp h).1.2
    linarith
  · have hc := (Nat.coprime_primes hp hq).mpr he
    have hd := hc.mul_dvd_of_dvd_of_dvd (dvd_modulus h) (dvd_modulus k)
    have hh : Periodic (fun z => Erase.mark p z * Erase.mark q z) (p * q) := by
      intro z
      simp only [Erase.mark, ← Nat.dvd_add_iff_left (dvd_mul_right p q),
        ← Nat.dvd_add_iff_left (dvd_mul_left q p)]
    rw [pm_multiple (old_pos H) hd hh, pm_independent hp.pos hq.pos hc
      (kernel_periodic p) (kernel_periodic q), pm_kernel hp.pos, pm_kernel hq.pos,
      ite_eq_right he, add_zero, one_mul]

lemma old_second (hs : (primes H).Nonempty) :
    periodMean (oldPeriod H) (fun z => markMean H 0 z ^ 2) ≤ oldBound H := by
  have hc : 0 < (primes H).card := card_pos.mpr hs
  have he (z : ℕ) : markMean H 0 z ^ 2 =
      (∑ p ∈ primes H, ∑ q ∈ primes H, Erase.mark p z * Erase.mark q z) *
        (((primes H).card : ℝ)⁻¹) ^ 2 := by
    rw [markMean, expect_eq_sum_div_card, div_eq_mul_inv, mul_pow, sq (∑ _ ∈ _, _), sum_mul_sum]
  simp_rw [he]
  rw [pm_mul', pm_sum _ _ (fun p z => ∑ q ∈ primes H, Erase.mark p z * Erase.mark q z)]
  calc
    _ ≤ (∑ p ∈ primes H, ∑ q ∈ primes H, ((1 : ℝ) +
        (if p = q then 2 * (H : ℝ) else 0))) * (((primes H).card : ℝ)⁻¹) ^ 2 := by
      refine mul_le_mul_of_nonneg_right (sum_le_sum fun p h => ?_) (sq_nonneg _)
      rw [pm_sum _ _ (fun q z => Erase.mark p z * Erase.mark q z)]
      exact sum_le_sum fun q k => old_pair h k
    _ = (((primes H).card : ℝ) ^ 2 + (primes H).card * (2 * (H : ℝ))) *
        (((primes H).card : ℝ)⁻¹) ^ 2 := by
      simp only [sum_add_distrib]
      congr 2
      · simp [sq]
      · rw [← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun p h => by simp [h]
    _ = _ := by unfold oldBound; field_simp

lemma old_harmonic {S : Finset ℕ} (hw : Window S 256) (hs : (primes H).Nonempty) :
    ∑ n ∈ S, markMean H 0 n / (n : ℝ) ≤ 9 := by
  have hc : 0 < (primes H).card := card_pos.mpr hs
  have h (p : ℕ) (hp : p ∈ primes H) :
      ∑ n ∈ S, Erase.mark p n / (n : ℝ) ≤ 9 := by
    have hpp := (old_prime H p hp).pos
    have hh := Ladder.window_multiples (j := 8) hw hpp
    have he : (∑ n ∈ S, Erase.mark p n / (n : ℝ)) =
        (p : ℝ) * ∑ n ∈ S, (if p ∣ n then (1 : ℝ) else 0) / (n : ℝ) := by
      rw [mul_sum]
      exact sum_congr rfl fun n _ => by rw [mark_as_hit, hit, mul_div_assoc]
    rw [he]
    refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans_eq ?_
    rw [mul_div_cancel₀ _ (by positivity)]
    norm_num
  have he (n : ℕ) : markMean H 0 n / (n : ℝ) =
      (∑ p ∈ primes H, Erase.mark p n / (n : ℝ)) / (primes H).card := by
    rw [markMean, expect_eq_sum_div_card, div_right_comm, sum_div]
  simp_rw [he]
  rw [← sum_div, sum_comm, div_le_iff₀ (by positivity)]
  exact (sum_le_sum h).trans_eq (by rw [sum_const, nsmul_eq_mul, mul_comm])

end Chowla.Gram

end

/-! ## Weighted off-diagonal estimates on the shorter-prime scale

The old mark can stay in the Gram pairing. Its second moment is used
only for clipping. Keep the covering mesh separate from the entropy
parameter so the mesh may improve arbitrarily slowly.
-/

section

open Finset Function
open scoped ComplexConjugate

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos)
open Levels Levels.Band Levels.Harmonic
open Law (primes markMean markMean_nonneg)

variable {H h : ℕ} {P Q : Finset ℕ} {R ρ r : ℝ} {W : Waves} {d : ℕ}

/-- Product of the second centered mark and the old weight. -/
def oldGap (H : ℕ) (Q : Finset ℕ) (z : ℕ) := gap Q z * markMean H 0 z

lemma oldGap_periodic (H : ℕ) (Q : Finset ℕ) :
    Periodic (oldGap H Q) (modulus Q * oldPeriod H) := by
  have h₁ : Periodic (gap Q) (modulus Q * oldPeriod H) := by
    simpa only [nsmul_eq_mul, Nat.cast_id, Nat.mul_comm] using (gap_periodic Q).nsmul (oldPeriod H)
  have h₂ : Periodic (markMean H 0) (modulus Q * oldPeriod H) := by
    simpa only [nsmul_eq_mul, Nat.cast_id] using (old_periodic H).nsmul (modulus Q)
  exact fun z => congrArg₂ (· * ·) (h₁ z) (h₂ z)

lemma oldGap_abs (hq : ∀ p ∈ Q, Nat.Prime p) (hs : Q.Nonempty)
    (hH : (primes H).Nonempty) (hd : Disjoint Q (primes H)) :
    periodMean (modulus Q * oldPeriod H) (fun y => |oldGap H Q y|) ≤ 2 := by
  have he : (fun y => |oldGap H Q y|) = (fun y => |gap Q y| * markMean H 0 y) := by
    funext y
    rw [oldGap, abs_mul, abs_of_nonneg (markMean_nonneg H 0 _)]
  have hf : Periodic (fun y => |gap Q y|) (modulus Q) :=
    fun y => congrArg abs (gap_periodic Q y)
  rw [he, pm_independent (modulus_pos hq) (old_pos H)
    (coprime_moduli hq (old_prime H) hd) hf (old_periodic H), old_mean hH, mul_one]
  exact pm_gap_abs hq hs

lemma oldGap_sq (hq : ∀ p ∈ Q, Nat.Prime p) (hs : Q.Nonempty)
    (hH : (primes H).Nonempty) (hd : Disjoint Q (primes H)) :
    periodMean (modulus Q * oldPeriod H) (fun y => (oldGap H Q y) ^ 2) ≤
      oldBound H / mass Q := by
  have hf : Periodic (fun y => gap Q y ^ 2) (modulus Q) :=
    fun y => congrArg (· ^ 2) (gap_periodic Q y)
  have hg : Periodic (fun y => markMean H 0 y ^ 2) (oldPeriod H) :=
    fun y => congrArg (· ^ 2) (old_periodic H y)
  simp only [oldGap, mul_pow]
  rw [pm_independent (modulus_pos hq) (old_pos H)
    (coprime_moduli hq (old_prime H) hd) hf hg]
  exact (mul_le_mul (pm_gap_sq hq hs) (old_second hH)
    (pm_nonneg fun _ => sq_nonneg _) (by have := mass_pos hq hs; positivity)).trans_eq (by ring)

/-- Weighted diagonal, using the old mark just once. -/
lemma oldGap_diagonal (hq : ∀ p ∈ Q, Nat.Prime p) (hs : Q.Nonempty)
    (hH : (primes H).Nonempty) (hd : Disjoint Q (primes H)) :
    periodMean (modulus Q * oldPeriod H) (fun y => gap Q y ^ 2 * markMean H 0 y) ≤
      1 / mass Q := by
  have hf : Periodic (fun y => gap Q y ^ 2) (modulus Q) :=
    fun y => congrArg (· ^ 2) (gap_periodic Q y)
  rw [pm_independent (modulus_pos hq) (old_pos H)
    (coprime_moduli hq (old_prime H) hd) hf (old_periodic H), old_mean hH, mul_one]
  exact pm_gap_sq hq hs

/-- The mesh may be fixed first and R subsequently taken as large as needed. -/
def LooseNet (W : Waves) (h : ℕ) (R ρ : ℝ) : Prop :=
  ∃ D : Finset Word, Net W h D ρ ∧ Real.log (4 * (D.card : ℝ) ^ 2) ≤ R

lemma loose_price (hr : 1 ≤ R) (hd : Real.log (4 * (d : ℝ)) ≤ R) :
    blockPrice d (1 / R ^ 8) (2 * ρ) (R ^ 2) (R ^ 2) 2 R ≤ 8 / R + 8 * ρ := by
  have h : 0 < R := zero_lt_one.trans_le hr
  unfold blockPrice rowPrice
  calc
    _ ≤ 2 * R / R ^ 2 + 4 * R ^ 2 * (1 / R ^ 8) * (R ^ 2) ^ 2 + 2 *
      (2 * ρ * 2 + R / R ^ 2) := by gcongr
    _ = 4 / R + 4 / R ^ 2 + 8 * ρ := by field_simp; ring
    _ ≤ 8 / R + 8 * ρ := by
      gcongr
      field_simp
      linarith

lemma old_mass_le (hq : ∀ p ∈ Q, Nat.Prime p) (hs : Q.Nonempty)
    (hm : oldBound H / mass Q ≤ R) : (mass Q)⁻¹ ≤ R := by
  have hh : 1 ≤ oldBound H := le_add_of_nonneg_right (by positivity)
  rw [← one_div]
  exact (div_le_div_of_nonneg_right hh (mass_pos hq hs).le).trans hm

theorem weighted_envelope (hn : LooseNet W h R ρ) (hh : 0 < h) (hr : 1 ≤ R)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hm : oldBound H / mass P ≤ R) (hl : ∀ p ∈ P, 2 / (p : ℝ) + 1 / (h : ℝ) ≤ 1 / R ^ 9)
    (hq : ∀ p ∈ Q, Nat.Prime p) (hs' : Q.Nonempty)
    (hm' : oldBound H / mass Q ≤ R) (hd : Disjoint P Q)
    (hH : (primes H).Nonempty) (hd₁ : Disjoint P (primes H)) (hd₂ : Disjoint Q (primes H)) :
    HasEnvelope (products W) h (fun n => ((gap P n * oldGap H Q n : ℝ) : ℂ))
      (modulus P * (modulus Q * oldPeriod H)) (8 / R + 8 * ρ) := by
  obtain ⟨D, hD, hcard⟩ := hn
  obtain ⟨E, he, hn'⟩ := hD.products
  have hpos : 0 < E.card := card_pos.mpr hn'.nonempty
  have hc : Real.log (4 * (E.card : ℝ)) ≤ R :=
    (Real.log_le_log (by positivity : (0 : ℝ) < 4 * E.card)
      (mul_le_mul_of_nonneg_left (show (E.card : ℝ) ≤ (D.card : ℝ) ^ 2 by exact_mod_cast he)
        (by norm_num))).trans hcard
  have h : 0 < R := zero_lt_one.trans_le hr
  have ht : R ^ 2 * (1 / R ^ 8 * R ^ 2) ≤ 1 := by
    rw [show R ^ 2 * (1 / R ^ 8 * R ^ 2) = 1 / R ^ 4 by field_simp]
    exact div_le_self zero_le_one (one_le_pow₀ hr)
  exact (independent_envelope hn' hh hp hs (Nat.mul_pos (modulus_pos hq) (old_pos H))
    ((coprime_moduli hp hq hd).mul_right (coprime_moduli hp (old_prime H) hd₁))
    (oldGap_periodic H Q) (by positivity) (scale_row hr hp (old_mass_le hp hs hm) hl)
    (by positivity) (by positivity) ht (oldGap_abs hq hs' hH hd₂)
    ((oldGap_sq hq hs' hH hd₂).trans hm')).mono (loose_price hr hc)

end Chowla.Gram

end

open Finset Function
open scoped ComplexConjugate

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos)
open Levels Levels.Band Levels.Harmonic
open Law (primes markMean markMean_nonneg)

variable {H h q : ℕ} {P Q : Finset ℕ} {X R ρ : ℝ} {W : Waves}
  {a b : Word}

lemma periodic_harmonic {g : ℕ → ℝ} (hq : 0 < q) (hx : (q : ℝ) ≤ X)
    (hg : Periodic g q) (hn : ∀ z, 0 ≤ g z) :
    (∑ n ∈ window X, harmonicWeight n * g n) ≤ 512 * periodMean q g := by
  have hh : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hX : 0 < X := by linarith
  have hsub : window X ⊆ range (⌈X * 16⌉₊+1) := by
    intro n h
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Iic.mp (mem_filter.mp h).1))
  have hbound (n : ℕ) (h : n ∈ window X) : harmonicWeight n ≤ 16 / X := by
    have hn' := (window_bound hX).positive n h
    rw [harmonicWeight, ← one_div, div_le_div_iff₀ (by positivity) hX]
    linarith only [(mem_window.mp h).1]
  have hlen : (↑(⌈X * 16⌉₊+1) : ℝ) + q ≤ 32 * X := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (show 0 ≤ X * 16 by positivity)]
  calc
    _ ≤ ∑ n ∈ window X, 16 / X * g n :=
      sum_le_sum fun n h => mul_le_mul_of_nonneg_right (hbound n h) (hn n)
    _ ≤ ∑ n ∈ range (⌈X * 16⌉₊+1), 16 / X * g n :=
      sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => mul_nonneg (by positivity) (hn n))
    _ ≤ 16 / X * (32 * X * periodMean q g) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((range_bound hq hg hn _).trans (mul_le_mul_of_nonneg_right hlen (pm_nonneg hn)))
        (by positivity)
    _ = _ := by field_simp; ring

/-- Harmonic weight multiplied by the original mean mark. -/
def weightedMeasure (H n : ℕ) : ℝ := harmonicWeight n * markMean H 0 n

lemma weighted_nonneg (H n : ℕ) : 0 ≤ weightedMeasure H n :=
  mul_nonneg (harmonic_nonneg _) (markMean_nonneg H 0 n)

/-- Complex sequence given by the Liouville signs. -/
def signs : Word := fun n => (L n : ℂ)

/-- The paired vector has uniformly bounded norm even for a very
small reciprocal mass of the old band. -/
lemma signs_energy (hX : 0 < X) (hH : (primes H).Nonempty) :
    ∑ n ∈ window X, weightedMeasure H n * ‖signs n‖^2 ≤ 100 := by
  apply le_trans _ (le_trans (old_harmonic (window_bound hX) hH) (by norm_num))
  refine sum_le_sum fun n _ => ?_
  have hu : ‖signs n‖ ≤ 1 := by
    rw [signs, Complex.norm_real, Real.norm_eq_abs]
    exact Law.abs_L n
  apply (mul_le_of_le_one_right (weighted_nonneg H n)
    (pow_le_one₀ (norm_nonneg _) hu)).trans
  rw [weightedMeasure, harmonicWeight, ← div_eq_inv_mul]

lemma weighted_pair (H : ℕ) (X : ℝ) (a : Word) :
    pair (window X) (weightedMeasure H) signs a =
      pair (window X) harmonicWeight (Wave.weighted H) a := by
  refine sum_congr rfl fun n _ => ?_
  simp only [signs, Wave.weighted, weightedMeasure, Complex.ofReal_mul]
  ring

lemma weighted_pair_two (H : ℕ) (P Q : Finset ℕ) (ha : InWindow X 4 a) :
    pair (window X) (weightedMeasure H) (timesGap P a) (timesGap Q b) =
      ip (fun n => ((gap P n * oldGap H Q n : ℝ) : ℂ)) (product a b) := by
  rw [ip, tsum_eq_sum (s := window X) (fun n hn => by simp [product, on_window ha n hn])]
  refine sum_congr rfl fun n _ => ?_
  simp only [timesGap, weightedMeasure, harmonicWeight, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_mul, map_mul, Complex.conj_ofReal, starRingEnd_self_apply, product, oldGap]
  ring

lemma weighted_diagonal {w : ℝ} (hh : 0 < h) (hH : (primes H).Nonempty)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty) (hd : Disjoint P (primes H))
    (hl : ((modulus P * oldPeriod H : ℕ) : ℝ) ≤ X) (hw : w ≤ mass P)
    (ha : W.Aligned h 1 a) :
    w * ‖pair (window X) (weightedMeasure H) (timesGap P a) (timesGap P a)‖ ≤ 768 := by
  have hm := mass_pos hp hs
  let g (z : ℕ) := gap P z ^ 2 * markMean H 0 z
  have hper : Periodic g (modulus P * oldPeriod H) := by
    have h₁ : Periodic (gap P) (modulus P * oldPeriod H) := by
      simpa only [nsmul_eq_mul, Nat.cast_id, Nat.mul_comm] using (gap_periodic P).nsmul
        (oldPeriod H)
    have h₂ : Periodic (markMean H 0) (modulus P * oldPeriod H) := by
      simpa only [nsmul_eq_mul, Nat.cast_id] using (old_periodic H).nsmul (modulus P)
    intro z
    simp only [g, h₁ z, h₂ z]
  have hsum := periodic_harmonic (Nat.mul_pos (modulus_pos hp) (old_pos H)) hl hper
    (fun z => mul_nonneg (sq_nonneg _) (markMean_nonneg H 0 z))
  apply le_trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  rw [norm_pair_self (fun n _ => weighted_nonneg H n)]
  have hh' (n : ℕ) : weightedMeasure H n * ‖timesGap P a n‖^2 ≤ harmonicWeight n * g n := by
    rw [timesGap, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (ha.bound hh n)))
      (weighted_nonneg H n)).trans
    unfold weightedMeasure g
    exact le_of_eq (by ring)
  calc
    _ ≤ mass P * (512 * periodMean (modulus P * oldPeriod H) g) :=
      mul_le_mul_of_nonneg_left ((sum_le_sum (fun n _ => hh' n)).trans hsum) hm.le
    _ ≤ mass P * (512 * (1 / mass P)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (oldGap_diagonal hp hs hH hd) (by norm_num)) hm.le
    _ = 512 := by field_simp
    _ ≤ 768 := by norm_num

/-- Off-diagonal cost with a free approximation mesh. -/
def weightedPrice (R ρ : ℝ) : ℝ := 3072 * (8 / R + 8 * ρ)

lemma weighted_off (hn : LooseNet W (3 * h) R ρ) (hh : 0 < h) (hr : 1 ≤ R)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hm : oldBound H / mass P ≤ R) (hl : ∀ p ∈ P, 2 / (p : ℝ) + 1 / ((3 * h : ℕ) : ℝ) ≤ 1 / R ^ 9)
    (hq : ∀ p ∈ Q, Nat.Prime p) (hs' : Q.Nonempty)
    (hm' : oldBound H / mass Q ≤ R) (hd : Disjoint P Q)
    (hH : (primes H).Nonempty) (hd₁ : Disjoint P (primes H)) (hd₂ : Disjoint Q (primes H))
    (hqX : ((modulus P * (modulus Q * oldPeriod H) : ℕ) : ℝ) ≤ X / 32) (hX : 64 * (h : ℝ) ≤ X)
    (h₁ : InWindow X 4 a) (ha : W.Aligned h 1 a) (hb : W.Aligned h 1 b) :
    ‖pair (window X) (weightedMeasure H) (timesGap P a) (timesGap Q b)‖ ≤
      weightedPrice R ρ := by
  rw [weighted_pair_two _ _ _ h₁]
  exact (weighted_envelope hn (by positivity) hr hp hs hm hl hq hs' hm' hd hH hd₁ hd₂).aligned
    hh (Nat.mul_pos (modulus_pos hp) (Nat.mul_pos (modulus_pos hq) (old_pos H))) hqX hX
    (product_window h₁ b) (product_aligned ha hb)

end Chowla.Gram
