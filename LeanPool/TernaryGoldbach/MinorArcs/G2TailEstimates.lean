/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailNum
public import LeanPool.TernaryGoldbach.MinorArcs.T2Small
public import LeanPool.TernaryGoldbach.MinorArcs.G2Euler
public import Mathlib.NumberTheory.ZetaValues

/-! # Divisor weights and integrals for the quadratic-form tail -/

@[expose] public section

open Real Finset MeasureTheory
open ArithmeticFunction (moebius sigma)
open scoped ArithmeticFunction.Moebius ArithmeticFunction.sigma

namespace TernaryGoldbach.MinorArcs.G2Tail

open TernaryGoldbach.MinorArcs TernaryGoldbach.MinorArcs.T2K TernaryGoldbach.MinorArcs.G2TailNum

/-! ### `∏_{p odd} p²/(p² − 1) ≤ π²/8` -/

/-- `f(n) = 1/n²` for odd `n`, `0` otherwise. -/
noncomputable def fodd (n : ℕ) : ℝ := if Odd n then 1 / (n : ℝ) ^ 2 else 0

theorem fodd_nonneg (n : ℕ) : 0 ≤ fodd n := by unfold fodd; split_ifs <;> positivity

theorem hasSum_fodd : HasSum fodd (π ^ 2 / 8) := by
  set g : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ 2
  have hg : HasSum g (π ^ 2 / 6) := hasSum_zeta_two
  set e : ℕ → ℝ := fun n => if Even n then g n else 0
  have hge : ∀ n, 0 ≤ e n := fun n => by simp only [e, g]; split_ifs <;> positivity
  have hse : Summable e := Summable.of_nonneg_of_le hge
    (fun n => by simp only [e, g]; split_ifs <;> [exact le_rfl; positivity]) hg.summable
  have hte : ∑' n, e n = π ^ 2 / 24 := by
    have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by simpa using h
    have hsupp : Function.support e ⊆ Set.range (fun k : ℕ => 2 * k) := by
      intro n hn
      simp only [Function.mem_support, e] at hn
      split_ifs at hn with h
      · obtain ⟨k, hk⟩ := h; exact ⟨k, by simp only; omega⟩
      · exact absurd rfl hn
    rw [← hinj.tsum_eq hsupp]
    have : ∀ k : ℕ, e (2 * k) = 1 / 4 * g k := by
      intro k
      simp only [e, g, even_two_mul, ite_true]
      push_cast
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · field_simp; ring
    simp_rw [this]
    rw [tsum_mul_left, hg.tsum_eq]
    ring
  have hfo : fodd = fun n => g n - e n := by
    funext n
    simp only [fodd, e, g]
    rcases Nat.even_or_odd n with h | h
    · rw [ite_eq_right (Nat.not_odd_iff_even.2 h), ite_eq_left h, sub_self]
    · rw [ite_eq_left h, ite_eq_right (Nat.not_even_iff_odd.2 h), sub_zero]
  rw [hfo]
  have := hg.sub (hte ▸ hse.hasSum)
  convert this using 1
  ring

theorem tsum_fodd_le : ∑' n, fodd n ≤ 1.2338 := by
  rw [hasSum_fodd.tsum_eq]
  have h1 := Real.pi_lt_d4
  have h0 := Real.pi_pos
  nlinarith

theorem fodd_mul {m n : ℕ} : fodd (m * n) = fodd m * fodd n := by
  unfold fodd
  by_cases hm : Odd m <;> by_cases hn : Odd n
  · rw [ite_eq_left (hm.mul hn), ite_eq_left hm, ite_eq_left hn]; push_cast; ring
  · rw [ite_eq_right (fun h => hn (Nat.odd_mul.1 h).2), ite_eq_right hn]; simp
  · rw [ite_eq_right (fun h => hm (Nat.odd_mul.1 h).1), ite_eq_right hm]; simp
  · rw [ite_eq_right (fun h => hm (Nat.odd_mul.1 h).1), ite_eq_right hm]; simp

theorem tsum_fodd_pow {p : ℕ} (hp : p.Prime) :
    ∑' e : ℕ, fodd (p ^ e) = if p = 2 then 1 else ell 0 p := by
  by_cases h2 : p = 2
  · subst h2
    rw [ite_eq_left rfl, tsum_eq_single 0]
    · simp [fodd]
    · intro e he
      have : ¬ Odd (2 ^ e) := by
        rw [Nat.not_odd_iff_even]; exact (Nat.even_pow.2 ⟨even_two, he⟩)
      simp [fodd, this]
  · rw [ite_eq_right h2]
    have hodd : Odd p := hp.odd_of_ne_two h2
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have e1 : ∀ e : ℕ, fodd (p ^ e) = (((p : ℝ) ^ 2)⁻¹) ^ e := by
      intro e
      simp only [fodd, ite_eq_left (hodd.pow), Nat.cast_pow]
      rw [one_div, inv_pow]; congr 1; ring
    simp_rw [e1]
    have hr : ((p : ℝ) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
    rw [tsum_geometric_of_lt_one (by positivity) hr]
    unfold ell
    rw [Real.rpow_zero]
    have hp2 : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp
    ring

/-- **`∏_{2 < p < M} ℓ₀(p) ≤ 1.2338`** (`ℓ₀(p) = p²/(p² − 1)`). -/
theorem prod_ell0_le (M : ℕ) : ∏ p ∈ (Nat.primesBelow M).filter (· ≠ 2), ell 0 p ≤ 1.2338 := by
  obtain ⟨-, hH⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := fodd) (by simp [fodd]) (fun {m n} _ => fodd_mul)
    (fun {p} hp => by
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (fodd_nonneg _)]
      by_cases h2 : p = 2
      · subst h2
        refine summable_of_ne_finset_zero (s := {0}) fun e he => ?_
        have : ¬ Odd (2 ^ e) := by
          rw [Nat.not_odd_iff_even]; exact Nat.even_pow.2 ⟨even_two, by simpa using he⟩
        simp [fodd, this]
      · have hodd : Odd p := hp.odd_of_ne_two h2
        have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
        have e1 : ∀ e : ℕ, fodd (p ^ e) = (((p : ℝ) ^ 2)⁻¹) ^ e := by
          intro e
          simp only [fodd, ite_eq_left (hodd.pow), Nat.cast_pow]
          rw [one_div, inv_pow]; congr 1; ring
        simp_rw [e1]
        exact summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by nlinarith))) M
  have hprod : ∏ p ∈ M.primesBelow, ∑' e : ℕ, fodd (p ^ e) =
      ∏ p ∈ (Nat.primesBelow M).filter (· ≠ 2), ell 0 p := by
    rw [prod_congr rfl fun p hp => tsum_fodd_pow (Nat.mem_primesBelow.1 hp).2, prod_ite,
      prod_const_one, one_mul]
  rw [← hprod, ← hH.tsum_eq]
  exact (Summable.tsum_subtype_le fodd _ fodd_nonneg
    (hasSum_fodd.summable)).trans tsum_fodd_le

/-- **`∑_{a ≤ A} H_d(a) ≤ 2 · 1.2338 ∏_{p ∣ d} (p+1)/p`** for odd `d`. -/
theorem sum_Hd_le {d : ℕ} (hd : Odd d) (A : ℕ) :
    ∑ a ∈ Icc 1 A, Hd d a ≤ 2 * 1.2338 * ∏ p ∈ d.primeFactors, (((p : ℝ) + 1) / p) := by
  have h := sum_Hd_rpow_le hd (s := 0) le_rfl (by norm_num) A
  simp only [Real.rpow_zero, mul_one] at h
  have hc : cfac 0 2 = 2 := by unfold cfac; rw [Real.rpow_zero]; norm_num
  have hr : ∀ p ∈ d.primeFactors, rho 0 p = ((p : ℝ) + 1) / p := by
    intro p _; unfold rho; rw [Real.rpow_zero]; ring_nf
  rw [hc, prod_congr rfl hr] at h
  have hr0 : 0 ≤ ∏ p ∈ d.primeFactors, (((p : ℝ) + 1) / p) := prod_nonneg fun p _ => by positivity
  refine h.trans ?_
  have := prod_ell0_le (A + 1)
  nlinarith

/-! ### `H_d(a) = σ((a, d))/den₁(a)` -/

theorem kapH_pos (d p : ℕ) : 0 < kapH d p := by unfold kapH; split_ifs <;> positivity

/-- `a H_d(a) = ∏_{p ∣ a} κ_d(p)`. -/
theorem Hd_mul_self {d a : ℕ} (ha : 0 < a) : Hd d a * a = ∏ p ∈ a.primeFactors, kapH d p := by
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization (Hd d) (isMultiplicative_Hd
    d)
    ha.ne']
  conv_lhs => rw [show (a : ℝ) = ((a.factorization.prod fun p k => p ^ k : ℕ) : ℝ) by
    rw [Nat.prod_factorization_pow_eq_self ha.ne']]
  unfold Finsupp.prod
  push_cast
  rw [← prod_mul_distrib, Nat.support_factorization]
  refine prod_congr rfl fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (Finsupp.mem_support_iff.1 (by rwa [Nat.support_factorization]))
  rw [hk, Hd_prime_pow hp']
  have : (p : ℝ) ≠ 0 := by exact_mod_cast hp'.ne_zero
  rw [Nat.succ_eq_add_one, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ this), mul_one]

theorem Hd_pos {d a : ℕ} (ha : 0 < a) : 0 < Hd d a := by
  have h := Hd_mul_self (d := d) ha
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have : 0 < ∏ p ∈ a.primeFactors, kapH d p := prod_pos fun p _ => kapH_pos d p
  rw [← h] at this
  exact pos_of_mul_pos_left this ha'.le

theorem toFinset_filter_oddPrimes {d a : ℕ} (hd : Odd d) (ha : 0 < a) :
    ((oddPrimes d).filter (fun p => a % p == 0)).toFinset =
      (a.primeFactors.filter (· ≠ 2)).filter (· ∣ d) := by
  ext p
  simp only [List.mem_toFinset, List.mem_filter, mem_oddPrimes hd.pos, beq_iff_eq, mem_filter,
    Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hp, hpd, hp2⟩, hpa⟩
    exact ⟨⟨⟨hp, Nat.dvd_of_mod_eq_zero hpa, ha.ne'⟩, hp2⟩, hpd⟩
  · rintro ⟨⟨⟨hp, hpa, -⟩, hp2⟩, hpd⟩
    exact ⟨⟨hp, hpd, hp2⟩, Nat.mod_eq_zero_of_dvd hpa⟩

/-- **`H_d(a) = σ((a, d))/den₁(a)`** for odd squarefree `d`. -/
theorem Hd_eq {d a : ℕ} (hd : Odd d) (ha : 0 < a) :
    Hd d a = (sgc (oddPrimes d) a : ℝ) / den1 a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  set F := a.primeFactors.filter (· ≠ 2)
  have hcomp : (Nat.cast ∘ fun x : ℕ => x + 1) = (fun p : ℕ => (p : ℝ) + 1) := by
    funext p; simp
  have hden : (den1 a : ℝ) = a * ∏ p ∈ F, ((p : ℝ) + 1) := by
    unfold den1
    rw [Nat.cast_mul, Nat.cast_list_prod, List.map_map, hcomp,
      ← List.prod_toFinset _ (nodup_oddPrimes ha), toFinset_oddPrimes ha]
  have hsg : (sgc (oddPrimes d) a : ℝ) = ∏ p ∈ F.filter (· ∣ d), ((p : ℝ) + 1) := by
    unfold sgc
    rw [Nat.cast_list_prod, List.map_map, hcomp,
      ← List.prod_toFinset _ ((nodup_oddPrimes hd.pos).filter _), toFinset_filter_oddPrimes hd ha]
  have hk : ∏ p ∈ a.primeFactors, kapH d p = ∏ p ∈ F.filter (fun p => ¬ p ∣ d), (1 / ((p : ℝ) + 1))
    := by
    unfold kapH
    rw [prod_ite, prod_const_one, mul_one, filter_filter]
  have hpos : ∀ p ∈ F, (0 : ℝ) < (p : ℝ) + 1 := fun p _ => by positivity
  rw [hden, hsg, ← prod_filter_mul_prod_filter_not F (· ∣ d)]
  rw [eq_div_iff (by positivity), ← mul_assoc, mul_comm (Hd d a), mul_assoc, ← mul_assoc _ (Hd d a),
    mul_comm _ (Hd d a), Hd_mul_self ha, hk]
  rw [prod_div_distrib, prod_const_one]
  have : ∏ p ∈ F.filter (fun p => ¬ p ∣ d), ((p : ℝ) + 1) ≠ 0 :=
    (prod_pos fun p hp => hpos p (mem_filter.1 hp).1).ne'
  field_simp

/-! ### `∫ m(⌊t⌋)²/t` -/

/-- `m(K) = ∑_{n ≤ K} μ(n)/n`. -/
noncomputable def mm (K : ℕ) : ℝ := ∑ b ∈ Icc 1 K, (μ b : ℝ) / b

theorem mm_zero : mm 0 = 0 := by simp [mm]

theorem abs_mm_le (K : ℕ) : |mm K| ≤ K := by
  unfold mm
  calc |∑ b ∈ Icc 1 K, (μ b : ℝ) / b| ≤ ∑ b ∈ Icc 1 K, |(μ b : ℝ) / b| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ Icc 1 K, (1 : ℝ) := sum_le_sum fun b hb => by
        have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (mem_Icc.1 hb).1
        rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < b)]
        exact (div_le_one (by linarith)).2 ((SmallG2.abs_moebius_le' b).trans hb1)
    _ = K := by simp

/-- `φ(t) = m(⌊t⌋)²/t`. -/
noncomputable def phi (t : ℝ) : ℝ := mm ⌊t⌋₊ ^ 2 / t

theorem measurable_phi : Measurable phi :=
  ((measurable_from_nat (f := fun K => mm K ^ 2)).comp Nat.measurable_floor).div measurable_id

theorem phi_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ phi t := div_nonneg (sq_nonneg _) ht

theorem abs_phi_le {t b : ℝ} (ht : 0 ≤ t) (htb : t ≤ b) : |phi t| ≤ b ^ 2 := by
  rw [abs_of_nonneg (phi_nonneg ht)]
  unfold phi
  rcases lt_or_ge t 1 with h | h
  · rw [Nat.floor_eq_zero.2 h, mm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    exact sq_nonneg b
  · have hfl : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht
    have h1 := abs_mm_le ⌊t⌋₊
    have h2 : mm ⌊t⌋₊ ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans hfl) 2
    rw [div_le_iff₀ (by linarith)]
    nlinarith

theorem intervalIntegrable_phi {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable phi volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine IntegrableOn.of_bound measure_Ioc_lt_top measurable_phi.aestronglyMeasurable (b ^ 2) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht => ?_)
  rw [Real.norm_eq_abs]
  exact abs_phi_le (ha.trans ht.1.le) ht.2

theorem integral_phi_step (j : ℕ) : ∫ t in (j : ℝ)..(j + 1), phi t = mm j ^ 2 * Real.log (1 + 1 / j)
  := by
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (j + 1 : ℝ) := by
    rw [ae_iff]; simp [measure_singleton]
  have e : ∫ t in (j : ℝ)..(j + 1), phi t = ∫ t in (j : ℝ)..(j + 1), mm j ^ 2 / t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne] with t ht hmem
    rw [Set.uIoc_of_le (by linarith)] at hmem
    have h0 : (0 : ℝ) ≤ t := le_trans (Nat.cast_nonneg j) hmem.1.le
    have : ⌊t⌋₊ = j := (Nat.floor_eq_iff h0).2 ⟨hmem.1.le, lt_of_le_of_ne hmem.2 ht⟩
    unfold phi; rw [this]
  rw [e]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [mm_zero]
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have : ∀ t : ℝ, mm j ^ 2 / t = mm j ^ 2 * t⁻¹ := fun t => div_eq_mul_inv _ _
  simp only [this]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hj0 (by linarith)]
  congr 2
  field_simp

theorem integral_phi_nat : ∀ m : ℕ, ∫ t in (0 : ℝ)..m, phi t = ∑ j ∈ range m, mm j ^ 2 * Real.log (1
  + 1 / j) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := (m : ℝ))
      (intervalIntegrable_phi le_rfl h0) (intervalIntegrable_phi h0 (by push_cast; linarith)), ih,
      sum_range_succ]
    push_cast
    rw [integral_phi_step]

/-- **`∫_A^B m(⌊t⌋)²/t dt ≤ ∑_{⌊A⌋ ≤ j ≤ ⌊B⌋} m(j)² log(1 + 1/j)`**. -/
theorem integral_phi_le {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) :
    ∫ t in A..B, phi t ≤ ∑ j ∈ Icc ⌊A⌋₊ ⌊B⌋₊, mm j ^ 2 * Real.log (1 + 1 / j) := by
  have h1 : (⌊A⌋₊ : ℝ) ≤ A := Nat.floor_le hA
  have h2 : B ≤ (⌊B⌋₊ + 1 : ℕ) := by push_cast; exact (Nat.lt_floor_add_one B).le
  have hmono : ∫ t in A..B, phi t ≤ ∫ t in (⌊A⌋₊ : ℝ)..((⌊B⌋₊ + 1 : ℕ) : ℝ), phi t :=
    intervalIntegral.integral_mono_interval h1 hAB h2
      ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht =>
        phi_nonneg (le_trans (Nat.cast_nonneg _) ht.1.le)))
      (intervalIntegrable_phi (Nat.cast_nonneg _) (h1.trans (hAB.trans h2)))
  refine hmono.trans (le_of_eq ?_)
  have hle : ⌊A⌋₊ ≤ ⌊B⌋₊ + 1 := by
    have := Nat.floor_le_floor (a := A) (b := B) hAB; omega
  rw [← intervalIntegral.integral_interval_sub_left (a := (0 : ℝ))
    (intervalIntegrable_phi le_rfl (Nat.cast_nonneg _)) (intervalIntegrable_phi le_rfl
      (Nat.cast_nonneg _)),
    integral_phi_nat, integral_phi_nat, ← Finset.sum_range_add_sum_Ico _ hle, add_sub_cancel_left]
  rfl

end TernaryGoldbach.MinorArcs.G2Tail
