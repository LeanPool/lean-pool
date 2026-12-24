/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Extract.Swap
public import LeanPool.OrdinaryChowla.Sieve.Limit
public import LeanPool.OrdinaryChowla.Sieve.PrimeCount
public import LeanPool.OrdinaryChowla.Sieve.Windows
public import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two dyadic prime intervals at the first scale

All estimates concern individual finite words. Fixing a lower bound for
the mean of the short cubes determines the diagonal cutoff first. The
sieve precision can then be chosen independently of the prime scale.
-/

@[expose] public section
noncomputable section

/-! ## Controlling the transposed pattern by the Gowers norm of the rows

The prime comparison uses a nonnegative majorant for a squared sample.
For a window of length M, the chosen prime characteristic lies between
4M and 8M. The normalization loss is linear in the upper bound for M/P.
-/

section

open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Extract
open Chowla.Reverse Chowla.Sieve

variable {M N P R k s K L : ℕ} {S T : Finset ℕ} {B : ℤ → ℂ} {A η δ : ℝ}

/-- Loss allowed when passing to a sample at prime scale. -/
def sampleCost (A : ℝ) : ℝ := 8 * (8 * A) * 8 ^ 2

/-- Loss allowed for transferring a prime pattern to the sample. -/
def patternCost (A : ℝ) : ℝ := 9 * sampleCost A

theorem patternCost_pos (hA : 0 < A) : 0 < patternCost A := by
  unfold patternCost sampleCost
  positivity

theorem sample_sq_bound (hks : k + 1 ≤ s) (hK : 0 < K)
    (hR : 0 < R) (hP : threshold s R ≤ P)
    (hS : ∀ p ∈ S, p.Prime ∧ P ≤ p ∧ p < 2 * P)
    (hcnt : (P : ℝ) ≤ 8 * Real.log P * S.card)
    (hM : 2 * P * K ≤ M) (hA : 0 ≤ A) (hratio : (M : ℝ) ≤ A * P)
    (herr : ∀ {q : ℕ} [NeZero q], P ≤ q →
      loss s R * gowersNorm s (fluctuation s R P 0 q (N := q)) ≤ η)
    (hB : ∀ x, ‖B x‖ ≤ 1) (h a : Fin k → ℕ) (hh : ∀ i, 0 < h i ∧ h i < K)
    (j b : ℕ) :
    ‖sample M S B h a j b‖^2 ≤ sampleCost A * (loss s R * rowNorm s M B j b + η) := by
  have hp : 0 < P := (Nat.zero_lt_one.trans (threshold_gt s hR)).trans_le hP
  have hm : 2 * P ≤ M := (Nat.le_mul_of_pos_right _ hK).trans hM
  have hmp : 0 < M := by omega
  obtain ⟨q, hq, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (4 * M) (by positivity)
  let : Fact q.Prime := ⟨hq⟩
  have hS' (p : ℕ) (he : p ∈ S) : p.Prime ∧ P ≤ p ∧ p < q := by
    obtain ⟨hu, hv, hw⟩ := hS p he
    exact ⟨hu, hv, by omega⟩
  have hn (i : Fin k) : (h i : ZMod q) ≠ 0 := by
    have hkm : K ≤ M := (Nat.le_mul_of_pos_left K (by omega : 0 < 2 * P)).trans hM
    have hlt : h i < q := (hh i).2.trans_le (by omega)
    intro he
    exact (hh i).1.ne' ((ZMod.val_natCast_of_lt hlt).symm.trans (by rw [he]; simp))
  have hbnd (p : ℕ) (he : p ∈ S) (v : ℕ) (hv : v ∈ range M) (i : Fin k) :
      v + p * h i < q := by
    have hu := (Nat.mul_le_mul (hS p he).2.2.le (hh i).2.le).trans hM
    have := mem_range.mp hv
    omega
  have hqm : (q : ℝ) ≤ 8 * M := by exact_mod_cast (show q ≤ 8 * M by omega)
  have hqp : (q : ℝ) ≤ 8 * A * P := by
    rw [mul_assoc]
    exact hqm.trans (mul_le_mul_of_nonneg_left hratio (by norm_num))
  have hw : finiteSupportGowersNorm s (starts M) (fun x => row B j b x.toNat) =
      rowNorm s M B j b := by
    apply finiteSupportGowersNorm_congr_on
    intro y hy
    unfold row
    rw [Int.toNat_of_nonneg (mem_Ico.mp hy).1]
  have ht := integer_sample_window_bound hks hR hP (fits_starts hlo) S hS'
    (fun _ => (1 : ℂ)) (fun _ _ => by simp) h hn hbnd
    (row B j b) (fun i v => conjugationPower (a i) (row B j b v)) (fun _ => hB _)
    (fun i _ => (conjugationPower_norm _ _).trans_le (hB _))
    (by positivity) (by norm_num) hcnt hqp hqm
  simp only [one_mul, hw, mul_add (loss s R)] at ht
  unfold sample sampleCost
  exact ht.trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (herr (by omega : P ≤ q)) _) (by positivity))

/-- The order s need only dominate the number of vertices. The row density
and the ratio of prime and row lengths are the only normalization losses. -/
theorem pattern_sq_bound (hks : k + 1 ≤ s) (hK : 0 < K)
    (hR : 0 < R) (hP : threshold s R ≤ P)
    (hS : ∀ p ∈ S, p.Prime ∧ P ≤ p ∧ p < 2 * P)
    (hcnt : (P : ℝ) ≤ 8 * Real.log P * S.card)
    (hM : 2 * P * K ≤ M) (hA : 0 ≤ A) (hratio : (M : ℝ) ≤ A * P)
    (herr : ∀ {q : ℕ} [NeZero q], P ≤ q →
      loss s R * gowersNorm s (fluctuation s R P 0 q (N := q)) ≤ η)
    (hN : 0 < N) (hT : T.Nonempty)
    (hj : ∀ j ∈ T, 0 < j ∧ N ≤ j * M ∧ j * M ≤ 3 * N)
    (hsup : Supported N B) (hB : ∀ x, ‖B x‖ ≤ 1)
    (h a : Fin k → ℕ) (hh : ∀ i, 0 < h i ∧ h i < K) :
    ‖pattern N S T B h a‖^2 ≤ patternCost A *
      (loss s R * (𝔼 j ∈ T, 𝔼 b ∈ range j, rowNorm s M B j b) + η) := by
  refine (interchange_sq hsup hN hT hj S h a).trans ?_
  rw [patternCost, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 9)
  have hb (j : ℕ) (hj' : j ∈ T) : (𝔼 b ∈ range j, ‖sample M S B h a j b‖^2) ≤
      sampleCost A * (loss s R * (𝔼 b ∈ range j, rowNorm s M B j b) + η) := by
    have hp : (range j).Nonempty := ⟨0, mem_range.mpr (hj j hj').1⟩
    rw [mul_expect, ← expect_const hp η, ← expect_add_distrib, mul_expect]
    exact expect_le_expect fun b _ =>
      sample_sq_bound hks hK hR hP hS hcnt hM hA hratio herr hB h a hh j b
  rw [mul_expect, ← expect_const hT η, ← expect_add_distrib, mul_expect]
  exact expect_le_expect hb

/-- If the energy exceeds the diagonal fraction by δ, it forces a large
moment at order m = 2^s, now averaging only over j and its residues. -/
theorem rows_lower (hs : 0 < s) (hK : 0 < K) (hN : 0 < N)
    (hR : 0 < R) (hP : threshold (2 ^ s) R ≤ P)
    (hS : ∀ p ∈ S, p.Prime ∧ P ≤ p ∧ p < 2 * P)
    (hcnt : (P : ℝ) ≤ 8 * Real.log P * S.card)
    (hM : 2 * P * K ≤ M) (hA : 0 < A) (hratio : (M : ℝ) ≤ A * P)
    (hT : T.Nonempty) (hj : ∀ j ∈ T, 0 < j ∧ N ≤ j * M ∧ j * M ≤ 3 * N)
    (hL : ∀ p ∈ S, ∀ j ∈ T, p * j * K ≤ L)
    (hsup : Supported N B) (hB : ∀ x, ‖B x‖ ≤ 1)
    (hδ : 0 < δ)
    (herr : ∀ {q : ℕ} [NeZero q], P ≤ q →
      loss (2 ^ s) R * gowersNorm (2 ^ s) (fluctuation (2 ^ s) R P 0 q (N := q)) ≤
        δ ^ 2 / (2 * patternCost A))
    (hlarge : δ + ((diagonals s K).card : ℝ) / Nat.card (Reverse.Cube s K) <
      energy s K N L S T B) :
    (δ ^ 2 / (2 * patternCost A) / loss (2 ^ s) R) ^ (2 ^ (2 ^ s)) <
      rows (2 ^ s) M T B := by
  have hp : 0 < P := (Nat.zero_lt_one.trans (threshold_gt _ hR)).trans_le hP
  have hSn : S.Nonempty := by
    by_contra he
    simp only [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero, mul_zero] at hcnt
    exact (Nat.cast_pos.mpr hp : (0 : ℝ) < P).not_ge hcnt
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by positivity : (2 : ℕ) ^ s ≠ 0)
  obtain ⟨h, a, _, hh, hval⟩ :=
    extract_pattern hs hK hN hk.symm hSn hT hsup hB hL hδ.le hlarge
  have hu := pattern_sq_bound hk.symm.le hK hR hP hS hcnt hM hA.le hratio herr
    hN hT hj hsup hB h a hh
  let μ := 𝔼 j ∈ T, 𝔼 b ∈ range j, rowNorm (2 ^ s) M B j b
  have hc := patternCost_pos hA
  have hl := loss_pos (2 ^ s) hR
  have hμ : δ ^ 2 / (2 * patternCost A) / loss (2 ^ s) R < μ := by
    rw [div_lt_iff₀' hl]
    have hu' : δ ^ 2 < patternCost A * (loss (2 ^ s) R * μ + δ ^ 2 / (2 * patternCost A)) :=
      (pow_lt_pow_left₀ hval hδ.le (by decide : (2 : ℕ) ≠ 0)).trans_le hu
    have hw := (div_lt_iff₀' hc).mpr hu'
    rw [mul_comm 2, ← div_div] at hw ⊢
    linarith only [hw]
  exact (pow_lt_pow_left₀ hμ (by positivity) (by positivity : (2 : ℕ) ^ (2 ^ s) ≠ 0)).trans_le
    (power_rows hT (fun j h => (hj j h).1) (2 ^ s) M B)

end Chowla.Extract

end

open Filter Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Extract
open Chowla.Reverse Chowla.Law Chowla.Sieve

variable {N P J H R s K : ℕ} {B : ℤ → ℂ} {A δ : ℝ}

/-- The least number of positions per residue needed to cover the word. -/
def padded (N J : ℕ) : ℕ := (N + J - 1) / J

theorem padded_cover (N : ℕ) (hJ : 0 < J) :
    N ≤ J * padded N J ∧ J * padded N J < N + J := by
  have hd := Nat.mod_add_div (N + J - 1) J
  have hm := Nat.mod_lt (N + J - 1) hJ
  unfold padded
  omega

theorem padded_band (hJ : 0 < J) (hN : 2 * J ≤ N) (j : ℕ) (hj : j ∈ primes J) :
    0 < j ∧ N ≤ j * padded N J ∧ j * padded N J ≤ 3 * N := by
  obtain ⟨⟨hl, hu⟩, hprime⟩ := mem_primes.mp hj
  obtain ⟨hx, hy⟩ := padded_cover N hJ
  refine ⟨hprime.pos, hx.trans (Nat.mul_le_mul_right _ hl), ?_⟩
  have hw := Nat.mul_le_mul_right (padded N J) hu.le
  rw [mul_assoc] at hw
  omega

theorem padded_size (hJ : 0 < J) (hP : 0 < P) (hH : 2 * K * J ≤ H)
    (hA : (H : ℝ) ≤ A * J) :
    2 * P * K ≤ padded (P * H) J ∧
    (padded (P * H) J : ℝ) ≤ (A + 1) * P := by
  obtain ⟨hx, hy⟩ := padded_cover (P * H) hJ
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hJ
    calc
      J * (2 * P * K) = P * (2 * K * J) := by ring
      _ ≤ P * H := Nat.mul_le_mul_left _ hH
      _ ≤ _ := hx
  · have hu : (J : ℝ) * padded (P * H) J ≤ (P : ℝ) * H + J := by exact_mod_cast hy.le
    have hp : (1 : ℝ) ≤ P := by exact_mod_cast hP
    apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hJ : (0 : ℝ) < J)).mp
    refine hu.trans ?_
    linarith only [mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg (α := ℝ) P),
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) J)]

theorem displacement (K : ℕ) (p : ℕ) (hp : p ∈ primes P)
    (j : ℕ) (hj : j ∈ primes J) : p * j * K ≤ 4 * P * J * K := by
  have hp' := (mem_primes.mp hp).1.2.le
  have hj' := (mem_primes.mp hj).1.2.le
  exact Nat.mul_le_mul_right K ((Nat.mul_le_mul hp' hj').trans_eq (by ring))

theorem band_nonempty (hJ : 200 ^ 4 ≤ J) : (primes J).Nonempty := by
  by_contra h
  have hc := prime_count hJ
  rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero, mul_zero] at hc
  exact (Nat.cast_pos.mpr (by omega : 0 < J) : (0 : ℝ) < J).not_ge hc

/-- Explicit loss in the row moment for a given choice of sieve truncation. -/
def gain (s R : ℕ) (A δ : ℝ) : ℝ :=
  (δ ^ 2 / (2 * patternCost (A + 1)) / loss (2 ^ s) R) ^ (2 ^ (2 ^ s))

theorem gain_pos (s : ℕ) (hR : 0 < R) (hA : 0 ≤ A) (hδ : 0 < δ) :
    0 < gain s R A δ := by
  have hc := patternCost_pos (show 0 < A + 1 by positivity)
  have hl := loss_pos (2 ^ s) hR
  unfold gain
  positivity

theorem band_rows_lower (hs : 0 < s) (hK : 0 < K)
    (hR : 0 < R) (hP : threshold (2 ^ s) R ≤ P) (hp : 200 ^ 4 ≤ P) (hj : 200 ^ 4 ≤ J)
    (hH : 2 * K * J ≤ H) (ha : 0 ≤ A) (hA : (H : ℝ) ≤ A * J)
    (hsup : Supported (P * H) B) (hB : ∀ x, ‖B x‖ ≤ 1) (hδ : 0 < δ)
    (herr : ∀ {q : ℕ} [NeZero q], P ≤ q →
      loss (2 ^ s) R * gowersNorm (2 ^ s) (fluctuation (2 ^ s) R P 0 q (N := q)) ≤
        δ ^ 2 / (2 * patternCost (A + 1)))
    (hdiag : ((diagonals s K).card : ℝ) / Nat.card (Reverse.Cube s K) < δ)
    (hlarge : 2 * δ ≤ energy s K (P * H) (4 * P * J * K) (primes P) (primes J) B) :
    gain s R A δ < rows (2 ^ s) (padded (P * H) J) (primes J) B := by
  have hj' : 0 < J := by omega
  have hp' : 0 < P := by omega
  have hH' : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hN : 2 * J ≤ P * H := by
    have h := Nat.mul_le_mul_right J (show 2 ≤ 2 * K by omega)
    exact (h.trans hH).trans (Nat.le_mul_of_pos_left _ hp')
  obtain ⟨hlo, hhi⟩ := padded_size hj' hp' hH hA
  have hS (p : ℕ) (h : p ∈ primes P) : p.Prime ∧ P ≤ p ∧ p < 2 * P :=
    ⟨(mem_primes.mp h).2, (mem_primes.mp h).1⟩
  refine rows_lower hs hK (Nat.mul_pos hp' hH') hR hP hS (prime_count hp) hlo
    (by positivity) hhi (band_nonempty hj) (padded_band hj' hN) (displacement K)
    hsup hB hδ herr ?_
  exact lt_of_lt_of_le (by linarith only [hdiag]) hlarge

/-- At each fixed order and energy threshold, first choose a short window
K, then a bound for H/J. The lower bound is uniform in all subsequent
choices of P,H,J and of the original word. -/
theorem prime_rows_lower (hs : 0 < s) (hδ : 0 < δ) :
    ∀ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 ≤ A → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ P : ℕ in atTop, ∀ {H J : ℕ} {B : ℤ → ℂ},
        200 ^ 4 ≤ J → 2 * K * J ≤ H → (H : ℝ) ≤ A * J →
        Supported (P * H) B → (∀ x, ‖B x‖ ≤ 1) →
        2 * δ ≤ energy s K (P * H) (4 * P * J * K) (primes P) (primes J) B →
        c < rows (2 ^ s) (padded (P * H) J) (primes J) B := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_diagonals_lt s hδ] with K hK hdiag
  intro A hA
  have hc := patternCost_pos (show 0 < A + 1 by positivity)
  have he : 0 < δ ^ 2 / (2 * patternCost (A + 1)) := by positivity
  obtain ⟨R, hR, herr⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (eventually_loss_uniformity (by positivity : 0 < (2 : ℕ) ^ s) he)).exists
  refine ⟨gain s R A δ, gain_pos s hR hA hδ, ?_⟩
  filter_upwards [eventually_ge_atTop (threshold (2 ^ s) R), eventually_ge_atTop (200 ^ 4 : ℕ)]
    with P hp hP
  intro H J B hj hH hratio hsup hB hlarge
  exact band_rows_lower hs hK hR hp hP hj hH hA hratio hsup hB hδ
    (fun hq => herr hp hq 0 _) hdiag hlarge

end Chowla.Extract
