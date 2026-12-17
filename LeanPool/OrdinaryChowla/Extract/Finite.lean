/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Extract.Atoms
public import LeanPool.OrdinaryChowla.Extract.Prime
public import LeanPool.OrdinaryChowla.Sieve.Quantitative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted extraction on finite blocks

Pass to the uniform prime band by diluting each test individually and
setting all unused tests to zero. The loss is at most the largest ratio
of a prime weight to its mass under the uniform law on the whole band.
-/

@[expose] public section
noncomputable section

/-! ## A dyadic calibration of the extraction costs

For energy greater than twice 2⁻ᵘ, the cube length may be chosen
of order 2ᵘ. If H/J is at most 2ᵛ, the sieve depth is linear in u+v+1.
The required log prime scale is quadratic in u+v+1.
-/

section

open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Extract
open Chowla.Reverse Chowla.Law Chowla.Sieve

variable {P J H R s K u v : ℕ} {B : ℤ → ℂ}

/-- The combinatorial constant in the fraction of repeated vertices. -/
def diagonalCost (s : ℕ) : ℕ := (2 ^ s * (2 ^ s * s)) * (s + 1) ^ (s + 1)

theorem diagonals_small (hk : diagonalCost s * 2 ^ u < K) :
    ((diagonals s K).card : ℝ) / Nat.card (Reverse.Cube s K) < (2⁻¹ : ℝ) ^ u := by
  have hK := Nat.zero_lt_of_lt hk
  have hp := card_cube_pos s hK
  have hm : (diagonals s K).card * K ≤ diagonalCost s * Nat.card (Reverse.Cube s K) := by
    calc
      _ ≤ 2 ^ s * (2 ^ s * s) * K ^ s * K := Nat.mul_le_mul_right K (card_diagonals_le s K)
      _ = 2 ^ s * (2 ^ s * s) * K ^ (s + 1) := by rw [pow_succ, Nat.mul_assoc]
      _ ≤ 2 ^ s * (2 ^ s * s) * ((s + 1) ^ (s + 1) * Nat.card (Reverse.Cube s K)) :=
        Nat.mul_le_mul_left _ (card_cube_lower s hK)
      _ = _ := (Nat.mul_assoc _ _ _).symm
  calc
    _ ≤ (diagonalCost s : ℝ) / K := by
      rw [div_le_div_iff₀ hp (by positivity)]
      exact_mod_cast hm
    _ < _ := by
      rw [inv_pow, ← one_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast hk

/-- Dyadic precision used in passing to short intervals. -/
def precision (u v : ℕ) := 2 * u + v + 18

lemma precision_le (u v : ℕ) :
    (2⁻¹ : ℝ) ^ precision u v ≤ ((2⁻¹ : ℝ) ^ u) ^ 2 / (2 * patternCost ((2 : ℝ) ^ v + 1)) := by
  have hv := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := v)
  have hc : 2 * patternCost ((2 : ℝ) ^ v + 1) ≤ 2 ^ v * 2 ^ 18 := by
    unfold patternCost sampleCost
    linarith only [hv]
  have hh := patternCost_pos (show 0 < (2 : ℝ) ^ v + 1 by positivity)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (2⁻¹ : ℝ) ^ precision u v * (2 ^ v * 2 ^ 18) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by
      rw [precision, mul_comm 2 u, pow_add, pow_add, pow_mul]
      simp only [inv_pow]
      field_simp

/-- With u and v allowed to grow independently, the precision is
linear and the normalization loss is polynomial in the sieve depth. -/
theorem calibrated_rows (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ {u v R K P J H : ℕ} {B : ℤ → ℂ},
      diagonalCost s * 2 ^ u < K → C * (precision u v + 1) ≤ R →
      threshold (2 ^ s) R ≤ P → 200 ^ 4 ≤ P → 200 ^ 4 ≤ J → 2 * K * J ≤ H →
      (H : ℝ) ≤ 2 ^ v * (J : ℝ) → Supported (P * H) B → (∀ x, ‖B x‖ ≤ 1) →
      2 * (2⁻¹ : ℝ) ^ u ≤ energy s K (P * H) (4 * P * J * K) (primes P) (primes J) B →
      ((2⁻¹ : ℝ) ^ precision u v / loss (2 ^ s) R) ^ (2 ^ (2 ^ s)) <
        rows (2 ^ s) (padded (P * H) J) (primes J) B := by
  obtain ⟨C, hC, he⟩ := calibrate_loss (by positivity : 0 < (2 : ℕ) ^ s)
  refine ⟨C, hC, ?_⟩
  intro u v R K P J H B hK hCR hP hp hj hH hA hsup hB hlarge
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hCR
  have hl := loss_pos (2 ^ s) hR
  have h := band_rows_lower hs (Nat.zero_lt_of_lt hK) hR hP hp hj hH (by positivity)
    hA hsup hB (by positivity : 0 < (2⁻¹ : ℝ) ^ u)
    (fun hq => (he _ _ hCR hP hq 0 _).trans (precision_le u v))
    (diagonals_small hK) hlarge
  exact lt_of_le_of_lt (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (precision_le u v) hl.le) _) h

end Chowla.Extract

end

/-! ## Extracting the transposed progressions at the first scale

The initial correlation is the one on the original word of length P H.
The tested order is s. The order of the extracted progressions is 2^s.
All parameters in the loss are given before the length of the word.
-/

section

open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Extract
open Chowla.Reverse Chowla.Law Chowla.Sieve Chowla.Raise

variable {s u K P J H R d : ℕ} {B : ℤ → ℂ} {δ τ : ℝ} {W : IntegerWaves}

/-- Power of two used as the short interval length. -/
def shortLength (d u : ℕ) : ℕ := 2 ^ (u + d)

/-- Auxiliary step size leaving room for a window of length `K`. -/
def auxStep (H K : ℕ) : ℕ := H / (4 * K)

/-- Number of stages allowed in the transposition estimate. -/
def transposeDepth (c d u : ℕ) : ℕ := c * (precision u (u + d + 3) + 1)

/-- Lower bound remaining after transposition and the Gowers power losses. -/
def transposeGain (s c d u : ℕ) : ℝ :=
  ((2⁻¹ : ℝ) ^ precision u (u + d + 3) / loss (2 ^ s) (transposeDepth c d u)) ^ (2 ^ (2 ^ s))

theorem transposeGain_pos {c : ℕ} (hc : 0 < c) (s d u : ℕ) :
    0 < transposeGain s c d u := by
  have hr : 0 < transposeDepth c d u := by unfold transposeDepth; positivity
  have hl := loss_pos (2 ^ s) hr
  unfold transposeGain
  positivity

theorem auxStep_bounds (hK : 0 < K) (hH : 200 ^ 4 * (4 * K) ≤ H) :
    200 ^ 4 ≤ auxStep H K ∧ 4 * K * auxStep H K ≤ H ∧ H ≤ 8 * K * auxStep H K := by
  have ha : 200 ^ 4 ≤ auxStep H K := (Nat.le_div_iff_mul_le (by positivity)).mpr hH
  have hb : H < (4 * K) * (auxStep H K + 1) := by
    have hh := Nat.mod_add_div H (4 * K)
    have hm := Nat.mod_lt H (by positivity : 0 < 4 * K)
    unfold auxStep
    rw [mul_add, mul_one]
    omega
  have hc : auxStep H K + 1 ≤ 2 * auxStep H K := by omega
  refine ⟨ha, Nat.mul_div_le _ _, hb.le.trans ?_⟩
  exact (Nat.mul_le_mul_left (4 * K) hc).trans_eq (by ring)

private theorem high_energy {v : ∀ _p : primes P, Fin (P * H) → ℂ}
    (hs : 0 < s) (hK : 0 < K) (hp : 200 ^ 4 ≤ P) (hj : 200 ^ 4 ≤ J)
    (hpad : 4 * K * J ≤ H) (hsup : Supported (P * H) B) (hB : ∀ x, ‖B x‖ ≤ 1)
    (hδ : 0 ≤ δ) (hτ : 0 < τ) (hd : Direct W s K δ τ)
    (hv : Raise.LocalRows W.toWaves (primes P) (P * H) 1 v)
    (hc : 4 * δ ≤ ‖finiteCorrelation (window (P * H)) B
      (fun x => 𝔼 p ∈ primes P, extend v p x)‖) :
    2 * (τ ^ (2 ^ s) * δ) ≤ energy s K (P * H) (4 * P * J * K) (primes P) (primes J) B := by
  have hj' : 0 < J := by omega
  have hp' : 0 < P := by omega
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hpad
  have hL : 4 * P * J * K ≤ P * H := by
    rw [show 4 * P * J * K = P * (4 * K * J) by ring]
    exact Nat.mul_le_mul_left _ hpad
  exact (hasRows_of_localRows hv).energy hsup hB hs hK hδ hτ hd (Nat.mul_pos hp' hH)
    (band_nonempty hp) (band_nonempty hj) hL (fun _ h => (mem_primes.mp h).2.pos)
    (fun _ h => (mem_primes.mp h).2.pos) (displacement K) hc

/-- Number of extra binary digits sufficient for the diagonal cost. -/
def orderOffset (s : ℕ) : ℕ := Nat.log 2 (diagonalCost s) + 1

/-- All short lengths, the auxiliary scale, and the sieve depth are chosen
before B and the local tests. The direct implication is needed only at the
chosen short length, and only on individual atoms. -/
theorem high_zero (hs : 0 < s) :
    ∃ c : ℕ, 0 < c ∧ ∀ {u P H : ℕ} {W : IntegerWaves} {δ τ : ℝ} {B : ℤ → ℂ}
      {v : ∀ _p : primes P, Fin (P * H) → ℂ},
      let d := orderOffset s
      let K := shortLength d u
      let J := auxStep H K
      let R := transposeDepth c d u
      200 ^ 4 * (4 * K) ≤ H → 200 ^ 4 ≤ P → threshold (2 ^ s) R ≤ P →
      Supported (P * H) B → (∀ x, ‖B x‖ ≤ 1) →
      0 ≤ δ → 0 < τ → (2⁻¹ : ℝ) ^ u ≤ τ ^ (2 ^ s) * δ → Direct W s K δ τ →
      Raise.LocalRows W.toWaves (primes P) (P * H) 1 v →
      4 * δ ≤ ‖finiteCorrelation (window (P * H)) B (fun x => 𝔼 p ∈ primes P, extend v p x)‖ →
      transposeGain s c d u < rows (2 ^ s) (padded (P * H) J) (primes J) B := by
  obtain ⟨c, hc, hcal⟩ := calibrated_rows hs
  refine ⟨c, hc, ?_⟩
  intro u P H W δ τ B v d K J R hH hp hP hsup hB hδ hτ hcost hd hv hcorr
  have hK : 0 < K := by unfold K shortLength; positivity
  have hd' : diagonalCost s < 2 ^ d :=
    Nat.lt_pow_succ_log_self (by decide : (1 : ℕ) < 2) _
  have hk : diagonalCost s * 2 ^ u < K := by
    rw [show K = 2 ^ d * 2 ^ u by unfold K shortLength; rw [Nat.add_comm, pow_add]]
    exact Nat.mul_lt_mul_of_pos_right hd' (by positivity)
  obtain ⟨hj, hpad, hupper⟩ := auxStep_bounds hK hH
  have hlow : 2 * K * J ≤ H := (Nat.mul_le_mul_right J
    (Nat.mul_le_mul_right K (by decide : 2 ≤ 4))).trans hpad
  have hratio : (H : ℝ) ≤ 2 ^ (u + d + 3) * (J : ℝ) := by
    have he : 2 ^ (u + d + 3) = 8 * K := by
      unfold K shortLength
      rw [pow_add, Nat.mul_comm]
      rfl
    exact_mod_cast (show H ≤ 2 ^ (u + d + 3) * J by rw [he]; exact hupper)
  have hen := high_energy hs hK hp hj hpad hsup hB hδ hτ hd hv hcorr
  exact hcal hk (le_refl R) hP hp hj hlow hratio hsup hB
    ((mul_le_mul_of_nonneg_left hcost (by norm_num : (0 : ℝ) ≤ 2)).trans hen)

end Chowla.Extract

end

open Finset OAI.Erdos3
open scoped BigOperators ComplexConjugate

namespace Chowla.Extract
open Chowla.Reverse Chowla.Law Chowla.Sieve Chowla.Raise
open Chowla.Entropy Chowla.Entropy.Row Chowla.Levels

variable {N P s : ℕ} {S T : Finset ℕ} {D : ℝ} {w : S → ℝ} {W : IntegerWaves}
  {B : Fin N → ℂ} {v : ∀ _p : S, Fin N → ℂ}

/-- Pad a finite block by zero on both sides. -/
def padWord (B : Fin N → ℂ) (x : ℤ) : ℂ :=
  if h : 0 ≤ x ∧ x < N then B ⟨x.toNat, by omega⟩ else 0

theorem padWord_supported (B : Fin N → ℂ) : Supported N (padWord B) := by
  intro x hx
  exact dite_eq_right (fun h => hx (mem_Ico.mpr h))

theorem padWord_bound (hB : ∀ i, ‖B i‖ ≤ 1) (x : ℤ) : ‖padWord B x‖ ≤ 1 := by
  unfold padWord
  split
  · exact hB _
  · simp

@[simp] theorem padWord_apply (i : Fin N) : padWord B (i.val : ℤ) = B i := by
  rw [padWord, dite_eq_left (by omega)]
  simp

theorem padWord_pair (B : Fin N → ℂ) (C : ℤ → ℂ) :
    finiteCorrelation (window N) (padWord B) C = pair B (fun i => C i.val) := by
  have hw : (window N).card = N := by rw [Reverse.window, Int.card_Ico]; omega
  simp only [finiteCorrelation, expect_eq_sum_div_card, hw, pair, cav, uniformLaw,
    Fintype.card_fin, Complex.ofReal_inv, Complex.ofReal_natCast, ← mul_sum,
    div_eq_inv_mul, Complex.star_def]
  symm
  apply congrArg ((N : ℂ)⁻¹ * ·)
  refine sum_bij (fun i _ => (i.val : ℤ)) ?_ ?_ ?_ ?_
  · exact fun i _ => mem_Ico.mpr (by omega)
  · intro i _ j _ h
    exact Fin.ext (by omega)
  · intro x hx
    have := mem_Ico.mp hx
    exact ⟨⟨x.toNat, by omega⟩, mem_univ _, by dsimp; omega⟩
  · intro i _
    simp only [padWord_apply]

/-- Extend the weighted vectors by zero to the larger sample and rescale their mean. -/
def dilute (T : Finset ℕ) (D : ℝ) (w : S → ℝ) (v : ∀ _p : S, Fin N → ℂ)
    (p : T) (n : Fin N) : ℂ :=
  if hp : p.val ∈ S then
    ((T.card : ℝ) * w ⟨p, hp⟩ / D) • v ⟨p, hp⟩ n
  else 0

theorem dilute_localRows (hD : 0 < D) (hw : ∀ p, 0 ≤ w p)
    (hcap : ∀ p, (T.card : ℝ) * w p ≤ D) (hv : LocalRows W.toWaves S N 1 v) :
    LocalRows W.toWaves T N 1 (dilute T D w v) := by
  intro p b
  by_cases hp : p.val ∈ S
  · obtain ⟨a, ha, he⟩ := hv ⟨p, hp⟩ b
    let t := (T.card : ℝ) * w ⟨p, hp⟩ / D
    have ht : 0 ≤ t := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw _)) hD.le
    have ht' : t ≤ 1 := (div_le_one hD).mpr (hcap _)
    refine ⟨t • a, (ha.scale t).mono (by simpa) (by simpa), ?_⟩
    intro n hn
    rw [dilute, dite_eq_left hp, he _ hn]
    rfl
  · refine ⟨0, Waves.Scaled.zero _ _, ?_⟩
    intro n _
    rw [dilute, dite_eq_right hp]
    rfl

theorem dilute_mean (hD : 0 < D) (hst : S ⊆ T) (hT : T.Nonempty)
    (w : S → ℝ) (v : ∀ _p : S, Fin N → ℂ) (n : Fin N) :
    (D : ℂ) * (𝔼 p ∈ T, extend (dilute T D w v) p n.val) =
      cav w (fun p => v p n) := by
  have htc : (T.card : ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr hT).ne'
  have hdc : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  let F (p : ℕ) := extend (dilute T D w v) p n.val
  have hz : ∀ p ∈ T, p ∉ S → F p = 0 := by
    intro p hp h
    unfold F
    rw [extend, dite_eq_left hp, dite_eq_left (by omega), dilute, dite_eq_right h]
  rw [expect_eq_sum_div_card, ← sum_subset hst hz, ← sum_coe_sort S F, sum_div, mul_sum, cav]
  refine sum_congr rfl fun p _ => ?_
  unfold F
  rw [extend, dite_eq_left (hst p.property), dite_eq_left (by omega), dilute,
    dite_eq_left p.property, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_natCast]
  simp only [Int.toNat_natCast, Fin.eta]
  field_simp

theorem dilute_pair (hD : 0 < D) (hst : S ⊆ T) (hT : T.Nonempty)
    (w : S → ℝ) (v : ∀ _p : S, Fin N → ℂ) (B : Fin N → ℂ) :
    D * ‖finiteCorrelation (window N) (padWord B)
          (fun x => 𝔼 p ∈ T, extend (dilute T D w v) p x)‖ =
      ‖pair B (fun n => cav w (fun p => v p n))‖ := by
  have hd : ‖(D : ℂ)‖ = D := by rw [Complex.norm_real, Real.norm_of_nonneg hD.le]
  rw [padWord_pair]
  conv_lhs => lhs; rw [← hd]
  rw [← norm_mul]
  apply congrArg norm
  rw [pair, pair, ← mul_cav]
  refine cav_congr fun n => ?_
  rw [← dilute_mean hD hst hT w v n, map_mul, Complex.conj_ofReal, mul_left_comm]

end Chowla.Extract
