/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs
public import LeanPool.LonelyRunnerTen.LonelyRunner.Defs
public import LeanPool.LonelyRunnerTen.LonelyRunner.Glue
public import LeanPool.LonelyRunnerTen.LonelyRunner.ForcedDivisors
public import LeanPool.LonelyRunnerTen.LonelyRunner.ProductBound
public import LeanPool.LonelyRunnerTen.LonelyRunner.FlagBound

/-!
# Calculus-Free Algebraic Shape Bound & Certified `K = 4 .. 15` Flag Prime Lists

Provides the complete product-bound + forced-divisor + prime-list glue layer for Option B across
`K = 4, 5, …, 15`:

1. **Calculus-Free Algebraic Shape Bound (`speedWeight_pow_ge_alphaShape`):**
   Proves that for every `n ≥ 3` and every normalized speed `u ∈ (0, 1]`,
   `alphaShapeRat n * u ^ 2 ≤ (speedWeight u) ^ n`
   using *only* a two-interval rational case split (`u ∈ (0, 1/2]` via unweighted AM–GM
   `prod_le_avg_pow`, and `u ∈ [1/2, 1]` via `speedWeight u ≥ 7/4`) — zero derivatives, zero Sturm
   root counts, zero fractional powers `Real.rpow`, and zero floating point, while coming within
   ~3–5 nats (< 1 prime) of Allikvere's Sturm-calculus Lemma 3.7 across all `4 ≤ n ≤ 16` (and
   extending cleanly to `n = 4, 5, 6` where `(n - 2)^2 - 4(n - 1) < 0`).

2. **Exact Squared-Rational Flag Glue (`prod_sq_lt_of_hypFlagCovolume`, `lrc_of_flag_sieve`):**
   Combines Allikvere's KZ prefix covolume bound (`HypFlagCovolume K`), the unconditional forced
   divisor `D_K = lcm(2..K+1)` (`ForcedDivisors.lcm_dvd_prod_of_counterexample`), and our exact
   rational shape factor into a pure natural-number comparison
   `kDen ^ K * aDen ^ (K - 1) ≤ (D_K * P_K.prod) ^ 2 * (kNum ^ K * aNum ^ (K - 1))`
   discharged by `decide +kernel`.

3. **Certified Constants & Prime Lists for `K = 4 .. 15` (`P4 .. P15`, `flag_glue_4 ..
  flag_glue_15`):**
   Verifies KZ ratio conditions (`c_{i+1} / c_i > 4/3`), forced divisors `lcm(2..K+1)`, primality,
   `Nodup`, coprimality with `D_K`, and exact integer product bounds for every `K ∈ {4, …, 15}`.
-/

@[expose] public section

namespace LonelyRunner

open scoped BigOperators

/-! ## §1  Exact Rational Flag Constants & KZ Ratio Verification -/

/-- Exact rational prefix Gram–Schmidt bound `B_r = (2r / ((n+1)(n+1-r)))^2`
(Allikvere Prop. 3.4). -/
def flagBRat (n r : ℕ) : ℚ :=
  ((2 * r : ℚ) / (((n + 1) * (n + 1 - r) : ℕ) : ℚ)) ^ 2

/-- Exact rational KZ increment `c_{i+1} = B_{i+1} - B_i` (`0 ≤ i < n - 1`). -/
def flagCRat (n i : ℕ) : ℚ :=
  flagBRat n (i + 1) - flagBRat n i

/-- Exact rational KZ covolume lower-bound constant `K_n = ∏_{i=0}^{n-2} c_{i+1}`
(Allikvere Thm 3.8). -/
def flagKRat (n : ℕ) : ℚ :=
  ((List.range (n - 1)).map (flagCRat n)).prod

/-- Upper-interval shape constant `(7 / 4)^n` for `u ∈ [1/2, 1]`. -/
def alphaHiRat (n : ℕ) : ℚ := (7 / 4 : ℚ) ^ n

/-- Lower-interval AM–GM shape constant `9 * n^n / (16 * (n - 2)^(n - 2))` for `u ∈ (0, 1/2]`. -/
def alphaLoRat (n : ℕ) : ℚ :=
  9 * (n : ℚ) ^ n / (16 * ((n - 2 : ℕ) : ℚ) ^ (n - 2))

/-- Calculus-free rational shape factor `α_n = min((7/4)^n, 9 n^n / (16 (n-2)^(n-2)))`. -/
def alphaShapeRat (n : ℕ) : ℚ :=
  min (alphaHiRat n) (alphaLoRat n)

/-- Computable verifier for Allikvere's KZ ratio hypothesis `c_{i+2} / c_{i+1} > 4 / 3`
(`4 * c_{i+1} < 3 * c_{i+2}` for all `0 ≤ i < n - 2`). -/
def checkKZRatios (n : ℕ) : Bool :=
  (List.range (n - 2)).all (fun i => decide (4 * flagCRat n i < 3 * flagCRat n (i + 1)))

/-- Allikvere's KZ ratio hypothesis `c_{i+1} / c_i > 4 / 3` holds for every `n ∈ {4, …, 16}`. -/
theorem kzRatios_4_to_16 :
    ([4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] : List ℕ).all checkKZRatios = true := by
  decide +kernel

/-! ## §2  Calculus-Free Algebraic Shape Theorem (`speedWeight_pow_ge_alphaShape`) -/

theorem alphaShapeRat_pos {n : ℕ} (hn : 3 ≤ n) : (0 : ℚ) < alphaShapeRat n := by
  unfold alphaShapeRat alphaHiRat alphaLoRat
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
  have hn2_pos : (0 : ℚ) < ((n - 2 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < n - 2)
  exact lt_min (by positivity) (by positivity)

/-- **Calculus-free algebraic shape bound (`speedWeight_pow_ge_alphaShape`).**
For every `n ≥ 3` and every `u ∈ (0, 1]`, `(alphaShapeRat n : ℝ) * u ^ 2 ≤ (speedWeight u) ^ n`. -/
theorem speedWeight_pow_ge_alphaShape {n : ℕ} (hn : 3 ≤ n) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ((alphaShapeRat n : ℚ) : ℝ) * u ^ 2 ≤
        (speedWeight u) ^ n := by
  have hα_pos : (0 : ℝ) < ((alphaShapeRat n : ℚ) : ℝ) := Rat.cast_pos.mpr (alphaShapeRat_pos hn)
  by_cases hhalf : (1 / 2 : ℝ) ≤ u
  · -- Upper subinterval `u ∈ [1/2, 1]`: `speedWeight u ≥ 7/4` and `u^2 ≤ 1`.
    have hq_ge : (7 / 4 : ℝ) ≤ speedWeight u := by
      unfold speedWeight
      nlinarith [mul_nonneg (by linarith : 0 ≤ u - 1 / 2) (by linarith : 0 ≤ 3 / 2 - u)]
    have hpow : (7 / 4 : ℝ) ^ n ≤ (speedWeight u) ^ n :=
      pow_le_pow_left₀ (by norm_num) hq_ge n
    have hu_sq : u ^ 2 ≤ 1 := by nlinarith
    have hα_le_hi : ((alphaShapeRat n : ℚ) : ℝ) ≤ (7 / 4 : ℝ) ^ n := by
      have h1 : alphaShapeRat n ≤ alphaHiRat n := min_le_left _ _
      have h2 : ((alphaShapeRat n : ℚ) : ℝ) ≤ ((alphaHiRat n : ℚ) : ℝ) := Rat.cast_le.mpr h1
      have h3 : ((alphaHiRat n : ℚ) : ℝ) = (7 / 4 : ℝ) ^ n := by unfold alphaHiRat; push_cast; rfl
      rwa [h3] at h2
    calc ((alphaShapeRat n : ℚ) : ℝ) * u ^ 2
        ≤ ((alphaShapeRat n : ℚ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hu_sq hα_pos.le
      _ = ((alphaShapeRat n : ℚ) : ℝ) := mul_one _
      _ ≤ (7 / 4 : ℝ) ^ n := hα_le_hi
      _ ≤ (speedWeight u) ^ n := hpow
  · -- Lower subinterval `u ∈ (0, 1/2)`: `speedWeight u ≥ 1 + (3/2) u` + unweighted AM-GM.
    have hu_lt : u < 1 / 2 := not_le.mp hhalf
    have hq_ge : 1 + (3 / 2 : ℝ) * u ≤ speedWeight u := by
      unfold speedWeight
      nlinarith [mul_nonneg hu0.le (by linarith : 0 ≤ 1 / 2 - u)]
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have hne : i₀ ≠ i₁ := by
      intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this
    set S₂ : Finset (Fin n) := {i₀, i₁}
    have hS₂_card : S₂.card = 2 := Finset.card_pair hne
    have hS₂c_card : S₂ᶜ.card = n - 2 := by
      rw [Finset.card_compl, Fintype.card_fin, hS₂_card]
    have hn2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 2)
    let f : Fin n → ℝ := fun k =>
      if k ∈ S₂ then (3 / 4 : ℝ) * u else 1 / ((n - 2 : ℕ) : ℝ)
    have hf_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin n)), 0 ≤ f k := by
      intro k _; dsimp only [f]; split_ifs <;> positivity
    have hsum_f : ∑ k : Fin n, f k = 1 + (3 / 2 : ℝ) * u := by
      rw [← Finset.sum_compl_add_sum S₂ f]
      have hs1 : ∑ k ∈ S₂ᶜ, f k = 1 := by
        have hc : ∀ k ∈ S₂ᶜ, f k = 1 / ((n - 2 : ℕ) : ℝ) := by
          intro k hk; dsimp only [f]; simp [Finset.mem_compl.mp hk]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, hS₂c_card, nsmul_eq_mul,
          mul_one_div_cancel hn2_pos.ne']
      have hs2 : ∑ k ∈ S₂, f k = (3 / 2 : ℝ) * u := by
        have hc : ∀ k ∈ S₂, f k = (3 / 4 : ℝ) * u := by
          intro k hk; dsimp only [f]; simp [hk]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, hS₂_card, nsmul_eq_mul]
        ring
      rw [hs1, hs2]
    have hprod_f : ∏ k : Fin n, f k = 9 * u ^ 2 / (16 * ((n - 2 : ℕ) : ℝ) ^ (n - 2)) := by
      rw [← Finset.prod_compl_mul_prod S₂ f]
      have hp1 : ∏ k ∈ S₂ᶜ, f k = 1 / ((n - 2 : ℕ) : ℝ) ^ (n - 2) := by
        have hc : ∀ k ∈ S₂ᶜ, f k = 1 / ((n - 2 : ℕ) : ℝ) := by
          intro k hk; dsimp only [f]; simp [Finset.mem_compl.mp hk]
        rw [Finset.prod_congr rfl hc, Finset.prod_const, hS₂c_card, one_div_pow]
      have hp2 : ∏ k ∈ S₂, f k = ((3 / 4 : ℝ) * u) ^ 2 := by
        have hc : ∀ k ∈ S₂, f k = (3 / 4 : ℝ) * u := by
          intro k hk; dsimp only [f]; simp [hk]
        rw [Finset.prod_congr rfl hc, Finset.prod_const, hS₂_card]
      rw [hp1, hp2]
      ring
    have hamgm := prod_le_avg_pow (Finset.univ : Finset (Fin n)) ⟨i₀, Finset.mem_univ i₀⟩
      f hf_nonneg
    rw [hprod_f, hsum_f, Finset.card_univ, Fintype.card_fin] at hamgm
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have havg_le : (1 + (3 / 2 : ℝ) * u) / (n : ℝ) ≤ speedWeight u / (n : ℝ) :=
      div_le_div_of_nonneg_right hq_ge hnR.le
    have hpow_le : ((1 + (3 / 2 : ℝ) * u) / (n : ℝ)) ^ n ≤ (speedWeight u) ^ n / (n : ℝ) ^ n := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (by positivity) havg_le n
    have hlo_le : 9 * (n : ℝ) ^ n / (16 * ((n - 2 : ℕ) : ℝ) ^ (n - 2)) * u ^ 2 ≤ (speedWeight u) ^
      n := by
      have h1 := hamgm.trans hpow_le
      have h2 := (le_div_iff₀ (pow_pos hnR n)).mp h1
      linarith [show 9 * u ^ 2 / (16 * ((n - 2 : ℕ) : ℝ) ^ (n - 2)) * (n : ℝ) ^ n =
        9 * (n : ℝ) ^ n / (16 * ((n - 2 : ℕ) : ℝ) ^ (n - 2)) * u ^ 2 by ring]
    have hα_le_lo : ((alphaShapeRat n : ℚ) : ℝ) ≤
        9 * (n : ℝ) ^ n / (16 * ((n - 2 : ℕ) : ℝ) ^ (n - 2)) := by
      have h1 : alphaShapeRat n ≤ alphaLoRat n := min_le_right _ _
      have h2 : ((alphaShapeRat n : ℚ) : ℝ) ≤ ((alphaLoRat n : ℚ) : ℝ) := Rat.cast_le.mpr h1
      have h3 : ((alphaLoRat n : ℚ) : ℝ) =
          9 * (n : ℝ) ^ n / (16 * ((n - 2 : ℕ) : ℝ) ^ (n - 2)) := by
        unfold alphaLoRat; push_cast; rfl
      rwa [h3] at h2
    calc ((alphaShapeRat n : ℚ) : ℝ) * u ^ 2
        ≤ 9 * (n : ℝ) ^ n / (16 * ((n - 2 : ℕ) : ℝ) ^ (n - 2)) * u ^ 2 :=
          mul_le_mul_of_nonneg_right hα_le_lo (sq_nonneg u)
      _ ≤ (speedWeight u) ^ n := hlo_le

/-! ## §3  Projected-Lattice KZ Covolume Hypothesis & Squared-Rational Glue -/

/-- Named projected-lattice KZ covolume hypothesis `HypFlagCovolume n` (Allikvere `2609.02604v2`,
Lemmas 3.1–3.6 + Proposition 3.4): for any primitive counterexample `v : Fin n → ℕ` (assuming
`HypH n`), `K_n * (∏_k q_k) * (∑_k v_k^2 / q_k) < 1` (`covol_E(Λ)^2 > K_n`). -/
def HypFlagCovolume (n : ℕ) : Prop :=
  HypH n → ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v →
    ∀ k₀ : Fin n, (∀ k : Fin n, v k ≤ v k₀) →
      let u : Fin n → ℝ := fun k => (v k : ℝ) / (v k₀ : ℝ)
      let q : Fin n → ℝ := fun k => speedWeight (u k)
      ((flagKRat n : ℚ) : ℝ) * (∏ k : Fin n, q k) *
        ((v k₀ : ℝ) ^ 2 * ∑ k : Fin n, (u k) ^ 2 / q k) < 1

/-- **Algebraic Reduction of `HypFlagCovolume n` to Exact Natural-Number Inequality:**
Under `HypFlagCovolume n` and `HypH n` (`n ≥ 3`), every primitive counterexample `v : Fin n → ℕ`
satisfies `(∏ k, v k)^2 * (kNum^n * aNum^(n-1)) < kDen^n * aDen^(n-1)` whenever
`flagKRat n = kNum / kDen` and `alphaShapeRat n = aNum / aDen` with positive denominators. -/
theorem prod_sq_lt_of_hypFlagCovolume {n kNum kDen aNum aDen : ℕ} (hn : 3 ≤ n)
    (hkNum : 0 < kNum) (hkDen : 0 < kDen) (haDen : 0 < aDen)
    (hK_eq : ((kNum : ℚ) / (kDen : ℚ)) = flagKRat n)
    (hA_eq : ((aNum : ℚ) / (aDen : ℚ)) = alphaShapeRat n)
    (hcov : HypFlagCovolume n) (H : HypH n)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    (∏ k : Fin n, v k) ^ 2 * (kNum ^ n * aNum ^ (n - 1)) < kDen ^ n * aDen ^ (n - 1) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  obtain ⟨k₀, _, hk₀_max⟩ :=
    (Finset.univ : Finset (Fin n)).exists_max_image v ⟨i₀, Finset.mem_univ i₀⟩
  have hmax : ∀ k : Fin n, v k ≤ v k₀ := fun k => hk₀_max k (Finset.mem_univ k)
  have hcov_ineq := hcov H v hv hprim k₀ hmax
  dsimp only at hcov_ineq
  set M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv.1 k₀)
  set u : Fin n → ℝ := fun k => (v k : ℝ) / M
  set q : Fin n → ℝ := fun k => speedWeight (u k)
  have hu_bounds : ∀ k : Fin n, 0 < u k ∧ u k ≤ 1 := fun k =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 k)) hM_pos,
      (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax k))⟩
  have hu_k₀ : u k₀ = 1 := div_self hM_pos.ne'
  have hq_k₀ : q k₀ = 2 := by
    change speedWeight (u k₀) = 2; rw [hu_k₀]; unfold speedWeight; norm_num
  have hsum_half : (1 / 2 : ℝ) ≤ ∑ k : Fin n, (u k) ^ 2 / q k := by
    have hterm_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (u k) ^ 2 / q k := fun k _ =>
      div_nonneg (sq_nonneg _) (speedWeight_pos (hu_bounds k).1 (hu_bounds k).2).le
    have hle := Finset.single_le_sum hterm_nonneg (Finset.mem_univ k₀)
    rw [hu_k₀, hq_k₀] at hle
    linarith
  have hM_sum : M ^ 2 / 2 ≤ M ^ 2 * ∑ k : Fin n, (u k) ^ 2 / q k := by nlinarith
  have hM_pow : (M ^ 2) ^ n / (2 : ℝ) ^ n ≤ (M ^ 2 * ∑ k : Fin n, (u k) ^ 2 / q k) ^ n := by
    rw [← div_pow]
    exact pow_le_pow_left₀ (by positivity) hM_sum n
  set αR : ℝ := ((alphaShapeRat n : ℚ) : ℝ)
  have hα_pos : 0 < αR := Rat.cast_pos.mpr (alphaShapeRat_pos hn)
  have herase_card : ((Finset.univ : Finset (Fin n)).erase k₀).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin]
  have hprod_erase :
      αR ^ (n - 1) * (∏ k ∈ (Finset.univ : Finset (Fin n)).erase k₀, (u k) ^ 2) ≤
        ∏ k ∈ (Finset.univ : Finset (Fin n)).erase k₀, (q k) ^ n := by
    have h1 : ∏ k ∈ (Finset.univ : Finset (Fin n)).erase k₀, (αR * (u k) ^ 2) ≤
        ∏ k ∈ (Finset.univ : Finset (Fin n)).erase k₀, (q k) ^ n := by
      gcongr with k _
      exact speedWeight_pow_ge_alphaShape hn (hu_bounds k).1 (hu_bounds k).2
    rw [Finset.prod_mul_distrib, Finset.prod_const, herase_card] at h1
    exact h1
  have hprod_q :
      (2 : ℝ) ^ n * αR ^ (n - 1) * (∏ k : Fin n, (u k) ^ 2) ≤ (∏ k : Fin n, q k) ^ n := by
    have hsplit_u : (u k₀) ^ 2 * (∏ k ∈ (Finset.univ : Finset (Fin n)).erase k₀, (u k) ^ 2) =
        ∏ k : Fin n, (u k) ^ 2 :=
      Finset.mul_prod_erase Finset.univ (fun k => (u k) ^ 2) (Finset.mem_univ k₀)
    have hsplit_q : (q k₀) ^ n * (∏ k ∈ (Finset.univ : Finset (Fin n)).erase k₀, (q k) ^ n) =
        (∏ k : Fin n, q k) ^ n := by
      rw [← Finset.prod_pow]
      exact Finset.mul_prod_erase Finset.univ (fun k => (q k) ^ n) (Finset.mem_univ k₀)
    rw [hu_k₀, one_pow, one_mul] at hsplit_u
    rw [hq_k₀] at hsplit_q
    rw [← hsplit_u, ← hsplit_q]
    calc (2 : ℝ) ^ n * αR ^ (n - 1) * ∏ k ∈ Finset.univ.erase k₀, (u k) ^ 2
        = (2 : ℝ) ^ n * (αR ^ (n - 1) * ∏ k ∈ Finset.univ.erase k₀, (u k) ^ 2) := by ring
      _ ≤ (2 : ℝ) ^ n * ∏ k ∈ Finset.univ.erase k₀, (q k) ^ n :=
          mul_le_mul_of_nonneg_left hprod_erase (by positivity)
  have hprod_v_eq : (M ^ 2) ^ n * (∏ k : Fin n, (u k) ^ 2) = ((∏ k : Fin n, v k : ℕ) : ℝ) ^ 2 := by
    have hu_prod : ∏ k : Fin n, u k = (∏ k : Fin n, (v k : ℝ)) / M ^ n := by
      dsimp only [u]
      simp only [div_eq_mul_inv]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        inv_pow, ← div_eq_mul_inv]
    have h1 : ∏ k : Fin n, (u k) ^ 2 = (∏ k : Fin n, u k) ^ 2 :=
      Finset.prod_pow Finset.univ 2 u
    rw [h1, hu_prod, Nat.cast_prod]
    have hMn : M ^ n ≠ 0 := (pow_pos hM_pos n).ne'
    field_simp [hMn]
    ring
  set KR : ℝ := ((flagKRat n : ℚ) : ℝ)
  have hKR_eq : KR = (kNum : ℝ) / (kDen : ℝ) := by
    dsimp only [KR]; rw [← hK_eq]; push_cast; rfl
  have hαR_eq : αR = (aNum : ℝ) / (aDen : ℝ) := by
    dsimp only [αR]; rw [← hA_eq]; push_cast; rfl
  have hKR_pos : 0 < KR := by rw [hKR_eq]; positivity
  have hq_prod_pos : 0 < ∏ k : Fin n, q k :=
    Finset.prod_pos fun k _ => speedWeight_pos (hu_bounds k).1 (hu_bounds k).2
  have hlhs_le :
      KR ^ n * αR ^ (n - 1) * (((∏ k : Fin n, v k : ℕ) : ℝ) ^ 2) ≤
        (KR * (∏ k : Fin n, q k) * (M ^ 2 * ∑ k : Fin n, (u k) ^ 2 / q k)) ^ n := by
    have hmul1 :
        ((2 : ℝ) ^ n * αR ^ (n - 1) * ∏ k : Fin n, (u k) ^ 2) * ((M ^ 2) ^ n / (2 : ℝ) ^ n) ≤
          (∏ k : Fin n, q k) ^ n * (M ^ 2 * ∑ k : Fin n, (u k) ^ 2 / q k) ^ n :=
      mul_le_mul hprod_q hM_pow (by positivity) (pow_nonneg hq_prod_pos.le n)
    have hcancel :
        ((2 : ℝ) ^ n * αR ^ (n - 1) * ∏ k : Fin n, (u k) ^ 2) * ((M ^ 2) ^ n / (2 : ℝ) ^ n) =
          αR ^ (n - 1) * (((∏ k : Fin n, v k : ℕ) : ℝ) ^ 2) := by
      have h2ne : ((2 : ℝ) ^ n) ≠ 0 := by positivity
      calc ((2 : ℝ) ^ n * αR ^ (n - 1) * ∏ k : Fin n, (u k) ^ 2) * ((M ^ 2) ^ n / (2 : ℝ) ^ n)
          = αR ^ (n - 1) * ((M ^ 2) ^ n * ∏ k : Fin n, (u k) ^ 2) := by field_simp [h2ne]
        _ = αR ^ (n - 1) * (((∏ k : Fin n, v k : ℕ) : ℝ) ^ 2) := by rw [hprod_v_eq]
    rw [hcancel] at hmul1
    calc KR ^ n * αR ^ (n - 1) * (((∏ k : Fin n, v k : ℕ) : ℝ) ^ 2)
        = KR ^ n * (αR ^ (n - 1) * (((∏ k : Fin n, v k : ℕ) : ℝ) ^ 2)) := by ring
      _ ≤ KR ^ n * ((∏ k : Fin n, q k) ^ n * (M ^ 2 * ∑ k : Fin n, (u k) ^ 2 / q k) ^ n) :=
          mul_le_mul_of_nonneg_left hmul1 (by positivity)
      _ = (KR * (∏ k : Fin n, q k) * (M ^ 2 * ∑ k : Fin n, (u k) ^ 2 / q k)) ^ n := by
          rw [← mul_assoc, ← mul_pow, ← mul_pow]
  have hrhs_lt :
      (KR * (∏ k : Fin n, q k) * (M ^ 2 * ∑ k : Fin n, (u k) ^ 2 / q k)) ^ n < 1 := by
    have hbase_nonneg : 0 ≤ KR * (∏ k : Fin n, q k) * (M ^ 2 * ∑ k : Fin n, (u k) ^ 2 / q k) := by
      have hsum_pos : 0 < M ^ 2 * ∑ k : Fin n, (u k) ^ 2 / q k := by nlinarith [pow_pos hM_pos 2]
      positivity
    calc (KR * (∏ k : Fin n, q k) * (M ^ 2 * ∑ k : Fin n, (u k) ^ 2 / q k)) ^ n
        < 1 ^ n := pow_lt_pow_left₀ hcov_ineq hbase_nonneg (by omega)
      _ = 1 := one_pow n
  have hlt_one : KR ^ n * αR ^ (n - 1) * (((∏ k : Fin n, v k : ℕ) : ℝ) ^ 2) < 1 :=
    lt_of_le_of_lt hlhs_le hrhs_lt
  rw [hKR_eq, hαR_eq, div_pow, div_pow] at hlt_one
  have hden_pos : (0 : ℝ) < (kDen : ℝ) ^ n * (aDen : ℝ) ^ (n - 1) := by positivity
  have hcleared :
      (((∏ k : Fin n, v k : ℕ) : ℝ) ^ 2) * ((kNum : ℝ) ^ n * (aNum : ℝ) ^ (n - 1)) <
        (kDen : ℝ) ^ n * (aDen : ℝ) ^ (n - 1) := by
    have hdiv : (((∏ k : Fin n, v k : ℕ) : ℝ) ^ 2 * ((kNum : ℝ) ^ n * (aNum : ℝ) ^ (n - 1))) /
        ((kDen : ℝ) ^ n * (aDen : ℝ) ^ (n - 1)) < 1 := by
      refine lt_of_eq_of_lt ?_ hlt_one
      field_simp [hden_pos.ne']
    exact (div_lt_one hden_pos).mp hdiv
  exact_mod_cast hcleared

/-- **Master Squared-Rational Flag Glue Theorem (`lrc_of_flag_sieve`).**
Automatically supplies `D ∣ ∏ i, v i` from `D = lcm(2..K+1)` (`ForcedDivisors.lean`), requiring
ZERO prime-power `LiftTree` certificates for `K = 4 .. 15`! -/
theorem lrc_of_flag_sieve (K D kNum kDen aNum aDen : ℕ) (P : List ℕ)
    (hK : 3 ≤ K) (hkNum : 0 < kNum) (hkDen : 0 < kDen) (haDen : 0 < aDen)
    (hD_eq : (Finset.Icc 2 (K + 1)).lcm id = D)
    (hK_eq : ((kNum : ℚ) / (kDen : ℚ)) = flagKRat K)
    (hA_eq : ((aNum : ℚ) / (aDen : ℚ)) = alphaShapeRat K)
    (hP_prime : ∀ q ∈ P, q.Prime)
    (hP_ndvd : ∀ q ∈ P, ¬ q ∣ D)
    (hP_nodup : P.Nodup)
    (hnum : kDen ^ K * aDen ^ (K - 1) ≤ (D * P.prod) ^ 2 * (kNum ^ K * aNum ^ (K - 1)))
    (hcov : HypFlagCovolume K)
    (H : HypH K)
    (hq : ∀ v : Fin K → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ P, q ∣ ∏ i, v i) :
    LRC K := by
  apply lrc_of_no_primitive_counterexample K
  intro v hv hprim
  have hprod_pos : 0 < ∏ i : Fin K, v i := Finset.prod_pos fun i _ => hv.1 i
  have hD_dvd : D ∣ ∏ i : Fin K, v i := by
    rw [← hD_eq]
    exact lcm_dvd_prod_of_counterexample hv
  have hP_prod_eq : P.prod = ∏ q ∈ P.toFinset, q := by
    simpa using (List.prod_toFinset id hP_nodup).symm
  have hP_dvd : P.prod ∣ ∏ i : Fin K, v i := by
    rw [hP_prod_eq]
    exact Finset.prod_primes_dvd _
      (fun q hq' => (hP_prime q (List.mem_toFinset.mp hq')).prime)
      (fun q hq' => hq v hv hprim q (List.mem_toFinset.mp hq'))
  have hcop : Nat.Coprime D P.prod := by
    rw [hP_prod_eq]
    refine Finset.prod_induction (fun q => q) (Nat.Coprime D) ?_ ?_ ?_
    · intro a b ha hb; exact Nat.Coprime.mul_right ha hb
    · exact Nat.coprime_one_right D
    · intro q hq'
      have hqP := List.mem_toFinset.mp hq'
      exact ((Nat.Prime.coprime_iff_not_dvd (hP_prime q hqP)).mpr (hP_ndvd q hqP)).symm
  have hDP_le : D * P.prod ≤ ∏ i : Fin K, v i :=
    Nat.le_of_dvd hprod_pos (hcop.mul_dvd_of_dvd_of_dvd hD_dvd hP_dvd)
  have hDP_sq_le : (D * P.prod) ^ 2 ≤ (∏ i : Fin K, v i) ^ 2 :=
    Nat.pow_le_pow_left hDP_le 2
  have hlt := prod_sq_lt_of_hypFlagCovolume hK hkNum hkDen haDen hK_eq hA_eq hcov H hv hprim
  have hge : kDen ^ K * aDen ^ (K - 1) ≤ (∏ i : Fin K, v i) ^ 2 * (kNum ^ K * aNum ^ (K - 1)) :=
    le_trans hnum (Nat.mul_le_mul_right _ hDP_sq_le)
  omega

/-- Bundled Boolean verifier checking all finite arithmetic conditions of `lrc_of_flag_sieve`
except `q.Prime` (checked via `norm_num`). -/
def checkFlagSieveParams (K D kNum kDen aNum aDen : ℕ) (P : List ℕ) : Bool :=
  decide (3 ≤ K) &&
  decide (0 < kNum) && decide (0 < kDen) && decide (0 < aDen) &&
  decide ((Finset.Icc 2 (K + 1)).lcm id = D) &&
  decide (((kNum : ℚ) / (kDen : ℚ)) = flagKRat K) &&
  decide (((aNum : ℚ) / (aDen : ℚ)) = alphaShapeRat K) &&
  P.all (fun q => decide (¬ q ∣ D)) &&
  decide P.Nodup &&
  decide (kDen ^ K * aDen ^ (K - 1) ≤ (D * P.prod) ^ 2 * (kNum ^ K * aNum ^ (K - 1)))

theorem lrc_of_checkFlagSieveParams {K D kNum kDen aNum aDen : ℕ} {P : List ℕ}
    (hchk : checkFlagSieveParams K D kNum kDen aNum aDen P = true)
    (hP_prime : ∀ q ∈ P, q.Prime)
    (hcov : HypFlagCovolume K) (H : HypH K)
    (hq : ∀ v : Fin K → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ P, q ∣ ∏ i, v i) :
    LRC K := by
  unfold checkFlagSieveParams at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hK, hkNum⟩, hkDen⟩, haDen⟩, hD⟩, hKeq⟩, hAeq⟩, hndvd⟩, hnodup⟩, hnum⟩ := hchk
  exact lrc_of_flag_sieve K D kNum kDen aNum aDen P hK hkNum hkDen haDen hD hKeq hAeq
    hP_prime hndvd hnodup hnum hcov H hq

/-! ## §4  Certified Prime Lists & Instantiated Glue Theorems for `K = 4 .. 15` -/

/-- The remaining prime cases in the flag range for 4 moving runners. -/
def P4 : List ℕ := [17, 19, 23, 29]

/-- The remaining prime cases in the flag range for 5 moving runners. -/
def P5 : List ℕ := [29, 31, 37, 41, 43, 47, 53]

/-- The remaining prime cases in the flag range for 6 moving runners. -/
def P6 : List ℕ := [37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

/-- The remaining prime cases in the flag range for 7 moving runners. -/
def P7 : List ℕ := [53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109]

/-- The remaining prime cases in the flag range for 8 moving runners. -/
def P8 : List ℕ :=
  [67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157]

/-- The remaining prime cases in the flag range for 9 moving runners. -/
def P9 : List ℕ :=
  [83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
   181, 191, 193, 197, 199, 211]

/-- The remaining prime cases in the flag range for 10 moving runners. -/
def P10 : List ℕ :=
  [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
   197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269]

/-- The remaining prime cases in the flag range for 11 moving runners. -/
def P11 : List ℕ :=
  [127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
   229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337,
   347, 349]

/-- The remaining prime cases in the flag range for 12 moving runners. -/
def P12 : List ℕ :=
  [149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241,
   251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
   367, 373, 379, 383, 389, 397, 401, 409, 419, 421]

/-- The remaining prime cases in the flag range for 13 moving runners. -/
def P13 : List ℕ :=
  [173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271,
   277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389,
   397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
   509]

/-- The remaining prime cases in the flag range for 14 moving runners. -/
def P14 : List ℕ :=
  [197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
   311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
   431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547,
   557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617]

/-- The remaining prime cases in the flag range for 15 moving runners. -/
def P15 : List ℕ :=
  [227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331,
   337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443,
   449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571,
   577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683,
   691, 701, 709, 719, 727]

theorem P4_prime : ∀ q ∈ P4, Nat.Prime q := by norm_num [P4]
theorem P5_prime : ∀ q ∈ P5, Nat.Prime q := by norm_num [P5]
theorem P6_prime : ∀ q ∈ P6, Nat.Prime q := by norm_num [P6]
theorem P7_prime : ∀ q ∈ P7, Nat.Prime q := by norm_num [P7]
theorem P8_prime : ∀ q ∈ P8, Nat.Prime q := by norm_num [P8]
theorem P9_prime : ∀ q ∈ P9, Nat.Prime q := by norm_num [P9]
theorem P10_prime : ∀ q ∈ P10, Nat.Prime q := by norm_num [P10]
theorem P11_prime : ∀ q ∈ P11, Nat.Prime q := by norm_num [P11]
theorem P12_prime : ∀ q ∈ P12, Nat.Prime q := by norm_num [P12]
theorem P13_prime : ∀ q ∈ P13, Nat.Prime q := by norm_num [P13]
theorem P14_prime : ∀ q ∈ P14, Nat.Prime q := by norm_num [P14]
theorem P15_prime : ∀ q ∈ P15, Nat.Prime q := by norm_num [P15]

theorem params4_ok : checkFlagSieveParams 4 60 143 810000 2401 256 P4 = true := by
  decide +kernel

theorem params5_ok : checkFlagSieveParams 5 60 7 2430000 16807 1024 P5 = true := by
  decide +kernel

theorem params6_ok : checkFlagSieveParams 6 420 8993 308758035600 117649 4096 P6 = true := by
  decide +kernel

theorem params7_ok : checkFlagSieveParams 7 840 1 5143824000 823543 16384 P7 = true := by
  decide +kernel

theorem params8_ok :
    checkFlagSieveParams 8 2520 19283407 21431729527810560000 5764801 65536 P8 = true := by
  decide +kernel

theorem params9_ok :
    checkFlagSieveParams 9 2520 2482597 826841416968000000000 40353607 262144 P9 = true := by
  decide +kernel

theorem params10_ok :
    checkFlagSieveParams 10 27720 31983096361649 4289227381918300405953600000000
      282475249 1048576 P10 = true := by
  decide +kernel

theorem params11_ok :
    checkFlagSieveParams 11 27720 289 20428512501085573500000
      285311670611 688747536 P11 = true := by
  decide +kernel

theorem params12_ok :
    checkFlagSieveParams 12 360360 1476748201913 70457736818858675876241619968000000
      4897760256 9765625 P12 = true := by
  decide +kernel

theorem params13_ok :
    checkFlagSieveParams 13 360360 89348172069691 3616460531462492894939937597619200000000
      2725875959330277 4564986729776 P13 = true := by
  decide +kernel

theorem params14_ok :
    checkFlagSieveParams 14 360360 2289670297 97243124257250844122250000000000000000
      678223072849 967458816 P14 = true := by
  decide +kernel

theorem params15_ok :
    checkFlagSieveParams 15 720720 233570089 12695029890685690413859209216000000000000
      3941045013427734375 4846001705476048 P15 = true := by
  decide +kernel

theorem lrc4_of_sieve (hcov : HypFlagCovolume 4) (H : HypH 4)
    (hq : ∀ v : Fin 4 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ P4, q ∣ ∏ i, v i) :
    LRC 4 := lrc_of_checkFlagSieveParams params4_ok P4_prime hcov H hq

theorem lrc5_of_sieve (hcov : HypFlagCovolume 5) (H : HypH 5)
    (hq : ∀ v : Fin 5 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ P5, q ∣ ∏ i, v i) :
    LRC 5 := lrc_of_checkFlagSieveParams params5_ok P5_prime hcov H hq

theorem lrc6_of_sieve (hcov : HypFlagCovolume 6) (H : HypH 6)
    (hq : ∀ v : Fin 6 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ P6, q ∣ ∏ i, v i) :
    LRC 6 := lrc_of_checkFlagSieveParams params6_ok P6_prime hcov H hq

theorem lrc7_of_sieve (hcov : HypFlagCovolume 7) (H : HypH 7)
    (hq : ∀ v : Fin 7 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ P7, q ∣ ∏ i, v i) :
    LRC 7 := lrc_of_checkFlagSieveParams params7_ok P7_prime hcov H hq

theorem lrc8_of_sieve (hcov : HypFlagCovolume 8) (H : HypH 8)
    (hq : ∀ v : Fin 8 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ P8, q ∣ ∏ i, v i) :
    LRC 8 := lrc_of_checkFlagSieveParams params8_ok P8_prime hcov H hq

theorem lrc9_of_sieve (hcov : HypFlagCovolume 9) (H : HypH 9)
    (hq : ∀ v : Fin 9 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ P9, q ∣ ∏ i, v i) :
    LRC 9 := lrc_of_checkFlagSieveParams params9_ok P9_prime hcov H hq

theorem lrc10_of_sieve (hcov : HypFlagCovolume 10) (H : HypH 10)
    (hq : ∀ v : Fin 10 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ P10, q ∣ ∏ i, v i) :
    LRC 10 := lrc_of_checkFlagSieveParams params10_ok P10_prime hcov H hq

theorem lrc11_of_sieve (hcov : HypFlagCovolume 11) (H : HypH 11)
    (hq : ∀ v : Fin 11 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ P11, q ∣ ∏ i, v i) :
    LRC 11 := lrc_of_checkFlagSieveParams params11_ok P11_prime hcov H hq

theorem lrc12_of_sieve (hcov : HypFlagCovolume 12) (H : HypH 12)
    (hq : ∀ v : Fin 12 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ P12, q ∣ ∏ i, v i) :
    LRC 12 := lrc_of_checkFlagSieveParams params12_ok P12_prime hcov H hq

theorem lrc13_of_sieve (hcov : HypFlagCovolume 13) (H : HypH 13)
    (hq : ∀ v : Fin 13 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ P13, q ∣ ∏ i, v i) :
    LRC 13 := lrc_of_checkFlagSieveParams params13_ok P13_prime hcov H hq

theorem lrc14_of_sieve (hcov : HypFlagCovolume 14) (H : HypH 14)
    (hq : ∀ v : Fin 14 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ P14, q ∣ ∏ i, v i) :
    LRC 14 := lrc_of_checkFlagSieveParams params14_ok P14_prime hcov H hq

theorem lrc15_of_sieve (hcov : HypFlagCovolume 15) (H : HypH 15)
    (hq : ∀ v : Fin 15 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ P15, q ∣ ∏ i, v i) :
    LRC 15 := lrc_of_checkFlagSieveParams params15_ok P15_prime hcov H hq

end LonelyRunner
