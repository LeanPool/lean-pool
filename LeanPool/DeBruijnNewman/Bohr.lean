/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/
module

public import LeanPool.DeBruijnNewman.Ft

/-!
# Bohr shifts (milestone B6)

For every `T` there is `τ ≥ T` with `|F_κ(s + iτ) − F_κ(s)| ≤ ε` uniformly in `Re s ≥ a`.
Proof: the tail of the series is small, and the numbers `τ log(n+1)/(2π)` (`n < N`) are
simultaneously approximated by integers, by the pigeonhole principle.
-/

@[expose] public section

open Complex Set Filter Topology Metric

noncomputable section

namespace DBN

/-- Two nonnegative reals with the same `⌊·⌋₊` are less than `1` apart. -/
lemma abs_sub_lt_one_of_floor_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ⌊x⌋₊ = ⌊y⌋₊) : |x - y| < 1 := by
  have h1 := Nat.floor_le hx
  have h2 := Nat.lt_floor_add_one x
  have h3 := Nat.floor_le hy
  have h4 := Nat.lt_floor_add_one y
  rw [h] at h1 h2
  rw [abs_lt]
  constructor <;> linarith

/-- **Simultaneous approximation.** Given `θ₀, …, θ_{N−1}`, `M ≥ 1`, and `L > 0`, there is a
positive integer multiple `τ = q L` such that each `τ θ_n` is within `1/M` of an integer. -/
lemma exists_simultaneous_approx (N M : ℕ) (hM : 0 < M) (θ : ℕ → ℝ) {L : ℝ} (_hL : 0 < L) :
    ∃ q : ℕ, 0 < q ∧ ∀ n < N, ∃ m : ℤ, |(q : ℝ) * L * θ n - m| < 1 / M := by
  -- the box of each multiple
  have hbox : ∀ (k : ℕ) (n : ℕ), ⌊(M : ℝ) * Int.fract ((k : ℝ) * L * θ n)⌋₊ < M := by
    intro k n
    have h0 := Int.fract_nonneg ((k : ℝ) * L * θ n)
    have h1 := Int.fract_lt_one ((k : ℝ) * L * θ n)
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    rw [Nat.floor_lt (by positivity)]
    nlinarith
  let f : Fin (M ^ N + 1) → (Fin N → Fin M) := fun k n ↦
    ⟨⌊(M : ℝ) * Int.fract (((k : ℕ) : ℝ) * L * θ n)⌋₊, hbox k n⟩
  have hcard : Fintype.card (Fin N → Fin M) < Fintype.card (Fin (M ^ N + 1)) := by
    simp
  obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  -- General case: `a < b` in the same box.
  have key : ∀ a b : ℕ, a < b → (∀ n < N, ⌊(M : ℝ) * Int.fract ((a : ℝ) * L * θ n)⌋₊ =
      ⌊(M : ℝ) * Int.fract ((b : ℝ) * L * θ n)⌋₊) →
      ∃ q : ℕ, 0 < q ∧ ∀ n < N, ∃ m : ℤ, |(q : ℝ) * L * θ n - m| < 1 / M := by
    intro a b hab hsame
    refine ⟨b - a, Nat.sub_pos_of_lt hab, fun n hn ↦ ?_⟩
    refine ⟨⌊(b : ℝ) * L * θ n⌋ - ⌊(a : ℝ) * L * θ n⌋, ?_⟩
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    have hlt := abs_sub_lt_one_of_floor_eq
      (mul_nonneg hMpos.le (Int.fract_nonneg _)) (mul_nonneg hMpos.le (Int.fract_nonneg _))
      (hsame n hn)
    have e : ((b - a : ℕ) : ℝ) * L * θ n - ((⌊(b : ℝ) * L * θ n⌋ - ⌊(a : ℝ) * L * θ n⌋ : ℤ) : ℝ) =
        -(Int.fract ((a : ℝ) * L * θ n) - Int.fract ((b : ℝ) * L * θ n)) := by
      rw [Nat.cast_sub hab.le]
      push_cast
      rw [Int.fract, Int.fract]
      ring
    rw [e, abs_neg]
    rw [← mul_sub, abs_mul, abs_of_pos hMpos] at hlt
    rw [lt_div_iff₀ hMpos]
    linarith
  have hfeq : ∀ n < N, ⌊(M : ℝ) * Int.fract (((k₁ : ℕ) : ℝ) * L * θ n)⌋₊ =
      ⌊(M : ℝ) * Int.fract (((k₂ : ℕ) : ℝ) * L * θ n)⌋₊ := by
    intro n hn
    have := congrArg (fun g ↦ (g ⟨n, hn⟩ : ℕ)) heq
    simpa [f] using this
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
  · exact key _ _ h hfeq
  · exact key _ _ h (fun n hn ↦ (hfeq n hn).symm)

/-- `|(n+1)^{−iτ} − 1| ≤ 2π |τ log(n+1)/(2π) − m|` for every integer `m`. -/
lemma norm_cpow_neg_I_sub_one_le (n : ℕ) (τ : ℝ) (m : ℤ) :
    ‖((n : ℂ) + 1) ^ (-(I * τ)) - 1‖ ≤
      2 * Real.pi * |τ * (Real.log ((n : ℝ) + 1) / (2 * Real.pi)) - m| := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by linarith [one_le_succ n]
  have hpi := Real.pi_pos
  set δ := τ * (Real.log ((n : ℝ) + 1) / (2 * Real.pi)) - m with hδ
  have hbase : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  have h1 : ((n : ℂ) + 1) ^ (-(I * τ)) = cexp (I * ((-(2 * Real.pi * δ) : ℝ) : ℂ)) := by
    rw [hbase, cpow_def_of_ne_zero (by exact_mod_cast hpos.ne'), ← ofReal_log hpos.le]
    have e : ((Real.log ((n : ℝ) + 1) : ℝ) : ℂ) * -(I * τ) =
        I * ((-(2 * Real.pi * δ) : ℝ) : ℂ) + (-(m : ℂ)) * (2 * Real.pi * I) := by
      rw [hδ]
      push_cast
      field_simp
      ring
    rw [e, Complex.exp_add]
    have : cexp (-(m : ℂ) * (2 * Real.pi * I)) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I (-m)
      push_cast at this
      exact this
    rw [this, mul_one]
  rw [h1]
  calc ‖cexp (I * ((-(2 * Real.pi * δ) : ℝ) : ℂ)) - 1‖ ≤ ‖(-(2 * Real.pi * δ) : ℝ)‖ :=
        Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = 2 * Real.pi * |δ| := by
        rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (by positivity)]

/-- **B6** (Bohr). -/
theorem bohr_shift' {κ : ℝ} (hκ : 0 < κ) (a : ℝ) {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    ∃ τ : ℝ, T ≤ τ ∧ ∀ s : ℂ, a ≤ s.re → ‖Ft κ (s + I * τ) - Ft κ s‖ ≤ ε := by
  set u : ℕ → ℝ := fun n ↦ cF κ n * ((n : ℝ) + 1) ^ (-a) with hu
  have hus : Summable u := summable_cF_mul_rpow hκ (-a)
  have hu0 : ∀ n, 0 ≤ u n := fun n ↦
    mul_nonneg (cF_pos κ n).le (Real.rpow_nonneg (by linarith [one_le_succ n]) _)
  -- The tail.
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∑' k, u (k + N) ≤ ε / 4 := by
    have := (tendsto_sum_nat_add u).eventually (ge_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))
    exact this.exists
  -- Accuracy of the phases.
  set S := ∑' n, u n with hS
  have hS0 : 0 ≤ S := tsum_nonneg hu0
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 4 * Real.pi * (S + 1) / ε < M := exists_nat_gt _
  have hMpos : 0 < M := by
    have : (0 : ℝ) < 4 * Real.pi * (S + 1) / ε := by have := Real.pi_pos; positivity
    exact_mod_cast this.trans hM
  set L := max T 1 with hL
  have hLpos : 0 < L := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨q, hq, happ⟩ := exists_simultaneous_approx N M hMpos
    (fun n ↦ Real.log ((n : ℝ) + 1) / (2 * Real.pi)) hLpos
  refine ⟨q * L, ?_, fun s hs ↦ ?_⟩
  · have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hTL : T ≤ L := le_max_left _ _
    nlinarith
  -- Termwise estimate.
  set τ := (q : ℝ) * L with hτ
  have hdiff : ∀ n, fT κ n (s + I * τ) - fT κ n s =
      fT κ n s * (((n : ℂ) + 1) ^ (-(I * τ)) - 1) := by
    intro n
    have h0 : ((n : ℂ) + 1) ≠ 0 := by
      have : (0 : ℝ) < (n : ℝ) + 1 := by linarith [one_le_succ n]
      exact_mod_cast this.ne'
    simp only [fT]
    rw [neg_add, cpow_add _ _ h0]
    ring
  have hterm : ∀ n, ‖fT κ n (s + I * τ) - fT κ n s‖ ≤
      u n * (if n < N then 2 * Real.pi / M else 2) := by
    intro n
    rw [hdiff, norm_mul]
    have h1 : ‖fT κ n s‖ ≤ u n := norm_fT_le n hs
    split_ifs with hn
    · obtain ⟨m, hm⟩ := happ n hn
      have h2 := norm_cpow_neg_I_sub_one_le n τ m
      have hm' : |τ * (Real.log ((n : ℝ) + 1) / (2 * Real.pi)) - m| < 1 / M := hm
      have h3 : ‖((n : ℂ) + 1) ^ (-(I * τ)) - 1‖ ≤ 2 * Real.pi / M := by
        calc ‖((n : ℂ) + 1) ^ (-(I * τ)) - 1‖
            ≤ 2 * Real.pi * |τ * (Real.log ((n : ℝ) + 1) / (2 * Real.pi)) - m| := h2
          _ ≤ 2 * Real.pi * (1 / M) := by
              gcongr
          _ = 2 * Real.pi / M := by ring
      exact mul_le_mul h1 h3 (norm_nonneg _) (hu0 n)
    · have h3 : ‖((n : ℂ) + 1) ^ (-(I * τ)) - 1‖ ≤ 2 := by
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by linarith [one_le_succ n]
        have hnorm : ‖((n : ℂ) + 1) ^ (-(I * τ))‖ = 1 := by
          have h : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
          rw [h, norm_natCast_cpow_of_pos (Nat.succ_pos n)]
          simp
        calc ‖((n : ℂ) + 1) ^ (-(I * τ)) - 1‖ ≤ ‖((n : ℂ) + 1) ^ (-(I * τ))‖ + ‖(1 : ℂ)‖ :=
              norm_sub_le _ _
          _ = 2 := by rw [hnorm, norm_one]; norm_num
      exact mul_le_mul h1 h3 (norm_nonneg _) (hu0 n)
  -- The sum.
  set v : ℕ → ℝ := fun n ↦ u n * (if n < N then 2 * Real.pi / M else 2) with hv
  have hvs : Summable v := by
    refine (hus.mul_right (2 * Real.pi / M + 2)).of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    · have : 0 ≤ (if n < N then 2 * Real.pi / M else 2) := by
        split_ifs <;> positivity
      exact mul_nonneg (hu0 n) this
    · have : (if n < N then 2 * Real.pi / M else 2) ≤ 2 * Real.pi / M + 2 := by
        have : 0 ≤ 2 * Real.pi / (M : ℝ) := by positivity
        split_ifs <;> linarith
      exact mul_le_mul_of_nonneg_left this (hu0 n)
  have hsum1 : Ft κ (s + I * τ) - Ft κ s = ∑' n, (fT κ n (s + I * τ) - fT κ n s) := by
    rw [Ft_eq_tsum, Ft_eq_tsum, ← (summable_fT hκ _).tsum_sub (summable_fT hκ _)]
  rw [hsum1]
  have hnorms : Summable (fun n ↦ ‖fT κ n (s + I * τ) - fT κ n s‖) :=
    Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) hterm hvs
  calc ‖∑' n, (fT κ n (s + I * τ) - fT κ n s)‖
      ≤ ∑' n, ‖fT κ n (s + I * τ) - fT κ n s‖ := norm_tsum_le_tsum_norm hnorms
    _ ≤ ∑' n, v n := hnorms.tsum_le_tsum hterm hvs
    _ = ∑ i ∈ Finset.range N, v i + ∑' k, v (k + N) := (hvs.sum_add_tsum_nat_add N).symm
    _ ≤ (2 * Real.pi / M) * S + 2 * (ε / 4) := by
        gcongr
        · calc ∑ i ∈ Finset.range N, v i = ∑ i ∈ Finset.range N, (2 * Real.pi / M) * u i := by
                refine Finset.sum_congr rfl (fun i hi ↦ ?_)
                simp only [hv, Finset.mem_range.mp hi, ite_true]
                ring
            _ = (2 * Real.pi / M) * ∑ i ∈ Finset.range N, u i := by rw [Finset.mul_sum]
            _ ≤ (2 * Real.pi / M) * S := by
                gcongr
                exact hus.sum_le_tsum _ (fun i _ ↦ hu0 i)
        · calc ∑' k, v (k + N) = ∑' k, 2 * u (k + N) := by
                congr! 1
                funext k
                simp only [hv, show ¬ (k + N < N) by omega, ite_false]
                ring
            _ = 2 * ∑' k, u (k + N) := tsum_mul_left
            _ ≤ 2 * (ε / 4) := by gcongr
    _ ≤ ε := by
        have hMr : 4 * Real.pi * (S + 1) / ε < (M : ℝ) := hM
        have hMp : (0 : ℝ) < M := by exact_mod_cast hMpos
        have h1 : 2 * Real.pi / M * S ≤ ε / 2 := by
          rw [div_lt_iff₀ hε] at hMr
          rw [div_mul_eq_mul_div, div_le_iff₀ hMp]
          nlinarith [Real.pi_pos]
        linarith

end DBN
