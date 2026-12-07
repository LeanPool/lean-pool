/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import Mathlib.Analysis.PSeries
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Interpolation from square-time averages

A uniform bound on the terms lets convergence of Cesàro averages along square
times extend to all times. This is the interpolation step in Kamae (1973),
Section 1, pp. 123–124.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter
open scoped Topology

private theorem sqrt_remainder_le (N : ℕ) :
    N - Nat.sqrt N * Nat.sqrt N ≤ 2 * Nat.sqrt N := by
  have hlow : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
  have hupp : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
  have hexp : (Nat.sqrt N + 1) * (Nat.sqrt N + 1) =
      Nat.sqrt N * Nat.sqrt N + 2 * Nat.sqrt N + 1 := by ring
  rw [hexp] at hupp
  generalize Nat.sqrt N * Nat.sqrt N = m at hlow hupp ⊢
  omega

/-- The tail after the largest square below N has length at most twice
the square root. -/
private theorem sqrt_tail_length (N : ℕ) :
    N - Nat.sqrt N * Nat.sqrt N ≤ 2 * Nat.sqrt N :=
  sqrt_remainder_le N

/-- The average up to N is bounded by the average up to the preceding
square plus the contribution of the short remaining interval. Kamae (1973),
Section 1, pp. 123–124. -/
theorem abs_avg_le_sqrtAvg_add
    {u : ℕ → ℝ} {B : ℝ} (hB : ∀ n, |u n| ≤ B)
    (N : ℕ) (hk : 0 < Nat.sqrt N) :
    |(∑ i ∈ Finset.range N, u i) / (N : ℝ)| ≤
      |(∑ i ∈ Finset.range (Nat.sqrt N * Nat.sqrt N), u i) /
        ((Nat.sqrt N * Nat.sqrt N : ℕ) : ℝ)| +
        2 * B / (Nat.sqrt N : ℝ) := by
  let k : ℕ := Nat.sqrt N
  let m : ℕ := k * k
  let d : ℕ := N - m
  have hkpos : 0 < (k : ℝ) := by
    exact_mod_cast (show 0 < k by simpa [k] using hk)
  have hmle : m ≤ N := by
    dsimp [m, k]
    exact Nat.sqrt_le N
  have hmpos : 0 < m := Nat.mul_pos (show 0 < k by simpa [k] using hk)
    (show 0 < k by simpa [k] using hk)
  have hNpos : 0 < N := lt_of_lt_of_le hmpos hmle
  have hmposR : 0 < (m : ℝ) := by exact_mod_cast hmpos
  have hNposR : 0 < (N : ℝ) := by exact_mod_cast hNpos
  have hBnonneg : 0 ≤ B :=
    le_trans (abs_nonneg (u 0)) (hB 0)
  have hdk : d ≤ 2 * k := by
    dsimp [d, m, k]
    exact sqrt_tail_length N
  have hdkR : (d : ℝ) ≤ 2 * (k : ℝ) := by
    exact_mod_cast hdk
  have hmleR : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmle
  have hsplit :
      (∑ i ∈ Finset.range N, u i) =
        (∑ i ∈ Finset.range m, u i) +
          ∑ i ∈ Finset.range d, u (m + i) := by
    have h := Finset.sum_range_add (fun i => u i) m d
    have hmd : m + d = N := Nat.add_sub_of_le hmle
    rw [hmd] at h
    exact h
  have htail :
      |∑ i ∈ Finset.range d, u (m + i)| ≤ (d : ℝ) * B := by
    calc
      |∑ i ∈ Finset.range d, u (m + i)| ≤
          ∑ i ∈ Finset.range d, |u (m + i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range d, B :=
        Finset.sum_le_sum fun i hi => hB (m + i)
      _ = (d : ℝ) * B := by simp
  have htail' :
      |∑ i ∈ Finset.range d, u (m + i)| ≤ 2 * (k : ℝ) * B := by
    calc
      _ ≤ (d : ℝ) * B := htail
      _ ≤ 2 * (k : ℝ) * B :=
        mul_le_mul_of_nonneg_right hdkR hBnonneg
  have hfirstDiv :
      |∑ i ∈ Finset.range m, u i| / (N : ℝ) ≤
        |∑ i ∈ Finset.range m, u i| / (m : ℝ) := by
    apply (div_le_div_iff₀ hNposR hmposR).2
    nlinarith [abs_nonneg (∑ i ∈ Finset.range m, u i)]
  have htailDiv :
      (2 * (k : ℝ) * B) / (N : ℝ) ≤ 2 * B / (k : ℝ) := by
    apply (div_le_div_iff₀ hNposR hkpos).2
    have hprod :
        2 * (k : ℝ) * B * (k : ℝ) ≤ 2 * B * (N : ℝ) := by
      have hkk : (k : ℝ) * k ≤ N := by
        have h' : ((k * k : ℕ) : ℝ) ≤ N := by exact_mod_cast hmle
        simpa [Nat.cast_mul] using h'
      calc
        2 * (k : ℝ) * B * (k : ℝ) = 2 * B * ((k : ℝ) * k) := by ring
        _ ≤ 2 * B * (N : ℝ) :=
          mul_le_mul_of_nonneg_left hkk (by linarith)
    linarith
  rw [hsplit]
  rw [abs_div, abs_of_pos hNposR]
  calc
    |(∑ i ∈ Finset.range m, u i) +
        ∑ i ∈ Finset.range d, u (m + i)| / (N : ℝ)
      ≤ (|∑ i ∈ Finset.range m, u i| +
          |∑ i ∈ Finset.range d, u (m + i)|) / (N : ℝ) :=
        div_le_div_of_nonneg_right (abs_add_le _ _) (le_of_lt hNposR)
    _ = |∑ i ∈ Finset.range m, u i| / (N : ℝ) +
        |∑ i ∈ Finset.range d, u (m + i)| / (N : ℝ) := by
          rw [add_div]
    _ ≤ |∑ i ∈ Finset.range m, u i| / (m : ℝ) +
        (2 * (k : ℝ) * B) / (N : ℝ) :=
      add_le_add hfirstDiv (div_le_div_of_nonneg_right htail' (le_of_lt hNposR))
    _ ≤ |∑ i ∈ Finset.range m, u i| / (m : ℝ) +
        2 * B / (k : ℝ) :=
      add_le_add le_rfl htailDiv
    _ = |(∑ i ∈ Finset.range m, u i) / (m : ℝ)| +
        2 * B / (k : ℝ) := by
          rw [abs_div, abs_of_pos hmposR]
    _ = |(∑ i ∈ Finset.range (Nat.sqrt N * Nat.sqrt N), u i) /
          ((Nat.sqrt N * Nat.sqrt N : ℕ) : ℝ)| +
        2 * B / (Nat.sqrt N : ℝ) := by
          simp [k, m]

/-- If the Cesàro averages converge to zero along square times, then a
uniform bound on the terms implies convergence along all times. Kamae
(1973), Section 1, pp. 123–124. -/
theorem tendsto_avg_of_tendsto_avg_sq
    {u : ℕ → ℝ} {B : ℝ}
    (hB : ∀ n, |u n| ≤ B)
    (hsq : Tendsto
      (fun k : ℕ =>
        (∑ i ∈ Finset.range (k * k), u i) / ((k * k : ℕ) : ℝ))
      atTop (𝓝 0)) :
    Tendsto
      (fun N : ℕ =>
        (∑ i ∈ Finset.range N, u i) / (N : ℝ))
      atTop (𝓝 0) := by
  have hBnonneg : 0 ≤ B :=
    le_trans (abs_nonneg (u 0)) (hB 0)
  have hsqrtNat : Tendsto Nat.sqrt atTop atTop := by
    apply tendsto_atTop.2
    intro K
    filter_upwards [eventually_ge_atTop (K * K)] with N hN
    exact Nat.le_sqrt.2 hN
  have hsquare :
      Tendsto
        (fun N : ℕ =>
          (∑ i ∈ Finset.range (Nat.sqrt N * Nat.sqrt N), u i) /
            ((Nat.sqrt N * Nat.sqrt N : ℕ) : ℝ))
        atTop (𝓝 0) :=
    hsq.comp hsqrtNat
  have hsquareAbs :
      Tendsto
        (fun N : ℕ =>
          |(∑ i ∈ Finset.range (Nat.sqrt N * Nat.sqrt N), u i) /
            ((Nat.sqrt N * Nat.sqrt N : ℕ) : ℝ)|)
        atTop (𝓝 0) := by
    simpa using hsquare.abs
  have herror :
      Tendsto (fun N : ℕ => 2 * B / (Nat.sqrt N : ℝ))
        atTop (𝓝 0) := by
    have hinv :
        Tendsto (fun N : ℕ => ((Nat.sqrt N : ℝ)⁻¹))
          atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp hsqrtNat)
    simpa [div_eq_mul_inv, mul_comm] using hinv.const_mul (2 * B)
  have hrhs :
      Tendsto
        (fun N : ℕ =>
          |(∑ i ∈ Finset.range (Nat.sqrt N * Nat.sqrt N), u i) /
            ((Nat.sqrt N * Nat.sqrt N : ℕ) : ℝ)| +
            2 * B / (Nat.sqrt N : ℝ))
        atTop (𝓝 0) :=
    by simpa using hsquareAbs.add herror
  have hpositive :
      ∀ᶠ N : ℕ in atTop, 0 < Nat.sqrt N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_sqrt'.2 hN)
  have hbound :
      ∀ᶠ N : ℕ in atTop,
        |(∑ i ∈ Finset.range N, u i) / (N : ℝ)| ≤
          |(∑ i ∈ Finset.range (Nat.sqrt N * Nat.sqrt N), u i) /
            ((Nat.sqrt N * Nat.sqrt N : ℕ) : ℝ)| +
            2 * B / (Nat.sqrt N : ℝ) := by
    filter_upwards [hpositive] with N hN
    exact abs_avg_le_sqrtAvg_add hB N hN
  apply (tendsto_zero_iff_norm_tendsto_zero).2
  apply squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _)
    ?_ hrhs
  filter_upwards [hbound] with N hN
  rw [Real.norm_eq_abs]
  exact hN


end Agafonov.Kamae1973
