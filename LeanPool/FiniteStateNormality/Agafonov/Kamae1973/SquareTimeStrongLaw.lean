/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A square-time strong law from a second-moment estimate

A linear second-moment bound implies almost-sure convergence of the averages
along square times. The proof uses Chebyshev's inequality, the first
Borel–Cantelli lemma, and the density of square times (Kamae (1973),
Section 1, pp. 123–124).
-/

@[expose] public section



namespace Agafonov.Kamae1973

open MeasureTheory Filter
open scoped Topology ENNReal

private def squareTimeBadSet {Ω : Type*}
    (S : ℕ → Ω → ℝ) (m k : ℕ) : Set Ω :=
  {ω | ((((k + 1) * (k + 1) : ℕ) : ℝ) /
      ((m + 1 : ℕ) : ℝ)) ≤ |S ((k + 1) * (k + 1)) ω|}

private theorem squareTimeBadSet_measure_le
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : ℕ → Ω → ℝ)
    (hint : ∀ N, Integrable (fun ω => S N ω ^ 2) μ)
    (C : ℝ) (hC : ∀ N, ∫ ω, S N ω ^ 2 ∂μ ≤ C * (N : ℝ))
    (hC_nonneg : 0 ≤ C) (m k : ℕ) :
    μ (squareTimeBadSet S m k) ≤
      ENNReal.ofReal
        (C * ((m + 1 : ℝ) ^ 2) * (((k + 1 : ℝ) ^ 2)⁻¹)) := by
  classical
  let n : ℕ := (k + 1) * (k + 1)
  let d : ℝ := (n : ℝ) / ((m + 1 : ℕ) : ℝ)
  let D : ℝ := C * ((m + 1 : ℝ) ^ 2)
  have hn : 0 < (n : ℝ) := by
    dsimp [n]
    positivity
  have hmpos : 0 < ((m + 1 : ℕ) : ℝ) := by
    positivity
  have hkpos : 0 < ((k + 1 : ℕ) : ℝ) := by
    positivity
  have hd : 0 < d := div_pos hn hmpos
  have hD : 0 ≤ D := mul_nonneg hC_nonneg (sq_nonneg _)
  let f : Ω → ℝ := fun ω => (d⁻¹) ^ 2 * (S n ω) ^ 2
  have hf : Integrable f μ := by
    exact (hint n).const_mul ((d⁻¹) ^ 2)
  have hf_nonneg : 0 ≤ᵐ[μ] f :=
    Filter.Eventually.of_forall fun ω =>
      mul_nonneg (sq_nonneg (d⁻¹)) (sq_nonneg (S n ω))
  have hpoint : ∀ ω ∈ squareTimeBadSet S m k, 1 ≤ f ω := by
    intro ω hω
    have hthreshold : d ≤ |S n ω| := by
      simpa [squareTimeBadSet, n, d] using hω
    have hsquare : d ^ 2 ≤ (S n ω) ^ 2 := by
      have haux := sq_nonneg (|S n ω| - d)
      nlinarith [sq_abs (S n ω)]
    have hratio : 1 ≤ (S n ω / d) ^ 2 := by
      rw [div_pow]
      apply (le_div_iff₀ (sq_pos_of_pos hd)).2
      simpa using hsquare
    have hfeq : f ω = (S n ω / d) ^ 2 := by
      dsimp [f]
      field_simp [ne_of_gt hd]
    rw [hfeq]
    exact hratio
  have hInt :
      (∫ ω, f ω ∂μ) ≤
        D * (((k + 1 : ℝ) ^ 2)⁻¹) := by
    calc
      (∫ ω, f ω ∂μ) =
          (d⁻¹) ^ 2 * (∫ ω, S n ω ^ 2 ∂μ) := by
            simp only [f, integral_const_mul]
      _ ≤ (d⁻¹) ^ 2 * (C * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (hC n) (sq_nonneg (d⁻¹))
      _ = D * (((k + 1 : ℝ) ^ 2)⁻¹) := by
        dsimp [D, d, n]
        push_cast
        field_simp [ne_of_gt hmpos, ne_of_gt hkpos]
  calc
    μ (squareTimeBadSet S m k) ≤ ENNReal.ofReal (∫ ω, f ω ∂μ) :=
      hf.measure_le_integral hf_nonneg hpoint
    _ ≤ ENNReal.ofReal (D * (((k + 1 : ℝ) ^ 2)⁻¹)) :=
      ENNReal.ofReal_le_ofReal hInt

private theorem squareTimeBadSet_tsum_ne_top
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : ℕ → Ω → ℝ)
    (hint : ∀ N, Integrable (fun ω => S N ω ^ 2) μ)
    (C : ℝ) (hC : ∀ N, ∫ ω, S N ω ^ 2 ∂μ ≤ C * (N : ℝ))
    (hC_nonneg : 0 ≤ C) (m : ℕ) :
    (∑' k, μ (squareTimeBadSet S m k)) ≠ ∞ := by
  let D : ℝ := C * ((m + 1 : ℝ) ^ 2)
  have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
    exact Real.summable_nat_pow_inv.mpr (by norm_num)
  have hshift : Summable (fun k : ℕ => ((k + 1 : ℝ) ^ 2)⁻¹) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).2 hbase
  have hseries :
      Summable (fun k : ℕ => D * ((k + 1 : ℝ) ^ 2)⁻¹) :=
    hshift.mul_left D
  have hseries_finite :
      (∑' k : ℕ, ENNReal.ofReal (D * ((k + 1 : ℝ) ^ 2)⁻¹)) < ∞ :=
    hseries.tsum_ofReal_lt_top
  have hle :
      (∑' k, μ (squareTimeBadSet S m k)) ≤
        ∑' k : ℕ, ENNReal.ofReal (D * ((k + 1 : ℝ) ^ 2)⁻¹) := by
    apply tsum_le_tsum
    intro k
    simpa [D] using
      squareTimeBadSet_measure_le μ S hint C hC hC_nonneg m k
  exact ne_of_lt (hle.trans_lt hseries_finite)

private theorem squareTimeBadSet_eventually_notMem
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : ℕ → Ω → ℝ)
    (hint : ∀ N, Integrable (fun ω => S N ω ^ 2) μ)
    (C : ℝ) (hC : ∀ N, ∫ ω, S N ω ^ 2 ∂μ ≤ C * (N : ℝ))
    (hC_nonneg : 0 ≤ C) (m : ℕ) :
    ∀ᵐ ω ∂μ, ∀ᶠ k : ℕ in atTop, ω ∉ squareTimeBadSet S m k :=
  ae_eventually_notMem
    (squareTimeBadSet_tsum_ne_top μ S hint C hC hC_nonneg m)

private theorem squareTimeBadSet_eventually_ratio
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : ℕ → Ω → ℝ)
    (hint : ∀ N, Integrable (fun ω => S N ω ^ 2) μ)
    (C : ℝ) (hC : ∀ N, ∫ ω, S N ω ^ 2 ∂μ ≤ C * (N : ℝ))
    (hC_nonneg : 0 ≤ C) (m : ℕ) :
    ∀ᵐ ω ∂μ, ∀ᶠ k : ℕ in atTop,
      |S ((k + 1) * (k + 1)) ω /
        (((k + 1) * (k + 1) : ℕ) : ℝ)| <
          (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
  filter_upwards
    [squareTimeBadSet_eventually_notMem μ S hint C hC hC_nonneg m]
    with ω hω
  filter_upwards [hω] with k hk
  let n : ℕ := (k + 1) * (k + 1)
  have hthreshold :
      |S n ω| < (n : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    have hnot : ¬ ((n : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ |S n ω|) := by
      simpa [squareTimeBadSet, n] using hk
    exact lt_of_not_ge hnot
  have hn : 0 < (n : ℝ) := by
    dsimp [n]
    positivity
  have hratio :
      |S n ω| / (n : ℝ) <
        (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    apply (div_lt_iff₀ hn).2
    simpa [div_eq_mul_inv, mul_comm] using hthreshold
  simpa [n, abs_div, abs_of_pos hn] using hratio

private theorem exists_reciprocal_nat_lt
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) < ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt ε⁻¹
  refine ⟨m, ?_⟩
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))).2
  have hm' : ε⁻¹ < ((m + 1 : ℕ) : ℝ) := by
    exact lt_of_lt_of_le hm (by exact_mod_cast (Nat.le_succ m))
  have hmul := mul_lt_mul_of_pos_right hm' hε
  rw [inv_mul_cancel₀ hε.ne'] at hmul
  simpa [mul_comm] using hmul

private theorem tendsto_zero_of_reciprocal_bounds
    (f : ℕ → ℝ)
    (hbound : ∀ m : ℕ, ∀ᶠ k : ℕ in atTop,
      |f k| < (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) :
    Tendsto f atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨m, hm⟩ := exists_reciprocal_nat_lt (neg_pos.mpr ha)
    filter_upwards [hbound m] with k hk
    have hleft := (abs_lt.mp hk).1
    have hstrict : a < -((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
      linarith
    exact hstrict.trans hleft
  · intro b hb
    obtain ⟨m, hm⟩ := exists_reciprocal_nat_lt hb
    filter_upwards [hbound m] with k hk
    exact (abs_lt.mp hk).2.trans hm

/-- A linear second-moment bound gives almost-sure convergence of the
averages along square times. The proof is Chebyshev's inequality followed
by the first Borel–Cantelli lemma (Kamae (1973), Section 1, pp. 123–124). -/
theorem ae_tendsto_div_sq_of_secondMoment_le
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω)
    (S : ℕ → Ω → ℝ)
    (hint : ∀ N, Integrable (fun ω => S N ω ^ 2) μ)
    (C : ℝ) (hC : ∀ N, ∫ ω, S N ω ^ 2 ∂μ ≤ C * (N : ℝ)) :
    ∀ᵐ ω ∂μ,
      Tendsto
        (fun k : ℕ => S (k * k) ω / ((k * k : ℕ) : ℝ))
        atTop (𝓝 0) := by
  have hC_nonneg : 0 ≤ C := by
    have hnonneg : 0 ≤ ∫ ω, S 1 ω ^ 2 ∂μ :=
      integral_nonneg (fun ω => sq_nonneg (S 1 ω))
    have hupper := hC 1
    exact le_trans hnonneg (by simpa using hupper)
  have hgood :
      ∀ᵐ ω ∂μ, ∀ m : ℕ, ∀ᶠ k : ℕ in atTop,
        |S ((k + 1) * (k + 1)) ω /
          (((k + 1) * (k + 1) : ℕ) : ℝ)| <
            (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    rw [ae_all_iff]
    intro m
    exact squareTimeBadSet_eventually_ratio μ S hint C hC hC_nonneg m
  filter_upwards [hgood] with ω hω
  have hshift :
      Tendsto
        (fun k : ℕ =>
          S ((k + 1) * (k + 1)) ω /
            (((k + 1) * (k + 1) : ℕ) : ℝ))
        atTop (𝓝 0) :=
    tendsto_zero_of_reciprocal_bounds
      (fun k : ℕ =>
        S ((k + 1) * (k + 1)) ω /
          (((k + 1) * (k + 1) : ℕ) : ℝ))
      (fun m => hω m)
  exact
    (tendsto_add_atTop_iff_nat
      (f := fun k : ℕ => S (k * k) ω / ((k * k : ℕ) : ℝ)) 1).1 hshift


end Agafonov.Kamae1973
