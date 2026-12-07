/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CappedGapGeometry
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# Linear growth and average selector spans

The eventual linear upper bound on a strictly increasing selector yields a
positive lower bound for selected density and controls the limsup of average
return spans. These are the two growth estimates used in Kamae (1973),
statement (4.9), pp. 142–147.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

noncomputable section

/-- The density of the first `n` selected points at the physical cutoff `τ n`. -/
noncomputable def selectedDensity (τ : ℕ → ℕ) (n : ℕ) : ℝ :=
  (n : ℝ) / (τ n : ℝ)

/-- Selected density lies in the unit interval at every positive selected index.
This is the density estimate used in Kamae (1973), statement (4.9),
pp. 142–147. -/
theorem selectedDensity_mem_Icc (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {n : ℕ} (hn : 0 < n) :
    selectedDensity τ n ∈ Set.Icc (0 : ℝ) 1 := by
  have hnτ : n ≤ τ n := nat_le_tau τ hτ n
  have hτposNat : 0 < τ n := hn.trans_le hnτ
  have hτpos : (0 : ℝ) < (τ n : ℝ) := Nat.cast_pos.mpr hτposNat
  constructor
  · exact div_nonneg (Nat.cast_nonneg n) hτpos.le
  · unfold selectedDensity
    apply (div_le_iff₀ hτpos).2
    simpa using (Nat.cast_le.mpr hnτ : (n : ℝ) ≤ (τ n : ℝ))

/-- Any eventual linear bound can be enlarged to one with a positive constant.
This is the positive-constant normalization used in Kamae (1973), statement
(4.9), pp. 142–147. -/
theorem exists_positive_linear_bound (τ : ℕ → ℕ)
    (hgrowth : HasLinearGrowth τ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n : ℕ in Filter.atTop, (τ n : ℝ) ≤ C * (n : ℝ) := by
  rcases hgrowth with ⟨C, hC⟩
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), ?_⟩
  filter_upwards [hC] with n hn
  exact hn.trans
    (mul_le_mul_of_nonneg_right (le_max_left C 1) (Nat.cast_nonneg n))

/-- An eventual linear upper bound on selector positions gives an eventual
positive lower bound for selected density. This is the density step in Kamae
(1973), statement (4.9), pp. 142–147. -/
theorem selectedDensity_eventually_ge (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {C : ℝ} (hC : 0 < C)
    (hlinear : ∀ᶠ n : ℕ in Filter.atTop, (τ n : ℝ) ≤ C * (n : ℝ)) :
    ∀ᶠ n : ℕ in Filter.atTop, 1 / C ≤ selectedDensity τ n := by
  filter_upwards [hlinear, eventually_ge_atTop 1] with n hnlinear hn
  have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
  have hnτ : n ≤ τ n := nat_le_tau τ hτ n
  have hτposNat : 0 < τ n := hnpos.trans_le hnτ
  have hτpos : (0 : ℝ) < (τ n : ℝ) := Nat.cast_pos.mpr hτposNat
  unfold selectedDensity
  apply (div_le_div_iff₀ hC hτpos).2
  simpa [mul_comm] using hnlinear

/-- The average selector span is eventually bounded by its linear main term plus
a finite boundary correction divided by the cutoff. This is the finite
rearrangement estimate in Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem averageSelectorSpan_eventually_le
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {C : ℝ} (_hC : 0 < C)
    (hlinear : ∀ᶠ n : ℕ in Filter.atTop, (τ n : ℝ) ≤ C * (n : ℝ))
    (m : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (((∑ j ∈ Finset.range N, selectorSpan τ j m : ℕ) : ℝ) / (N : ℝ)) ≤
        (m : ℝ) * C +
          (∑ r ∈ Finset.range m, C * (r : ℝ)) / (N : ℝ) := by
  let K : ℝ := ∑ r ∈ Finset.range m, C * (r : ℝ)
  have hshift :
      ∀ᶠ N : ℕ in atTop,
        ∀ r ∈ Finset.range m,
          (τ (N + r) : ℝ) ≤ C * ((N + r : ℕ) : ℝ) := by
    rcases eventually_atTop.1 hlinear with ⟨N₀, hN₀⟩
    refine eventually_atTop.2 ⟨N₀, ?_⟩
    intro N hN r _hr
    exact hN₀ (N + r) (by omega)
  filter_upwards [hshift, eventually_ge_atTop 1] with N hshiftN hN
  have hNposNat : 0 < N := lt_of_lt_of_le Nat.zero_lt_one hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNposNat
  apply (div_le_iff₀ hNpos).2
  have hsum :
      (((∑ j ∈ Finset.range N, selectorSpan τ j m : ℕ) : ℝ)) ≤
        (m : ℝ) * (C * (N : ℝ)) + K := by
    calc
      (((∑ j ∈ Finset.range N, selectorSpan τ j m : ℕ) : ℝ)) =
          ∑ r ∈ Finset.range m,
            ((τ (N + r) - τ r : ℕ) : ℝ) := by
        rw [sum_selectorSpan τ hτ N m, Nat.cast_sum]
      _ ≤ ∑ r ∈ Finset.range m, C * ((N + r : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro r hr
        have hrle : τ r ≤ τ (N + r) := hτ.monotone (by omega)
        rw [Nat.cast_sub hrle]
        exact (sub_le_self _ (Nat.cast_nonneg _)).trans (hshiftN r hr)
      _ = (m : ℝ) * (C * (N : ℝ)) + K := by
        dsimp [K]
        simp_rw [Nat.cast_add, mul_add]
        rw [Finset.sum_add_distrib]
        simp
  calc
    (((∑ j ∈ Finset.range N, selectorSpan τ j m : ℕ) : ℝ)) ≤
        (m : ℝ) * (C * (N : ℝ)) + K := hsum
    _ =
        ((m : ℝ) * C + K / (N : ℝ)) * (N : ℝ) := by
      rw [add_mul, div_mul_cancel₀ K hNpos.ne', mul_assoc]

/-- Under eventual linear growth, the limsup of the mean length of the next `m`
selector gaps is at most `C m`. This is the average-return estimate in Kamae
(1973), statement (4.9), pp. 142–147. -/
theorem average_selectorSpan_limsup_le (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {C : ℝ} (hC : 0 < C)
    (hlinear : ∀ᶠ n : ℕ in Filter.atTop, (τ n : ℝ) ≤ C * (n : ℝ))
    (m : ℕ) :
    limsup
      (fun N : ℕ =>
        (((∑ j ∈ Finset.range N, selectorSpan τ j m : ℕ) : ℝ) / (N : ℝ)))
      Filter.atTop ≤ C * (m : ℝ) := by
  let f : ℕ → ℝ := fun N =>
    (((∑ j ∈ Finset.range N, selectorSpan τ j m : ℕ) : ℝ) / (N : ℝ))
  let K : ℝ := ∑ r ∈ Finset.range m, C * (r : ℝ)
  have hfg :
      ∀ᶠ N : ℕ in atTop,
        f N ≤ (m : ℝ) * C + K / (N : ℝ) := by
    simpa [f, K] using
      averageSelectorSpan_eventually_le τ hτ hC hlinear m
  have hK0 : 0 ≤ K := by
    dsimp [K]
    exact Finset.sum_nonneg fun r _ =>
      mul_nonneg hC.le (Nat.cast_nonneg r)
  have hfCobounded : Filter.IsCoboundedUnder (· ≤ ·) atTop f := by
    exact Filter.isCoboundedUnder_le_of_le atTop (fun N => by
      dsimp [f]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hboundary :
      ∀ᶠ N : ℕ in atTop,
        (m : ℝ) * C + K / (N : ℝ) ≤ (m : ℝ) * C + K := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    apply add_le_add_right
    have hNpos : (0 : ℝ) < (N : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN)
    apply (div_le_iff₀ hNpos).2
    have hOne : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    simpa using mul_le_mul_of_nonneg_left hOne hK0
  have hfBounded : Filter.IsBoundedUnder (· ≤ ·) atTop f := by
    exact Filter.isBoundedUnder_of_eventually_le <| by
      filter_upwards [hfg, hboundary] with N hfirst hsecond
      exact hfirst.trans hsecond
  have hlim : limsup f atTop ≤ (m : ℝ) * C := by
    refine (Filter.limsup_le_iff' hfCobounded hfBounded).2 ?_
    intro y hy
    have hsmall :
        ∀ᶠ N : ℕ in atTop,
          K / (N : ℝ) < y - (m : ℝ) * C :=
      (tendsto_const_div_atTop_nhds_zero_nat K).eventually
        (Iio_mem_nhds (sub_pos.mpr hy))
    filter_upwards [hfg, hsmall] with N hfirst hsecond
    refine hfirst.trans (le_of_lt ?_)
    have hadd : K / (N : ℝ) + (m : ℝ) * C < y :=
      (lt_sub_iff_add_lt).mp hsecond
    simpa [add_comm] using hadd
  simpa [f, mul_comm] using hlim

end

end Agafonov.Kamae1973
