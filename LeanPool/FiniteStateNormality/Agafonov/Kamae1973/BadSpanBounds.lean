/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CappedGapDecoder
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.LinearGrowthSpans

/-!
# Bounds for bad selector spans

The fraction of selected starts whose next `m` return gaps reach a physical
window of length `R` is bounded by the mean return span divided by `R`.
Combining this finite Markov estimate with the linear-growth bound for average
selector spans gives the limsup estimate used in the proof of Kamae (1973),
statement (4.9), pp. 142–147.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

noncomputable section

/-- The bad-start count times the window length is at most the sum of all
return spans.  This is the finite Markov estimate in Kamae (1973), statement
(4.9), pp. 142–147. -/
theorem badSpanFraction_le_average
    (τ : ℕ → ℕ) {N m R : ℕ}
    (hN : 0 < N) (hR : 0 < R) :
    badSpanFraction τ N m R ≤
      ((((∑ j ∈ Finset.range N, selectorSpan τ j m : ℕ) : ℝ) /
        (N : ℝ)) / (R : ℝ)) := by
  classical
  have hcount :
      R * ((Finset.range N).filter
        (fun j => R ≤ selectorSpan τ j m)).card ≤
        ∑ j ∈ Finset.range N, selectorSpan τ j m := by
    calc
      R * ((Finset.range N).filter
          (fun j => R ≤ selectorSpan τ j m)).card =
          ∑ j ∈ ((Finset.range N).filter
            (fun j => R ≤ selectorSpan τ j m)), R := by
        simp [Nat.mul_comm]
      _ ≤ ∑ j ∈ ((Finset.range N).filter
          (fun j => R ≤ selectorSpan τ j m)),
          selectorSpan τ j m := by
        apply Finset.sum_le_sum
        intro j hj
        exact (Finset.mem_filter.mp hj).2
      _ ≤ ∑ j ∈ Finset.range N, selectorSpan τ j m := by
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset (fun j => R ≤ selectorSpan τ j m)
            (Finset.range N))
          (fun j _ _ => Nat.zero_le (selectorSpan τ j m))
  have hcountReal :
      (R : ℝ) *
          (((Finset.range N).filter
            (fun j => R ≤ selectorSpan τ j m)).card : ℝ) ≤
        ((∑ j ∈ Finset.range N, selectorSpan τ j m : ℕ) : ℝ) := by
    have hcast :
        ((R * ((Finset.range N).filter
          (fun j => R ≤ selectorSpan τ j m)).card : ℕ) : ℝ) ≤
          ((∑ j ∈ Finset.range N, selectorSpan τ j m : ℕ) : ℝ) :=
      Nat.cast_le.mpr hcount
    simpa only [Nat.cast_mul] using hcast
  have hNReal : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hRReal : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  unfold badSpanFraction
  apply (le_div_iff₀ hRReal).2
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hNReal).2
  rw [div_mul_cancel₀ _ hNReal.ne']
  simpa [mul_comm] using hcountReal

/-- Linear growth gives an explicit eventual constant upper bound for mean
return spans.  This supplies the boundedness witness needed by the conditional
lattice limsup API in the proof of Kamae (1973), statement (4.9),
pp. 142–147. -/
private theorem averageSelectorSpan_eventually_le_constant
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {C : ℝ} (hC : 0 < C)
    (hlinear : ∀ᶠ n : ℕ in Filter.atTop,
      (τ n : ℝ) ≤ C * (n : ℝ))
    (m : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (((∑ j ∈ Finset.range N, selectorSpan τ j m : ℕ) : ℝ) /
        (N : ℝ)) ≤
      (m : ℝ) * C +
        ∑ r ∈ Finset.range m, C * (r : ℝ) := by
  let K : ℝ := ∑ r ∈ Finset.range m, C * (r : ℝ)
  have hshift :
      ∀ᶠ N : ℕ in Filter.atTop,
        ∀ r ∈ Finset.range m,
          (τ (N + r) : ℝ) ≤ C * ((N + r : ℕ) : ℝ) := by
    rcases eventually_atTop.1 hlinear with ⟨N₀, hN₀⟩
    refine eventually_atTop.2 ⟨N₀, ?_⟩
    intro N hN r _hr
    exact hN₀ (N + r) (by omega)
  have hKNonneg : 0 ≤ K := by
    dsimp [K]
    exact Finset.sum_nonneg fun r _ =>
      mul_nonneg hC.le (Nat.cast_nonneg r)
  filter_upwards [hshift, eventually_ge_atTop 1] with N hshiftN hN
  change
    (((∑ j ∈ Finset.range N, selectorSpan τ j m : ℕ) : ℝ) /
      (N : ℝ)) ≤ (m : ℝ) * C + K
  have hNposNat : 0 < N := lt_of_lt_of_le Nat.zero_lt_one hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNposNat
  have hsum :
      ((∑ j ∈ Finset.range N, selectorSpan τ j m : ℕ) : ℝ) ≤
        (m : ℝ) * (C * (N : ℝ)) + K := by
    calc
      ((∑ j ∈ Finset.range N, selectorSpan τ j m : ℕ) : ℝ) =
          ∑ r ∈ Finset.range m,
            ((τ (N + r) - τ r : ℕ) : ℝ) := by
        rw [sum_selectorSpan τ hτ N m, Nat.cast_sum]
      _ ≤ ∑ r ∈ Finset.range m, C * ((N + r : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro r hr
        have hrle : τ r ≤ τ (N + r) := hτ.monotone (by omega)
        rw [Nat.cast_sub hrle]
        exact (sub_le_self _ (Nat.cast_nonneg _)).trans
          (hshiftN r hr)
      _ = (m : ℝ) * (C * (N : ℝ)) + K := by
        dsimp [K]
        simp_rw [Nat.cast_add, mul_add]
        rw [Finset.sum_add_distrib]
        simp
  have hOne : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hKScale : K ≤ K * (N : ℝ) := by
    simpa using mul_le_mul_of_nonneg_left hOne hKNonneg
  apply (div_le_iff₀ hNpos).2
  calc
    ((∑ j ∈ Finset.range N, selectorSpan τ j m : ℕ) : ℝ) ≤
        (m : ℝ) * (C * (N : ℝ)) + K := hsum
    _ = ((m : ℝ) * C) * (N : ℝ) + K := by
      rw [← mul_assoc]
    _ ≤ ((m : ℝ) * C) * (N : ℝ) + K * (N : ℝ) :=
      add_le_add_right hKScale _
    _ = ((m : ℝ) * C + K) * (N : ℝ) := by
      rw [add_mul]

/-- The sequence of mean return spans is eventually bounded above under the
linear-growth hypothesis used in Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem averageSelectorSpan_isBounded
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {C : ℝ} (hC : 0 < C)
    (hlinear : ∀ᶠ n : ℕ in Filter.atTop,
      (τ n : ℝ) ≤ C * (n : ℝ))
    (m : ℕ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun N : ℕ =>
        ((∑ j ∈ Finset.range N, selectorSpan τ j m : ℕ) : ℝ) /
          (N : ℝ)) := by
  apply Filter.isBoundedUnder_of_eventually_le
  exact averageSelectorSpan_eventually_le_constant
    τ hτ hC hlinear m

/-- Every bad-span fraction is eventually bounded by one.  This is the bounded
probability-vector fact used by the limsup argument in Kamae (1973), statement
(4.9), pp. 142–147. -/
private theorem badSpanFraction_isBounded
    (τ : ℕ → ℕ) (m R : ℕ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun N : ℕ => badSpanFraction τ N m R) := by
  classical
  apply Filter.isBoundedUnder_of_eventually_le
  show ∀ᶠ N : ℕ in Filter.atTop,
    badSpanFraction τ N m R ≤ (1 : ℝ)
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNposNat : 0 < N := lt_of_lt_of_le Nat.zero_lt_one hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNposNat
  have hcardNat :
      ((Finset.range N).filter
        (fun j => R ≤ selectorSpan τ j m)).card ≤ N := by
    calc
      ((Finset.range N).filter
          (fun j => R ≤ selectorSpan τ j m)).card ≤
          (Finset.range N).card :=
        Finset.card_le_card
          (Finset.filter_subset (fun j => R ≤ selectorSpan τ j m)
            (Finset.range N))
      _ = N := Finset.card_range N
  have hcardReal :
      (((Finset.range N).filter
        (fun j => R ≤ selectorSpan τ j m)).card : ℝ) ≤ (N : ℝ) :=
    Nat.cast_le.mpr hcardNat
  unfold badSpanFraction
  apply (div_le_iff₀ hNpos).2
  simpa using hcardReal

/-- Under eventual linear growth, the limsup bad-span fraction for a physical
window of length `D*m` is at most `C/D`.  This is Markov's inequality followed
by the average-return bound in Kamae (1973), statement (4.9), pp. 142–147. -/
theorem badSpanFraction_limsup_le
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {C : ℝ} (hC : 0 < C)
    (hlinear : ∀ᶠ n : ℕ in Filter.atTop,
      (τ n : ℝ) ≤ C * (n : ℝ))
    {m D : ℕ} (hm : 0 < m) (hD : 0 < D) :
    limsup (fun N => badSpanFraction τ N m (D * m)) Filter.atTop ≤
      C / (D : ℝ) := by
  classical
  let meanSpan : ℕ → ℝ := fun N =>
    ((∑ j ∈ Finset.range N, selectorSpan τ j m : ℕ) : ℝ) /
      (N : ℝ)
  have hmReal : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hDReal : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hDm : 0 < D * m := Nat.mul_pos hD hm
  have hDmReal : (0 : ℝ) < ((D * m : ℕ) : ℝ) :=
    Nat.cast_pos.mpr hDm
  have hmeanCobounded :
      Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop meanSpan := by
    exact Filter.isCoboundedUnder_le_of_le Filter.atTop fun N => by
      dsimp [meanSpan]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hmeanBounded :
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop meanSpan := by
    simpa [meanSpan] using
      averageSelectorSpan_isBounded τ hτ hC hlinear m
  have hmeanLimsup :
      limsup meanSpan Filter.atTop ≤ C * (m : ℝ) := by
    simpa [meanSpan] using
      average_selectorSpan_limsup_le τ hτ hC hlinear m
  have hbadCobounded :
      Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
        (fun N => badSpanFraction τ N m (D * m)) := by
    exact Filter.isCoboundedUnder_le_of_le Filter.atTop fun N => by
      unfold badSpanFraction
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hbadBounded :
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun N => badSpanFraction τ N m (D * m)) :=
    badSpanFraction_isBounded τ m (D * m)
  refine (Filter.limsup_le_iff' hbadCobounded hbadBounded).2 ?_
  intro y hy
  have hscaled : C < y * (D : ℝ) :=
    (div_lt_iff₀ hDReal).1 hy
  have hthreshold :
      C * (m : ℝ) < y * ((D * m : ℕ) : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right hscaled hmReal
    simpa [Nat.cast_mul, mul_assoc] using hmul
  have hmeanEventually :
      ∀ᶠ N : ℕ in Filter.atTop,
        meanSpan N ≤ y * ((D * m : ℕ) : ℝ) :=
    (Filter.limsup_le_iff' hmeanCobounded hmeanBounded).1
      hmeanLimsup (y * ((D * m : ℕ) : ℝ)) hthreshold
  filter_upwards [hmeanEventually, eventually_gt_atTop 0] with N hmean hN
  have hfinite :=
    badSpanFraction_le_average
      (τ := τ) (N := N) (m := m) (R := D * m) hN hDm
  refine hfinite.trans ?_
  apply (div_le_iff₀ hDmReal).2
  simpa [meanSpan] using hmean

end

end Agafonov.Kamae1973
