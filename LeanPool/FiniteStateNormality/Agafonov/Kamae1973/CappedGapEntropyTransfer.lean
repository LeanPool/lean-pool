/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CappedGapFiniteTransfer
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.BadSpanBounds
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.FiniteLimitUtilities
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.TransferSubsequence

/-!
# Entropy transfer from capped selector gaps

The finite capped-gap decoder inequality is passed to synchronized limit
profiles. The bad-span error is controlled by the linear-growth limsup
estimate, and a decreasing family of strict upper bounds removes the final
slack. This is the fixed-block entropy transfer in Kamae (1973), statement
(4.9), pp. 142–147.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology

noncomputable section

/-- An infinite set of natural cutoffs makes the at-top filter restricted to
that set nontrivial. This is the filter nonvacuity used in Kamae (1973),
statement (4.9), pp. 142–147. -/
private theorem restrictedAtTop_neBot
    {S : Set ℕ} (hS : S.Infinite) :
    NeBot (Filter.atTop ⊓ Filter.principal S) := by
  simpa only [Nat.cofinite_eq_atTop] using
    hS.cofinite_inf_principal_neBot

/-- Every finite bad-span fraction is nonnegative. This is the lower
boundedness needed for the limsup characterization in Kamae (1973), statement
(4.9), pp. 142–147. -/
private theorem badSpanFraction_nonnegative
    (τ : ℕ → ℕ) (N m R : ℕ) :
    0 ≤ badSpanFraction τ N m R := by
  unfold badSpanFraction
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Bad-span fractions are eventually at most one. This is the upper
boundedness needed for the limsup characterization in Kamae (1973), statement
(4.9), pp. 142–147. -/
private theorem badSpanFraction_eventually_at_most_one
    (τ : ℕ → ℕ) (m R : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop, badSpanFraction τ N m R ≤ (1 : ℝ) := by
  classical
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
          (Finset.filter_subset
            (fun j => R ≤ selectorSpan τ j m) (Finset.range N))
      _ = N := Finset.card_range N
  have hcardReal :
      (((Finset.range N).filter
        (fun j => R ≤ selectorSpan τ j m)).card : ℝ) ≤ (N : ℝ) :=
    Nat.cast_le.mpr hcardNat
  unfold badSpanFraction
  apply (div_le_iff₀ hNpos).2
  simpa using hcardReal

/-- Replacing the bad-span fraction by any strict upper bound on its limsup
allows the finite decoder inequality to pass to the synchronized profiles.
This is the fixed-error limit passage in Kamae (1973), statement (4.9),
pp. 142–147. -/
private theorem entropy_transfer_above_badSpan_limsup
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {C ρ : ℝ} (hC : 0 < C)
    (hlinear : ∀ᶠ n : ℕ in Filter.atTop,
      (τ n : ℝ) ≤ C * (n : ℝ))
    {L : ℕ} (hL : 0 < L)
    {S : Set ℕ}
    {lamProfile : BlockFamily (Fin (L + 1))}
    {μ : BlockFamily Bool}
    (hlamProfile : IsLimitProfile (cappedGap τ L) S lamProfile)
    (hμ : IsLimitProfile (rangeIndicator τ) (τ '' S) μ)
    (hρ : Filter.Tendsto (selectedDensity τ)
      (Filter.atTop ⊓ Filter.principal S) (𝓝 ρ))
    {m D : ℕ} (hm : 0 < m) (hD : 0 < D)
    {y : ℝ} (hy : C / (D : ℝ) < y) :
    ρ *
        (lamProfile.blockEntropy m -
          y * Real.log ((L ^ m : ℕ) : ℝ)) ≤
      μ.blockEntropy (D * m) := by
  classical
  have hwindow : 0 < D * m := Nat.mul_pos hD hm
  have hLoneNat : 1 ≤ L := hL
  have hLoneReal : (1 : ℝ) ≤ (L : ℝ) :=
    Nat.one_le_cast.mpr hLoneNat
  have hlogLNonnegative : 0 ≤ Real.log (L : ℝ) :=
    Real.log_nonneg hLoneReal
  have hlogPowerNonnegative :
      0 ≤ Real.log ((L ^ m : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_nonneg (Nat.cast_nonneg m) hlogLNonnegative
  have hbadCobounded :
      Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
        (fun N : ℕ => badSpanFraction τ N m (D * m)) := by
    exact Filter.isCoboundedUnder_le_of_le Filter.atTop fun N =>
      badSpanFraction_nonnegative τ N m (D * m)
  have hbadBounded :
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun N : ℕ => badSpanFraction τ N m (D * m)) := by
    apply Filter.isBoundedUnder_of_eventually_le
    exact badSpanFraction_eventually_at_most_one τ m (D * m)
  have hbadLimsup :
      limsup (fun N : ℕ => badSpanFraction τ N m (D * m))
          Filter.atTop ≤
        C / (D : ℝ) := by
    exact badSpanFraction_limsup_le
      (τ := τ) hτ hC hlinear (m := m) (D := D) hm hD
  have hbadAtTop :
      ∀ᶠ N : ℕ in Filter.atTop,
        badSpanFraction τ N m (D * m) ≤ y :=
    (Filter.limsup_le_iff' hbadCobounded hbadBounded).1
      hbadLimsup y hy
  have hbadRestricted :
      ∀ᶠ N : ℕ in Filter.atTop ⊓ Filter.principal S,
        badSpanFraction τ N m (D * m) ≤ y :=
    Filter.Eventually.filter_mono inf_le_left hbadAtTop
  let : NeBot (Filter.atTop ⊓ Filter.principal S) :=
    restrictedAtTop_neBot hlamProfile.1
  have hgapEntropy :
      Filter.Tendsto
        (fun N : ℕ =>
          finiteLawEntropy
            (empiricalLaw (cappedGap τ L) N m))
        (Filter.atTop ⊓ Filter.principal S)
        (𝓝 (lamProfile.blockEntropy m)) := by
    simpa only [BlockFamily.blockEntropy] using
      (finiteLawEntropy_tendsto (h := hlamProfile.2 m))
  have hinputCoordinates :
      ∀ w : Fin (D * m) → Bool,
        Filter.Tendsto
          (fun N : ℕ =>
            empiricalLaw (rangeIndicator τ) (τ N) (D * m) w)
          (Filter.atTop ⊓ Filter.principal S)
          (𝓝 (μ.law (D * m) w)) := by
    exact isLimitProfile_comp_image
      (rangeIndicator τ) τ hτ hμ (D * m)
  have hinputEntropy :
      Filter.Tendsto
        (fun N : ℕ =>
          finiteLawEntropy
            (empiricalLaw (rangeIndicator τ) (τ N) (D * m)))
        (Filter.atTop ⊓ Filter.principal S)
        (𝓝 (μ.blockEntropy (D * m))) := by
    simpa only [BlockFamily.blockEntropy] using
      (finiteLawEntropy_tendsto (h := hinputCoordinates))
  have hleft :
      Filter.Tendsto
        (fun N : ℕ =>
          selectedDensity τ N *
            (finiteLawEntropy
                (empiricalLaw (cappedGap τ L) N m) -
              y * Real.log ((L ^ m : ℕ) : ℝ)))
        (Filter.atTop ⊓ Filter.principal S)
        (𝓝
          (ρ *
            (lamProfile.blockEntropy m -
              y * Real.log ((L ^ m : ℕ) : ℝ)))) := by
    exact hρ.mul (hgapEntropy.sub tendsto_const_nhds)
  have hNPositive :
      ∀ᶠ N : ℕ in Filter.atTop ⊓ Filter.principal S, 0 < N :=
    Filter.Eventually.filter_mono inf_le_left
      (eventually_gt_atTop 0)
  have hfiniteEventually :
      ∀ᶠ N : ℕ in Filter.atTop ⊓ Filter.principal S,
        selectedDensity τ N *
            (finiteLawEntropy
                (empiricalLaw (cappedGap τ L) N m) -
              y * Real.log ((L ^ m : ℕ) : ℝ)) ≤
          finiteLawEntropy
            (empiricalLaw (rangeIndicator τ) (τ N) (D * m)) := by
    filter_upwards [hNPositive, hbadRestricted] with N hN hbad
    have hfinite :=
      finite_cappedGap_entropy_transfer
        (τ := τ) hτ (L := L) hL
        (N := N) (m := m) (R := D * m) hN hwindow
    have hdensityNonnegative : 0 ≤ selectedDensity τ N :=
      (selectedDensity_mem_Icc τ hτ hN).1
    have hpenalty :
        badSpanFraction τ N m (D * m) *
              Real.log ((L ^ m : ℕ) : ℝ) ≤
          y * Real.log ((L ^ m : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hbad hlogPowerNonnegative
    have hinside :
        finiteLawEntropy
              (empiricalLaw (cappedGap τ L) N m) -
            y * Real.log ((L ^ m : ℕ) : ℝ) ≤
          finiteLawEntropy
              (empiricalLaw (cappedGap τ L) N m) -
            badSpanFraction τ N m (D * m) *
              Real.log ((L ^ m : ℕ) : ℝ) :=
      sub_le_sub_left hpenalty _
    exact
      (mul_le_mul_of_nonneg_left hinside hdensityNonnegative).trans
        hfinite
  exact le_of_tendsto_of_tendsto
    hleft hinputEntropy hfiniteEventually

/-- The entropy of every capped-gap limit block transfers to the corresponding
range-indicator block entropy, with the linear-growth bad-span correction.
This is the fixed-`m,D` inequality in Kamae (1973), statement (4.9),
pp. 142–147. -/
theorem cappedGap_entropy_transfer
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {C ρ : ℝ} (hC : 0 < C)
    (hlinear : ∀ᶠ n : ℕ in Filter.atTop, (τ n : ℝ) ≤ C * (n : ℝ))
    {L : ℕ} (hL : 0 < L)
    {S : Set ℕ} {lamProfile : BlockFamily (Fin (L + 1))} {μ : BlockFamily Bool}
    (hlamProfile : IsLimitProfile (cappedGap τ L) S lamProfile)
    (hμ : IsLimitProfile (rangeIndicator τ) (τ '' S) μ)
    (hρ : Filter.Tendsto (selectedDensity τ)
      (Filter.atTop ⊓ Filter.principal S) (𝓝 ρ)) :
    ∀ m D : ℕ, 0 < m → 0 < D →
      ρ *
          (lamProfile.blockEntropy m -
            (C / (D : ℝ)) * (m : ℝ) * Real.log (L : ℝ)) ≤
        μ.blockEntropy (D * m) := by
  classical
  intro m D hm hD
  have happroximants :
      ∀ k : ℕ,
        ρ *
            (lamProfile.blockEntropy m -
              (C / (D : ℝ) + 1 / ((k : ℝ) + 1)) *
                Real.log ((L ^ m : ℕ) : ℝ)) ≤
          μ.blockEntropy (D * m) := by
    intro k
    refine entropy_transfer_above_badSpan_limsup
      (τ := τ) hτ (C := C) (ρ := ρ) hC hlinear
      (L := L) hL (S := S)
      (lamProfile := lamProfile) (μ := μ)
      hlamProfile hμ hρ
      (m := m) (D := D) hm hD
      (y := C / (D : ℝ) + 1 / ((k : ℝ) + 1)) ?_
    have hkDenominator :
        (0 : ℝ) < (k : ℝ) + 1 :=
      add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one
    exact lt_add_of_pos_right _
      (one_div_pos.mpr hkDenominator)
  have hupperTendsto :
      Filter.Tendsto
        (fun k : ℕ =>
          C / (D : ℝ) + 1 / ((k : ℝ) + 1))
        Filter.atTop (𝓝 (C / (D : ℝ))) := by
    have hzero :
        Filter.Tendsto
          (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1))
          Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (tendsto_const_nhds.add hzero)
  have hpenaltyTendsto :
      Filter.Tendsto
        (fun k : ℕ =>
          (C / (D : ℝ) + 1 / ((k : ℝ) + 1)) *
            Real.log ((L ^ m : ℕ) : ℝ))
        Filter.atTop
        (𝓝
          ((C / (D : ℝ)) *
            Real.log ((L ^ m : ℕ) : ℝ))) :=
    hupperTendsto.mul_const
      (Real.log ((L ^ m : ℕ) : ℝ))
  have hbracketTendsto :
      Filter.Tendsto
        (fun k : ℕ =>
          lamProfile.blockEntropy m -
            (C / (D : ℝ) + 1 / ((k : ℝ) + 1)) *
              Real.log ((L ^ m : ℕ) : ℝ))
        Filter.atTop
        (𝓝
          (lamProfile.blockEntropy m -
            (C / (D : ℝ)) *
              Real.log ((L ^ m : ℕ) : ℝ))) :=
    tendsto_const_nhds.sub hpenaltyTendsto
  have hleftTendsto :
      Filter.Tendsto
        (fun k : ℕ =>
          ρ *
            (lamProfile.blockEntropy m -
              (C / (D : ℝ) + 1 / ((k : ℝ) + 1)) *
                Real.log ((L ^ m : ℕ) : ℝ)))
        Filter.atTop
        (𝓝
          (ρ *
            (lamProfile.blockEntropy m -
              (C / (D : ℝ)) *
                Real.log ((L ^ m : ℕ) : ℝ)))) :=
    tendsto_const_nhds.mul hbracketTendsto
  have hlimit :
      ρ *
          (lamProfile.blockEntropy m -
            (C / (D : ℝ)) *
              Real.log ((L ^ m : ℕ) : ℝ)) ≤
        μ.blockEntropy (D * m) :=
    le_of_tendsto' hleftTendsto happroximants
  have hlogPower :
      Real.log ((L ^ m : ℕ) : ℝ) =
        (m : ℝ) * Real.log (L : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  rw [hlogPower] at hlimit
  simpa [mul_assoc] using hlimit

end

end Agafonov.Kamae1973
