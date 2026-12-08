/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.ImageLimitProfiles
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.LinearGrowthSpans
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.RestrictedSubsequences

/-!
# A common transfer subsequence

An infinite capped-gap profile is refined to one common selected-clock
subsequence carrying three compatible limits: the original capped-gap profile,
an ordinary input-clock profile along selector images, and a positive selected
density limit.  This is the synchronized subsequence step in the proof of
Kamae (1973), statement (4.9), pp. 142–147.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology

noncomputable section

/-- An eventual linear-growth constant may be enlarged so that it is at least
one while preserving the eventual bound.  This normalization is used for the
positive-density compact interval in Kamae (1973), statement (4.9),
pp. 142–147. -/
private theorem exists_linear_bound_at_least_one
    (τ : ℕ → ℕ) (hgrowth : HasLinearGrowth τ) :
    ∃ C : ℝ, 0 < C ∧ 1 ≤ C ∧
      ∀ᶠ n : ℕ in Filter.atTop, (τ n : ℝ) ≤ C * (n : ℝ) := by
  obtain ⟨Cbase, hCbase, hlinear⟩ :=
    exists_positive_linear_bound τ hgrowth
  refine ⟨max Cbase 1, ?_, le_max_right Cbase 1, ?_⟩
  · exact lt_of_lt_of_le hCbase (le_max_left Cbase 1)
  · filter_upwards [hlinear] with n hn
    exact hn.trans
      (mul_le_mul_of_nonneg_right (le_max_left Cbase 1)
        (Nat.cast_nonneg n))

/-- On every restricted selected clock, selected density is eventually in the
compact interval from the reciprocal growth bound to one.  This is the bounded
density step in Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem selectedDensity_eventually_mem_Icc
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {C : ℝ} (hC : 0 < C)
    (hlinear : ∀ᶠ n : ℕ in Filter.atTop,
      (τ n : ℝ) ≤ C * (n : ℝ))
    {S : Set ℕ} :
    ∀ᶠ n : ℕ in Filter.atTop ⊓ Filter.principal S,
      selectedDensity τ n ∈ Set.Icc (1 / C) 1 := by
  have hge :
      ∀ᶠ n : ℕ in Filter.atTop ⊓ Filter.principal S,
        1 / C ≤ selectedDensity τ n :=
    Filter.Eventually.filter_mono inf_le_left
      (selectedDensity_eventually_ge τ hτ hC hlinear)
  have hpos :
      ∀ᶠ n : ℕ in Filter.atTop ⊓ Filter.principal S, 0 < n :=
    Filter.Eventually.filter_mono inf_le_left
      (eventually_gt_atTop 0)
  filter_upwards [hge, hpos] with n hnge hnpos
  exact ⟨hnge, (selectedDensity_mem_Icc τ hτ hnpos).2⟩

/-- A limit profile remains the same on an infinite smaller cutoff set.  This is
the restriction step used to synchronize profiles in Kamae (1973), statement
(4.9), pp. 142–147. -/
private theorem limitProfile_restrict_to_infinite_subset
    {C : Type*} [Fintype C] [DecidableEq C]
    {x : ℕ → C} {S T : Set ℕ} {μ : BlockFamily C}
    (hμ : IsLimitProfile x S μ)
    (hsub : T ⊆ S) (hTinf : T.Infinite) :
    IsLimitProfile x T μ := by
  refine ⟨hTinf, ?_⟩
  intro n w
  exact tendsto_on_smaller_infinite_subset (hμ.2 n w) hsub

/-- Every capped-gap limit profile admits a common infinite subsequence carrying
an input range-indicator profile and a selected-density limit bounded below by
the reciprocal linear-growth constant.  This is the common subsequence in
Kamae (1973), statement (4.9), pp. 142–147. -/
theorem exists_transfer_subsequence
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (hgrowth : HasLinearGrowth τ)
    {L : ℕ} {S : Set ℕ} {lamProfile : BlockFamily (Fin (L + 1))}
    (hlamProfile : IsLimitProfile (cappedGap τ L) S lamProfile) :
    ∃ C : ℝ, 0 < C ∧
      (∀ᶠ n : ℕ in Filter.atTop, (τ n : ℝ) ≤ C * (n : ℝ)) ∧
      ∃ S' : Set ℕ, S' ⊆ S ∧ S'.Infinite ∧
        IsLimitProfile (cappedGap τ L) S' lamProfile ∧
        ∃ μ : BlockFamily Bool,
          IsLimitProfile (rangeIndicator τ) (τ '' S') μ ∧
          ∃ ρ : ℝ, 1 / C ≤ ρ ∧ ρ ≤ 1 ∧
            Filter.Tendsto (selectedDensity τ)
              (Filter.atTop ⊓ Filter.principal S') (𝓝 ρ) := by
  obtain ⟨C, hC, hCone, hlinear⟩ :=
    exists_linear_bound_at_least_one τ hgrowth
  refine ⟨C, hC, hlinear, ?_⟩
  obtain ⟨T, hTsub, hTinf, μ, hμ⟩ :=
    exists_image_limitProfile_subset
      (rangeIndicator τ) τ hτ hlamProfile.1
  have hinterval : (1 / C : ℝ) ≤ 1 := by
    apply (div_le_iff₀ hC).2
    simpa using hCone
  have hdensity :
      ∀ᶠ n : ℕ in Filter.atTop ⊓ Filter.principal T,
        selectedDensity τ n ∈ Set.Icc (1 / C) 1 :=
    selectedDensity_eventually_mem_Icc τ hτ hC hlinear
  obtain ⟨Sfinal, hfinalSubT, hfinalInf, ρ, hρmem, hρlim⟩ :=
    exists_tendsto_on_infinite_subset hTinf hinterval hdensity
  have hfinalSubS : Sfinal ⊆ S :=
    fun n hn => hTsub (hfinalSubT hn)
  have hlamProfilefinal :
      IsLimitProfile (cappedGap τ L) Sfinal lamProfile :=
    limitProfile_restrict_to_infinite_subset
      hlamProfile hfinalSubS hfinalInf
  have himageSub : τ '' Sfinal ⊆ τ '' T :=
    Set.image_mono hfinalSubT
  have himageInf : (τ '' Sfinal).Infinite :=
    image_infinite_of_strictMono τ hτ hfinalInf
  have hμfinal :
      IsLimitProfile (rangeIndicator τ) (τ '' Sfinal) μ :=
    limitProfile_restrict_to_infinite_subset
      hμ himageSub himageInf
  exact ⟨Sfinal, hfinalSubS, hfinalInf, hlamProfilefinal,
    μ, hμfinal, ρ, hρmem.1, hρmem.2, hρlim⟩

end

end Agafonov.Kamae1973
