/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.ADSDEq35Fraction
public import LeanPool.FiniteStateNormality.Agafonov.ADSDFixedBlockGale
public import LeanPool.FiniteStateNormality.Agafonov.ADSDNonposGamma
public import LeanPool.FiniteStateNormality.Agafonov.BlockEntropy
public import LeanPool.FiniteStateNormality.Agafonov.BlockDivergence
public import LeanPool.FiniteStateNormality.Agafonov.LowerDivergenceScoreCover
public import LeanPool.FiniteStateNormality.Agafonov.OrdinaryDimensionBound
public import LeanPool.FiniteStateNormality.Agafonov.DimensionBaseline
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Positive-parameter case of the entropy-dimension theorem

The positive-parameter argument selects a block length at which normalized
lower block divergence exceeds the prescribed fraction of global lower
divergence. The corrected fraction comparison then supplies one rational
block gambler which succeeds above the final quotient. Together with the
nonpositive-parameter case this proves the repaired entropy-dimension
theorem V.2 of Huang–Lutz–Mayordomo–Stull.
-/

@[expose] public section



namespace Agafonov

open Filter Topology
open scoped BigOperators ENNReal

private theorem adsd_lowerEntropy_le_lowerBlockEntropy
    {b : ℕ} (S : ℕ → Fin b) (k : ℕ) (hk : 0 < k) :
    lowerEntropy S ≤ lowerBlockEntropy S k := by
  have hbdd : BddBelow (Set.range fun j : ℕ => lowerBlockEntropy S (j + 1)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact adsd_lowerBlockEntropy_nonneg S (j + 1)
  have hci := ciInf_le hbdd (k - 1)
  simpa [lowerEntropy,
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk.ne')] using hci

private theorem adsd_lowerBlockEntropy_le_upperBlockEntropy
    {b : ℕ} (S : ℕ → Fin b) (k : ℕ) :
    lowerBlockEntropy S k ≤ upperBlockEntropy S k := by
  have hlim :
      liminf (fun n : ℕ => (empiricalBlockLaw S k n).entropyBits) atTop ≤
        limsup (fun n : ℕ => (empiricalBlockLaw S k n).entropyBits) atTop :=
    liminf_le_limsup (adsd_entropy_boundedAbove S k)
      (adsd_entropy_boundedBelow S k)
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  simpa [lowerBlockEntropy, upperBlockEntropy] using
    (div_le_div_of_nonneg_right hlim hk)

private theorem adsd_upperBlockEntropy_nonneg
    {b : ℕ} (S : ℕ → Fin b) (k : ℕ) :
    0 ≤ upperBlockEntropy S k :=
  (adsd_lowerBlockEntropy_nonneg S k).trans
    (adsd_lowerBlockEntropy_le_upperBlockEntropy S k)

/-- A normalized lower block divergence is bounded by the global lower
divergence. The global supremum is indexed by positive block lengths.
ADSD-TIT, Theorem V.2. -/
private theorem adsd_lowerBlock_rate_le_global
    {b : ℕ} (hb : 2 ≤ b) (α : LetterDistribution b)
    (hα : α.FullSupport) (S : ℕ → Fin b)
    (k : ℕ) (hk : 0 < k) :
    (lowerBlockDivergence S α k).toReal / (k : ℝ) ≤
      (lowerDivergence S α).toReal := by
  have hbound :=
    (lowerDivergence_le_upperDivergence S α).trans
      (upperDivergence_le_maxLetterInformation hb α hα S)
  have hfinite : lowerDivergence S α ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
  have hquot :
      lowerBlockDivergence S α k / (k : ℕ) ≤ lowerDivergence S α := by
    have hle := le_iSup
      (fun j : ℕ => lowerBlockDivergence S α (j + 1) / (j + 1 : ℕ))
      (k - 1)
    simpa [lowerDivergence,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk.ne')] using hle
  have hquotFinite :
      lowerBlockDivergence S α k / (k : ℕ) ≠ ∞ :=
    ne_top_of_le_ne_top hfinite hquot
  have hreal :=
    (ENNReal.toReal_le_toReal hquotFinite hfinite).mpr hquot
  have hden : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast] at hreal
  simpa [hden] using hreal

/-- A positive fraction of global lower divergence is exceeded by a
normalized lower block divergence at some positive block length.
Huang–Lutz–Mayordomo–Stull, ADSD-TIT, Theorem V.2, PDF p. 9,
lines 1457–1575. -/
theorem ADSD_exists_block_divergence_rate_gt
    {b : ℕ} (hb : 2 ≤ b) (α : LetterDistribution b)
    (hα : α.FullSupport) (S : ℕ → Fin b)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hd : 0 < (lowerDivergence S α).toReal) :
    ∃ k : ℕ, 0 < k ∧
      γ * (lowerDivergence S α).toReal <
        (lowerBlockDivergence S α k).toReal / (k : ℝ) := by
  let D : ℝ := (lowerDivergence S α).toReal
  have hbound :=
    (lowerDivergence_le_upperDivergence S α).trans
      (upperDivergence_le_maxLetterInformation hb α hα S)
  have hfinite : lowerDivergence S α ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
  have hDpos : 0 < D := by
    simpa [D] using hd
  have hgammaD : γ * D < D := by
    dsimp [D]
    nlinarith
  have hsup : ENNReal.ofReal (γ * D) < lowerDivergence S α := by
    rw [← ENNReal.ofReal_toReal hfinite]
    exact (ENNReal.ofReal_lt_ofReal_iff').2
      ⟨hgammaD, hDpos⟩
  have hsup' :
      ENNReal.ofReal (γ * D) <
        ⨆ j : ℕ, lowerBlockDivergence S α (j + 1) / (j + 1 : ℕ) := by
    simpa [lowerDivergence] using hsup
  obtain ⟨j, hj⟩ := lt_iSup_iff.mp hsup'
  let k : ℕ := j + 1
  have hk : 0 < k := by
    dsimp [k]
    omega
  have hquotLe :
      lowerBlockDivergence S α (j + 1) / (j + 1 : ℕ) ≤
        lowerDivergence S α := by
    unfold lowerDivergence
    exact le_iSup
      (fun j : ℕ => lowerBlockDivergence S α (j + 1) / (j + 1 : ℕ)) j
  have hquotFinite :
      lowerBlockDivergence S α k / (k : ℕ) ≠ ∞ :=
    ne_top_of_le_ne_top hfinite (by simpa [k] using hquotLe)
  have hreal :
      (ENNReal.ofReal (γ * D)).toReal <
        (lowerBlockDivergence S α k / (k : ℕ)).toReal :=
    (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hquotFinite).mpr hj
  have hleft : (ENNReal.ofReal (γ * D)).toReal = γ * D :=
    ENNReal.toReal_ofReal (mul_nonneg (le_of_lt hγ0) hDpos.le)
  have hden : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast] at hreal
  rw [hleft] at hreal
  simpa [hden] using ⟨k, hk, hreal⟩

/-- One rational block law supplies a single fixed gambler succeeding at
every exponent above the global quotient and below one. This is the
corrected Eq. (35) comparison in ADSD-TIT, Theorem V.2. -/
theorem ADSD_positiveGamma_fixed_gambler_succeeds_above_quotient
    {b : ℕ} (hb : 2 ≤ b) (α : LetterDistribution b)
    (hα : α.FullSupport) (S : ℕ → Fin b)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (k : ℕ) (hk : 0 < k)
    (hδ : γ * (lowerDivergence S α).toReal <
      (lowerBlockDivergence S α k).toReal / (k : ℝ))
    (hB : 0 < lowerEntropy S +
      γ * (lowerDivergence S α).toReal)
    (hR :
      (upperBlockEntropy S k +
        (1 - γ) * (lowerDivergence S α).toReal) /
        (lowerEntropy S + γ * (lowerDivergence S α).toReal) < 1) :
    ∃ (β : LetterDistribution (Fintype.card (Fin k → Fin b))),
      ∃ hβ : β.FullSupport,
        (∀ a, ∃ q : ℚ, (q : ℝ) = β.prob a) ∧
        (blockLawGambler α hα hk β hβ).RationalWagers ∧
        ∀ s : ℝ,
          (upperBlockEntropy S k +
            (1 - γ) * (lowerDivergence S α).toReal) /
            (lowerEntropy S + γ * (lowerDivergence S α).toReal) < s →
          s < 1 →
          (blockLawGambler α hα hk β hβ).GaleSucceeds s S := by
  let d : ℝ := (lowerDivergence S α).toReal
  let m : ℝ := lowerEntropy S
  let δ : ℝ := (lowerBlockDivergence S α k).toReal / (k : ℝ)
  let hminus : ℝ := lowerBlockEntropy S k
  let hplus : ℝ := upperBlockEntropy S k
  let A : ℝ := hplus + δ - γ * d
  let C : ℝ := δ + hminus
  let N : ℝ := hplus + (1 - γ) * d
  let B : ℝ := m + γ * d
  have hd : 0 ≤ d := by
    dsimp [d]
    exact ENNReal.toReal_nonneg
  have hδglobal : δ ≤ d := by
    dsimp [δ, d]
    exact adsd_lowerBlock_rate_le_global hb α hα S k hk
  have hδstrict : γ * d < δ := by
    dsimp [δ, d]
    exact hδ
  have hdpos : 0 < d := by
    by_contra hnot
    have hdzero : d = 0 := le_antisymm (le_of_not_gt hnot) hd
    rw [hdzero] at hδglobal hδstrict
    linarith
  have hδpos : 0 < δ :=
    lt_trans (mul_pos hγ0 hdpos) hδstrict
  have hminusLower : m ≤ hminus := by
    dsimp [m, hminus]
    exact adsd_lowerEntropy_le_lowerBlockEntropy S k hk
  have hminusUpper : hminus ≤ hplus := by
    dsimp [hminus, hplus]
    exact adsd_lowerBlockEntropy_le_upperBlockEntropy S k
  have hHnonneg : 0 ≤ hplus := by
    dsimp [hplus]
    exact adsd_upperBlockEntropy_nonneg S k
  have hfactor : 0 < 1 - γ := sub_pos.mpr hγ1
  have hApos : 0 < A := by
    dsimp [A]
    linarith
  have hA0 : 0 ≤ A := hApos.le
  have hAB : A ≤ N := by
    dsimp [A, N]
    nlinarith [hδglobal]
  have hBpos : 0 < B := by
    dsimp [B, m, d]
    exact hB
  have hBC : B ≤ C := by
    dsimp [B, C, m, d, δ, hminus]
    nlinarith [hδstrict, hminusLower]
  have hCpos : 0 < C := lt_of_lt_of_le hBpos hBC
  have hCupper : C ≤ hplus + δ := by
    dsimp [C]
    linarith [hminusUpper]
  have hAabove : hplus < A := by
    dsimp [A]
    linarith
  have hNpos : 0 < N := by
    dsimp [N]
    exact add_pos_of_nonneg_of_pos hHnonneg (mul_pos hfactor hdpos)
  have hRpos : 0 < N / B := div_pos hNpos hBpos
  have hRlt : N / B < 1 := by
    dsimp [N, B, m, d, hplus]
    exact hR
  have hfrac :
      A / C ≤ N / B :=
    ADSD_eqThirtyFive_fraction_le A C N B hA0 hAB hBpos hBC
  have hHden : 0 < hplus + δ :=
    add_pos_of_nonneg_of_pos hHnonneg hδpos
  have hHdiv :
      hplus / (hplus + δ) ≤ hplus / C :=
    div_le_div_of_nonneg_left hHnonneg hCpos hCupper
  have hAdiv : hplus / C < A / C :=
    div_lt_div_of_pos_right hAabove hCpos
  have hratio : hplus / (hplus + δ) < N / B :=
    lt_of_le_of_lt hHdiv (lt_of_lt_of_le hAdiv hfrac)
  have hcross := (div_lt_iff₀ hHden).mp hratio
  have hmargin : 0 < (N / B) * δ - (1 - N / B) * hplus := by
    nlinarith [hcross]
  obtain ⟨β, hβ, hrat, hG, hsuccess⟩ :=
    ADSD_fixedBlock_gambler_succeeds_on_interval
      hb α hα S k hk (N / B) hRpos hRlt hmargin
  refine ⟨β, hβ, hrat, hG, ?_⟩
  intro s hs hs1
  exact hsuccess s (le_of_lt (by
    simpa [N, B, m, d, hplus] using hs)) hs1

/-- Every exponent strictly above the corrected global quotient and below
one belongs to the finite-state success-exponent set. The same gambler
works throughout the interval. ADSD-TIT, Theorem V.2. -/
theorem ADSD_positiveGamma_success_exponents_above_quotient
    {b : ℕ} (hb : 2 ≤ b) (α : LetterDistribution b)
    (hα : α.FullSupport) (S : ℕ → Fin b)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (k : ℕ) (hk : 0 < k)
    (hδ : γ * (lowerDivergence S α).toReal <
      (lowerBlockDivergence S α k).toReal / (k : ℝ))
    (hB : 0 < lowerEntropy S +
      γ * (lowerDivergence S α).toReal)
    (hR :
      (upperBlockEntropy S k +
        (1 - γ) * (lowerDivergence S α).toReal) /
        (lowerEntropy S + γ * (lowerDivergence S α).toReal) < 1) :
    ∀ s : ℝ,
      (upperBlockEntropy S k +
        (1 - γ) * (lowerDivergence S α).toReal) /
        (lowerEntropy S + γ * (lowerDivergence S α).toReal) < s →
      s < 1 →
      s ∈ finiteStateSuccessExponents α S := by
  obtain ⟨β, hβ, hrat, hG, hsuccess⟩ :=
    ADSD_positiveGamma_fixed_gambler_succeeds_above_quotient
      hb α hα S γ hγ0 hγ1 k hk hδ hB hR
  intro s hs hs1
  change 0 ≤ s ∧
    ∃ (Q : Type) (_ : Fintype Q) (G : WeightedGambler α Q),
      G.RationalWagers ∧ G.GaleSucceeds s S
  have hH : 0 ≤ upperBlockEntropy S k :=
    adsd_upperBlockEntropy_nonneg S k
  have hd : 0 ≤ (lowerDivergence S α).toReal :=
    ENNReal.toReal_nonneg
  have hnum : 0 ≤ upperBlockEntropy S k +
      (1 - γ) * (lowerDivergence S α).toReal :=
    add_nonneg hH (mul_nonneg (sub_nonneg.mpr hγ1.le) hd)
  have hRnonneg :
      0 ≤
        (upperBlockEntropy S k +
          (1 - γ) * (lowerDivergence S α).toReal) /
        (lowerEntropy S +
          γ * (lowerDivergence S α).toReal) :=
    div_nonneg hnum hB.le
  refine ⟨hRnonneg.trans hs.le, ?_⟩
  refine ⟨BlockPrefixState b k, inferInstance,
    blockLawGambler α hα hk β hβ, hG, ?_⟩
  exact hsuccess s hs hs1

/-- The positive-parameter case of the repaired entropy-dimension theorem.
The block length is chosen from the global lower divergence, and the
fixed-block gambler bounds every exponent above the final quotient.
Huang–Lutz–Mayordomo–Stull, ADSD-TIT, Theorem V.2, PDF p. 9,
lines 1457–1575. -/
theorem ADSD_entropyDimension_of_positive_gamma {b : ℕ}
    (hb : 2 ≤ b) (α : LetterDistribution b)
    (hα : α.FullSupport) (S : ℕ → Fin b)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hB : 0 < lowerEntropy S +
      γ * (lowerDivergence S α).toReal) :
    ∃ k : ℕ, 0 < k ∧
      finiteStateDimension α S ≤
        (upperBlockEntropy S k +
          (1 - γ) * (lowerDivergence S α).toReal) /
        (lowerEntropy S + γ * (lowerDivergence S α).toReal) := by
  by_cases hdzero : lowerDivergence S α = 0
  · have hmpos : 0 < lowerEntropy S := by
      simpa [hdzero] using hB
    have hEntropy :
        lowerEntropy S ≤ upperBlockEntropy S 1 :=
      (adsd_lowerEntropy_le_lowerBlockEntropy S 1 (by norm_num)).trans
        (adsd_lowerBlockEntropy_le_upperBlockEntropy S 1)
    have hratio :
        1 ≤
          (upperBlockEntropy S 1 +
            (1 - γ) * (lowerDivergence S α).toReal) /
          (lowerEntropy S +
            γ * (lowerDivergence S α).toReal) := by
      have hnum :
          lowerEntropy S ≤ upperBlockEntropy S 1 +
            (1 - γ) * (lowerDivergence S α).toReal := by
        simpa [hdzero] using hEntropy
      apply (le_div_iff₀ hB).2
      simpa [hdzero] using hEntropy
    have hdim := finiteStateDimension_le_one hb α hα S
    exact ⟨1, by norm_num, hdim.trans hratio⟩
  · have hdpos : 0 < lowerDivergence S α :=
      pos_iff_ne_zero.mpr hdzero
    have hbound :=
      (lowerDivergence_le_upperDivergence S α).trans
        (upperDivergence_le_maxLetterInformation hb α hα S)
    have hdreal : 0 < (lowerDivergence S α).toReal :=
      ENNReal.toReal_pos_iff.mpr
        ⟨hdpos, lt_top_iff_ne_top.mpr
          (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound)⟩
    obtain ⟨k, hk, hδ⟩ :=
      ADSD_exists_block_divergence_rate_gt hb α hα S γ hγ0 hγ1 hdreal
    let R : ℝ :=
      (upperBlockEntropy S k +
        (1 - γ) * (lowerDivergence S α).toReal) /
      (lowerEntropy S +
        γ * (lowerDivergence S α).toReal)
    by_cases hRlarge : 1 ≤ R
    · have hdim := finiteStateDimension_le_one hb α hα S
      exact ⟨k, hk, hdim.trans hRlarge⟩
    · have hRsmall : R < 1 := lt_of_not_ge hRlarge
      have hsuccess :=
        ADSD_positiveGamma_success_exponents_above_quotient
          hb α hα S γ hγ0 hγ1 k hk hδ hB hRsmall
      have hdim : finiteStateDimension α S ≤ R := by
        by_contra hnot
        have hRdim : R < finiteStateDimension α S := lt_of_not_ge hnot
        obtain ⟨s, hslo, hshi⟩ :=
          exists_between (lt_min hRdim hRsmall)
        have hsDim : s < finiteStateDimension α S :=
          hshi.trans_le (min_le_left _ _)
        have hsOne : s < 1 :=
          hshi.trans_le (min_le_right _ _)
        have hmem := hsuccess s hslo hsOne
        exact (not_lt_of_ge (finiteStateDimension_le_of_mem hmem)) hsDim
      exact ⟨k, hk, hdim⟩

/-- The repaired entropy-dimension theorem for every gamma below one,
assuming its global denominator is positive. The nonpositive and positive
parameter cases are combined without adding a sign hypothesis.
Huang–Lutz–Mayordomo–Stull, ADSD-TIT, Theorem V.2, PDF p. 9,
lines 1457–1575. -/
theorem ADSD_entropyDimension_of_positive_denominator {b : ℕ}
    (hb : 2 ≤ b) (α : LetterDistribution b)
    (hα : α.FullSupport) (S : ℕ → Fin b)
    (γ : ℝ) (hγ : γ < 1)
    (hB : 0 < lowerEntropy S +
      γ * (lowerDivergence S α).toReal) :
    ∃ k : ℕ, 0 < k ∧
      finiteStateDimension α S ≤
        (upperBlockEntropy S k +
          (1 - γ) * (lowerDivergence S α).toReal) /
        (lowerEntropy S + γ * (lowerDivergence S α).toReal) := by
  by_cases hγpos : 0 < γ
  · exact ADSD_entropyDimension_of_positive_gamma
      hb α hα S γ hγpos hγ hB
  · have hγnonpos : γ ≤ 0 := le_of_not_gt hγpos
    exact ADSD_entropyDimension_of_nonpos_gamma
      hb α hα S γ hγnonpos hB


end Agafonov
