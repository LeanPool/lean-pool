/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.ADSDAlignedSurprisal
public import LeanPool.FiniteStateNormality.Agafonov.ADSDSameIndexBlockLaw
public import LeanPool.FiniteStateNormality.Agafonov.BlockCapitalScore
public import LeanPool.FiniteStateNormality.Agafonov.RationalLogScore
public import LeanPool.FiniteStateNormality.Agafonov.BlockLawGambler
public import LeanPool.FiniteStateNormality.Agafonov.BlockPrefixState
public import LeanPool.FiniteStateNormality.Agafonov.FiniteStateDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Fixed-block gale for the entropy-dimension theorem

The common-index rational block law determines one finite-state block
gambler. Its normalized logarithmic gale rate is expressed by empirical
block divergence, entropy, and the KL penalty of the selected reference
law. A positive rate on a frequent set of aligned block prefixes gives
ordinary gale success for every exponent in the specified interval.
Huang–Lutz–Mayordomo–Stull, ADSD-TIT, Theorem V.2.
-/

@[expose] public section



namespace Agafonov

open Filter Topology
open scoped BigOperators ENNReal

/-- The normalized logarithm of the fixed-block alpha-s-gale is the
divergence-minus-entropy rate, with the KL penalty for the rational
reference law retained. Huang–Lutz–Mayordomo–Stull, Theorem V.2. -/
theorem ADSD_blockLawGambler_log_galeValue_rate
    {b : ℕ} (α : LetterDistribution b)
    (hα : α.FullSupport) (S : ℕ → Fin b)
    (k : ℕ) (hk : 0 < k)
    (β : LetterDistribution (Fintype.card (Fin k → Fin b)))
    (hβ : β.FullSupport) (s : ℝ) (n : ℕ) :
    Real.log ((blockLawGambler α hα hk β hβ).galeValue s
      (blockPrefixStart hk) (prefixList S ((n + 1) * k))) /
      ((((n + 1) * k : ℕ) : ℝ) * Real.log 2) =
      s * ((blockKL S α k n).toReal / (k : ℝ)) -
        (1 - s) *
          ((empiricalBlockLaw S k n).entropyBits / (k : ℝ)) -
        ((empiricalBlockLaw S k n).klBits β).toReal / (k : ℝ) := by
  rw [blockLawGambler_log_galeValue α hα hk β hβ S s n]
  rw [LetterDistribution.logScore_eq_KL_sub
    (empiricalBlockLaw S k n) β (α.blockLaw k) hβ
    (α.blockLaw_fullSupport hα k)]
  have hsurp := ADSD_empirical_surprisal_identity α hα S k n
  have hW : Real.log (α.wordMass (prefixList S ((n + 1) * k))) =
      -((n + 1 : ℝ) * Real.log 2 *
        ((blockKL S α k n).toReal +
          (empiricalBlockLaw S k n).entropyBits)) := by
    linarith
  rw [hW]
  unfold blockKL
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have hkR : (k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hk)
  have hlog : Real.log 2 ≠ 0 :=
    ne_of_gt (Real.log_pos (by norm_num))
  push_cast
  field_simp [hn, hkR, hlog]
  ring

/-- The upper aligned-block entropy is nonnegative. The common-index
rational-law theorem supplies arbitrarily large empirical indices, and
the entropy of each empirical law is nonnegative. -/
private theorem ADSD_upperBlockEntropy_nonneg
    {b : ℕ} (hb : 2 ≤ b) (α : LetterDistribution b)
    (hα : α.FullSupport) (S : ℕ → Fin b)
    (k : ℕ) (hk : 0 < k) :
    0 ≤ upperBlockEntropy S k := by
  by_contra h
  have hneg : upperBlockEntropy S k < 0 := lt_of_not_ge h
  let ε : ℝ := -upperBlockEntropy S k / 2
  have hε : 0 < ε := by
    dsimp [ε]
    linarith
  obtain ⟨β, _hβ, _hrat, hf⟩ :=
    ADSD_sameIndex_rational_block_law hb α hα S k hk ε hε
  obtain ⟨n, _hn0, _hkl, hent, _hpenalty⟩ := frequently_atTop.mp hf 0
  have hnon :
      0 ≤ (empiricalBlockLaw S k n).entropyBits / (k : ℝ) :=
    div_nonneg (LetterDistribution.entropyBits_nonneg _)
      (by exact_mod_cast hk.le)
  have hupper :
      (empiricalBlockLaw S k n).entropyBits / (k : ℝ) <
        upperBlockEntropy S k + ε := hent
  dsimp [ε] at hupper
  linarith

/-- A single rational full-support block law gives one finite-state
gambler which succeeds at every gale exponent in the interval
[s₀,1). The proof uses one common frequent set of empirical indices,
as required in ADSD-TIT, Theorem V.2. -/
theorem ADSD_fixedBlock_gambler_succeeds_on_interval
    {b : ℕ} (hb : 2 ≤ b) (α : LetterDistribution b)
    (hα : α.FullSupport) (S : ℕ → Fin b)
    (k : ℕ) (hk : 0 < k)
    (s₀ : ℝ) (hs₀ : 0 < s₀) (hs₀1 : s₀ < 1)
    (hmargin :
      0 < s₀ * ((lowerBlockDivergence S α k).toReal / (k : ℝ)) -
        (1 - s₀) * upperBlockEntropy S k) :
    ∃ (β : LetterDistribution (Fintype.card (Fin k → Fin b))),
      ∃ hβ : β.FullSupport,
        (∀ a, ∃ q : ℚ, (q : ℝ) = β.prob a) ∧
        (blockLawGambler α hα hk β hβ).RationalWagers ∧
        ∀ s : ℝ, s₀ ≤ s → s < 1 →
          (blockLawGambler α hα hk β hβ).GaleSucceeds s S := by
  let δ : ℝ := (lowerBlockDivergence S α k).toReal / (k : ℝ)
  let H : ℝ := upperBlockEntropy S k
  let η₀ : ℝ := s₀ * δ - (1 - s₀) * H
  have hδ : 0 ≤ δ := by
    dsimp [δ]
    exact div_nonneg ENNReal.toReal_nonneg (by exact_mod_cast hk.le)
  have hH : 0 ≤ H :=
    ADSD_upperBlockEntropy_nonneg hb α hα S k hk
  have hη₀ : 0 < η₀ := by
    dsimp [η₀, δ, H]
    exact hmargin
  let ε : ℝ := η₀ / 4
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  have h2ε : 2 * ε = η₀ / 2 := by
    dsimp [ε]
    ring
  have hrateBase (s : ℝ) (hs : s₀ ≤ s) :
      η₀ ≤ s * δ - (1 - s) * H := by
    have hcoef : 0 ≤ δ + H := add_nonneg hδ hH
    dsimp [η₀]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) hcoef]
  obtain ⟨β, hβ, hrat, hf⟩ :=
    ADSD_sameIndex_rational_block_law hb α hα S k hk ε hε
  let G := blockLawGambler α hα hk β hβ
  have hGpositive : G.Positive :=
    blockLawGambler_positive α hα hk β hβ
  have hG_rational : G.RationalWagers :=
    blockLawGambler_rational α hα hk β hβ hrat
  refine ⟨β, hβ, hrat, hG_rational, ?_⟩
  intro s hs₀s hs1
  let c : ℝ := η₀ / 2
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hfreq :
      ∃ᶠ n in atTop,
        c < Real.log (G.galeValue s (blockPrefixStart hk)
          (prefixList S ((n + 1) * k))) /
          ((((n + 1) * k : ℕ) : ℝ) * Real.log 2) := by
    apply hf.mono
    intro n hn
    rcases hn with ⟨hkl, hent, hpenalty⟩
    have hKlow :
        δ - ε < (blockKL S α k n).toReal / (k : ℝ) := by
      dsimp [δ]
      linarith [(abs_lt.mp hkl).1]
    have hlogarithmic :
        Real.log (G.galeValue s (blockPrefixStart hk)
          (prefixList S ((n + 1) * k))) /
          ((((n + 1) * k : ℕ) : ℝ) * Real.log 2) =
        s * ((blockKL S α k n).toReal / (k : ℝ)) -
          (1 - s) *
            ((empiricalBlockLaw S k n).entropyBits / (k : ℝ)) -
          ((empiricalBlockLaw S k n).klBits β).toReal / (k : ℝ) := by
      exact ADSD_blockLawGambler_log_galeValue_rate
        α hα S k hk β hβ s n
    have hspos : 0 < s := lt_of_lt_of_le hs₀ hs₀s
    have h1spos : 0 < 1 - s := sub_pos.mpr hs1
    have hKmul :
        s * (δ - ε) <
          s * ((blockKL S α k n).toReal / (k : ℝ)) :=
      mul_lt_mul_of_pos_left hKlow hspos
    have hHmul :
        (1 - s) *
            ((empiricalBlockLaw S k n).entropyBits / (k : ℝ)) <
          (1 - s) * (H + ε) :=
      mul_lt_mul_of_pos_left hent h1spos
    have hpenalty' :
        -ε < -(((empiricalBlockLaw S k n).klBits β).toReal / (k : ℝ)) := by
      linarith
    have hrateStrict :
        η₀ - 2 * ε <
          s * ((blockKL S α k n).toReal / (k : ℝ)) -
            (1 - s) *
              ((empiricalBlockLaw S k n).entropyBits / (k : ℝ)) -
            ((empiricalBlockLaw S k n).klBits β).toReal / (k : ℝ) := by
      have hbase := hrateBase s hs₀s
      nlinarith [hKmul, hHmul, hpenalty']
    rw [hlogarithmic]
    rw [h2ε] at hrateStrict
    dsimp [c]
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdenRate : 0 < c * (k : ℝ) * Real.log 2 :=
    mul_pos (mul_pos hc (by exact_mod_cast hk)) hlog2
  have hGalePositive (n : ℕ) :
      0 < G.galeValue s (blockPrefixStart hk)
        (prefixList S ((n + 1) * k)) := by
    rw [WeightedGambler.galeValue]
    exact mul_pos
      (Real.rpow_pos_of_pos
        (α.wordMass_pos hα (prefixList S ((n + 1) * k))) _)
      (G.capital_pos hGpositive _ _)
  intro M N
  obtain ⟨T, hT⟩ :=
    exists_nat_gt (Real.log (max M 1) / (c * (k : ℝ) * Real.log 2))
  obtain ⟨n, hn, hrate⟩ :=
    frequently_atTop.mp hfreq (max N T)
  refine ⟨(n + 1) * k, ?_, ?_⟩
  · exact (le_trans (le_max_left N T) hn).trans
      ((Nat.le_succ n).trans (Nat.le_mul_of_pos_right (n + 1) hk))
  · have hden :
        0 < ((((n + 1) * k : ℕ) : ℝ) * Real.log 2) := by
      exact mul_pos (by exact_mod_cast Nat.mul_pos (Nat.succ_pos n) hk) hlog2
    have hlogG :
        c * ((((n + 1) * k : ℕ) : ℝ) * Real.log 2) <
          Real.log (G.galeValue s (blockPrefixStart hk)
            (prefixList S ((n + 1) * k))) :=
      (lt_div_iff₀ hden).mp hrate
    have hscale :
        c * ((((n + 1) * k : ℕ) : ℝ) * Real.log 2) =
          (c * (k : ℝ) * Real.log 2) * (n + 1 : ℝ) := by
      push_cast
      ring
    have hnT : (T : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (le_max_right N T) hn)
    have htarget :
        Real.log (max M 1) <
          (c * (k : ℝ) * Real.log 2) * (n + 1 : ℝ) := by
      have hT' :
          Real.log (max M 1) / (c * (k : ℝ) * Real.log 2) <
            (T : ℝ) := hT
      have hT'' := mul_lt_mul_of_pos_right hT' hdenRate
      rw [div_mul_cancel₀ _ (ne_of_gt hdenRate)] at hT''
      nlinarith [hnT, hdenRate]
    have hlogCompare :
        Real.log (max M 1) <
          Real.log (G.galeValue s (blockPrefixStart hk)
            (prefixList S ((n + 1) * k))) := by
      rw [hscale] at hlogG
      exact lt_trans htarget hlogG
    have hmaxpos : 0 < max M 1 :=
      lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hvalue :
        max M 1 <
          G.galeValue s (blockPrefixStart hk)
            (prefixList S ((n + 1) * k)) := by
      have hexp := Real.exp_lt_exp.mpr hlogCompare
      rw [Real.exp_log hmaxpos,
        Real.exp_log (hGalePositive n)] at hexp
      exact hexp
    exact lt_of_le_of_lt (le_max_left M 1) hvalue

/-- Every exponent in the interval [s₀,1) belongs to the finite-state
success-exponent set, witnessed by the same rational block gambler.
Huang–Lutz–Mayordomo–Stull, Theorem V.2. -/
theorem ADSD_fixedBlock_success_exponents_on_interval
    {b : ℕ} (hb : 2 ≤ b) (α : LetterDistribution b)
    (hα : α.FullSupport) (S : ℕ → Fin b)
    (k : ℕ) (hk : 0 < k)
    (s₀ : ℝ) (hs₀ : 0 < s₀) (hs₀1 : s₀ < 1)
    (hmargin :
      0 < s₀ * ((lowerBlockDivergence S α k).toReal / (k : ℝ)) -
        (1 - s₀) * upperBlockEntropy S k) :
    ∀ s : ℝ, s₀ ≤ s → s < 1 →
      s ∈ finiteStateSuccessExponents α S := by
  obtain ⟨β, hβ, _hrat, hsuccess⟩ :=
    ADSD_fixedBlock_gambler_succeeds_on_interval
      hb α hα S k hk s₀ hs₀ hs₀1 hmargin
  let G := blockLawGambler α hα hk β hβ
  intro s hs hs1
  change 0 ≤ s ∧
    ∃ (Q : Type) (_ : Fintype Q) (G' : WeightedGambler α Q),
      G'.RationalWagers ∧ G'.GaleSucceeds s S
  refine ⟨le_of_lt (lt_of_lt_of_le hs₀ hs),
    ⟨BlockPrefixState b k, inferInstance, G, hsuccess.1, hsuccess.2 s hs hs1⟩⟩


end Agafonov
