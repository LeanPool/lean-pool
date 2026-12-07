/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.BlockEntropy
public import LeanPool.FiniteStateNormality.Agafonov.BlockDivergence
public import LeanPool.FiniteStateNormality.Agafonov.ADSDRelativeBlockKL
public import LeanPool.FiniteStateNormality.Agafonov.ADSDSupportedDimensionBaseline
public import LeanPool.FiniteStateNormality.Agafonov.ADSDSameIndexBlockLaw
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# ADSD Theorem V.2 for nonpositive gamma

The repaired Theorem V.2 of ADSD-TIT (PDF p. 9) in the case `γ ≤ 0`, with
block length one: the global lower entropy is at most the lower one-block
entropy, which is at most the upper one-block entropy, so for `γ ≤ 0` and a
positive denominator `lowerEntropy S + γ * d` the quotient is at least one;
the finite-state dimension is at most one by the supported baseline gale.
No block gambler is needed in this case.
-/

@[expose] public section



namespace Agafonov

open Filter Topology
open scoped ENNReal

/-- The empirical block entropies of a stream are bounded above. -/
theorem adsd_entropy_boundedAbove
    {b : ℕ} (S : ℕ → Fin b) (k : ℕ) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ => (empiricalBlockLaw S k n).entropyBits) :=
  isBoundedUnder_of
    ⟨(Fintype.card (Fin k → Fin b) : ℝ) / Real.log 2,
      fun n => ADSD_entropyBits_le_card (empiricalBlockLaw S k n)⟩

/-- The empirical block entropies of a stream are bounded below by zero. -/
theorem adsd_entropy_boundedBelow
    {b : ℕ} (S : ℕ → Fin b) (k : ℕ) :
    IsBoundedUnder (· ≥ ·) atTop
      (fun n : ℕ => (empiricalBlockLaw S k n).entropyBits) :=
  isBoundedUnder_of ⟨0, fun n => (empiricalBlockLaw S k n).entropyBits_nonneg⟩

/-- The lower block entropy of a stream is nonnegative. -/
theorem adsd_lowerBlockEntropy_nonneg
    {b : ℕ} (S : ℕ → Fin b) (k : ℕ) :
    0 ≤ lowerBlockEntropy S k := by
  unfold lowerBlockEntropy
  apply div_nonneg _ (Nat.cast_nonneg k)
  exact le_liminf_of_le (adsd_entropy_boundedAbove S k).isCoboundedUnder_ge
    (Eventually.of_forall fun n => (empiricalBlockLaw S k n).entropyBits_nonneg)

/-- The global lower entropy is bounded by the lower entropy at any fixed
positive block length; here we use length one. ADSD-TIT, Theorem V.2. -/
private theorem adsd_lowerEntropy_le_lowerBlockEntropy_one
    {b : ℕ} (S : ℕ → Fin b) :
    lowerEntropy S ≤ lowerBlockEntropy S 1 := by
  have hbdd : BddBelow (Set.range fun k : ℕ => lowerBlockEntropy S (k + 1)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact adsd_lowerBlockEntropy_nonneg S (k + 1)
  exact ciInf_le hbdd 0

/-- At a fixed block length, lower entropy does not exceed upper entropy.
ADSD-TIT, Theorem V.2. -/
private theorem adsd_lowerBlockEntropy_le_upperBlockEntropy_one
    {b : ℕ} (S : ℕ → Fin b) :
    lowerBlockEntropy S 1 ≤ upperBlockEntropy S 1 := by
  have hlim :
      liminf
          (fun n : ℕ => (empiricalBlockLaw S 1 n).entropyBits) atTop ≤
        limsup
          (fun n : ℕ => (empiricalBlockLaw S 1 n).entropyBits) atTop :=
    liminf_le_limsup (adsd_entropy_boundedAbove S 1)
      (adsd_entropy_boundedBelow S 1)
  simpa [lowerBlockEntropy, upperBlockEntropy] using hlim

/-- For nonpositive gamma, the quotient in Theorem V.2 is at least one
whenever its denominator is positive. -/
private theorem adsd_nonposGamma_quotient_ge_one
    (m h d γ : ℝ) (hmh : m ≤ h) (hd : 0 ≤ d)
    (hγ : γ ≤ 0) (hB : 0 < m + γ * d) :
    1 ≤ (h + (1 - γ) * d) / (m + γ * d) := by
  have hγ' : γ ≤ 1 - γ := by linarith
  have hnum : m + γ * d ≤ h + (1 - γ) * d := by
    calc
      m + γ * d ≤ h + γ * d :=
        add_le_add hmh le_rfl
      _ ≤ h + (1 - γ) * d :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hγ' hd)
  apply (le_div_iff₀ hB).2
  simpa using hnum

/-- A full-support law on an alphabet with at least two letters has two
distinct supported letters. -/
private theorem adsd_two_supported_of_full_support
    {b : ℕ} (hb : 2 ≤ b) (α : LetterDistribution b)
    (hα : α.FullSupport) : ADSDTwoSupportedLetters α := by
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, hα _, hα _⟩
  intro he
  have hval : (0 : ℕ) = 1 := by
    simpa using congrArg Fin.val he
  omega

/-- The nonpositive-gamma case of the repaired entropy-dimension theorem.
Taking the one-letter block length, the entropy order makes the quotient
at least one. The supported dimension-one baseline completes the proof.
Huang–Lutz–Mayordomo–Stull, ADSD-TIT, Theorem V.2, PDF p. 9,
lines 1457–1466 and 1559–1575. -/
theorem ADSD_entropyDimension_of_nonpos_gamma {b : ℕ}
    (hb : 2 ≤ b) (α : LetterDistribution b)
    (hα : α.FullSupport) (S : ℕ → Fin b)
    (γ : ℝ) (hγ : γ ≤ 0)
    (hB : 0 < lowerEntropy S +
      γ * (lowerDivergence S α).toReal) :
    ∃ k : ℕ, 0 < k ∧
      finiteStateDimension α S ≤
        (upperBlockEntropy S k +
          (1 - γ) * (lowerDivergence S α).toReal) /
        (lowerEntropy S + γ * (lowerDivergence S α).toReal) := by
  have hEntropy :
      lowerEntropy S ≤ upperBlockEntropy S 1 :=
    (adsd_lowerEntropy_le_lowerBlockEntropy_one S).trans
      (adsd_lowerBlockEntropy_le_upperBlockEntropy_one S)
  have hd : 0 ≤ (lowerDivergence S α).toReal :=
    ENNReal.toReal_nonneg
  have hratio :
      1 ≤
        (upperBlockEntropy S 1 +
          (1 - γ) * (lowerDivergence S α).toReal) /
        (lowerEntropy S + γ * (lowerDivergence S α).toReal) :=
    adsd_nonposGamma_quotient_ge_one
      (lowerEntropy S) (upperBlockEntropy S 1)
      (lowerDivergence S α).toReal γ hEntropy hd hγ hB
  have hletters : ADSDTwoSupportedLetters α :=
    adsd_two_supported_of_full_support hb α hα
  have hstream : ADSDSupported α S := fun n => hα (S n)
  obtain ⟨_hnonneg, hdimStrong, hstrongOne⟩ :=
    ADSD_finiteState_dimension_chain_supported α S hletters hstream
  have hdim : finiteStateDimension α S ≤ 1 :=
    hdimStrong.trans hstrongOne
  refine ⟨1, by norm_num, ?_⟩
  exact hdim.trans hratio

end Agafonov
