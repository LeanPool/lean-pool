/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.ADSDExtendedExponentSets
public import LeanPool.FiniteStateNormality.Agafonov.ADSDSupportedDimensionBaseline

/-!
# Extended-real dimension on supported streams

A stream that uses only positive-probability letters has positive reference
mass on every finite prefix. Therefore the extended-real gale agrees on all
its prefixes with the ENNReal embedding of the ordinary real alpha-gale.
The rational one-state strong-gale construction from the supported
finite-state baseline consequently transfers to the extended-real
strong-success exponent set, giving strong dimension at most one.

Reference: Huang, Lutz, Mayordomo and Stull, *Asymptotic Divergences and
Strong Dichotomy*, IEEE Transactions on Information Theory (2021),
Section IV; extended-real boundary convention as recorded in erratum P06.
-/

@[expose] public section



namespace Agafonov

open Filter Topology
open scoped ENNReal

noncomputable section

/-- If every letter of a finite word has positive reference mass, then
the product word mass is positive. -/
private theorem adsd_wordMass_pos_of_supported_letters
    {b : ℕ} (α : LetterDistribution b) (w : List (Fin b)) :
    (∀ a ∈ w, 0 < α.prob a) → 0 < α.wordMass w := by
  induction w with
  | nil =>
      intro _
      simp
  | cons a w ih =>
      intro hw
      rw [LetterDistribution.wordMass_cons]
      apply mul_pos
      · exact hw a (by simp)
      · apply ih
        intro c hc
        exact hw c (by simp [hc])

/-- Every letter in a finite prefix of a supported stream has positive
reference mass. -/
private theorem adsd_supported_prefix_letters
    {b : ℕ} (α : LetterDistribution b) (S : ℕ → Fin b)
    (hS : ADSDSupported α S) (n : ℕ) :
    ∀ a ∈ prefixList S n, 0 < α.prob a := by
  intro a ha
  change a ∈ List.ofFn (fun i : Fin n => S i) at ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact hS i

/-- Every prefix of a supported stream has positive reference word mass. -/
private theorem adsd_supported_prefix_wordMass_pos
    {b : ℕ} (α : LetterDistribution b) (S : ℕ → Fin b)
    (hS : ADSDSupported α S) (n : ℕ) :
    0 < α.wordMass (prefixList S n) :=
  adsd_wordMass_pos_of_supported_letters α (prefixList S n)
    (adsd_supported_prefix_letters α S hS n)

/-- Transfer real strong success to extended-real strong success when all
letters of the stream are supported. The pointwise equality follows from
positive word mass on every finite prefix. -/
private theorem adsd_supported_gale_strong_to_extended
    {b : ℕ} (α : LetterDistribution b) (S : ℕ → Fin b)
    (hS : ADSDSupported α S) (s : ℝ)
    (G : WeightedGambler α Unit)
    (hG : G.GaleSucceedsStrongly s S) :
    G.ExtendedGaleSucceedsStrongly s S := by
  have hEq :
      (fun n : ℕ =>
        G.extendedGaleValue s G.start (prefixList S n)) =
      (fun n : ℕ =>
        ENNReal.ofReal (G.galeValue s G.start (prefixList S n))) := by
    funext n
    exact G.extendedGaleValue_eq_ofReal_galeValue s G.start
      (prefixList S n) (adsd_supported_prefix_wordMass_pos α S hS n)
  change Tendsto
    (fun n : ℕ => G.extendedGaleValue s G.start (prefixList S n))
    atTop (𝓝 ∞)
  rw [hEq]
  exact ENNReal.tendsto_ofReal_nhds_top.mpr hG

/-- For every exponent greater than one, a rational finite-state gambler
strongly succeeds in the extended-real sense on any stream supported by a
law with at least two positive coordinates.

The witness is the rational one-state gambler supplied by
ADSD_exists_rational_supported_strong_gale_above_one. Its real strong
success transfers because each prefix of the supported stream has positive
word mass. This is the supported-input upper-bound argument of Section IV
of Huang, Lutz, Mayordomo and Stull.
Huang, Lutz, Mayordomo, Stull (2021), ADSD, IV-baseline (part). -/
theorem extendedFiniteStateStrongSuccessExponents_contains_above_one_of_supported
    {b : ℕ} (α : LetterDistribution b) (S : ℕ → Fin b)
    (hα : ADSDTwoSupportedLetters α)
    (hS : ADSDSupported α S) {s : ℝ} (hs : 1 < s) :
    s ∈ extendedFiniteStateStrongSuccessExponents α S := by
  obtain ⟨G, hrat, hG⟩ :=
    ADSD_exists_rational_supported_strong_gale_above_one α S hα hS hs
  refine ⟨le_of_lt (lt_trans zero_lt_one hs), Unit, inferInstance, G, hrat, ?_⟩
  exact adsd_supported_gale_strong_to_extended α S hS s G hG

/-- On a supported stream under a law with at least two positive
coordinates, the extended-real strong finite-state dimension is at most
one. Every real exponent strictly greater than one belongs to the strong
success exponent set, so its ENNReal image accumulates at one from above.
This is the supported-stream upper bound in Section IV of Huang, Lutz,
Mayordomo and Stull.
Huang, Lutz, Mayordomo, Stull (2021), ADSD, IV-baseline (part). -/
theorem extendedFiniteStateStrongDimension_le_one_of_supported
    {b : ℕ} (α : LetterDistribution b) (S : ℕ → Fin b)
    (hα : ADSDTwoSupportedLetters α)
    (hS : ADSDSupported α S) :
    extendedFiniteStateStrongDimension α S ≤ 1 := by
  change sInf
    (ENNReal.ofReal '' extendedFiniteStateStrongSuccessExponents α S) ≤
      (1 : ℝ≥0∞)
  have htwo :
      sInf (ENNReal.ofReal '' extendedFiniteStateStrongSuccessExponents α S) ≤
        (2 : ℝ≥0∞) := by
    apply sInf_le
    exact ⟨2,
      extendedFiniteStateStrongSuccessExponents_contains_above_one_of_supported
        α S hα hS (by norm_num),
      by norm_num⟩
  have hDtop :
      sInf (ENNReal.ofReal '' extendedFiniteStateStrongSuccessExponents α S) ≠
        ∞ := by
    intro htop
    rw [htop] at htwo
    simp at htwo
  by_contra hD
  have hDlt :
      (1 : ℝ≥0∞) <
        sInf (ENNReal.ofReal '' extendedFiniteStateStrongSuccessExponents α S) :=
    lt_of_not_ge hD
  have hDreal :
      (1 : ℝ) <
        (sInf (ENNReal.ofReal '' extendedFiniteStateStrongSuccessExponents α S)).toReal := by
    have h := ENNReal.toReal_strict_mono hDtop hDlt
    simpa using h
  obtain ⟨s, hs₁, hs₂⟩ := exists_between hDreal
  have hs_mem :
      s ∈ extendedFiniteStateStrongSuccessExponents α S :=
    extendedFiniteStateStrongSuccessExponents_contains_above_one_of_supported
      α S hα hS hs₁
  have himage :
      ENNReal.ofReal s ∈
        ENNReal.ofReal '' extendedFiniteStateStrongSuccessExponents α S :=
    ⟨s, hs_mem, rfl⟩
  have hle :
      sInf (ENNReal.ofReal '' extendedFiniteStateStrongSuccessExponents α S) ≤
        ENNReal.ofReal s :=
    sInf_le himage
  have hlt :
      ENNReal.ofReal s <
        sInf (ENNReal.ofReal '' extendedFiniteStateStrongSuccessExponents α S) :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) hDtop).2 hs₂
  exact (not_lt_of_ge hle) hlt

end
end Agafonov
