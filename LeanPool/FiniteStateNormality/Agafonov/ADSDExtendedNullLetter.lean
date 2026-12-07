/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.ADSDExtendedExponentSets

/-!
# Positive finite-state betting at a null letter

A finite-state gambler can keep every payoff factor strictly positive even
when the reference distribution has zero coordinates. Its rational wager
at a null coordinate is necessarily zero, while the payoff factor there
may be chosen independently and positively. We construct such a gambler
by choosing positive rational wagers below the reference probabilities on
the positive support, normalizing their sum, and assigning factor one off
the support.

If a stream encounters a null letter, every longer prefix has zero word
mass. For every exponent greater than one, the negative ENNReal power of
that zero mass is infinity. Strictly positive factors ensure that the
capital multiplier does not annihilate this infinity.

Reference: Huang, Lutz, Mayordomo and Stull, *Asymptotic Divergences and
Strong Dichotomy*, IEEE Transactions on Information Theory (2021),
Section IV and the extended-real boundary convention.
-/

@[expose] public section



namespace Agafonov

open Filter Topology
open scoped BigOperators ENNReal

noncomputable section

/-- Every finite probability vector admits a one-state fair gambler with
rational wagers and strictly positive payoff factors on every letter.
The wager is zero at null coordinates, but the payoff factor there is
chosen to be one. This is the null-letter betting construction for the
extended-real finite-state dimension in Section IV of
Huang–Lutz–Mayordomo–Stull, *Asymptotic Divergences and Strong Dichotomy*. -/
theorem exists_rational_positive_factor_gambler {b : ℕ}
    (α : LetterDistribution b) :
    ∃ G : WeightedGambler α Unit,
      G.RationalWagers ∧
      (∀ a, 0 < G.factor () a) := by
  classical
  let r : Fin b → ℚ := fun a =>
    if ha : 0 < α.prob a then Classical.choose (exists_rat_btwn ha) else 0
  have hrpos (a : Fin b) (ha : 0 < α.prob a) :
      0 < (r a : ℝ) := by
    simp only [r, dite_eq_left ha]
    exact (Classical.choose_spec (exists_rat_btwn ha)).1
  have hrzero (a : Fin b) (hz : α.prob a = 0) : r a = 0 := by
    have hnot : ¬ 0 < α.prob a := by simp [hz]
    simp [r, hnot]
  have hrnonneg (a : Fin b) : 0 ≤ (r a : ℝ) := by
    by_cases ha : 0 < α.prob a
    · exact (hrpos a ha).le
    · have hz : α.prob a = 0 :=
        le_antisymm (le_of_not_gt ha) (α.nonneg a)
      rw [hrzero a hz]
      norm_num
  let R : ℝ := ∑ a : Fin b, (r a : ℝ)
  have hRpos : 0 < R := by
    obtain ⟨a, ha⟩ := α.exists_pos
    change 0 < ∑ c : Fin b, (r c : ℝ)
    exact Finset.sum_pos' (fun c _ => hrnonneg c)
      ⟨a, Finset.mem_univ _, hrpos a ha⟩
  let pay : Fin b → ℝ := fun a =>
    if ha : 0 < α.prob a then ((r a : ℝ) / R) / α.prob a else 1
  have hpaypos (a : Fin b) : 0 < pay a := by
    by_cases ha : 0 < α.prob a
    · simp only [pay, dite_eq_left ha]
      exact div_pos (div_pos (hrpos a ha) hRpos) ha
    · simp [pay, ha]
  have hpay (a : Fin b) :
      α.prob a * pay a = (r a : ℝ) / R := by
    by_cases ha : 0 < α.prob a
    · simp only [pay, dite_eq_left ha]
      field_simp [ne_of_gt ha, ne_of_gt hRpos]
    · have hz : α.prob a = 0 :=
        le_antisymm (le_of_not_gt ha) (α.nonneg a)
      simp [pay, hz, hrzero a hz]
  let G : WeightedGambler α Unit :=
    { step := fun _ _ => ()
      start := ()
      factor := fun _ a => pay a
      factor_nonneg := by
        intro _ a
        exact (hpaypos a).le
      fair := by
        intro _
        simp_rw [hpay]
        change (∑ a : Fin b, (r a : ℝ) / R) = 1
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
        exact mul_inv_cancel₀ (ne_of_gt hRpos) }
  have hrat : G.RationalWagers := by
    intro q a
    cases q
    refine ⟨r a / (∑ c : Fin b, r c), ?_⟩
    change ((r a / (∑ c : Fin b, r c) : ℚ) : ℝ) =
      α.prob a * pay a
    simpa only [Rat.cast_div, Rat.cast_sum, R] using (hpay a).symm
  refine ⟨G, hrat, ?_⟩
  intro a
  change 0 < pay a
  exact hpaypos a

/-- A zero-mass word has infinite extended gale value at every exponent
greater than one, provided its gambler has positive capital on that word. -/
private theorem extendedGaleValue_eq_top_of_zero_mass
    {b : ℕ} {α : LetterDistribution b} {Q : Type*}
    (G : WeightedGambler α Q) (s : ℝ) (hs : 1 < s)
    (q : Q) (w : List (Fin b))
    (hw : α.wordMass w = 0)
    (hcapital : 0 < G.capital q w) :
    G.extendedGaleValue s q w = ∞ := by
  change ENNReal.ofReal (α.wordMass w) ^ (1 - s) *
    ENNReal.ofReal (G.capital q w) = ∞
  rw [hw, ENNReal.ofReal_zero,
    ENNReal.zero_rpow_of_neg (sub_lt_zero.mpr hs)]
  exact ENNReal.top_mul (ENNReal.ofReal_ne_zero_iff.mpr hcapital)

/-- If a stream visits a null-probability letter, every exponent greater
than one is a strong extended-real success exponent. After the first
such occurrence, every prefix has zero word mass, while the constructed
positive-factor gambler has positive capital on every prefix. This is
the null-letter case of the Section IV extended-real dimension argument
of Huang–Lutz–Mayordomo–Stull.
Huang, Lutz, Mayordomo, Stull (2021), ADSD, IV-baseline (part). -/
theorem extendedFiniteStateStrongSuccessExponents_contains_above_one_of_null_occurrence
    {b : ℕ} (α : LetterDistribution b) (x : ℕ → Fin b)
    (a : Fin b) (ha : α.prob a = 0)
    (k : ℕ) (hk : x k = a) :
    ∀ s : ℝ, 1 < s →
      s ∈ extendedFiniteStateStrongSuccessExponents α x := by
  intro s hs
  obtain ⟨G, hrat, hfactor_pos⟩ :=
    exists_rational_positive_factor_gambler α
  have hGpos : G.Positive := by
    intro q a
    cases q
    exact hfactor_pos a
  have hzero_word (n : ℕ) (hn : k < n) :
      α.wordMass (prefixList x n) = 0 := by
    apply α.wordMass_eq_zero_of_mem ha
    change a ∈ List.ofFn (fun i : Fin n => x i)
    apply List.mem_ofFn.mpr
    exact ⟨⟨k, hn⟩, by simp [hk]⟩
  have htop (n : ℕ) (hn : k < n) :
      G.extendedGaleValue s G.start (prefixList x n) = ∞ :=
    extendedGaleValue_eq_top_of_zero_mass G s hs G.start
      (prefixList x n) (hzero_word n hn)
      (G.capital_pos hGpos G.start (prefixList x n))
  refine ⟨(zero_le_one : (0 : ℝ) ≤ 1).trans hs.le,
    Unit, inferInstance, G, hrat, ?_⟩
  change Tendsto
    (fun n : ℕ => G.extendedGaleValue s G.start (prefixList x n))
    atTop (𝓝 ∞)
  apply ENNReal.tendsto_nhds_top
  intro N
  filter_upwards [eventually_ge_atTop (k + 1)] with n hn
  have hkn : k < n := lt_of_lt_of_le (Nat.lt_succ_self k) hn
  rw [htop n hkn]
  simp

/-- A null-letter occurrence bounds the extended-real strong finite-state
dimension by one: every exponent strictly greater than one belongs to
the strong-success set, so its ENNReal image has infimum at most one.
This is the boundary case of the Section IV extended-real dimension
argument of Huang–Lutz–Mayordomo–Stull.
Huang, Lutz, Mayordomo, Stull (2021), ADSD, IV-baseline (part). -/
theorem extendedFiniteStateStrongDimension_le_one_of_null_occurrence
    {b : ℕ} (α : LetterDistribution b) (x : ℕ → Fin b)
    (a : Fin b) (ha : α.prob a = 0)
    (k : ℕ) (hk : x k = a) :
    extendedFiniteStateStrongDimension α x ≤ 1 := by
  by_contra hnot
  have hlt : (1 : ℝ≥0∞) < extendedFiniteStateStrongDimension α x :=
    lt_of_not_ge hnot
  obtain ⟨y, h1y, hydim⟩ := exists_between hlt
  have hy_top : y ≠ ∞ := ne_of_lt (lt_of_lt_of_le hydim le_top)
  let s : ℝ := y.toReal
  have hs : 1 < s := by
    have hcoe : ENNReal.ofReal (1 : ℝ) < ENNReal.ofReal s := by
      change ENNReal.ofReal (1 : ℝ) < ENNReal.ofReal y.toReal
      rw [ENNReal.ofReal_toReal hy_top]
      simpa using h1y
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (zero_le_one : (0 : ℝ) ≤ 1)).mp hcoe
  have hmem : s ∈ extendedFiniteStateStrongSuccessExponents α x :=
    extendedFiniteStateStrongSuccessExponents_contains_above_one_of_null_occurrence
      α x a ha k hk s hs
  have hy_image :
      y ∈ ENNReal.ofReal '' extendedFiniteStateStrongSuccessExponents α x := by
    refine ⟨s, hmem, ?_⟩
    exact ENNReal.ofReal_toReal hy_top
  have hbelow : extendedFiniteStateStrongDimension α x ≤ y := by
    change sInf
      (ENNReal.ofReal '' extendedFiniteStateStrongSuccessExponents α x) ≤ y
    exact sInf_le hy_image
  exact (lt_irrefl y) (lt_of_lt_of_le hydim hbelow)

end
end Agafonov
