/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.ADSDRelativeBlockKL
public import LeanPool.FiniteStateNormality.Agafonov.DimensionBaseline

/-!
# Supported finite-state dimension baseline

For a finite reference law with at least two positive coordinates, a rational
one-state betting law gives uniform strong gale growth on any stream using
only positive-mass letters. This is the support-face version of the dimension
baseline in Huang–Lutz–Mayordomo–Stull, *Asymptotic Divergences and Strong
Dichotomy*, Section IV.
-/

@[expose] public section



namespace Agafonov

open Filter Topology
open scoped BigOperators

noncomputable section

/-- At least two distinct letters have positive reference mass.
Huang–Lutz–Mayordomo–Stull, Section IV. -/
def ADSDTwoSupportedLetters {b : ℕ}
    (α : LetterDistribution b) : Prop :=
  ∃ a c : Fin b, a ≠ c ∧
    0 < α.prob a ∧ 0 < α.prob c

/-- No coordinate of a probability law with two supported letters can equal one. -/
private theorem adsd_prob_lt_one_of_two_supported {b : ℕ}
    (α : LetterDistribution b) (hα : ADSDTwoSupportedLetters α)
    (a : Fin b) : α.prob a < 1 := by
  obtain ⟨u, v, huv, hu, hv⟩ := hα
  obtain ⟨c, hc, hcp⟩ : ∃ c : Fin b, c ≠ a ∧ 0 < α.prob c := by
    by_cases h : u = a
    · refine ⟨v, ?_, hv⟩
      intro he
      exact huv (h.trans he.symm)
    · exact ⟨u, h, hu⟩
  have h := Finset.sum_lt_sum_of_subset (f := α.prob)
    (s := {a}) (t := Finset.univ) (Finset.subset_univ _)
    (Finset.mem_univ c) (by simpa using hc) hcp
    (fun i _ _ => α.nonneg i)
  simpa [α.sum_eq_one] using h

/-- A rational wager can be chosen strictly between the powered mass
and the mass itself at every supported letter; off-support wagers are zero. -/
private theorem adsd_exists_rational_supported_choice {b : ℕ}
    (α : LetterDistribution b) (hα : ADSDTwoSupportedLetters α)
    {s : ℝ} (hs : 1 < s) (a : Fin b) :
    ∃ r : ℚ,
      0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ α.prob a ∧
      (0 < α.prob a → α.prob a ^ s < (r : ℝ)) ∧
      (α.prob a = 0 → r = 0) := by
  by_cases ha : 0 < α.prob a
  · have hpow : α.prob a ^ s < α.prob a :=
      Real.rpow_lt_self_of_lt_one ha
        (adsd_prob_lt_one_of_two_supported α hα a) hs
    obtain ⟨r, hlo, hhi⟩ := exists_rat_btwn hpow
    refine ⟨r, ?_, hhi.le, ?_, ?_⟩
    · exact ((Real.rpow_pos_of_pos ha s).trans hlo).le
    · exact fun _ => hlo
    · intro hz
      exact ((ne_of_gt ha) hz).elim
  · have hz : α.prob a = 0 :=
      le_antisymm (le_of_not_gt ha) (α.nonneg a)
    refine ⟨0, ?_, ?_, ?_, ?_⟩
    · norm_num
    · simp [hz]
    · intro hp
      exact (ha hp).elim
    · intro _
      rfl

/-- For any exponent above one, a single rational one-state gambler
strongly succeeds along every supported input stream.
Huang–Lutz–Mayordomo–Stull, Section IV, dimension baseline.
Huang, Lutz, Mayordomo, Stull (2021), ADSD, IV-baseline (part). -/
theorem ADSD_exists_rational_supported_strong_gale_above_one {b : ℕ}
    (α : LetterDistribution b) (S : ℕ → Fin b)
    (hα : ADSDTwoSupportedLetters α)
    (hS : ADSDSupported α S)
    {s : ℝ} (hs : 1 < s) :
    ∃ G : WeightedGambler α Unit,
      G.RationalWagers ∧ G.GaleSucceedsStrongly s S := by
  choose r hrnonneg hrle hrpow hrzero using
    fun a => adsd_exists_rational_supported_choice α hα hs a
  have hrpos (a : Fin b) (ha : 0 < α.prob a) : 0 < (r a : ℝ) :=
    (Real.rpow_pos_of_pos ha s).trans (hrpow a ha)
  let R : ℝ := ∑ a : Fin b, (r a : ℝ)
  have hRpos : 0 < R := by
    obtain ⟨u, _, _, hu, _⟩ := hα
    change 0 < ∑ a : Fin b, (r a : ℝ)
    exact Finset.sum_pos' (fun a _ => hrnonneg a)
      ⟨u, Finset.mem_univ _, hrpos u hu⟩
  have hRle : R ≤ 1 := by
    change (∑ a : Fin b, (r a : ℝ)) ≤ 1
    rw [← α.sum_eq_one]
    exact Finset.sum_le_sum (fun a _ => hrle a)
  let pay (a : Fin b) : ℝ :=
    if ha : 0 < α.prob a then ((r a : ℝ) / R) / α.prob a else 0
  have hpay_nonneg (a : Fin b) : 0 ≤ pay a := by
    by_cases ha : 0 < α.prob a
    · simp only [pay, dite_eq_left ha]
      exact (div_pos (div_pos (hrpos a ha) hRpos) ha).le
    · simp [pay, ha]
  have hpay (a : Fin b) :
      α.prob a * pay a = (r a : ℝ) / R := by
    by_cases ha : 0 < α.prob a
    · simp only [pay, dite_eq_left ha]
      field_simp [ne_of_gt ha]
    · have hz : α.prob a = 0 :=
        le_antisymm (le_of_not_gt ha) (α.nonneg a)
      simp [pay, hz, hrzero a hz]
  let G : WeightedGambler α Unit := {
    step := fun _ _ => ()
    start := ()
    factor := fun _ a => pay a
    factor_nonneg := fun _ a => hpay_nonneg a
    fair := fun _ => by
      simp_rw [hpay]
      have he : (∑ a : Fin b, (r a : ℝ) / R) = R / R := by
        (simp only [div_eq_mul_inv, ← Finset.sum_mul]; rfl)
      rw [he]
      exact div_self (ne_of_gt hRpos)
  }
  have hrat : G.RationalWagers := by
    intro _ a
    refine ⟨r a / (∑ i : Fin b, r i), ?_⟩
    change ((r a / (∑ i : Fin b, r i) : ℚ) : ℝ) =
      α.prob a * pay a
    simpa only [Rat.cast_div, Rat.cast_sum, R] using (hpay a).symm
  let growth (a : Fin b) : ℝ :=
    if ha : 0 < α.prob a then
      α.prob a ^ (1 - s) * pay a
    else 2
  have hgrowth (a : Fin b) : 1 < growth a := by
    by_cases ha : 0 < α.prob a
    · have hp : α.prob a ^ s < (r a : ℝ) / R :=
        (hrpow a ha).trans_le
          ((le_div_iff₀ hRpos).mpr
            (mul_le_of_le_one_right (hrpos a ha).le hRle))
      have he : α.prob a ^ (1 - s) / α.prob a =
          1 / α.prob a ^ s := by
        conv_lhs => arg 2; rw [← Real.rpow_one (α.prob a)]
        rw [← Real.rpow_sub ha]
        rw [show 1 - s - 1 = -s by ring,
          Real.rpow_neg (α.nonneg a), one_div]
      simp only [growth, pay, dite_eq_left ha]
      calc
        1 < ((r a : ℝ) / R) / α.prob a ^ s :=
          (one_lt_div (Real.rpow_pos_of_pos ha s)).mpr hp
        _ = α.prob a ^ (1 - s) *
            (((r a : ℝ) / R) / α.prob a) := by
              rw [div_eq_mul_inv]
              rw [← one_div, ← he]
              ring
    · simp [growth, ha]
  obtain ⟨u, _, _, _, _⟩ := hα
  obtain ⟨a, _, hmin⟩ :=
    Finset.exists_min_image Finset.univ growth
      ⟨u, Finset.mem_univ _⟩
  let ρ : ℝ := growth a
  have hρ : 1 < ρ := hgrowth a
  have hstep (c : Fin b) (hc : 0 < α.prob c)
      (w : List (Fin b)) :
      G.galeValue s () (c :: w) =
        growth c * G.galeValue s () w := by
    have hgc : growth c = α.prob c ^ (1 - s) * pay c := by
      simp [growth, hc]
    rw [hgc]
    change (α.prob c * α.wordMass w) ^ (1 - s) *
        (pay c * G.capital () w) =
      (α.prob c ^ (1 - s) * pay c) *
        (α.wordMass w ^ (1 - s) * G.capital () w)
    rw [Real.mul_rpow (α.nonneg c) (α.wordMass_nonneg w)]
    ring
  have hv (w : List (Fin b))
      (hw : ∀ c ∈ w, 0 < α.prob c) :
      ρ ^ w.length ≤ G.galeValue s () w := by
    induction w with
    | nil => simp
    | cons c w ih =>
      have hc : 0 < α.prob c := hw c (by simp)
      have hw' : ∀ d ∈ w, 0 < α.prob d := by
        intro d hd
        exact hw d (by simp [hd])
      rw [hstep c hc, List.length_cons, pow_succ]
      simpa only [mul_comm] using
        mul_le_mul (ih hw') (hmin c (Finset.mem_univ _))
          (lt_trans zero_lt_one hρ).le (G.galeValue_nonneg s () w)
  have hprefix (n : ℕ) :
      ∀ c ∈ prefixList S n, 0 < α.prob c := by
    intro c hc
    change c ∈ List.ofFn (fun i : Fin n => S i) at hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    exact hS i
  refine ⟨G, hrat, ?_⟩
  change Tendsto (fun n : ℕ =>
    G.galeValue s G.start (prefixList S n)) atTop atTop
  apply tendsto_atTop_mono (f := fun n : ℕ => ρ ^ n)
  · intro n
    simpa only [prefix_length] using hv (prefixList S n) (hprefix n)
  · exact tendsto_pow_atTop_atTop_of_one_lt hρ

/-- Strong success exponents are nonempty on supported streams,
and their infimum cannot exceed one. -/
private theorem adsd_supported_strong_dimension_le_one {b : ℕ}
    (α : LetterDistribution b) (S : ℕ → Fin b)
    (hα : ADSDTwoSupportedLetters α) (hS : ADSDSupported α S) :
    finiteStateStrongDimension α S ≤ 1 := by
  by_contra h
  obtain ⟨s, hs, hsd⟩ := exists_between (lt_of_not_ge h)
  obtain ⟨G, hrat, hg⟩ :=
    ADSD_exists_rational_supported_strong_gale_above_one α S hα hS hs
  have hm : s ∈ finiteStateStrongSuccessExponents α S :=
    ⟨(lt_trans zero_lt_one hs).le, Unit, inferInstance, G, hrat, hg⟩
  exact (not_lt_of_ge (finiteStateStrongDimension_le_of_mem hm)) hsd

/-- Nonempty strong-success exponent sets embed in ordinary-success sets,
so their real infima have the expected order. -/
private theorem adsd_supported_dimension_le_strong_dimension {b : ℕ}
    (α : LetterDistribution b) (S : ℕ → Fin b)
    (hα : ADSDTwoSupportedLetters α) (hS : ADSDSupported α S) :
    finiteStateDimension α S ≤ finiteStateStrongDimension α S := by
  obtain ⟨G, hrat, hg⟩ :=
    ADSD_exists_rational_supported_strong_gale_above_one α S hα hS
      (s := 2) (by norm_num)
  have hnonempty : (finiteStateStrongSuccessExponents α S).Nonempty :=
    ⟨2, by norm_num, Unit, inferInstance, G, hrat, hg⟩
  apply le_csInf hnonempty
  rintro s ⟨hs, Q, hQ, H, hr, hstrong⟩
  exact finiteStateDimension_le_of_mem
    ⟨hs, Q, hQ, H, hr, hstrong.succeeds⟩

/-- The supported dimension baseline: for streams restricted to the positive
support of a reference law with at least two supported letters, ordinary and
strong finite-state dimensions lie between zero and one.
Huang–Lutz–Mayordomo–Stull, Section IV.
Huang, Lutz, Mayordomo, Stull (2021), ADSD, IV-baseline (corrected). -/
theorem ADSD_finiteState_dimension_chain_supported {b : ℕ}
    (α : LetterDistribution b) (S : ℕ → Fin b)
    (hα : ADSDTwoSupportedLetters α)
    (hS : ADSDSupported α S) :
    0 ≤ finiteStateDimension α S ∧
      finiteStateDimension α S ≤ finiteStateStrongDimension α S ∧
      finiteStateStrongDimension α S ≤ 1 := by
  exact ⟨finiteStateDimension_nonneg α S,
    adsd_supported_dimension_le_strong_dimension α S hα hS,
    adsd_supported_strong_dimension_le_one α S hα hS⟩

end

end Agafonov
