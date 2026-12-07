/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.ADSDBoundarySchedule
public import LeanPool.FiniteStateNormality.Agafonov.FiniteStateDimension

/-!
# Exponent sets of the boundary counterexample

This module proves the exponent-set and raw-dimension conclusions for any
schedule satisfying the fixed diagonal interface. The first symbol is the
zero-mass letter, so every nonempty prefix has zero word mass. At exponent
one the gale is exactly capital; the burst and support-block endpoint
invariants then give ordinary success and exclude strong success.

Reference: Huang, Lutz, Mayordomo, and Stull, “Asymptotic divergences and
strong dichotomy,” IEEE Transactions on Information Theory (2021),
Section IV; the P06 errata discussion of the boundary counterexample.
-/

@[expose] public section



namespace Agafonov

open Filter Topology

noncomputable section

/-- The first input symbol of every scheduled stream is the null letter. -/
private theorem adsdBoundary_first_letter_is_null
    {U : ℕ → Fin 2} (S : ADSDBoundaryDiagonalSchedule U) :
    S.stream 0 = adsdBoundaryTwo := by
  have h := S.burst_block 0 0 (S.burst_positive 0)
  simpa [S.start_zero] using h

/-- Every nonempty prefix of a scheduled stream contains the null
letter, and therefore has zero probability under the boundary law. -/
theorem adsdBoundary_wordMass_prefix_eq_zero
    {U : ℕ → Fin 2} (S : ADSDBoundaryDiagonalSchedule U) :
    ∀ n : ℕ, 0 < n →
      adsdBoundaryAlpha3.wordMass (prefixList S.stream n) = 0 := by
  intro n hn
  have hmem : adsdBoundaryTwo ∈ prefixList S.stream n := by
    have hsplit : n = 1 + (n - 1) := by omega
    rw [hsplit, prefix_add]
    have hhead : prefixList S.stream 1 = [S.stream 0] := by
      simp [prefixList]
    rw [hhead]
    simp [adsdBoundary_first_letter_is_null S]
  have hzero : adsdBoundaryAlpha3.prob adsdBoundaryTwo = 0 := by
    simpa [adsdBoundaryTwo] using adsdBoundaryAlpha3_prob_zero
  exact LetterDistribution.wordMass_eq_zero_of_mem
    adsdBoundaryAlpha3 hzero hmem

/-- At every positive prefix, an exponent other than one gives zero
gale value, because the prefix word mass is zero and its exponent is
nonzero. -/
theorem adsdBoundary_galeValue_zero_of_exponent_ne_one
    {U : ℕ → Fin 2} (S : ADSDBoundaryDiagonalSchedule U)
    {s : ℝ} (hs : s ≠ 1) {Q : Type*}
    (G : WeightedGambler adsdBoundaryAlpha3 Q) (n : ℕ) (hn : 0 < n) :
    G.galeValue s G.start (prefixList S.stream n) = 0 := by
  have hexp : (1 : ℝ) - s ≠ 0 := by
    intro h
    apply hs
    linarith
  rw [WeightedGambler.galeValue,
    adsdBoundary_wordMass_prefix_eq_zero S n hn,
    Real.zero_rpow hexp]
  simp

/-- At exponent one the boundary gale is exactly the underlying capital,
including on prefixes of zero word mass. -/
theorem adsdBoundary_galeValue_one
    {b : ℕ} {α : LetterDistribution b} {Q : Type*}
    (G : WeightedGambler α Q) (q : Q) (w : List (Fin b)) :
    G.galeValue 1 q w = G.capital q w := by
  simp [WeightedGambler.galeValue]

/-- Stage starts dominate their indices, since each stage begins with a
nonempty null-letter burst. -/
private theorem adsdBoundary_stageStart_ge
    {U : ℕ → Fin 2} (S : ADSDBoundaryDiagonalSchedule U) :
    ∀ j : ℕ, j ≤ S.stageStart j := by
  intro j
  induction j with
  | zero =>
      simp [S.start_zero]
  | succ j ih =>
      rw [S.start_succ]
      have hburst : 1 ≤ S.burstLength j :=
        Nat.succ_le_of_lt (S.burst_positive j)
      omega

/-- The witness gale succeeds at exponent one: arbitrarily late burst
endpoints have capital larger than the stage index. -/
private theorem adsdBoundary_witness_galeSucceeds_one
    {U : ℕ → Fin 2} (S : ADSDBoundaryDiagonalSchedule U) :
    adsdBoundaryWitnessGambler.GaleSucceeds 1 S.stream := by
  intro M N
  obtain ⟨k, hk⟩ := exists_nat_gt M
  let j := max N k
  have hcast : (k : ℝ) ≤ (j : ℝ) := by
    exact_mod_cast Nat.le_max_right N k
  have hMj : M < (j : ℝ) := hk.trans_le hcast
  have hNstart : N ≤ S.stageStart j :=
    (Nat.le_max_left N k).trans (adsdBoundary_stageStart_ge S j)
  have hNburst : N ≤ S.stageStart j + S.burstLength j := by
    omega
  refine ⟨S.stageStart j + S.burstLength j, hNburst, ?_⟩
  rw [adsdBoundary_galeValue_one]
  exact hMj.trans (S.witness_burst_gain j)

/-- A gambler cannot succeed at any exponent other than one: every
positive-length prefix has gale value zero. -/
private theorem adsdBoundary_not_galeSucceeds_of_exponent_ne_one
    {U : ℕ → Fin 2} (S : ADSDBoundaryDiagonalSchedule U)
    {s : ℝ} (hs : s ≠ 1) {Q : Type*}
    (G : WeightedGambler adsdBoundaryAlpha3 Q) :
    ¬ G.GaleSucceeds s S.stream := by
  intro hsuccess
  obtain ⟨n, hn, hpositive⟩ := hsuccess 0 1
  have hzero :=
    adsdBoundary_galeValue_zero_of_exponent_ne_one S hs G n (by omega)
  rw [hzero] at hpositive
  exact (lt_irrefl 0) hpositive

/-- The ordinary success-exponent set of every scheduled stream is
exactly the singleton containing one. -/
theorem adsdBoundary_success_exponents_eq_singleton
    {U : ℕ → Fin 2} (S : ADSDBoundaryDiagonalSchedule U) :
    finiteStateSuccessExponents adsdBoundaryAlpha3 S.stream = {1} := by
  ext s
  constructor
  · intro hs
    change s = 1
    by_contra hne
    rcases hs with ⟨_hsnonneg, Q, _hQ, G, hG, hsuccess⟩
    exact adsdBoundary_not_galeSucceeds_of_exponent_ne_one S hne G hsuccess
  · intro hs
    have hsEq : s = 1 := by simpa using hs
    subst s
    refine ⟨zero_le_one, Unit, inferInstance, adsdBoundaryWitnessGambler,
      adsdBoundaryWitnessGambler_rationalWagers, ?_⟩
    exact adsdBoundary_witness_galeSucceeds_one S

/-- No finite-state rational-wager gambler strongly succeeds at exponent
one. Its bounded code occurs in the enumeration, and every sufficiently
late stage endpoint has code capital at most one from every state. -/
theorem adsdBoundary_no_strong_success_at_one
    {U : ℕ → Fin 2} (S : ADSDBoundaryDiagonalSchedule U)
    {Q : Type*} [Finite Q]
    (G : WeightedGambler adsdBoundaryAlpha3 Q)
    (hG : G.RationalWagers) :
    ¬ G.GaleSucceedsStrongly 1 S.stream := by
  let := Fintype.ofFinite Q
  intro hstrong
  obtain ⟨C, e, hstep, hthird, hsupported, hbound⟩ :=
    boundaryGambler_has_boundedCode G hG
  obtain ⟨i, hi⟩ := adsdBoundaryCodeEnumeration_surjective C
  subst C
  have hevent :
      ∀ᶠ n : ℕ in atTop,
        1 < G.galeValue 1 G.start (prefixList S.stream n) :=
    hstrong.eventually (eventually_gt_atTop (1 : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hevent
  let j := max i N
  have hNj : N ≤ S.stageStart (j + 1) := by
    have hNle : N ≤ j := Nat.le_max_right i N
    have hstage := adsdBoundary_stageStart_ge S (j + 1)
    omega
  have hcapital :
      G.capital G.start (prefixList S.stream (S.stageStart (j + 1))) ≤ 1 := by
    calc
      G.capital G.start (prefixList S.stream (S.stageStart (j + 1))) ≤
          (adsdBoundaryCodeEnumeration i).toThreeGambler.capital
            (e G.start) (prefixList S.stream (S.stageStart (j + 1))) :=
        boundedCode_capital_le G (adsdBoundaryCodeEnumeration i) e
          hstep hthird hsupported hbound G.start _
      _ ≤ 1 :=
        S.code_support_loss i j (Nat.le_max_left i N) (e G.start)
  have hvalue :
      G.galeValue 1 G.start
        (prefixList S.stream (S.stageStart (j + 1))) ≤ 1 := by
    rw [adsdBoundary_galeValue_one]
    exact hcapital
  exact (not_lt_of_ge hvalue) (hN (S.stageStart (j + 1)) hNj)

/-- The strong success-exponent set of every scheduled stream is empty.
Exponents other than one vanish on positive prefixes; exponent one is
excluded by the enumerated-code endpoint bound. -/
theorem adsdBoundary_strongSuccessExponents_eq_empty
    {U : ℕ → Fin 2} (S : ADSDBoundaryDiagonalSchedule U) :
    finiteStateStrongSuccessExponents adsdBoundaryAlpha3 S.stream = ∅ := by
  ext s
  constructor
  · intro hs
    rcases hs with ⟨_hsnonneg, Q, hQ, G, hG, hstrong⟩
    let : Fintype Q := hQ
    by_cases heq : s = 1
    · subst s
      exact (adsdBoundary_no_strong_success_at_one S G hG) hstrong
    · exact adsdBoundary_not_galeSucceeds_of_exponent_ne_one
        S heq G hstrong.succeeds
  · simp

/-- Assuming the fixed schedule interface is satisfiable for every
supported-normal stream, the boundary law has raw finite-state dimension
one and strong dimension zero, in the reverse order to the unrestricted
full-support comparison. This is the Section IV boundary counterexample
recorded in the P06 errata. -/
theorem finiteStateDimension_gt_strongDimension_of_schedule
    (hSchedule : ∀ U : ℕ → Fin 2,
      IsWeightedNormal adsdBoundaryAlpha2 U →
        Nonempty (ADSDBoundaryDiagonalSchedule U)) :
    ∃ (α : LetterDistribution 3) (x : ℕ → Fin 3),
      finiteStateStrongDimension α x < finiteStateDimension α x := by
  obtain ⟨U, hU⟩ := adsdBoundary_exists_supported_normal
  obtain ⟨S⟩ := hSchedule U hU
  refine ⟨adsdBoundaryAlpha3, S.stream, ?_⟩
  change sInf (finiteStateStrongSuccessExponents adsdBoundaryAlpha3 S.stream) <
    sInf (finiteStateSuccessExponents adsdBoundaryAlpha3 S.stream)
  rw [adsdBoundary_strongSuccessExponents_eq_empty S,
    adsdBoundary_success_exponents_eq_singleton S]
  rw [Real.sInf_empty, csInf_singleton]
  exact zero_lt_one

end
end Agafonov
