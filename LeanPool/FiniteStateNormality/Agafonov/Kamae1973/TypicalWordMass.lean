/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.TypicalWordVariance
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Simultaneous mass of typical Bernoulli words

Chebyshev's inequality is applied to every word of every positive length at
most `R`.  A finite union bound and a sufficiently large ambient length then
show that the Bernoulli mass of the simultaneous typical set is at least
`1 - β`.  This is the finite typical-block estimate in Kamae (1973),
Theorem 3, p. 139.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open scoped BigOperators

/-- Bernoulli mass of the words that are simultaneously typical through order
`R`, as used in the typical-block step of Kamae (1973), Theorem 3, p. 139. -/
noncomputable def typicalWordMass {b : ℕ}
    (P : LetterDistribution b) (L R : ℕ) (β : ℝ) : ℝ := by
  classical
  exact finiteEventMass (bernoulliWordLaw P L) (IsTypicalWord P L R β)

private abbrev typicalConstraint (b R : ℕ) :=
  Σ r : Fin R, Fin (r.val + 1) → Fin b

private noncomputable def typicalVarianceConstant (b R : ℕ) : ℝ :=
  ∑ c : typicalConstraint b R,
    ((2 * (c.1.val + 1) - 1 : ℕ) : ℝ)

private noncomputable def centeredDeviationEvent
    {b L R : ℕ} (P : LetterDistribution b) (β : ℝ)
    (c : typicalConstraint b R) (u : Fin L → Fin b) : Prop :=
  β / 2 ≤
    |internalFrequency u c.2 -
      finiteExpectation (bernoulliWordLaw P L)
        (fun v => internalFrequency v c.2)|

private theorem finiteEventMass_mono
    {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (hp0 : ∀ ω, 0 ≤ p ω)
    (E F : Ω → Prop) [DecidablePred E] [DecidablePred F]
    (hEF : ∀ ω, E ω → F ω) :
    finiteEventMass p E ≤ finiteEventMass p F := by
  unfold finiteEventMass
  apply Finset.sum_le_sum
  intro ω _
  by_cases hE : E ω
  · have hF : F ω := hEF ω hE
    simp [hE, hF]
  · by_cases hF : F ω
    · simpa [hE, hF] using hp0 ω
    · simp [hE, hF]

private theorem exists_typical_length_bounds
    (b R Lmin : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∃ L : ℕ, Lmin ≤ L ∧ R ≤ L ∧ 0 < L ∧
      ((R - 1 : ℕ) : ℝ) / (L : ℝ) ≤ β / 2 ∧
      typicalVarianceConstant b R /
          ((L : ℝ) * β ^ 2) ≤ β := by
  let target : ℝ :=
    max (Lmin : ℝ)
      (max (R : ℝ)
        (max 1
          (max
            (2 * ((R - 1 : ℕ) : ℝ) / β)
            (typicalVarianceConstant b R / β ^ 3))))
  obtain ⟨L, hLtarget⟩ := exists_nat_gt target
  have hLminTarget : (Lmin : ℝ) ≤ target :=
    le_max_left _ _
  have hRTarget : (R : ℝ) ≤ target :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hOneTarget : (1 : ℝ) ≤ target :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hBiasTarget :
      2 * ((R - 1 : ℕ) : ℝ) / β ≤ target :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hVarianceTarget :
      typicalVarianceConstant b R / β ^ 3 ≤ target :=
    (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hLminReal : (Lmin : ℝ) < (L : ℝ) :=
    hLminTarget.trans_lt hLtarget
  have hRReal : (R : ℝ) < (L : ℝ) :=
    hRTarget.trans_lt hLtarget
  have hOneReal : (1 : ℝ) < (L : ℝ) :=
    hOneTarget.trans_lt hLtarget
  have hLminNat : Lmin < L := Nat.cast_lt.mp hLminReal
  have hRNat : R < L := Nat.cast_lt.mp hRReal
  have hLpos : 0 < L := by
    exact Nat.cast_pos.mp (zero_lt_one.trans hOneReal)
  have hLreal : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
  have hBiasStrict :
      2 * ((R - 1 : ℕ) : ℝ) / β < (L : ℝ) :=
    hBiasTarget.trans_lt hLtarget
  have hBiasMul :
      2 * ((R - 1 : ℕ) : ℝ) < (L : ℝ) * β :=
    (div_lt_iff₀ hβ).mp hBiasStrict
  have hBiasHalf :
      ((R - 1 : ℕ) : ℝ) / (L : ℝ) ≤ β / 2 := by
    apply (div_le_iff₀ hLreal).2
    calc
      ((R - 1 : ℕ) : ℝ) ≤ ((L : ℝ) * β) / 2 := by
        linarith only [hBiasMul]
      _ = (β / 2) * (L : ℝ) := by
        ring
  have hVarianceStrict :
      typicalVarianceConstant b R / β ^ 3 < (L : ℝ) :=
    hVarianceTarget.trans_lt hLtarget
  have hβcube : 0 < β ^ 3 := pow_pos hβ 3
  have hVarianceMul :
      typicalVarianceConstant b R < (L : ℝ) * β ^ 3 :=
    (div_lt_iff₀ hβcube).mp hVarianceStrict
  have hdenom : 0 < (L : ℝ) * β ^ 2 :=
    mul_pos hLreal (pow_pos hβ 2)
  have hVarianceBound :
      typicalVarianceConstant b R /
          ((L : ℝ) * β ^ 2) ≤ β := by
    apply (div_le_iff₀ hdenom).2
    calc
      typicalVarianceConstant b R ≤ (L : ℝ) * β ^ 3 :=
        le_of_lt hVarianceMul
      _ = β * ((L : ℝ) * β ^ 2) := by
        ring
  exact ⟨L, hLminNat.le, hRNat.le, hLpos, hBiasHalf,
    hVarianceBound⟩

open Classical in
private theorem centeredDeviationEvent_mass_le
    {b L R : ℕ} (P : LetterDistribution b)
    (hL : 0 < L) (hRL : R ≤ L)
    (β : ℝ) (hβ : 0 < β)
    (c : typicalConstraint b R) :
    finiteEventMass (bernoulliWordLaw P L)
        (centeredDeviationEvent (L := L) P β c) ≤
      ((2 * (c.1.val + 1) - 1 : ℕ) : ℝ) /
        ((L : ℝ) * β ^ 2) := by
  classical
  have hhalf : 0 < β / 2 := by
    linarith
  have hchebyshev :
      finiteEventMass (bernoulliWordLaw P L)
          (centeredDeviationEvent (L := L) P β c) ≤
        finiteVariance (bernoulliWordLaw P L)
            (fun u => internalFrequency u c.2) /
          (β / 2) ^ 2 := by
    change
      finiteEventMass (bernoulliWordLaw P L)
          (fun u =>
            β / 2 ≤
              |internalFrequency u c.2 -
                finiteExpectation (bernoulliWordLaw P L)
                  (fun v => internalFrequency v c.2)|) ≤
        finiteVariance (bernoulliWordLaw P L)
            (fun u => internalFrequency u c.2) /
          (β / 2) ^ 2
    exact
      finite_chebyshev
        (bernoulliWordLaw P L)
        (fun u => internalFrequency u c.2)
        (fun u => bernoulliWordLaw_nonneg P L u)
        (bernoulliWordLaw_sum P L)
        (hε := hhalf)
  have hrpos : 1 ≤ c.1.val + 1 := by
    omega
  have hrR : c.1.val + 1 ≤ R := by
    omega
  have hvariance :=
    overlapIndicator_variance P hL hrpos (hrR.trans hRL) c.2
  have hinv : 0 ≤ (((β / 2) ^ 2)⁻¹) :=
    inv_nonneg.mpr (sq_nonneg (β / 2))
  have hscaled :
      finiteVariance (bernoulliWordLaw P L)
            (fun u => internalFrequency u c.2) /
          (β / 2) ^ 2 ≤
        (((2 * (c.1.val + 1) - 1 : ℕ) : ℝ) /
            (4 * (L : ℝ))) /
          (β / 2) ^ 2 := by
    simpa [div_eq_mul_inv] using
      mul_le_mul_of_nonneg_right hvariance hinv
  calc
    finiteEventMass (bernoulliWordLaw P L)
        (centeredDeviationEvent (L := L) P β c) ≤
      finiteVariance (bernoulliWordLaw P L)
            (fun u => internalFrequency u c.2) /
          (β / 2) ^ 2 := hchebyshev
    _ ≤ (((2 * (c.1.val + 1) - 1 : ℕ) : ℝ) /
            (4 * (L : ℝ))) /
          (β / 2) ^ 2 := hscaled
    _ = ((2 * (c.1.val + 1) - 1 : ℕ) : ℝ) /
        ((L : ℝ) * β ^ 2) := by
      have hLne : (L : ℝ) ≠ 0 :=
        ne_of_gt (Nat.cast_pos.mpr hL)
      have hβne : β ≠ 0 := ne_of_gt hβ
      (field_simp [hLne, hβne]; ring)

private theorem not_isTypicalWord_imp_centeredDeviation
    {b L R : ℕ} (P : LetterDistribution b)
    (hL : 0 < L) (hRL : R ≤ L)
    {β : ℝ} (_hβ : 0 < β)
    (hbias : ((R - 1 : ℕ) : ℝ) / (L : ℝ) ≤ β / 2)
    (u : Fin L → Fin b)
    (hu : ¬ IsTypicalWord P L R β u) :
    ∃ c : typicalConstraint b R,
      centeredDeviationEvent (L := L) P β c u := by
  classical
  have hex :
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ R ∧
        ∃ w : Fin r → Fin b,
          β < |internalFrequency u w - P.wordMass (List.ofFn w)| := by
    simp only [IsTypicalWord, not_forall, not_le] at hu
    rcases hu with ⟨r, hrpos, hrR, w, hbad⟩
    exact ⟨r, hrpos, hrR, w, hbad⟩
  rcases hex with ⟨r, hrpos, hrR, w, hbad⟩
  obtain ⟨s, rfl⟩ :=
    Nat.exists_eq_add_one_of_ne_zero (by omega : r ≠ 0)
  let c : typicalConstraint b R :=
    ⟨⟨s, by omega⟩, w⟩
  refine ⟨c, ?_⟩
  have hbiasWord :=
    internalFrequency_expectation_bias P hL (by omega)
      (hrR.trans hRL) w
  have hbiasWord' :
      |finiteExpectation (bernoulliWordLaw P L)
          (fun v => internalFrequency v w) -
        P.wordMass (List.ofFn w)| ≤
        (s : ℝ) / (L : ℝ) := by
    simpa using hbiasWord
  have hsR : s ≤ R - 1 := by
    omega
  have hfrac :
      (s : ℝ) / (L : ℝ) ≤
        ((R - 1 : ℕ) : ℝ) / (L : ℝ) := by
    have hinvL : 0 ≤ ((L : ℝ)⁻¹) :=
      inv_nonneg.mpr (Nat.cast_pos.mpr hL).le
    simpa [div_eq_mul_inv] using
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsR) hinvL
  have hbiasHalf :
      |finiteExpectation (bernoulliWordLaw P L)
          (fun v => internalFrequency v w) -
        P.wordMass (List.ofFn w)| ≤ β / 2 :=
    hbiasWord'.trans (hfrac.trans hbias)
  have htriangle :=
    abs_sub_le
      (internalFrequency u w)
      (finiteExpectation (bernoulliWordLaw P L)
        (fun v => internalFrequency v w))
      (P.wordMass (List.ofFn w))
  have hcenter :
      β / 2 ≤
        |internalFrequency u w -
          finiteExpectation (bernoulliWordLaw P L)
            (fun v => internalFrequency v w)| := by
    linarith
  simpa [c, centeredDeviationEvent] using hcenter

open Classical in
private theorem atypical_mass_le
    {b L R : ℕ} (P : LetterDistribution b)
    (hL : 0 < L) (hRL : R ≤ L)
    {β : ℝ} (hβ : 0 < β)
    (hbias : ((R - 1 : ℕ) : ℝ) / (L : ℝ) ≤ β / 2)
    (hvariance :
      typicalVarianceConstant b R /
          ((L : ℝ) * β ^ 2) ≤ β) :
    finiteEventMass (bernoulliWordLaw P L)
        (fun u => ¬ IsTypicalWord P L R β u) ≤ β := by
  classical
  calc
    finiteEventMass (bernoulliWordLaw P L)
        (fun u => ¬ IsTypicalWord P L R β u) ≤
      finiteEventMass (bernoulliWordLaw P L)
        (fun u => ∃ c : typicalConstraint b R,
          centeredDeviationEvent (L := L) P β c u) := by
      exact finiteEventMass_mono
        (bernoulliWordLaw P L)
        (fun u => bernoulliWordLaw_nonneg P L u)
        (fun u => ¬ IsTypicalWord P L R β u)
        (fun u => ∃ c : typicalConstraint b R,
          centeredDeviationEvent (L := L) P β c u)
        (fun u hu =>
          not_isTypicalWord_imp_centeredDeviation
            P hL hRL hβ hbias u hu)
    _ ≤ ∑ c : typicalConstraint b R,
        finiteEventMass (bernoulliWordLaw P L)
          (centeredDeviationEvent (L := L) P β c) := by
      exact finiteEventMass_iUnion_le
        (bernoulliWordLaw P L)
        (fun u => bernoulliWordLaw_nonneg P L u)
        (fun c : typicalConstraint b R =>
          centeredDeviationEvent (L := L) P β c)
    _ ≤ ∑ c : typicalConstraint b R,
        ((2 * (c.1.val + 1) - 1 : ℕ) : ℝ) /
          ((L : ℝ) * β ^ 2) := by
      apply Finset.sum_le_sum
      intro c _
      exact centeredDeviationEvent_mass_le P hL hRL β hβ c
    _ = typicalVarianceConstant b R /
        ((L : ℝ) * β ^ 2) := by
      unfold typicalVarianceConstant
      simp only [div_eq_mul_inv]
      rw [Finset.sum_mul]
    _ ≤ β := hvariance

open Classical in
private theorem atypical_add_typicalWordMass
    {b L R : ℕ} (P : LetterDistribution b) (β : ℝ) :
    finiteEventMass (bernoulliWordLaw P L)
        (fun u => ¬ IsTypicalWord P L R β u) +
      typicalWordMass P L R β = 1 := by
  classical
  calc
    finiteEventMass (bernoulliWordLaw P L)
        (fun u => ¬ IsTypicalWord P L R β u) +
      typicalWordMass P L R β =
        ∑ u : Fin L → Fin b,
          ((if ¬ IsTypicalWord P L R β u
            then bernoulliWordLaw P L u else 0) +
           (if IsTypicalWord P L R β u
            then bernoulliWordLaw P L u else 0)) := by
      unfold typicalWordMass
      unfold finiteEventMass
      rw [Finset.sum_add_distrib]
    _ = ∑ u : Fin L → Fin b, bernoulliWordLaw P L u := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : IsTypicalWord P L R β u <;> simp [hu]
    _ = 1 := bernoulliWordLaw_sum P L

/-- For every positive tolerance below one, sufficiently long Bernoulli blocks
have simultaneous typical mass at least `1 - β`, with the deterministic edge
bias also at most `β`.  This is the finite typical-block estimate in Kamae
(1973), Theorem 3, p. 139. -/
theorem exists_large_typical_length {b : ℕ}
    (P : LetterDistribution b) (R : ℕ) (_hR : 1 ≤ R)
    (β : ℝ) (hβ : 0 < β) (_hβone : β < 1) (Lmin : ℕ) :
    ∃ L : ℕ, Lmin ≤ L ∧ R ≤ L ∧ 0 < L ∧
      ((R - 1 : ℕ) : ℝ) / (L : ℝ) ≤ β ∧
      1 - β ≤ typicalWordMass P L R β := by
  classical
  obtain ⟨L, hLmin, hRL, hL, hbias, hvariance⟩ :=
    exists_typical_length_bounds b R Lmin hβ
  have hatypical :=
    atypical_mass_le P hL hRL hβ hbias hvariance
  have hpartition :=
    atypical_add_typicalWordMass (L := L) (R := R) P β
  refine ⟨L, hLmin, hRL, hL, ?_, ?_⟩
  · linarith
  · linarith

/-- Positive mass of the simultaneous typical event supplies an actual typical
word.  This is the nonemptiness conclusion in the typical-block step of Kamae
(1973), Theorem 3, p. 139. -/
theorem exists_typicalWord {b L R : ℕ}
    (P : LetterDistribution b) (β : ℝ)
    (hmass : 0 < typicalWordMass P L R β) :
    ∃ u : Fin L → Fin b, IsTypicalWord P L R β u := by
  classical
  by_contra h
  have hnone :
      ∀ u : Fin L → Fin b, ¬ IsTypicalWord P L R β u := by
    simpa only [not_exists] using h
  have hzero : typicalWordMass P L R β = 0 := by
    unfold typicalWordMass finiteEventMass
    simp [hnone]
  linarith

end Agafonov.Kamae1973
