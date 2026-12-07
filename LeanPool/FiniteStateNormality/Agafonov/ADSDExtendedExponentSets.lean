/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.ADSDExtendedGale

/-!
# Extended-real finite-state exponent sets

This module defines the rational finite-state success exponent sets using
the extended-real gale, and takes their infima in the complete lattice of
extended nonnegative reals. Strong success implies ordinary success, so
the corresponding extended dimensions satisfy the expected order. Under
full support, the exponent sets agree with the original real-valued sets.

Reference: Huang, Lutz, Mayordomo and Stull, Asymptotic Divergences and
Strong Dichotomy, IEEE Transactions on Information Theory (2021),
Section IV; the extended-real boundary convention is the P06 erratum.
-/

@[expose] public section



namespace Agafonov

open scoped ENNReal

noncomputable section

/-- The extended-real success exponents witnessed by rational-wager
finite-state gamblers. The state type and its finite instance are chosen
once for the whole stream, as in the source definition in Section IV of
Huang–Lutz–Mayordomo–Stull, Asymptotic Divergences and Strong Dichotomy. -/
def extendedFiniteStateSuccessExponents {b : ℕ}
    (α : LetterDistribution b) (x : ℕ → Fin b) : Set ℝ :=
  {s | 0 ≤ s ∧ ∃ (Q : Type) (_ : Fintype Q)
    (G : WeightedGambler α Q), G.RationalWagers ∧
    G.ExtendedGaleSucceeds s x}

/-- The extended-real strong-success exponents witnessed by
rational-wager finite-state gamblers. The quantification matches the
ordinary finite-state exponent set in Section IV of
Huang–Lutz–Mayordomo–Stull, Asymptotic Divergences and Strong Dichotomy. -/
def extendedFiniteStateStrongSuccessExponents {b : ℕ}
    (α : LetterDistribution b) (x : ℕ → Fin b) : Set ℝ :=
  {s | 0 ≤ s ∧ ∃ (Q : Type) (_ : Fintype Q)
    (G : WeightedGambler α Q), G.RationalWagers ∧
    G.ExtendedGaleSucceedsStrongly s x}

/-- The extended-real finite-state dimension is the infimum in ENNReal
of the image of the success exponent set under ENNReal.ofReal.
This is the extended-real version of the Section IV dimension. -/
noncomputable def extendedFiniteStateDimension {b : ℕ}
    (α : LetterDistribution b) (x : ℕ → Fin b) : ℝ≥0∞ :=
  sInf (ENNReal.ofReal '' extendedFiniteStateSuccessExponents α x)

/-- The extended-real strong finite-state dimension is the infimum in
ENNReal of the image of the strong-success exponent set under
ENNReal.ofReal, following the Section IV strong dimension. -/
noncomputable def extendedFiniteStateStrongDimension {b : ℕ}
    (α : LetterDistribution b) (x : ℕ → Fin b) : ℝ≥0∞ :=
  sInf (ENNReal.ofReal '' extendedFiniteStateStrongSuccessExponents α x)

/-- Every strong-success exponent is an ordinary success exponent.
This follows by applying the strong-to-ordinary success implication to
the witnessing gambler; compare the success notions in Section IV of
Huang–Lutz–Mayordomo–Stull. -/
theorem extendedFiniteStateStrongSuccessExponents_subset
    {b : ℕ} (α : LetterDistribution b) (x : ℕ → Fin b) :
    extendedFiniteStateStrongSuccessExponents α x ⊆
      extendedFiniteStateSuccessExponents α x := by
  intro s hs
  rcases hs with ⟨hs_nonneg, Q, hQ, G, hrat, hstrong⟩
  exact ⟨hs_nonneg, Q, hQ, G, hrat, hstrong.succeeds⟩

/-- The extended-real finite-state dimension is nonnegative, including
when its exponent set is empty (whose infimum in ENNReal is infinity).
This is the order-theoretic nonnegativity of the Section IV dimension.
Huang, Lutz, Mayordomo, Stull (2021), ADSD, IV-baseline (part). -/
theorem extendedFiniteStateDimension_nonneg
    {b : ℕ} (α : LetterDistribution b) (x : ℕ → Fin b) :
    0 ≤ extendedFiniteStateDimension α x :=
  bot_le

/-- The extended-real strong finite-state dimension is nonnegative,
including the empty-exponent-set case. This is the order-theoretic
nonnegativity of the Section IV strong dimension.
Huang, Lutz, Mayordomo, Stull (2021), ADSD, IV-baseline (part). -/
theorem extendedFiniteStateStrongDimension_nonneg
    {b : ℕ} (α : LetterDistribution b) (x : ℕ → Fin b) :
    0 ≤ extendedFiniteStateStrongDimension α x :=
  bot_le

/-- Strong-success exponents form a subset of ordinary success
exponents, so taking the two ENNReal infima gives the dimension
comparison from Section IV of Huang–Lutz–Mayordomo–Stull.
Huang, Lutz, Mayordomo, Stull (2021), ADSD, IV-baseline (part). -/
theorem extendedFiniteStateDimension_le_strong
    {b : ℕ} (α : LetterDistribution b) (x : ℕ → Fin b) :
    extendedFiniteStateDimension α x ≤
      extendedFiniteStateStrongDimension α x := by
  apply le_sInf
  intro y hy
  rcases hy with ⟨s, hs, rfl⟩
  exact sInf_le
    ⟨s, extendedFiniteStateStrongSuccessExponents_subset α x hs, rfl⟩

/-- Under full support, the extended-real success exponent set agrees
with the original real-valued success exponent set of Section IV.
The pointwise bridge is
WeightedGambler.extendedGaleSucceeds_iff_of_fullSupport. -/
theorem extendedFiniteStateSuccessExponents_eq_finiteStateSuccessExponents_of_fullSupport
    {b : ℕ} (α : LetterDistribution b) (x : ℕ → Fin b)
    (hα : α.FullSupport) :
    extendedFiniteStateSuccessExponents α x =
      finiteStateSuccessExponents α x := by
  ext s
  simp only [extendedFiniteStateSuccessExponents, finiteStateSuccessExponents,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hs_nonneg, Q, hQ, G, hrat, hsuccess⟩
    exact ⟨hs_nonneg, Q, hQ, G, hrat,
      (G.extendedGaleSucceeds_iff_of_fullSupport hα s x).mp hsuccess⟩
  · rintro ⟨hs_nonneg, Q, hQ, G, hrat, hsuccess⟩
    exact ⟨hs_nonneg, Q, hQ, G, hrat,
      (G.extendedGaleSucceeds_iff_of_fullSupport hα s x).mpr hsuccess⟩

/-- Under full support, the extended-real strong-success exponent set
agrees with the original real-valued strong-success exponent set of
Section IV. The pointwise bridge is
WeightedGambler.extendedGaleSucceedsStrongly_iff_of_fullSupport. -/
theorem extendedStrongSuccessExponents_eq_of_fullSupport
    {b : ℕ} (α : LetterDistribution b) (x : ℕ → Fin b)
    (hα : α.FullSupport) :
    extendedFiniteStateStrongSuccessExponents α x =
      finiteStateStrongSuccessExponents α x := by
  ext s
  simp only [extendedFiniteStateStrongSuccessExponents,
    finiteStateStrongSuccessExponents, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hs_nonneg, Q, hQ, G, hrat, hsuccess⟩
    exact ⟨hs_nonneg, Q, hQ, G, hrat,
      (G.extendedGaleSucceedsStrongly_iff_of_fullSupport hα s x).mp hsuccess⟩
  · rintro ⟨hs_nonneg, Q, hQ, G, hrat, hsuccess⟩
    exact ⟨hs_nonneg, Q, hQ, G, hrat,
      (G.extendedGaleSucceedsStrongly_iff_of_fullSupport hα s x).mpr hsuccess⟩

end
end Agafonov
