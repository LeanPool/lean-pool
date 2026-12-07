/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.DimensionBaseline
public import LeanPool.FiniteStateNormality.Agafonov.WeightedSchnorrStimm
public import LeanPool.FiniteStateNormality.Agafonov.DivergenceCharacterization

/-!
# Weighted normality and finite-state dimension one

The dimension in this file is the existing infimum over actual finite-state
alpha-gales with rational wagers. Full support and an alphabet with at least two
letters are explicit. The reverse implication uses ordinary dimension only.
-/

@[expose] public section


namespace Agafonov
open Filter Topology
open scoped ENNReal
noncomputable section

namespace WeightedGambler
variable {b : ℕ} {α : LetterDistribution b} {Q : Type*}

/-- At exponents at most one, gale capital does not exceed fair capital. -/
theorem galeValue_le_capital (G : WeightedGambler α Q) {s : ℝ} (hs : s ≤ 1)
    (q : Q) (w : List (Fin b)) : G.galeValue s q w ≤ G.capital q w := by
  exact mul_le_of_le_one_left (G.capital_nonneg q w)
    (Real.rpow_le_one (α.wordMass_nonneg w) (α.wordMass_le_one w) (sub_nonneg.mpr hs))

/-- Normal input precludes even ordinary gale success at every exponent at most
one. The capital bound applies to arbitrary real nonnegative fair factors. -/
theorem not_galeSucceeds_of_normal [Finite Q] (G : WeightedGambler α Q)
    (hα : α.FullSupport) {x : ℕ → Fin b} (hx : IsWeightedNormal α x)
    {s : ℝ} (hs : s ≤ 1) : ¬ G.GaleSucceeds s x := by
  let := Fintype.ofFinite Q
  obtain ⟨C, N, hN⟩ := G.eventually_bounded_of_dichotomy x
    (G.schnorr_stimm_dichotomy hα hx)
  intro h
  obtain ⟨n, hn, hg⟩ := h C N
  exact (not_lt_of_ge ((G.galeValue_le_capital hs _ _).trans (hN n hn))) hg

end WeightedGambler

/-- Every successful rational finite-state exponent on a normal sequence exceeds
one; nonemptiness from the baseline makes the real infimum legitimate. -/
theorem one_le_finiteStateDimension_of_normal {b : ℕ} (hb : 2 ≤ b)
    (α : LetterDistribution b) (hα : α.FullSupport) {x : ℕ → Fin b}
    (hx : IsWeightedNormal α x) : 1 ≤ finiteStateDimension α x := by
  apply le_csInf (finiteStateSuccessExponents_nonempty hb α hα x)
  rintro s ⟨_, Q, hQ, G, _, hg⟩
  exact (lt_of_not_ge (fun hs => G.not_galeSucceeds_of_normal hα hx hs hg)).le

/-- Weighted normality forces the existing ordinary finite-state dimension to be
one, with no additional success-set or gambler-existence premise. -/
theorem finiteStateDimension_eq_one_of_normal {b : ℕ} (hb : 2 ≤ b)
    (α : LetterDistribution b) (hα : α.FullSupport) {x : ℕ → Fin b}
    (hx : IsWeightedNormal α x) : finiteStateDimension α x = 1 :=
  le_antisymm (finiteStateDimension_le_one hb α hα x)
    (one_le_finiteStateDimension_of_normal hb α hα hx)

/-- Positive divergence of a nonnormal input yields a strict ordinary-dimension
gap. Finiteness is proved before taking the real projection of divergence. -/
theorem finiteStateDimension_lt_one_of_not_normal {b : ℕ} (hb : 2 ≤ b)
    (α : LetterDistribution b) (hα : α.FullSupport) (x : ℕ → Fin b)
    (hx : ¬ IsWeightedNormal α x) : finiteStateDimension α x < 1 := by
  have hD := upperDivergence_pos_of_not_normal α hα x hx
  have hfin : upperDivergence x α ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (upperDivergence_le_maxLetterInformation hb α hα x)
  have hDpos : 0 < (upperDivergence x α).toReal :=
    ENNReal.toReal_pos_iff.mpr ⟨hD, lt_top_iff_ne_top.mpr hfin⟩
  have hgap := div_pos hDpos (α.maxLetterInformation_pos hα hb)
  exact (finiteStateDimension_le_one_sub_divergence_all hb α hα x).trans_lt (by linarith)

/-- Dimension one is equivalent to weighted normality for the actual rational
finite-state alpha-gales. This is an ordinary-dimension characterization. -/
theorem finiteStateDimension_eq_one_iff_normal {b : ℕ} (hb : 2 ≤ b)
    (α : LetterDistribution b) (hα : α.FullSupport) (x : ℕ → Fin b) :
    finiteStateDimension α x = 1 ↔ IsWeightedNormal α x := by
  constructor
  · intro h
    by_contra hx
    exact (ne_of_lt (finiteStateDimension_lt_one_of_not_normal hb α hα x hx)) h
  · exact finiteStateDimension_eq_one_of_normal hb α hα

/-- The complementary strict-dimension characterization. -/
theorem finiteStateDimension_lt_one_iff_not_normal {b : ℕ} (hb : 2 ≤ b)
    (α : LetterDistribution b) (hα : α.FullSupport) (x : ℕ → Fin b) :
    finiteStateDimension α x < 1 ↔ ¬ IsWeightedNormal α x := by
  constructor
  · intro h hx
    exact (ne_of_lt h) (finiteStateDimension_eq_one_of_normal hb α hα hx)
  · exact finiteStateDimension_lt_one_of_not_normal hb α hα x

/-- Strong success implies ordinary success; the nonempty strong exponent set
lets this inclusion pass to the real infima in the expected direction. -/
theorem finiteStateDimension_le_finiteStateStrongDimension {b : ℕ} (hb : 2 ≤ b)
    (α : LetterDistribution b) (hα : α.FullSupport) (x : ℕ → Fin b) :
    finiteStateDimension α x ≤ finiteStateStrongDimension α x := by
  apply le_csInf (finiteStateStrongSuccessExponents_nonempty hb α hα x)
  rintro s ⟨hs, Q, hQ, G, hr, hg⟩
  exact finiteStateDimension_le_of_mem ⟨hs, Q, hQ, G, hr, hg.succeeds⟩

/-- Normality also implies strong dimension one. No converse for strong dimension
is asserted. -/
theorem finiteStateStrongDimension_eq_one_of_normal {b : ℕ} (hb : 2 ≤ b)
    (α : LetterDistribution b) (hα : α.FullSupport) {x : ℕ → Fin b}
    (hx : IsWeightedNormal α x) : finiteStateStrongDimension α x = 1 := by
  apply le_antisymm (finiteStateStrongDimension_le_one hb α hα x)
  rw [← finiteStateDimension_eq_one_of_normal hb α hα hx]
  exact finiteStateDimension_le_finiteStateStrongDimension hb α hα x

/-- The uniform specialization recovers classical base-`b` normality. -/
theorem finiteStateDimension_uniform_eq_one_iff_normal {b : ℕ} (hb : 2 ≤ b)
    (x : ℕ → Fin b) :
    finiteStateDimension (LetterDistribution.uniform b (by omega)) x = 1 ↔ IsNormal x := by
  have hα : (LetterDistribution.uniform b (by omega)).FullSupport := by
    intro a
    change 0 < (b : ℝ)⁻¹
    positivity
  exact (finiteStateDimension_eq_one_iff_normal hb _ hα x).trans
    (isWeightedNormal_uniform_iff (by omega) x)

/-- In particular, binary normality is exactly finite-state dimension one for the
uniform binary source and the existing rational-wager finite-state definition. -/
theorem finiteStateDimension_binary_eq_one_iff_normal (x : ℕ → Fin 2) :
    finiteStateDimension (LetterDistribution.uniform 2 (by decide)) x = 1 ↔ IsNormal x :=
  finiteStateDimension_uniform_eq_one_iff_normal (by decide) x

end
end Agafonov
