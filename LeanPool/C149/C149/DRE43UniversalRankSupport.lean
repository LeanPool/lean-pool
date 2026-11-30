/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.DRE43PhysicalRankSupport
public import LeanPool.C149.C149.ComplementExist

/-! C149 / C003-B DRE43 upper support for every compatible finite-rate tuple.
The source's weighted-complement frame is constructed here. This is the upper
bound only; physical sharpness and the all-input optimizer are separate. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.DRE43UniversalRankSupport
open C149.DRE43PhysicalRankSupport C149.ComplementExist
open C149.DRE43ThresholdSupport C149.ScalarSupportMax
open C149.HelperPlaneWhitening C149.TwoEigenvalueGeometricWrapper
open C149DRE43RankCount C003B.BlockGap

/-- The physical rank-stratified upper bound needs no supplied complement:
an isometric full weighted complement exists for the actual positive-rate
cut frame, including empty and full cuts. The closed `lambda=a, delta=0`
case extends the source's printed open-range scalar definition. -/
theorem physical_rate_output_le_rankEnvelope_all
    {N : ℕ} (hN : 0 < N) (p q c alpha beta lambda : ℝ)
    (hq : 0 < q) (hqp : q < p) (hpq1 : p + q = 1)
    (hc : 0 ≤ c) (hc1 : c < 1)
    (halpha : 0 < alpha) (hbeta : alpha < beta) (hlambda : 0 ≤ lambda)
    (hmargin : lambda ≤ 1 - c ^ 2 - C149.DRE43TraceScalar.chi (p / q) *
      ((1 - c ^ 2) / (1 - c ^ 2 * ((p - q) / (p + q)) ^ 2) - (1 - c ^ 2)))
    (E₀ E₁ : Matrix.unitaryGroup (Fin N ⊕ Fin N) ℂ)
    (gamma₀ gamma₁ : (Fin N ⊕ Fin N) → ℝ)
    (hgamma₀ : ∀ i, 0 ≤ gamma₀ i) (hgamma₁ : ∀ i, 0 ≤ gamma₁ i)
    (hcap₀ : ∀ i, gamma₀ i ≤ beta) (hcap₁ : ∀ i, gamma₁ i ≤ alpha)
    (hcompat : rateMatrix E₀ gamma₀ * repeatedHelper N p q * rateMatrix E₁ gamma₁ = 0)
    (C₀ C₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef)
    (hCsum : C₀ + C₁ = repeatedHelper N p q) :
    physicalRateOutput C₀ C₁ c beta E₀ E₁ gamma₀ gamma₁ -
      lambda*rTr (C₀*rateMatrix E₀ gamma₀+C₁*rateMatrix E₁ gamma₁) ≤
      rankEnvelope N (rateCut gamma₁ 0).card alpha beta (1-c^2-lambda)
        (supportMax p q c alpha beta lambda (hq.trans hqp) hq hpq1 hc hc1) := by
  let W := cutFrame E₁ (rateCut gamma₁ 0)
  obtain ⟨m, F, hF, hComp⟩ :=
    exists_full_weighted_complement (repeatedHelper N p q) W
  exact physical_rate_output_le_rankEnvelope hN p q c alpha beta lambda
    hq hqp hpq1 hc hc1 halpha hbeta hlambda hmargin E₀ E₁
    gamma₀ gamma₁ hgamma₀ hgamma₁ hcap₀ hcap₁ hcompat
    C₀ C₁ hC₀ hC₁ hCsum F hF hComp

/-- For a nonnegative spectral rate list, the native positive-rate mode count
is exactly the matrix rank of the label generator. -/
theorem rateMatrix_rank_eq_positive_cut
    {k : Type*} [Fintype k] [DecidableEq k]
    (E : Matrix.unitaryGroup k ℂ) (gamma : k → ℝ)
    (hgamma : ∀ i, 0 ≤ gamma i) :
    (rateMatrix E gamma).rank = (rateCut gamma 0).card := by
  classical
  have hEadj : IsUnit ((E : Matrix k k ℂ)ᴴ).det :=
    Matrix.isUnit_det_of_left_inverse (Unitary.coe_mul_star_self E)
  unfold rateMatrix
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hEadj]
  rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ (UnitaryGroup.det_isUnit E)]
  rw [Matrix.rank_diagonal]
  rw [Fintype.card_subtype]
  change (Finset.univ.filter (fun i => (gamma i : ℂ) ≠ 0)).card =
    (rateCut gamma 0).card
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, rateCut]
  constructor
  · intro hi
    have hreal : gamma i ≠ 0 := by exact_mod_cast hi
    rcases eq_or_lt_of_le (hgamma i) with hzero | hpos
    · exact False.elim (hreal hzero.symm)
    · exact hpos
  · intro hi
    exact_mod_cast hi.ne'

/-- Native Proposition 43.4's mode count is the rank of the actual label-one
rate generator. This remains an upper support theorem; sharpness is separate. -/
theorem physical_rate_output_le_generator_rankEnvelope
    {N : ℕ} (hN : 0 < N) (p q c alpha beta lambda : ℝ)
    (hq : 0 < q) (hqp : q < p) (hpq1 : p + q = 1)
    (hc : 0 ≤ c) (hc1 : c < 1)
    (halpha : 0 < alpha) (hbeta : alpha < beta) (hlambda : 0 ≤ lambda)
    (hmargin : lambda ≤ 1 - c ^ 2 - C149.DRE43TraceScalar.chi (p / q) *
      ((1 - c ^ 2) / (1 - c ^ 2 * ((p - q) / (p + q)) ^ 2) - (1 - c ^ 2)))
    (E₀ E₁ : Matrix.unitaryGroup (Fin N ⊕ Fin N) ℂ)
    (gamma₀ gamma₁ : (Fin N ⊕ Fin N) → ℝ)
    (hgamma₀ : ∀ i, 0 ≤ gamma₀ i) (hgamma₁ : ∀ i, 0 ≤ gamma₁ i)
    (hcap₀ : ∀ i, gamma₀ i ≤ beta) (hcap₁ : ∀ i, gamma₁ i ≤ alpha)
    (hcompat : rateMatrix E₀ gamma₀ * repeatedHelper N p q * rateMatrix E₁ gamma₁ = 0)
    (C₀ C₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef)
    (hCsum : C₀ + C₁ = repeatedHelper N p q) :
    physicalRateOutput C₀ C₁ c beta E₀ E₁ gamma₀ gamma₁ -
      lambda*rTr (C₀*rateMatrix E₀ gamma₀+C₁*rateMatrix E₁ gamma₁) ≤
      rankEnvelope N (rateMatrix E₁ gamma₁).rank alpha beta (1-c^2-lambda)
        (supportMax p q c alpha beta lambda (hq.trans hqp) hq hpq1 hc hc1) := by
  rw [rateMatrix_rank_eq_positive_cut E₁ gamma₁ hgamma₁]
  exact physical_rate_output_le_rankEnvelope_all hN p q c alpha beta lambda
    hq hqp hpq1 hc hc1 halpha hbeta hlambda hmargin E₀ E₁
    gamma₀ gamma₁ hgamma₀ hgamma₁ hcap₀ hcap₁ hcompat
    C₀ C₁ hC₀ hC₁ hCsum

end C149.DRE43UniversalRankSupport
