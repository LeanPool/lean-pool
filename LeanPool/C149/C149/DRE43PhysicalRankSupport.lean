/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.DRE43RankEnvelope
public import LeanPool.C149.C149.DRE43RateSupport
public import LeanPool.C149.C149.ProjectionPlaneNormalForm
public import Mathlib.Tactic

/-! C149/C003-B DRE43 literal physical rate-output upper support at each
actual positive-rate mode count. This proves only the upper half of native
Proposition 43.4; physical sharpness and all-input equality remain separate. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder BigOperators

namespace C149.DRE43PhysicalRankSupport
open C149.DRE43ThresholdSupport C149.DRE43RankEnvelope C149.ScalarSupportMax
open C149.HelperPlaneWhitening C149.ProjectionPlaneInterface
open C149.ProjectionPlaneNormalForm C149.TwoEigenvalueGeometricWrapper
open C149DRE43RankCount C003B.BlockGap

/-- Every physically compatible finite rate tuple is upper-bounded by the
rank-stratified source support. The full weighted complement is explicit;
the actual paired normal form is derived, not assumed. The closed lambda=a,
delta=0 point is the labeled continuous endpoint extension of S_lambda. -/
theorem physical_rate_output_le_rankEnvelope
    {N : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (hN : 0 < N) (p q c alpha beta lambda : ℝ)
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
    (hCsum : C₀ + C₁ = repeatedHelper N p q)
    (F : Matrix (Fin N ⊕ Fin N) I ℂ) (hF : Fᴴ * F = 1)
    (hComp : FullWeightedComplement (repeatedHelper N p q) F
      (cutFrame E₁ (rateCut gamma₁ 0))) :
    physicalRateOutput C₀ C₁ c beta E₀ E₁ gamma₀ gamma₁ -
      lambda*rTr (C₀*rateMatrix E₀ gamma₀+C₁*rateMatrix E₁ gamma₁) ≤
      rankEnvelope N (rateCut gamma₁ 0).card alpha beta (1-c^2-lambda)
        (supportMax p q c alpha beta lambda (hq.trans hqp) hq hpq1 hc hc1) := by
  let W := cutFrame E₁ (rateCut gamma₁ 0)
  have hp : 0<p := hq.trans hqp
  have hW : Wᴴ*W=1 := cutFrame_isometry E₁ (rateCut gamma₁ 0)
  have hdelta := repeated_delta_nonneg p q c hq hqp hc hc1
  have hla : lambda≤1-c^2 := by linarith
  have hTau : (repeatedHelper N p q).PosDef :=
    repeatedHelper_posDef N hN p q hp hq
  have hP := whitenedProjection_orthogonal (repeatedHelper N p q) W hTau hW
  obtain ⟨d⟩ := (actual_two_projection_decomposition N
    (whitenedProjection (repeatedHelper N p q) W) hP.1 hP.2)
  have hrate := repeated_rate_support N hN p q c alpha beta lambda
    hq hqp hc hc1 halpha hbeta hlambda hmargin E₀ E₁
    gamma₀ gamma₁ hgamma₀ hgamma₁ hcap₀ hcap₁ hcompat
    C₀ C₁ hC₀ hC₁ hCsum F hF hComp
  have hobj := actual_objective_le_rankEnvelope hN p q hp hq hqp
    hpq1 c alpha beta lambda hc hc1 hbeta.le hla F W hF hW hComp d
  have hmode : W.rank=(rateCut gamma₁ 0).card := by
    rw [frame_rank W hW]
    simp
  change _ ≤ C149.DRE43Completion.objective (repeatedHelper N p q)
    c alpha beta lambda F W at hrate
  rw [hmode] at hobj
  exact hrate.trans hobj

/-- The source high-rank envelope is no larger than the full-rank one.
This is a support upper-envelope comparison, not physical sharpness. -/
theorem rankEnvelope_high_le_full_at_source
    {N j : ℕ} (hN : 0 < N) (hNj : N ≤ j)
    (p q c alpha beta lambda : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hqp : q < p) (hpq1 : p + q = 1)
    (hc : 0 ≤ c) (hc1 : c < 1)
    (hba : alpha ≤ beta) (hla : lambda ≤ 1 - c ^ 2) :
    rankEnvelope N j alpha beta (1-c^2-lambda)
      (supportMax p q c alpha beta lambda hp hq hpq1 hc hc1) ≤
    rankEnvelope N N alpha beta (1-c^2-lambda)
      (supportMax p q c alpha beta lambda hp hq hpq1 hc hc1) := by
  have hS := (supportMax_rank_premises p q c alpha beta lambda
    hp hq hqp.le hpq1 hc hc1 hba (by simpa [aValue] using hla)).2
  exact rank_envelope_le_full alpha beta (1-c^2-lambda)
    (supportMax p q c alpha beta lambda hp hq hpq1 hc hc1)
    hN hNj (by simpa [aValue] using hS)

end C149.DRE43PhysicalRankSupport
