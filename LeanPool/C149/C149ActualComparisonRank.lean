/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149AlmostProjectiveEffect
public import LeanPool.C149.C149EffectAttainment

/-! Actual fixed-generator comparison optimizer and rank bound in Appendix D.
Compact attainment and zero-cost feasibility are discharged by the actual source
matrices. Invertibility is required only for equality of comparison/effect ranks. -/

@[expose] public section


noncomputable section
open Matrix Set
open scoped MatrixOrder ComplexOrder BigOperators
namespace C149.ActualComparisonRank
open C003B.BlockGap C149.ComparisonEffects C149.AlmostProjectiveEffect
open C149.DRE43ThresholdSupport C149.GeneralRateProfile C149.GeneralRateOperators
variable {H : Type*} [Fintype H] [DecidableEq H]

/-- The actual fixed-generator problem has an optimal almost-projective effect.
Neither primal attainment nor rank-smallness is a final hypothesis. -/
theorem exists_almostProjective_effect (tau G0 G1 B0 B1 : Matrix H H ℂ) (xi : ℝ)
    (htau : 0 ≤ tau) (hG0 : 0 ≤ G0) (hG1 : 0 ≤ G1)
    (hcomp : G0 * tau * G1 = 0) (hxi : 0 ≤ xi) :
    ∃ E : Matrix H H ℂ, Effect E ∧ X tau G0 G1 E≤xi ∧
      (∀ F : Matrix H H ℂ, Effect F → X tau G0 G1 F≤xi →
        Y tau B0 B1 F≤Y tau B0 B1 E) ∧
      AlmostProjective E ∧ E.rank+(1-E).rank≤Fintype.card H+1 := by
  obtain ⟨E,hE,hb,hm⟩ := exists_effect_maximizer tau G0 G1 B0 B1 xi htau hG0 hG1 hcomp hxi
  have hb' : rTr (E*N tau G0 G1)≤xi-rTr (tau*G1) := by
    rw [X_coordinates] at hb
    linarith
  have hm' : ∀ Q : Matrix H H ℂ, (0≤Q ∧ Q≤1) →
      rTr (Q*N tau G0 G1)≤xi-rTr (tau*G1) →
      rTr (Q*M tau B0 B1)≤rTr (E*M tau B0 B1) := by
    intro Q hQ hbQ
    have hbX : X tau G0 G1 Q≤xi := by rw [X_coordinates]; linarith
    have hy := hm Q hQ hbX
    simpa only [Y_coordinates,add_le_add_iff_left] using hy
  obtain ⟨Q,hQ,hbQ,hmQ,hap,hrank⟩ := exists_almostProjective_maximizer
    (N tau G0 G1) (M tau B0 B1) E (xi-rTr (tau*G1)) hE hb' hm'
  refine ⟨Q,hQ,?_,?_,hap,hrank⟩
  · rw [X_coordinates]; linarith
  · intro R hR hbR
    have hbR' : rTr (R*N tau G0 G1)≤xi-rTr (tau*G1) := by
      rw [X_coordinates] at hbR
      linarith
    have hh := hmQ R hR hbR'
    simpa only [Y_coordinates,add_le_add_iff_left] using hh

/-- Faithful congruence preserves the ordinary matrix rank exactly. -/
theorem rank_sandwich (tau E : Matrix H H ℂ) (htau : tau.PosDef) :
    (sandwich tau E).rank=E.rank := by
  have hi : IsUnit (CFC.sqrt tau).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (sqrt_isUnit tau htau)
  unfold sandwich
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hi,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hi]

/-- The source's two actual comparison blocks satisfy rank(C0)+rank(C1)≤n+1.
The helper is arbitrary faithful complex Hermitian and need not commute with E. -/
theorem exists_comparison_optimizer (tau G0 G1 B0 B1 : Matrix H H ℂ) (xi : ℝ)
    (htau : tau.PosDef) (hG0 : 0 ≤ G0) (hG1 : 0 ≤ G1)
    (hcomp : G0 * tau * G1 = 0) (hxi : 0 ≤ xi) :
    ∃ C : Matrix H H ℂ, (0≤C ∧ C≤tau) ∧
      rTr (C*G0)+rTr ((tau-C)*G1)≤xi ∧
      (∀ D : Matrix H H ℂ, (0≤D ∧ D≤tau) →
        rTr (D*G0)+rTr ((tau-D)*G1)≤xi →
        rTr (D*B0)+rTr ((tau-D)*B1)≤rTr (C*B0)+rTr ((tau-C)*B1)) ∧
      C.rank+(tau-C).rank≤Fintype.card H+1 ∧
      ∃ E : Matrix H H ℂ, Effect E ∧ AlmostProjective E ∧ C=sandwich tau E := by
  obtain ⟨E,hE,hb,hm,hap,hr⟩ := exists_almostProjective_effect tau G0 G1 B0 B1 xi
    htau.posSemidef.nonneg hG0 hG1 hcomp hxi
  refine ⟨sandwich tau E,sandwich_comparison tau E htau.posSemidef.nonneg hE,hb,?_,?_,
    ⟨E,hE,hap,rfl⟩⟩
  · intro D hD hbD
    let F := pullback tau D
    have hF : Effect F := pullback_effect tau D htau hD.1 hD.2
    have hs : sandwich tau F=D := sandwich_pullback tau D htau
    have hXF : X tau G0 G1 F≤xi := by simpa only [X,hs] using hbD
    simpa only [Y,hs] using hm F hF hXF
  · rw [←sandwich_complement tau E htau.posSemidef.nonneg,
      rank_sandwich tau E htau,rank_sandwich tau (1-E) htau]
    exact hr

/-- Literal native physical-output version, for arbitrary finite complex frames,
all ties and zero rates, and the source's weighted compatibility. -/
theorem exists_native_comparison_optimizer (tau : Matrix H H ℂ) (c alpha beta xi : ℝ)
    (htau : tau.PosDef) (hc : 0 ≤ c) (hc1 : c < 1) (hxi : 0 ≤ xi)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ)
    (hg0 : ∀ i, 0 ≤ g0 i) (hg1 : ∀ i, 0 ≤ g1 i)
    (hcap0 : ∀ i, g0 i ≤ beta) (hcap1 : ∀ i, g1 i ≤ alpha)
    (hcomp : rateMatrix F0 g0 * tau * rateMatrix F1 g1 = 0) :
    ∃ C : Matrix H H ℂ, C.PosSemidef ∧ (tau-C).PosSemidef ∧
      rTr (C*rateMatrix F0 g0)+rTr ((tau-C)*rateMatrix F1 g1)≤xi ∧
      (∀ D : Matrix H H ℂ, D.PosSemidef → (tau-D).PosSemidef →
        rTr (D*rateMatrix F0 g0)+rTr ((tau-D)*rateMatrix F1 g1)≤xi →
        physicalRateOutput D (tau-D) c beta F0 F1 g0 g1≤
          physicalRateOutput C (tau-C) c beta F0 F1 g0 g1) ∧
      C.rank+(tau-C).rank≤Fintype.card H+1 ∧
      ∃ E : Matrix H H ℂ, Effect E ∧ AlmostProjective E ∧ C=sandwich tau E := by
  have hG0 : 0≤rateMatrix F0 g0 := (rateMatrix_bounds F0 g0 beta hg0 hcap0).1.nonneg
  have hG1 : 0≤rateMatrix F1 g1 := (rateMatrix_bounds F1 g1 alpha hg1 hcap1).1.nonneg
  obtain ⟨C,hC,hb,hm,hr,hap⟩ := exists_comparison_optimizer tau
    (rateMatrix F0 g0) (rateMatrix F1 g1)
    (B0 c beta F0 F1 g0 g1) (B1 c beta F0 F1 g0 g1) xi htau hG0 hG1 hcomp hxi
  refine ⟨C,hC.1.posSemidef,(sub_nonneg.mpr hC.2).posSemidef,hb,?_,hr,hap⟩
  intro D hD0 hD1 hbD
  rw [physicalRateOutput_eq_trace_B D (tau-D) c beta hc hc1,
    physicalRateOutput_eq_trace_B C (tau-C) c beta hc hc1]
  exact hm D ⟨hD0.nonneg,sub_nonneg.mp hD1.nonneg⟩ hbD

end C149.ActualComparisonRank
