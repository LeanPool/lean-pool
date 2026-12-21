/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.Dau24.Interface.Gibbs
public import LeanPool.KPZDirectedLandscape.Identification.Dau24.Mixture.Numerator
import LeanPool.KPZDirectedLandscape.Identification.Dau24.Toolkit.SubWindowCoupling

/-! # Outer-window avoidance is stochastically below full avoidance (DAU-MCJ, averaged form)

Dau24 Lemma 2.4 (dau 652–661), one line: a rate-2 Brownian bridge on `[-S, S]` conditioned to
avoid a wall only on `J = [-S, 0] ∪ [T, S]` is stochastically dominated by the bridge conditioned
to avoid it on all of `[-S, S]`. `jAvoid_lintegral_le_wallAvoid` is the averaged form, for
increasing measurable tests, of the ordered coupling `dau24_subwindow_le_full_wall_coupling`
(DAU24-PLAN §2.6, N5 and N7). -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace KPZIdentification.Dau24.Mixture

open PathLaws PathLaws.DL PathLaws.BrownianBridgeGibbs KPZIdentification.Dau24.Interface
  KPZIdentification.Dau24.Toolkit

private theorem lintegral_cond_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Set Ω)
    (φ : Ω → ℝ≥0∞) : ∫⁻ x, φ x ∂cond μ A = (μ A)⁻¹ * ∫⁻ x in A, φ x ∂μ := by
  rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]

/-- **DAU-MCJ, averaged.** For an increasing measurable `φ`, the mean of `φ` under the bridge
conditioned to avoid `g` on `J` is at most its mean under avoidance on the whole window. -/
theorem jAvoid_lintegral_le_wallAvoid {S T : ℝ} (hS : -S < S) (x y : ℝ) (g : C(ℝ, ℝ))
    (hx : g (-S) < x) (hy : g S < y) {φ : C(Icc (-S) S, ℝ) → ℝ≥0∞} (hφ : Measurable φ)
    (hmono : ∀ X X' : C(Icc (-S) S, ℝ), (∀ u, X u ≤ X' u) → φ X ≤ φ X') :
    ((brownianBridgeLaw hS x y (scaledPathLaw 2 standardWienerPathLaw) :
        Measure C(Icc (-S) S, ℝ)) (jAvoid S T g))⁻¹ *
      ∫⁻ X in jAvoid S T g, φ X
        ∂(brownianBridgeLaw hS x y (scaledPathLaw 2 standardWienerPathLaw) :
          Measure C(Icc (-S) S, ℝ)) ≤
    ((brownianBridgeLaw hS x y (scaledPathLaw 2 standardWienerPathLaw) :
        Measure C(Icc (-S) S, ℝ)) (wallAvoid (-S) S g))⁻¹ *
      ∫⁻ X in wallAvoid (-S) S g, φ X
        ∂(brownianBridgeLaw hS x y (scaledPathLaw 2 standardWienerPathLaw) :
          Measure C(Icc (-S) S, ℝ)) := by
  obtain ⟨Q, h1, h2, ho⟩ := dau24_subwindow_le_full_wall_coupling 2 (by norm_num) hS
    {u | u ≤ 0 ∨ T ≤ u} (isClosed_Iic.union isClosed_Ici) g g.continuous.continuousOn x y x y
    le_rfl le_rfl (fun _ => hx) (fun _ => hy) hx hy
  have hclosed : IsClosed {z : C(Icc (-S) S, ℝ) × C(Icc (-S) S, ℝ) | ∀ u, z.1 u ≤ z.2 u} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun u => isClosed_le
      ((continuous_eval_const u).comp continuous_fst)
      ((continuous_eval_const u).comp continuous_snd)
  have hord : ∀ᵐ z ∂(Q : Measure (C(Icc (-S) S, ℝ) × C(Icc (-S) S, ℝ))), ∀ u, z.1 u ≤ z.2 u :=
    (mem_ae_iff_prob_eq_one hclosed.measurableSet).2 ho
  rw [← lintegral_cond_eq, ← lintegral_cond_eq]
  calc ∫⁻ X, φ X ∂cond _ (jAvoid S T g) = ∫⁻ z, φ z.1 ∂(Q : Measure (C(Icc (-S) S, ℝ) × C(Icc (-S)
    S, ℝ))) := by
        rw [← lintegral_map hφ measurable_fst, ← ProbabilityMeasure.toMeasure_map, h1]; rfl
    _ ≤ ∫⁻ z, φ z.2 ∂(Q : Measure (C(Icc (-S) S, ℝ) × C(Icc (-S) S, ℝ))) :=
        lintegral_mono_ae (hord.mono fun z hz => hmono _ _ hz)
    _ = _ := by
        rw [← lintegral_map hφ measurable_snd, ← ProbabilityMeasure.toMeasure_map, h2]; rfl

end KPZIdentification.Dau24.Mixture

end
