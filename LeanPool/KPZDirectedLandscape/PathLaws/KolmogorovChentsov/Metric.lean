/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Bases
public import Mathlib.Topology.UniformSpace.Cauchy
import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.Metric.CountableBound
import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.Metric.Transfer
import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.Metric.Extension
import Mathlib.Tactic

/-!
# Metric Kolmogorov–Chentsov continuity

Krätschmer–Urusov, Theorem 1.1: a metric entropy estimate and increment
moments give a continuous modification with quantitative Hölder moment bounds.
-/

@[expose] public section

namespace PathLaws

open MeasureTheory
open scoped ENNReal NNReal

universe u v w

/-- Metric Kolmogorov–Chentsov continuity with Hölder moment bounds and
a constant independent of the index space (Krätschmer–Urusov, Theorem 1.1). -/
theorem kolmogorov_chentsov_metric :
    ∀ C₀ Q ν q : ℝ, 0 < C₀ → 0 < Q → 0 < ν → Q < q →
    ∃ L : ℝ → ℝ → ℝ,
    ∀ (Θ : Type u) [MetricSpace Θ], TotallyBounded (Set.univ : Set Θ) →
      (∀ η : ℝ≥0, 0 < η → (η : ℝ) ≤ Metric.diam (Set.univ : Set Θ) →
        (Metric.coveringNumber η (Set.univ : Set Θ) : ℝ≥0∞) ≤
          ENNReal.ofReal (C₀ * (η : ℝ) ^ (-Q))) →
    ∀ (S : Type v) [MetricSpace S] [CompleteSpace S] [TopologicalSpace.SeparableSpace S]
      [MeasurableSpace S] [BorelSpace S],
    ∀ (Ω : Type w) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
    ∀ X : Θ → Ω → S, (∀ u, Measurable (X u)) →
    ∀ A : ℝ, 0 < A →
      (∀ u v : Θ,
        ∫⁻ ω, ENNReal.ofReal (dist (X u ω) (X v ω) ^ ν) ∂μ ≤
          ENNReal.ofReal (A * dist u v ^ q)) →
      ∃ Y : Θ → Ω → S,
        (∀ u, Measurable (Y u)) ∧
        (∀ u, ∀ᵐ ω ∂μ, Y u ω = X u ω) ∧
        (∀ ω, ∀ θ ∈ Set.Ioo 0 ((q - Q) / ν), ∃ K : ℝ, ∀ u v : Θ,
          dist (Y u ω) (Y v ω) ≤ K * dist u v ^ θ) ∧
        ∀ θ ∈ Set.Ioo 0 ((q - Q) / ν),
          ∫⁻ ω, (⨆ (u : Θ) (v : Θ) (_ : u ≠ v),
              ENNReal.ofReal (dist (Y u ω) (Y v ω) ^ ν / dist u v ^ (θ * ν))) ∂μ ≤
            ENNReal.ofReal (A * L θ (Metric.diam (Set.univ : Set Θ))) := by
  intro C₀ Q ν q hC₀ hQ hν hQq
  obtain ⟨L, hL⟩ := kc_metric_countable_bound C₀ Q ν q hC₀ hQ hν hQq
  refine ⟨L, ?_⟩
  intro Θ _ hTB hcov S _ _ _ _ _ Ω _ μ _ X hX A hA hmom
  have hsep : TopologicalSpace.SeparableSpace Θ :=
    TopologicalSpace.isSeparable_univ_iff.mp hTB.isSeparable
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense Θ
  have hc : 0 < (q - Q) / ν := div_pos (by linarith) hν
  obtain ⟨θs, hθs, hcof⟩ := exists_seq_Ioo_cofinal hc
  have hfin : ∀ j, ∫⁻ ω, (⨆ (u : ↥D) (v : ↥D) (_ : u ≠ v),
      ENNReal.ofReal (dist (X u ω) (X v ω) ^ ν / dist (u : Θ) v ^ (θs j * ν))) ∂μ ≠ ⊤ :=
    fun j => ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (hL Θ hTB hcov S Ω μ X hX A hA hmom (θs j) (hθs j) D hDc)
  obtain ⟨Y, hYm, hYae, hYc, hdich⟩ :=
    kc_metric_exists_extension hD hDc X hX hν (by linarith) hmom θs (fun j => (hθs j).1) hfin
  have hΔ : ∀ u v : Θ, dist u v ≤ Metric.diam (Set.univ : Set Θ) := fun u v =>
    Metric.dist_le_diam_of_mem hTB.isBounded (Set.mem_univ u) (Set.mem_univ v)
  have hagree : ∀ ω, (∀ u : ↥D, Y u ω = X u ω) → ∀ p : ℝ,
      (⨆ (u : ↥D) (v : ↥D) (_ : u ≠ v),
        ENNReal.ofReal (dist (Y u ω) (Y v ω) ^ ν / dist (u : Θ) v ^ p)) =
      ⨆ (u : ↥D) (v : ↥D) (_ : u ≠ v),
        ENNReal.ofReal (dist (X u ω) (X v ω) ^ ν / dist (u : Θ) v ^ p) := by
    intro ω h p
    simp only [h]
  refine ⟨Y, hYm, hYae, fun ω θ hθ => ?_, fun θ hθ => ?_⟩
  · rcases hdich ω with hconst | ⟨hag, hZ⟩
    · exact ⟨0, fun u v => by rw [hconst u v, dist_self, zero_mul]⟩
    · obtain ⟨j, hj⟩ := hcof θ hθ
      refine exists_holder_of_iSup_ne_top hν hθ.1 hj hΔ ?_
      exact ne_top_of_le_ne_top (hZ j)
        ((iSup_dist_rpow_div_le_of_dense hD (hYc ω) hν).trans (le_of_eq (hagree ω hag _)))
  · calc ∫⁻ ω, (⨆ (u : Θ) (v : Θ) (_ : u ≠ v),
          ENNReal.ofReal (dist (Y u ω) (Y v ω) ^ ν / dist u v ^ (θ * ν))) ∂μ
        ≤ ∫⁻ ω, (⨆ (u : ↥D) (v : ↥D) (_ : u ≠ v),
          ENNReal.ofReal (dist (X u ω) (X v ω) ^ ν / dist (u : Θ) v ^ (θ * ν))) ∂μ := by
          refine lintegral_mono fun ω => ?_
          rcases hdich ω with hconst | ⟨hag, _⟩
          · have h0 : (⨆ (u : Θ) (v : Θ) (_ : u ≠ v),
                ENNReal.ofReal (dist (Y u ω) (Y v ω) ^ ν / dist u v ^ (θ * ν))) = 0 := by
              refine le_antisymm (iSup_le fun u => iSup_le fun v => iSup_le fun _ => ?_) zero_le
              rw [hconst u v, dist_self, Real.zero_rpow hν.ne', zero_div, ENNReal.ofReal_zero]
            rw [h0]
            exact zero_le
          · exact (iSup_dist_rpow_div_le_of_dense hD (hYc ω) hν).trans (le_of_eq (hagree ω hag _))
      _ ≤ ENNReal.ofReal (A * L θ (Metric.diam (Set.univ : Set Θ))) :=
          hL Θ hTB hcov S Ω μ X hX A hA hmom θ hθ D hDc


end PathLaws

end
