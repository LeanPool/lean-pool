/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.Quadrant
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LastPassage.Translate
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.TranslationEquiv
import Mathlib.Tactic

/-!
# Uniform shape estimates from every start

Translation invariance and countability transfer a uniform origin shape estimate to every
lattice start. Homogeneity then gives normalized passage convergence from the shape estimate
(2.2) of arXiv:1510.00860v2, used in the proof of its Theorem 4.3.
-/

public section

open MeasureTheory Filter LPPDifferentiability
open scoped ENNReal NNReal Topology

namespace LPP

/-- An almost sure uniform shape estimate at the origin holds simultaneously from
every fixed lattice start by translation invariance and countability. This is a routine
consequence of the origin estimate (2.2) of arXiv:1510.00860v2, which is an explicit input. -/
theorem ae_uniform_passage_shape_all_starts_of_origin
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : Quadrant → ℝ)
    (hOrigin : ∀ᵐ ω ∂environmentLaw μ,
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ z : ℕ × ℕ,
        N ≤ z.1 + z.2 →
        |lastPassage ω (0, 0) z - g ((z.1 : ℝ≥0), (z.2 : ℝ≥0))| ≤
          ε * ((z.1 + z.2 : ℕ) : ℝ)) :
    ∀ᵐ ω ∂environmentLaw μ, ∀ x : Lattice,
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ z : ℕ × ℕ,
        N ≤ z.1 + z.2 →
        |lastPassage ω x z - g ((z.1 : ℝ≥0), (z.2 : ℝ≥0))| ≤
          ε * ((z.1 + z.2 : ℕ) : ℝ) := by
  -- Pull the origin event back through the actual translation of the iid law.
  have hAtStart : ∀ x : Lattice, ∀ᵐ ω ∂environmentLaw μ,
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ z : ℕ × ℕ,
        N ≤ z.1 + z.2 →
        |lastPassage ω x z - g ((z.1 : ℝ≥0), (z.2 : ℝ≥0))| ≤
          ε * ((z.1 + z.2 : ℕ) : ℝ) := by
    intro x
    have htranslateLaw := measurePreserving_environmentTranslationEquiv μ x
    filter_upwards [htranslateLaw.quasiMeasurePreserving.ae hOrigin] with ω hω
    intro ε hε
    obtain ⟨N, hN⟩ := hω ε hε
    refine ⟨N, ?_⟩
    intro z hz
    have htranslate :
        lastPassage (environmentTranslationEquiv x ω) (0, 0) z =
          lastPassage ω x z := by
      change lastPassage (fun y : Lattice => ω (x + y)) 0 z = lastPassage ω x z
      simpa only [add_zero] using lastPassage_translate ω x 0 z
    simpa only [htranslate] using hN z hz
  -- A countable intersection gives one event for all fixed signed starts.
  exact ae_all_iff.mpr hAtStart

/-- A homogeneous rate and a uniform origin shape estimate give normalized passage
convergence from every fixed lattice start. This is a routine normalization of
the shape estimate (2.2) of arXiv:1510.00860v2 after the all-start transfer. -/
theorem ae_normalized_passage_shape_all_starts_of_origin
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : Quadrant → ℝ)
    (hhom : ∀ (c : ℝ≥0) (x : Quadrant), g (c • x) = (c : ℝ) * g x)
    (hOrigin : ∀ᵐ ω ∂environmentLaw μ,
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ z : ℕ × ℕ,
        N ≤ z.1 + z.2 →
        |lastPassage ω (0, 0) z - g ((z.1 : ℝ≥0), (z.2 : ℝ≥0))| ≤
          ε * ((z.1 + z.2 : ℕ) : ℝ)) :
    ∀ᵐ ω ∂environmentLaw μ, ∀ x : Lattice, ∀ d : ℕ → ℕ × ℕ,
      (∀ n, (d n).1 + (d n).2 = n) →
      Tendsto (fun n => lastPassage ω x (d n) / (n : ℝ) -
        g (Real.toNNReal (((d n).1 : ℝ) / (n : ℝ)),
          Real.toNNReal (1 - ((d n).1 : ℝ) / (n : ℝ)))) atTop (𝓝 0) := by
  classical
  -- Transfer the actual origin event to all fixed starts.
  have hAllStarts : ∀ᵐ ω ∂environmentLaw μ, ∀ x : Lattice,
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ z : ℕ × ℕ,
        N ≤ z.1 + z.2 →
        |lastPassage ω x z - g ((z.1 : ℝ≥0), (z.2 : ℝ≥0))| ≤
          ε * ((z.1 + z.2 : ℕ) : ℝ) := by
    exact ae_uniform_passage_shape_all_starts_of_origin μ g hOrigin
  filter_upwards [hAllStarts] with ω hω
  intro x d hlength
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := hω x (ε / 2) (by positivity)
  refine ⟨max 1 N, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := (le_max_left 1 N).trans hn
  have hnN : N ≤ n := (le_max_right 1 N).trans hn
  have hnNat : 0 < n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnNat
  have hlengthN : (d n).1 + (d n).2 = n := hlength n
  have hlengthR : ((d n).1 : ℝ) + ((d n).2 : ℝ) = (n : ℝ) := by
    exact_mod_cast hlengthN
  have hthreshold : N ≤ (d n).1 + (d n).2 := by
    rw [hlengthN]
    exact hnN
  have hshapeBound := hN (d n) hthreshold
  -- Homogeneity identifies the normalized endpoint with the target coordinates.
  let c : ℝ≥0 := 1 / (n : ℝ≥0)
  let v : Quadrant := (((d n).1 : ℝ≥0), ((d n).2 : ℝ≥0))
  let q : Quadrant :=
    (Real.toNNReal (((d n).1 : ℝ) / (n : ℝ)),
      Real.toNNReal (1 - ((d n).1 : ℝ) / (n : ℝ)))
  have hc : (c : ℝ) = 1 / (n : ℝ) := by simp [c]
  have hfirstNonneg : 0 ≤ ((d n).1 : ℝ) / (n : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hnpos.le
  have hsecondRatio : ((d n).2 : ℝ) / (n : ℝ) =
      1 - ((d n).1 : ℝ) / (n : ℝ) := by
    field_simp [ne_of_gt hnpos]
    linarith [hlengthR]
  have hsecondNonneg : 0 ≤ 1 - ((d n).1 : ℝ) / (n : ℝ) := by
    rw [← hsecondRatio]
    exact div_nonneg (Nat.cast_nonneg _) hnpos.le
  have hscale : c • v = q := by
    apply Prod.ext
    · apply NNReal.coe_injective
      change (c : ℝ) * ((d n).1 : ℝ) =
        ((Real.toNNReal (((d n).1 : ℝ) / (n : ℝ)) : ℝ≥0) : ℝ)
      rw [hc, Real.coe_toNNReal _ hfirstNonneg]
      field_simp [ne_of_gt hnpos]
    · apply NNReal.coe_injective
      change (c : ℝ) * ((d n).2 : ℝ) =
        ((Real.toNNReal (1 - ((d n).1 : ℝ) / (n : ℝ)) : ℝ≥0) : ℝ)
      rw [hc, Real.coe_toNNReal _ hsecondNonneg, ← hsecondRatio]
      field_simp [ne_of_gt hnpos]
  have hshapeScale : g q =
      g (((d n).1 : ℝ≥0), ((d n).2 : ℝ≥0)) / (n : ℝ) := by
    calc
      g q = g (c • v) := by rw [hscale]
      _ = (c : ℝ) * g v := hhom c v
      _ = g (((d n).1 : ℝ≥0), ((d n).2 : ℝ≥0)) / (n : ℝ) := by
        rw [hc]
        dsimp [v]
        ring
  have hnormalized :
      lastPassage ω x (d n) / (n : ℝ) - g q =
        (lastPassage ω x (d n) -
          g (((d n).1 : ℝ≥0), ((d n).2 : ℝ≥0))) / (n : ℝ) := by
    rw [hshapeScale]
    ring
  have habsNormalized :
      |lastPassage ω x (d n) / (n : ℝ) - g q| =
        |lastPassage ω x (d n) -
          g (((d n).1 : ℝ≥0), ((d n).2 : ℝ≥0))| / (n : ℝ) := by
    rw [hnormalized, abs_div, abs_of_pos hnpos]
  have herror :
      |lastPassage ω x (d n) -
        g (((d n).1 : ℝ≥0), ((d n).2 : ℝ≥0))| ≤
        (ε / 2) * (n : ℝ) := by
    calc
      |lastPassage ω x (d n) -
        g (((d n).1 : ℝ≥0), ((d n).2 : ℝ≥0))| ≤
          (ε / 2) * ((d n).1 + (d n).2 : ℕ) := hshapeBound
      _ = (ε / 2) * (n : ℝ) := by rw [hlengthN]
  have hsmall : |lastPassage ω x (d n) / (n : ℝ) - g q| ≤ ε / 2 := by
    rw [habsNormalized]
    exact (div_le_iff₀ hnpos).2 herror
  have hlt : |lastPassage ω x (d n) / (n : ℝ) - g q| < ε := by
    exact lt_of_le_of_lt hsmall (by linarith)
  simpa [q, Real.dist_eq] using hlt

end LPP

end
