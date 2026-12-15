/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173PalomarModel
public import LeanPool.C173.C173ObservedGenerator
public import LeanPool.C173.C173PhysicalDerivative

/-! The literal Gibbs-started diffusion and its Eq. (7) observation interface. -/

@[expose] public section

open MeasureTheory ProbabilityTheory MvPolynomial Filter Set C173CollectiveCommutator
open scoped NNReal

namespace C173

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

namespace GibbsQuarticPath

variable {μ : Measure Ω} {K : ι → ι → ℝ} {g h : ι → ℝ} {T : ℝ}

theorem state_measurable (P : GibbsQuarticPath μ K g h T) (t : ℝ) (ht : 0 ≤ t) :
    Measurable (P.state t) := (P.adapted t ht).mono (P.past_le t ht) le_rfl

/-- The initial physical state has the exact Gibbs law because Brownian paths start at zero. -/
theorem state_initial (P : GibbsQuarticPath μ K g h T) :
    HasLaw (P.state 0) (gibbsMeasure g h K T) μ := by
  apply P.initial.congr
  have hzero : ∀ᵐ w ∂μ, ∀ i, P.noise i 0 w = 0 :=
    ae_all_iff.mpr fun i ↦ (P.brownian i).eval_zero_ae_eq_zero
  filter_upwards [hzero] with w hw
  funext i
  simp [state, additiveNoise, hw i]

private theorem integerCoordinateMoments [IsProbabilityMeasure μ]
    (P : GibbsQuarticPath μ K g h T) (hg : ∀ i, 0 < g i) (hT : 0 < T)
    (t : ℝ) (ht : 0 ≤ t) (i : ι) : HasAllMoments μ (fun w ↦ P.state t w i) := by
  let H : ℝ := t + 1
  have hH : 0 < H := by dsimp [H]; linarith
  have htH : t ∈ Icc 0 H := ⟨ht, by dsimp [H]; linarith⟩
  have hState (s : ℝ) (hs : s ∈ Icc 0 H) : AEStronglyMeasurable (P.state s) μ :=
    (P.state_measurable s hs.1).aestronglyMeasurable
  have hUniform := gibbsBrownian_uniformRadiusMoments P.brownian g h K hg hT P.shifted P.initial
    (P.noise_joint H hH) hState (P.pathwise H hH)
  apply allMoments_coord (hState t htH)
  intro n
  cases n with
  | zero => simp
  | succ n =>
    have hq : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    obtain ⟨_, _, hm⟩ := uniform_stateSupNorm_moments (fun s : Icc (0 : ℝ) H ↦ hState s s.property)
      hUniform hq
    simpa only [Real.rpow_natCast] using (hm ⟨t, htH⟩).1

/-- All finite ordered observation words arise from the actual diffusion via Eq. (7). -/
theorem hasWeightedGenerator [IsProbabilityMeasure μ]
    (P : GibbsQuarticPath μ K g h T) (hg : ∀ i, 0 < g i) (hT : 0 < T)
    (powers : ℕ → ℕ) (δ : ℝ) :
    ObservedWords.HasWeightedGenerator μ P.state powers
      (fun p ↦ -(physicalOp T (ScalarExtractor.force K g h) p)) δ := by
  apply ObservedWords.hasWeightedGenerator_of_path_derivative P.state powers
    (fun p ↦ -(physicalOp T (ScalarExtractor.force K g h) p)) δ
    P.past P.past_mono P.adapted (P.integerCoordinateMoments hg hT)
    (fun t s w ↦ additiveNoise P.noise T w (t+s) - additiveNoise P.noise T w t)
    P.future_independent
  intro t ht A _ hA hInd p
  let H : ℝ := t + 1
  have hH : 0 < H := by dsimp [H]; linarith
  have htH : t < H := by dsimp [H]; linarith
  refine physical_weighted_rightDerivative P.brownian P.independentCoordinates K g h hg hT
    P.shifted P.initial ht htH (P.noise_joint H hH) (P.state_joint H hH)
    (fun s hs ↦ (P.state_measurable s hs.1).aestronglyMeasurable)
    (P.pathwise H hH) hA ?_ p
  intro b hb
  have hs := hInd (b - t) (sub_pos.mpr hb.1)
  have htime : t + (b - t) = b := by ring
  simpa only [htime, state] using hs

end GibbsQuarticPath

end C173
