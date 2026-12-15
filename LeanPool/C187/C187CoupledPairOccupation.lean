/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BrownianContinuousConfiguration
public import Mathlib.Tactic.Abel
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Coupled Brownian pair occupations

Translate the original continuous labeled paths on their common probability
space. A shift in starting configuration is a deterministic shift of every
pair separation, so the physical pair law gives an exact planar heat average.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace C187.PassB

/-- Keeping the same Brownian sample makes a shift of starting point deterministic. -/
theorem continuousConfigBrownian_start_shift {L : ℕ} (a' a : KatoConfiguration L)
    (s : ℝ≥0) (ω : BrownianConfigurationPaths L) :
    continuousConfigBrownian a' s ω = continuousConfigBrownian a s ω + (a' - a) := by
  funext i
  apply Prod.ext
  · change (a' i).1 + continuousBrownian s (ω.1 i) =
      ((a i).1 + continuousBrownian s (ω.1 i)) + ((a' i).1 - (a i).1)
    abel
  · change (a' i).2 + continuousBrownian s (ω.2 i) =
      ((a i).2 + continuousBrownian s (ω.2 i)) + ((a' i).2 - (a i).2)
    abel

/-- The label-pair difference of a translated configuration. -/
private theorem translated_pair_difference {L : ℕ} (x d : KatoConfiguration L)
    (i j : Fin L) :
    (x + d) i - (x + d) j = (x i - x j) + (d i - d j) := by
  simp only [Pi.add_apply]
  abel

private theorem lintegral_continuousConfigBrownianOccupation {L : ℕ}
    (a : KatoConfiguration L) (T : ℝ) (V : KatoConfiguration L → ℝ≥0∞)
    (hV : Measurable V) :
    (∫⁻ ω, (∫⁻ s in Icc 0 T, V (continuousConfigBrownian a s.toNNReal ω))
      ∂configBrownianMeasure L) =
      ∫⁻ s in Ioc 0 T, ∫⁻ x, V x ∂configFreeLaw a s.toNNReal := by
  calc
    _ = ∫⁻ ω, (∫⁻ s in Icc 0 T, V (configBrownian a s.toNNReal ω))
        ∂configBrownianMeasure L :=
      lintegral_congr_ae (ae_continuousConfigBrownianOccupation_eq a T V)
    _ = _ := by
      rw [lintegral_configBrownianOccupation a T V hV, ← restrict_Ioc_eq_restrict_Icc]

/-- A single pair of continuously coupled paths has exactly the shifted planar occupation. -/
theorem lintegral_continuousConfigBrownian_pair_difference {L : ℕ}
    {w : KatoPlane → ℝ} (hw : Measurable w) (a' a : KatoConfiguration L)
    (T : ℝ) {i j : Fin L} (hij : i ≠ j) :
    (∫⁻ ω, (∫⁻ s in Icc 0 T,
      ENNReal.ofReal |w (continuousConfigBrownian a' s.toNNReal ω i -
        continuousConfigBrownian a' s.toNNReal ω j) -
        w (continuousConfigBrownian a s.toNNReal ω i -
          continuousConfigBrownian a s.toNNReal ω j)|) ∂configBrownianMeasure L) =
    ∫⁻ s in Ioc 0 T, pairHeatAverage
      (fun y => w (y + ((a' - a) i - (a' - a) j)) - w y) s (a i - a j) := by
  let v : KatoPlane → ℝ := fun y => w (y + ((a' - a) i - (a' - a) j)) - w y
  let V : KatoConfiguration L → ℝ≥0∞ := fun x => ENNReal.ofReal |v (x i - x j)|
  have hv : Measurable v := (hw.comp (measurable_id.add measurable_const)).sub hw
  have htest : Measurable (fun y : ℝ => ENNReal.ofReal |y|) := by fun_prop
  have hV : Measurable V :=
    htest.comp (hv.comp ((measurable_pi_apply i).sub (measurable_pi_apply j)))
  calc
    _ = ∫⁻ ω, (∫⁻ s in Icc 0 T, V (continuousConfigBrownian a s.toNNReal ω))
        ∂configBrownianMeasure L := by
      apply lintegral_congr
      intro ω
      apply lintegral_congr
      intro s
      rw [continuousConfigBrownian_start_shift a' a,
        translated_pair_difference _ _ i j]
    _ = ∫⁻ s in Ioc 0 T, ∫⁻ x, V x ∂configFreeLaw a s.toNNReal :=
      lintegral_continuousConfigBrownianOccupation a T V hV
    _ = _ := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      exact configFreeLaw_pairHeatAverage hv a hs.1 hij

/-- The coupled physical pair-potential difference is bounded by the finite sum of
the exact shifted planar occupations, even if some of those occupations are infinite. -/
theorem lintegral_continuousConfigBrownian_potential_difference_le {L : ℕ}
    {w : KatoPlane → ℝ} (hw : Measurable w) (a' a : KatoConfiguration L) (T : ℝ) :
    (∫⁻ ω, (∫⁻ s in Icc 0 T, ENNReal.ofReal
      |pairPotential w (continuousConfigBrownian a' s.toNNReal ω) -
        pairPotential w (continuousConfigBrownian a s.toNNReal ω)|)
      ∂configBrownianMeasure L) ≤
    ∑ p ∈ labeledPairs L, ∫⁻ s in Ioc 0 T, pairHeatAverage
      (fun y => w (y + ((a' - a) p.1 - (a' - a) p.2)) - w y) s (a p.1 - a p.2) := by
  let d := a' - a
  let v (p : Fin L × Fin L) : KatoPlane → ℝ := fun y => w (y + (d p.1 - d p.2)) - w y
  let U : KatoConfiguration L → ℝ≥0∞ :=
    fun x => ENNReal.ofReal |pairPotential w (x + d) - pairPotential w x|
  have htest : Measurable (fun y : ℝ => ENNReal.ofReal |y|) := by fun_prop
  have hv (p : Fin L × Fin L) : Measurable (v p) :=
    (hw.comp (measurable_id.add measurable_const)).sub hw
  have hpot := measurable_pairPotential (L := L) hw
  have hU : Measurable U :=
    htest.comp ((hpot.comp (measurable_id.add measurable_const)).sub hpot)
  calc
    _ = ∫⁻ ω, (∫⁻ s in Icc 0 T, U (continuousConfigBrownian a s.toNNReal ω))
        ∂configBrownianMeasure L := by
      apply lintegral_congr
      intro ω
      apply lintegral_congr
      intro s
      rw [continuousConfigBrownian_start_shift a' a]
    _ = ∫⁻ s in Ioc 0 T, ∫⁻ x, U x ∂configFreeLaw a s.toNNReal :=
      lintegral_continuousConfigBrownianOccupation a T U hU
    _ ≤ ∫⁻ s in Ioc 0 T, ∑ p ∈ labeledPairs L, pairHeatAverage (v p) s (a p.1 - a p.2) := by
      refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
      calc
        _ ≤ ∫⁻ x, ∑ p ∈ labeledPairs L, ENNReal.ofReal |v p (x p.1 - x p.2)|
            ∂configFreeLaw a s.toNNReal := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          unfold pairPotential
          rw [← Finset.sum_sub_distrib]
          simpa only [translated_pair_difference, v] using
            (Finset.abs_sum_le_sum_abs (fun p : Fin L × Fin L => v p (x p.1 - x p.2))
              (labeledPairs L))
        _ = _ := by
          have hmeas (p : Fin L × Fin L) (_ : p ∈ labeledPairs L) :
              Measurable (fun x : KatoConfiguration L =>
                ENNReal.ofReal |v p (x p.1 - x p.2)|) :=
            htest.comp ((hv p).comp ((measurable_pi_apply p.1).sub (measurable_pi_apply p.2)))
          rw [lintegral_finsetSum _ hmeas]
          refine Finset.sum_congr rfl fun p hp => ?_
          exact configFreeLaw_pairHeatAverage (hv p) a hs.1
            (ne_of_lt (Finset.mem_filter.mp hp).2)
    _ = _ := lintegral_finsetSum _ fun p _ => measurable_pairHeatAverage (hv p) _

/-- Vanishing shifted planar occupation at each center gives vanishing physical
coupled occupation difference as the finite labeled starting configuration varies. -/
theorem tendsto_continuousConfigBrownian_potential_difference {L : ℕ}
    {w : KatoPlane → ℝ} (hw : Measurable w) (T : ℝ)
    (hshift : ∀ z : KatoPlane, Tendsto
      (fun h : KatoPlane => ∫⁻ s in Ioc 0 T,
        pairHeatAverage (fun y => w (y + h) - w y) s z) (𝓝 0) (𝓝 0))
    (a : KatoConfiguration L) :
    Tendsto (fun a' : KatoConfiguration L =>
      ∫⁻ ω, (∫⁻ s in Icc 0 T, ENNReal.ofReal
        |pairPotential w (continuousConfigBrownian a' s.toNNReal ω) -
          pairPotential w (continuousConfigBrownian a s.toNNReal ω)|)
        ∂configBrownianMeasure L) (𝓝 a) (𝓝 0) := by
  let G (p : Fin L × Fin L) (a' : KatoConfiguration L) : ℝ≥0∞ :=
    ∫⁻ s in Ioc 0 T, pairHeatAverage
      (fun y => w (y + ((a' - a) p.1 - (a' - a) p.2)) - w y) s (a p.1 - a p.2)
  have hG (p : Fin L × Fin L) : Tendsto (G p) (𝓝 a) (𝓝 0) := by
    have hdelta : Continuous (fun a' : KatoConfiguration L =>
        (a' - a) p.1 - (a' - a) p.2) := by
      exact ((continuous_apply p.1).comp (continuous_id.sub continuous_const)).sub
        ((continuous_apply p.2).comp (continuous_id.sub continuous_const))
    have hzero : Tendsto (fun a' : KatoConfiguration L =>
        (a' - a) p.1 - (a' - a) p.2) (𝓝 a) (𝓝 0) := by
      simpa only [sub_self, Pi.zero_apply] using (hdelta.continuousAt (x := a)).tendsto
    exact (hshift (a p.1 - a p.2)).comp hzero
  have hsum : Tendsto (fun a' => ∑ p ∈ labeledPairs L, G p a') (𝓝 a) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (labeledPairs L) (fun p _ => hG p))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => bot_le) (fun a' => lintegral_continuousConfigBrownian_potential_difference_le hw
        a' a T)

end C187.PassB
