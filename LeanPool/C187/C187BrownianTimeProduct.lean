/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BrownianProduct
public import Mathlib.Probability.ProductMeasure

/-!
# Successive labeled Brownian configuration increments

Regrouping the independent axis-major laws by time produces the exact
native configuration law for each interval.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace C187.PassB

private theorem finiteProduct_transpose {I J E : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace E] (μ : I → J → Measure E)
    [∀ i j, IsProbabilityMeasure (μ i j)] :
    MeasurePreserving (fun (u : I → J → E) j i => u i j)
      (Measure.pi fun i => Measure.pi (μ i))
      (Measure.pi fun j => Measure.pi (fun i => μ i j)) := by
  let ungroup := (MeasurableEquiv.curry I J E).symm
  let swap := MeasurableEquiv.piCongrLeft (fun _ : J × I => E) (Equiv.prodComm I J)
  let regroup := MeasurableEquiv.curry J I E
  have hu : MeasurePreserving ungroup
      (Measure.pi fun i => Measure.pi (μ i))
      (Measure.pi fun p : I × J => μ p.1 p.2) :=
    ⟨ungroup.measurable, by
      simpa only [Measure.infinitePi_eq_pi] using Measure.infinitePi_map_curry_symm μ⟩
  have hs : MeasurePreserving swap
      (Measure.pi fun p : I × J => μ p.1 p.2)
      (Measure.pi fun p : J × I => μ p.2 p.1) :=
    ⟨swap.measurable, by
      simpa only [swap, Measure.infinitePi_eq_pi, Equiv.prodComm_apply, Prod.fst_swap,
        Prod.snd_swap] using Measure.infinitePi_map_piCongrLeft (fun p : J × I => μ p.2 p.1)
          (Equiv.prodComm I J)⟩
  have hr : MeasurePreserving regroup
      (Measure.pi fun p : J × I => μ p.2 p.1)
      (Measure.pi fun j => Measure.pi (fun i => μ i j)) :=
    ⟨regroup.measurable, by
      simpa only [Measure.infinitePi_eq_pi] using
        Measure.infinitePi_map_curry (fun j i => μ i j)⟩
  exact (hr.comp hs).comp hu

/-- The elapsed time of interval j, written as the distance between its endpoints. -/
noncomputable def brownianClockGap {n : ℕ} (clock : Fin (n + 1) → ℝ≥0) (j : Fin n) : ℝ≥0 :=
  nndist (clock j.succ : ℝ) (clock j.castSucc : ℝ)

/-- The increments of each coordinate path across successive clock times. -/
noncomputable def axisClockIncrements {L n : ℕ} (clock : Fin (n + 1) → ℝ≥0)
    (ω : BrownianAxisPaths L) (j : Fin n) (i : Fin L) : ℝ :=
  occupationBrownian (clock j.succ) (ω i) - occupationBrownian (clock j.castSucc) (ω i)

private theorem measurable_axisClockIncrements {L n : ℕ} (clock : Fin (n + 1) → ℝ≥0) :
    Measurable (axisClockIncrements (L := L) clock) := by
  apply measurable_pi_iff.2
  intro j
  apply measurable_pi_iff.2
  intro i
  exact ((measurable_occupationBrownian.of_uncurry_left (x := clock j.succ)).sub
    (measurable_occupationBrownian.of_uncurry_left (x := clock j.castSucc))).comp
      (measurable_pi_apply i)

private theorem axisClockIncrements_hasLaw {L n : ℕ} (clock : Fin (n + 1) → ℝ≥0)
    (hclock : Monotone clock) :
    HasLaw (axisClockIncrements (L := L) clock)
      (Measure.pi fun j => axisFreeLaw 0 (brownianClockGap clock j)) (axisBrownianMeasure L) :=
  (finiteProduct_transpose (fun (_ : Fin L) (j : Fin n) =>
    gaussianReal 0 (brownianClockGap clock j))).hasLaw.comp
      (axisBrownianIncrements_hasLaw clock hclock)

/-- Labeled planar increments, grouped by successive intervals of the observation clock. -/
noncomputable def configClockIncrements {L n : ℕ} (clock : Fin (n + 1) → ℝ≥0)
    (ω : BrownianConfigurationPaths L) (j : Fin n) : KatoConfiguration L :=
  fun i => (axisClockIncrements clock ω.1 j i, axisClockIncrements clock ω.2 j i)

theorem configClockIncrements_eq_sub {L n : ℕ} (a : KatoConfiguration L)
    (clock : Fin (n + 1) → ℝ≥0) (ω : BrownianConfigurationPaths L) (j : Fin n) :
    configClockIncrements clock ω j =
      configBrownian a (clock j.succ) ω - configBrownian a (clock j.castSucc) ω := by
  funext i
  apply Prod.ext
  · change occupationBrownian (clock j.succ) (ω.1 i) -
      occupationBrownian (clock j.castSucc) (ω.1 i) =
      (a i).1 + occupationBrownian (clock j.succ) (ω.1 i) -
        ((a i).1 + occupationBrownian (clock j.castSucc) (ω.1 i))
    abel
  · change occupationBrownian (clock j.succ) (ω.2 i) -
      occupationBrownian (clock j.castSucc) (ω.2 i) =
      (a i).2 + occupationBrownian (clock j.succ) (ω.2 i) -
        ((a i).2 + occupationBrownian (clock j.castSucc) (ω.2 i))
    abel

/-- The time-major increment array has the exact product of the native free laws. -/
theorem configClockIncrements_hasLaw {L n : ℕ} (clock : Fin (n + 1) → ℝ≥0)
    (hclock : Monotone clock) :
    HasLaw (configClockIncrements (L := L) clock)
      (Measure.pi fun j => configFreeLaw 0 (brownianClockGap clock j))
      (configBrownianMeasure L) := by
  let A := Fin L → ℝ
  let ν (j : Fin n) : Measure A := axisFreeLaw 0 (brownianClockGap clock j)
  let X := axisClockIncrements (L := L) clock
  let regroup := (MeasurableEquiv.arrowProdEquivProdArrow A A (Fin n)).symm
  let zip (z : A × A) : KatoConfiguration L := fun i => (z.1 i, z.2 i)
  have hX : Measurable X := measurable_axisClockIncrements clock
  have hlaw : HasLaw X (Measure.pi ν) (axisBrownianMeasure L) :=
    axisClockIncrements_hasLaw clock hclock
  have hpairs : HasLaw (Prod.map X X) ((Measure.pi ν).prod (Measure.pi ν))
      (configBrownianMeasure L) := by
    refine ⟨(hX.prodMap hX).aemeasurable, ?_⟩
    unfold configBrownianMeasure
    rw [← Measure.map_prod_map _ _ hX hX, hlaw.map_eq]
  have hregroup : MeasurePreserving regroup ((Measure.pi ν).prod (Measure.pi ν))
      (Measure.pi fun j => (ν j).prod (ν j)) :=
    (measurePreserving_arrowProdEquivProdArrow A A (Fin n) ν ν).symm
  have hzip : Measurable zip := measurable_pi_iff.2 fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have hmaps (j : Fin n) : ((ν j).prod (ν j)).map zip =
      configFreeLaw 0 (brownianClockGap clock j) := rfl
  let (j : Fin n) : IsProbabilityMeasure (((ν j).prod (ν j)).map zip) := by
    rw [hmaps j]
    infer_instance
  have hzipLaw : HasLaw (fun (ω : Fin n → A × A) j => zip (ω j))
      (Measure.pi fun j => configFreeLaw 0 (brownianClockGap clock j))
      (Measure.pi fun j => (ν j).prod (ν j)) := by
    refine ⟨(Measurable.of_eval fun j => hzip.comp (measurable_pi_apply j)).aemeasurable, ?_⟩
    rw [Measure.pi_map_pi (f := fun _ => zip) (fun _ => hzip.aemeasurable)]
    exact congrArg Measure.pi (funext hmaps)
  exact hzipLaw.comp (hregroup.hasLaw.comp hpairs)

/-- All interval increments can be integrated against their native product law. -/
theorem lintegral_configClockIncrements {L n : ℕ} (clock : Fin (n + 1) → ℝ≥0)
    (hclock : Monotone clock) (F : (Fin n → KatoConfiguration L) → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ ω, F (configClockIncrements clock ω) ∂configBrownianMeasure L) =
      ∫⁻ z, F z ∂Measure.pi (fun j => configFreeLaw 0 (brownianClockGap clock j)) :=
  (configClockIncrements_hasLaw clock hclock).lintegral_comp hF.aemeasurable

end C187.PassB
