/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.ConditionalSampling
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! Restricted conditional laws and nonnegative tests of the conditioning data. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PathLaws.BrownianBridgeGibbs

/-- A conditional law also describes the future restricted to every event
in the sigma-field of the conditioning variable.
Source: KM-OUTLINE-INT, §2, conditioning on stopping atoms in Rise. -/
theorem map_restrict_of_hasCondDistrib {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure Ω) [IsFiniteMeasure P] (U : Ω → X) (V : Ω → Y)
    (hU : Measurable U) (hV : Measurable V) (κ : Kernel X Y) [IsSFiniteKernel κ]
    (h : HasCondDistrib V U κ P) (A : Set X) (hA : MeasurableSet A) :
    (P.restrict (U ⁻¹' A)).map V = (κ.comap U hU) ∘ₘ P.restrict (U ⁻¹' A) := by
  ext B hB
  calc
    _ = (P.map (fun ω => (U ω, V ω))) (A ×ˢ B) := by
      rw [Measure.map_apply hV hB, Measure.restrict_apply (hV hB),
        Measure.map_apply (hU.prodMk hV) (hA.prod hB)]
      congr 1
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, and_comm]
    _ = ((P.map U) ⊗ₘ κ) (A ×ˢ B) := congrArg (fun μ => μ (A ×ˢ B)) h.map_eq
    _ = ∫⁻ ω in U ⁻¹' A, κ (U ω) B ∂P := by
      rw [Measure.compProd_apply_prod hA hB,
        setLIntegral_map hA (Kernel.measurable_coe κ hB) hU]
    _ = _ := by
      rw [Measure.bind_apply hB (Kernel.aemeasurable _)]
      rfl

/-- Equality of the restricted future measures on a sub-sigma-field
implies the conditional identity for every nonnegative jointly measurable
test of data from that sigma-field and the future.
Source: KM-OUTLINE-INT, §2, stopping-domain conditioning in Rise. -/
theorem lintegral_joint_of_restrict_map_eq {Ω S Y : Type*}
    (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace Y]
    (P : Measure Ω) [IsFiniteMeasure P] (hm : m ≤ mΩ)
    (U : Ω → Y) (hU : Measurable U) (κ : Kernel Ω Y) [IsMarkovKernel κ]
    (hcond : ∀ E : Set Ω, MeasurableSet[m] E →
      (P.restrict E).map U = κ ∘ₘ P.restrict E)
    (X : Ω → S) (hX : Measurable[m] X) (F : S × Y → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ ω, F (X ω, U ω) ∂P) = ∫⁻ ω, ∫⁻ z, F (X ω, z) ∂κ ω ∂P := by
  have hXa : Measurable X := hX.mono hm le_rfl
  let J : Kernel Ω (S × Y) := Kernel.deterministic X hXa ×ₖ κ
  -- Rectangles reduce the joint law to a future law on a conditioning event.
  have hjoint : P.map (fun ω => (X ω, U ω)) = J ∘ₘ P := by
    apply Measure.ext_prod
    intro A B hA hB
    have hE : MeasurableSet[m] (X ⁻¹' A) := hX hA
    have he := congrArg (fun μ => μ B) (hcond (X ⁻¹' A) hE)
    rw [Measure.map_apply hU hB, Measure.restrict_apply (hU hB),
      Measure.bind_apply hB (Kernel.aemeasurable _)] at he
    rw [Measure.map_apply (hXa.prodMk hU) (hA.prod hB),
      Measure.bind_apply (hA.prod hB) J.aemeasurable]
    calc
      _ = ∫⁻ ω in X ⁻¹' A, κ ω B ∂P := by
        rw [← he]
        congr 1
        ext ω
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_inter_iff, and_comm]
      _ = _ := by
        rw [← lintegral_indicator (hXa hA)]
        apply lintegral_congr
        intro ω
        change (X ⁻¹' A).indicator (fun ω => κ ω B) ω =
          (Kernel.deterministic X hXa ×ₖ κ) ω (A ×ˢ B)
        rw [Kernel.prod_apply_prod, Kernel.deterministic_apply,
          Measure.dirac_apply' _ hA]
        by_cases hω : X ω ∈ A
        · rw [Set.indicator_of_mem (show ω ∈ X ⁻¹' A from hω), Set.indicator_of_mem hω]
          exact (one_mul _).symm
        · rw [Set.indicator_of_notMem (show ω ∉ X ⁻¹' A from hω), Set.indicator_of_notMem hω,
            zero_mul]
  change (∫⁻ ω, F ((fun ω => (X ω, U ω)) ω) ∂P) = _
  rw [← lintegral_map hF (hXa.prodMk hU), hjoint,
    Measure.lintegral_bind J.aemeasurable hF.aemeasurable]
  apply lintegral_congr
  intro ω
  exact Kernel.lintegral_deterministic_prod hXa κ ω hF

end PathLaws.BrownianBridgeGibbs
