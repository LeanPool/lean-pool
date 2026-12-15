/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.FiniteEdgeStep
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.FiniteTiltCoordinate
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.RandomCocycle
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.RecoveryAE
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.SupportsAt
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.TranslationEquiv
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.EnvironmentSwap
public import LeanPool.LPPCommonDirection.Martin2004.Shape.ExpectedRateShape
import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.PassageSymmetry
import Mathlib.Tactic

/-!
# Exchanging the coordinates of a recovering cocycle

Coordinate exchange transports supporting directions, tilts and recovering cocycles. It converts
horizontal tail estimates into vertical ones for the Busemann passage bounds.
-/

@[expose] public section

open Filter MeasureTheory LPPDifferentiability

namespace LPP.Busemann.Moments

/-- The direction obtained by exchanging both coordinates. -/
def swapInteriorDirection (ξ : InteriorDirection) : InteriorDirection :=
  ⟨ξ.val.swap, ξ.property.2.1, ξ.property.1, by
    simpa only [Prod.swap, add_comm] using ξ.property.2.2⟩

/-- Coordinate exchange is continuous on the interior directions. -/
theorem continuous_swapInteriorDirection : Continuous swapInteriorDirection :=
  Continuous.subtype_mk (continuous_swap.comp continuous_subtype_val) _

/-- Coordinate exchange sends compact contact sets to compact contact sets. -/
theorem isCompact_image_swapInteriorDirection {K : Set InteriorDirection} (hK : IsCompact K) :
    IsCompact (swapInteriorDirection '' K) :=
  hK.image continuous_swapInteriorDirection

/-- The expected-rate shape transports under exchange of the coordinates. -/
theorem isExpectedRateShape_swap (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun t : ℝ => t) μ) {g : Quadrant → ℝ}
    (hg : IsExpectedRateShape μ g) :
    IsExpectedRateShape μ (fun x => g x.swap) := by
  intro x
  refine (hg x.swap).congr' (Eventually.of_forall (fun n => ?_))
  let d : ℕ × ℕ := (⌊(n : ℝ) * (x.1 : ℝ)⌋₊, ⌊(n : ℝ) * (x.2 : ℝ)⌋₊)
  have h := (integrable_and_integral_lastPassage_swap μ hμ 0 d).2.2
  have hzero : (0 : Lattice).swap = 0 := by
    apply Prod.ext <;> rfl
  rw [hzero] at h
  exact congrArg (fun y : ℝ => y / (n : ℝ)) h

/-- The supported direction and its tilt are exchanged together. -/
theorem supportsAt_swap_iff (g : Quadrant → ℝ) (ξ : InteriorDirection) (h : ℝ × ℝ) :
    SupportsAt (fun x => g x.swap) (swapInteriorDirection ξ) h.swap ↔
      SupportsAt g ξ h := by
  constructor <;> intro hs x
  · have hx := hs x.swap
    dsimp only [swapInteriorDirection, Prod.swap] at hx
    linarith only [hx]
  · have hx := hs x.swap
    dsimp only [swapInteriorDirection, Prod.swap] at hx ⊢
    linarith only [hx]

/-- Swap both endpoints and the weight environment of a cocycle. -/
def swapCocycleCoordinates (B : Lattice → Lattice → Environment → ℝ)
    (x y : Lattice) (ω : Environment) : ℝ :=
  B x.swap y.swap (environmentSwap ω)

/-- A recovering covariant cocycle transports to the exchanged
coordinates with the same environment law and with the tilt swapped. -/
theorem swap_cocycle_coordinates_properties
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (B : Lattice → Lattice → Environment → ℝ) (h : ℝ × ℝ)
    (hcov : isShiftCovariantCocycle (environmentLaw μ)
      (fun z ω => environmentTranslationEquiv z ω) B)
    (hrec : recoversWeightMapAE (environmentLaw μ) (fun ω => ω) B)
    (hInt : ∀ i : Fin 2, Integrable (B 0 (finiteEdgeStep i)) (environmentLaw μ))
    (hmean : ∀ i : Fin 2, (∫ ω, B 0 (finiteEdgeStep i) ω ∂environmentLaw μ) =
      -finiteTiltCoordinate h i) :
    isShiftCovariantCocycle (environmentLaw μ)
      (fun z ω => environmentTranslationEquiv z ω) (swapCocycleCoordinates B) ∧
      recoversWeightMapAE (environmentLaw μ) (fun ω => ω) (swapCocycleCoordinates B) ∧
      ∀ i : Fin 2, Integrable (swapCocycleCoordinates B 0 (finiteEdgeStep i)) (environmentLaw μ) ∧
        (∫ ω, swapCocycleCoordinates B 0 (finiteEdgeStep i) ω ∂environmentLaw μ) =
          -finiteTiltCoordinate h.swap i := by
  have hpull {p : Environment → Prop} (hp : ∀ᵐ ω ∂environmentLaw μ, p ω) :
      ∀ᵐ ω ∂environmentLaw μ, p (environmentSwap ω) := by
    apply ae_of_ae_map measurable_environmentSwap.aemeasurable
    rwa [environmentLaw_map_environmentSwap μ]
  have hzero : (0 : Lattice).swap = 0 := by
    apply Prod.ext <;> rfl
  have hcomm (z : Lattice) (ω : Environment) :
      environmentSwap (environmentTranslationEquiv z ω) =
        environmentTranslationEquiv z.swap (environmentSwap ω) := by
    funext w
    simp only [environmentSwap_apply, environmentTranslationEquiv_apply, Prod.swap_add,
      Prod.swap_swap]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · have hpair : Measurable (fun p : (Lattice × Lattice) × Environment =>
        ((p.1.1.swap, p.1.2.swap), environmentSwap p.2)) :=
      (((measurable_fst.fst.snd).prodMk measurable_fst.fst.fst).prodMk
        ((measurable_fst.snd.snd).prodMk measurable_fst.snd.fst)).prodMk
        (measurable_environmentSwap.comp measurable_snd)
    exact hcov.1.comp hpair
  · intro x y z
    filter_upwards [hpull (hcov.2.1 x.swap y.swap z.swap)] with ω hω
    simpa only [swapCocycleCoordinates, Prod.swap_add, hcomm] using hω
  · filter_upwards [hpull hcov.2.2] with ω hω
    intro x y z
    exact hω x.swap y.swap z.swap
  · filter_upwards [hpull hrec] with ω hω
    intro z
    simpa [swapCocycleCoordinates, environmentSwap, Prod.swap, Prod.swap_add, min_comm]
      using hω z.swap
  · intro i
    let j : Fin 2 := if i.val = 0 then 1 else 0
    have hstep : (finiteEdgeStep i).swap = finiteEdgeStep j := by
      fin_cases i <;> decide
    have htilt : finiteTiltCoordinate h j = finiteTiltCoordinate h.swap i := by
      fin_cases i <;> simp [j, finiteTiltCoordinate, Prod.swap]
    have hEq : swapCocycleCoordinates B 0 (finiteEdgeStep i) =
        fun ω => B 0 (finiteEdgeStep j) (environmentSwap ω) := by
      funext ω
      rw [swapCocycleCoordinates, hzero, hstep]
    rw [hEq]
    refine ⟨(measurePreserving_environmentSwap μ).integrable_comp_of_integrable (hInt j), ?_⟩
    rw [← integral_map measurable_environmentSwap.aemeasurable
      (f := B 0 (finiteEdgeStep j)) (by
        rw [environmentLaw_map_environmentSwap μ]
        exact (hInt j).aestronglyMeasurable),
      environmentLaw_map_environmentSwap μ, hmean, htilt]

/-- The horizontal tail of the exchanged field equals the vertical tail
of the original field under the same i.i.d. law. -/
theorem measure_swap_cocycle_horizontal_gt
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (B : Lattice → Lattice → Environment → ℝ)
    (hcov : isShiftCovariantCocycle (environmentLaw μ)
      (fun z ω => environmentTranslationEquiv z ω) B) (t : ℝ) :
    environmentLaw μ {ω | t < swapCocycleCoordinates B 0 (finiteEdgeStep 0) ω} =
      environmentLaw μ {ω | t < B 0 (finiteEdgeStep 1) ω} := by
  let A : Set Environment := {ω | t < B 0 (finiteEdgeStep 1) ω}
  have hpair : Measurable (fun ω : Environment => (((0 : Lattice), finiteEdgeStep 1), ω)) :=
    measurable_const.prodMk measurable_id
  have hM : Measurable (B 0 (finiteEdgeStep 1)) := hcov.1.comp hpair
  have hA : MeasurableSet A := measurableSet_lt measurable_const hM
  have hswap : swapCocycleCoordinates B 0 (finiteEdgeStep 0) =
      fun ω => B 0 (finiteEdgeStep 1) (environmentSwap ω) := by
    funext ω
    have hz : (0 : Lattice).swap = 0 := by apply Prod.ext <;> rfl
    rw [swapCocycleCoordinates, hz]
    simp [finiteEdgeStep, Prod.swap]
  rw [hswap]
  calc
    _ = ((environmentLaw μ).map environmentSwap) A :=
      (Measure.map_apply measurable_environmentSwap hA).symm
    _ = _ := by rw [environmentLaw_map_environmentSwap μ]

end LPP.Busemann.Moments
