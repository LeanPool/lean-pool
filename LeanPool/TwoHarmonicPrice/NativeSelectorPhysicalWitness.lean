/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeCommonFrontierFamily
public import LeanPool.TwoHarmonicPrice.NativeFrontierNearOptimalChart

/-! The common horizontal fundamental region and a stationary observation witness.
The definition deliberately does not assert a generator identification. -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped NNReal BoundedContinuousFunction Topology ContDiff

namespace C201.AppendixB.Selector.Common
open SpeedChange.OneSided Cells

/-- Takes the horizontal representatives in the intervals of lengths 2π and 1. -/
def liftPoint (x : Horizontal) : CellVector :=
  ![((AddCircle.measurableEquivIco (2 * Real.pi) 0) x.1).1,
    ((AddCircle.measurableEquivIco 1 0) x.2).1]

theorem measurable_liftPoint : Measurable liftPoint := by
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact
      measurable_subtype_coe.comp
        ((AddCircle.measurableEquivIco _ _).measurable.comp measurable_fst)
  · exact
      measurable_subtype_coe.comp
        ((AddCircle.measurableEquivIco _ _).measurable.comp measurable_snd)

theorem quotient_lift (x : Horizontal) : quotient (liftPoint x) = x :=
  Prod.ext ((AddCircle.measurableEquivIco _ 0).symm_apply_apply x.1)
    ((AddCircle.measurableEquivIco _ 0).symm_apply_apply x.2)

/-- The pushforward of horizontal Haar measure to the chosen representatives. -/
def liftLaw :=
  haar.map liftPoint
instance liftLaw_prob : IsProbabilityMeasure liftLaw :=
  ⟨by
    rw [liftLaw, Measure.map_apply measurable_liftPoint MeasurableSet.univ, preimage_univ,
      measure_univ]⟩

theorem quotient_preserves : MeasurePreserving quotient liftLaw haar := by
  refine ⟨continuous_quotient.measurable, ?_⟩
  rw [liftLaw, Measure.map_map continuous_quotient.measurable measurable_liftPoint,
    show quotient ∘ liftPoint = id from funext quotient_lift, Measure.map_id]

/-- A stationary smooth elliptic selector witness with two exact responses, mean mobility m and
cost at most K. -/
def PhysicalWitness (m K : ℝ) (target : Plane) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (D : Cells ι Horizontal) (J : ι → CellVector)
    (σ : ι → Fin 2 → CellVector) (smooth : ∀ i, ContDiff ℝ ∞ (fun y => D.d i (quotient y)))
    (ell : ∀ i, (blockA σ i).PosDef) (k : ℕ) (p : Plane) (γ : ℝ) (hγ : 0 < γ),
    let S := D.coefficients J σ quotient smooth ell k p hγ
    let B := D.blend k
    let ν := physicalLaw (B.density (Fin 2)) (selectorOperationalLaw haar) (γ, p)
    let V : CellVector →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    B.response J σ quotient continuous_quotient V haar 1 (γ, p) = target.1 ∧
      B.response J σ quotient continuous_quotient V haar 2 (γ, p) = target.2 ∧
        IsProbabilityMeasure ν ∧
          (∀ t,
              MeasurePreserving
                (changedFlow (B.flow J σ quotient continuous_quotient (γ, p))
                  (sliceDensity (B.density (Fin 2)) (γ, p)) (mul_pos B.hp B.hl)
                  (fun x => B.density_lower ((γ, p), x)) t)
                ν ν) ∧
            (∀ y s b paths,
                S.density (y, s) =
                  B.density (Fin 2) ((γ, p), quotient y, ((s : SelectorCircle), b), paths)) ∧
              ContDiff ℝ ∞ S.density ∧
                ContDiff ℝ ∞ S.current ∧
                  (∀ a b, ContDiff ℝ ∞ (fun x => S.mobility x a b)) ∧
                    (∀ x, 0 < S.density x ∧ (S.mobility x).PosDef ∧ S.fluxDivergence x = 0) ∧
                      (∫ x, S.density x ∂liftLaw.prod selectorIntervalHaar) = 1 ∧
                        (∫ x,
                              S.density x *
                                S.mobility x (.inl 0)
                                  (.inl 0) ∂liftLaw.prod selectorIntervalHaar) =
                            m ∧
                          (∫ x,
                              S.density x *
                                fluxCost (S.mobility x)
                                  (S.current x) ∂liftLaw.prod selectorIntervalHaar) ≤
                            K

/-- The identity continuous linear equivalence on the plane of response pairs. -/
abbrev identityChart :=
  ContinuousLinearEquiv.refl ℝ Plane
/-- The norm of the inverse map from the response plane to complex coordinates. -/
def distortion :=
  ‖(Complex.equivRealProdCLM.trans identityChart).symm.toContinuousLinearMap‖
/-- The two response deficits from one divided by the mean mobility. -/
def normalized (m : ℝ) (target : Plane) : Plane :=
  ((1 - target.1) / m, (1 - target.2) / m)

theorem witness_of_cells {ι : Type} [Fintype ι] [Nonempty ι] (D : Cells ι Horizontal)
    (J : ι → CellVector) (σ : ι → Fin 2 → CellVector) {m R ε K : ℝ} (hm : 0 < m) (hR : 0 < R)
    (hε : 0 < ε)
    (data :
      ∀ i,
        ContDiff ℝ ∞ (fun x => D.d i (quotient x)) ∧
          (∫ y, D.d i y ∂haar) = 1 ∧ (blockA σ i).PosDef ∧ blockA σ i 0 0 = m)
    (v : ι → Plane) (target : Plane)
    (cell₁ :
      ∀ i, |(1 - D.separate J σ quotient continuous_quotient haar 0 1 i) / m - (v i).1| ≤ ε)
    (cell₂ :
      ∀ i, |(1 - D.separate J σ quotient continuous_quotient haar 0 2 i) / m - (v i).2| ≤ ε)
    (aff : ∀ p ∈ closedBall (normalized m target) R, (D.blend 0).ideal v p = p)
    (cost : ∀ p, ∑ i, (D.w p i : ℝ) * fluxCost (blockA σ i) (J i) ≤ K)
    (budget : distortion * (3 * ε) < R) : PhysicalWitness m K target := by
  have smooth := fun i => (data i).1
  have ell := fun i => (data i).2.2.1
  have ha :
    ∀ p ∈ disk identityChart 0 target m R, (D.blend 0).ideal v p = identityChart (p - 0) := by
    simpa only [disk, identityChart, ContinuousLinearEquiv.refl_apply,
      ContinuousLinearEquiv.refl_symm, zero_add, sub_zero, normalized] using aff
  have hb : distortion * (2 * (m * ε) / m + ε) < R := by
    rw [show 2 * (m * ε) / m + ε = 3 * ε by field_simp; ring]
    exact budget
  have hit :=
    D.exact_smooth_selector J σ quotient continuous_quotient haar liftLaw 0 quotient_preserves
      smooth ell (fun i => (data i).2.1) hm hR (mul_pos hm hε) (fun i => (data i).2.2.2) v
      identityChart 0 target cell₁ cell₂ ha (fun p _ => cost p) hb
  obtain ⟨k, hk⟩ := hit.exists
  obtain ⟨γ, p, _, hγ, h⟩ := hk.exists
  exact ⟨ι, inferInstance, inferInstance, D, J, σ, smooth, ell, k, p, γ, hγ, h⟩

end C201.AppendixB.Selector.Common
