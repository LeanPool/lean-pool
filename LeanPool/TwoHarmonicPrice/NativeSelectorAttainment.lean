/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorSmoothFamily

/-! Exact two-correlation attainment on a single explicitly smoothed sample.
Individual cells, affine weight chart and their separate estimates are inputs.
A generator martingale problem or identity with the reverse law is not asserted here. -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped NNReal BoundedContinuousFunction Topology

namespace C201.AppendixB.Selector
open SpeedChange.OneSided

open scoped ContDiff
open Patches

namespace Cells
variable {ι κ n T : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Fintype n]
  [TopologicalSpace T] [AddCommGroup T] [IsTopologicalAddGroup T] [MeasurableSpace T]
  [BorelSpace T] [SecondCountableTopology T] [HasOuterApproxClosed (Sample ι κ T)]
  (D : Cells ι T) (J : ι → n → ℝ) (σ : ι → κ → n → ℝ) (q : (n → ℝ) →+ T) (hq : Continuous q)
  (η : Measure T) [IsProbabilityMeasure η] [η.IsAddRightInvariant] (μ : Measure (n → ℝ))
  [IsProbabilityMeasure μ] (j : n)

/-- The cell observation ignores the patch parameter, since it uses only
one independent block and its own physical density. -/
def separate (r : ℕ) (i : ι) :=
  (D.blend 0).cellResponse J σ q hq (ContinuousLinearMap.proj j) η r i

/-- Centers a closed ball at the affine solution for the scaled target deficits. -/
def disk (A : Plane ≃L[ℝ] Plane) (p₀ target : Plane) (m R : ℝ) :=
  closedBall (p₀ + A.symm ((1 - target.1) / m, (1 - target.2) / m)) R

omit [BorelSpace T] [SecondCountableTopology T] [HasOuterApproxClosed (Sample ι κ T)]
    [IsProbabilityMeasure η] [η.IsAddRightInvariant] in
private theorem blend_cellResponse_eq_separate (k r : ℕ) (i : ι) :
    (D.blend k).cellResponse J σ q hq (ContinuousLinearMap.proj j) η r i =
      D.separate J σ q hq η j r i := by
  unfold separate Blend.cellResponse Blend.cellObs
  rfl

omit [AddCommGroup T] [IsTopologicalAddGroup T] [MeasurableSpace T] [BorelSpace T]
    [SecondCountableTopology T] in
private theorem blend_ideal_eq_at_zero (k : ℕ) (v : ι → Plane) (p : Plane) :
    (D.blend k).ideal v p = (D.blend 0).ideal v p := by
  unfold Blend.ideal
  rfl

theorem exact_smooth_selector [DecidableEq n] (hqμ : MeasurePreserving q μ η)
    (smooth : ∀ i, ContDiff ℝ ∞ (fun y => D.d i (q y))) (ell : ∀ i, (blockA σ i).PosDef)
    (md : ∀ i, (∫ y, D.d i y ∂η) = 1) {m R ε δ K : ℝ} (hm : 0 < m) (hR : 0 < R) (hδ : 0 < δ)
    (hmob : ∀ i, blockA σ i j j = m) (v : ι → Plane) (A : Plane ≃L[ℝ] Plane)
    (p₀ target : Plane) (cell₁ : ∀ i, |(1 - D.separate J σ q hq η j 1 i) / m - (v i).1| ≤ ε)
    (cell₂ : ∀ i, |(1 - D.separate J σ q hq η j 2 i) / m - (v i).2| ≤ ε)
    (aff : ∀ p ∈ disk A p₀ target m R, (D.blend 0).ideal v p = A (p - p₀))
    (cost : ∀ p ∈ disk A p₀ target m R, ∑ i, (D.w p i : ℝ) * fluxCost (blockA σ i) (J i) ≤ K)
    (budget :
      ‖(Complex.equivRealProdCLM.trans A).symm.toContinuousLinearMap‖ * (2 * δ / m + ε) < R) :
    ∀ᶠ k : ℕ in atTop,
      ∀ᶠ γ in 𝓝[>] (0 : ℝ),
        ∃ p ∈ disk A p₀ target m R,
          ∃ hγ : 0 < γ,
            let S := D.coefficients J σ q smooth ell k p hγ
            let B := D.blend k
            let ν := physicalLaw (B.density κ) (selectorOperationalLaw η) (γ, p)
            let V : (n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
            B.response J σ q hq V η 1 (γ, p) = target.1 ∧
              B.response J σ q hq V η 2 (γ, p) = target.2 ∧
                IsProbabilityMeasure ν ∧
                  (∀ t,
                      MeasurePreserving
                        (changedFlow (B.flow J σ q hq (γ, p))
                          (sliceDensity (B.density κ) (γ, p)) (mul_pos B.hp B.hl)
                          (fun x => B.density_lower ((γ, p), x)) t)
                        ν ν) ∧
                    (∀ y s b paths,
                        S.density (y, s) =
                          B.density κ ((γ, p), q y, ((s : SelectorCircle), b), paths)) ∧
                      ContDiff ℝ ∞ S.density ∧
                        ContDiff ℝ ∞ S.current ∧
                          (∀ a b, ContDiff ℝ ∞ (fun x => S.mobility x a b)) ∧
                            (∀ x,
                                0 < S.density x ∧
                                  (S.mobility x).PosDef ∧ S.fluxDivergence x = 0) ∧
                              (∫ x, S.density x ∂μ.prod selectorIntervalHaar) = 1 ∧
                                (∫ x,
                                      S.density x *
                                        S.mobility x (.inl j)
                                          (.inl j) ∂μ.prod selectorIntervalHaar) =
                                    m ∧
                                  (∫ x,
                                      S.density x *
                                        fluxCost (S.mobility x)
                                          (S.current x) ∂μ.prod selectorIntervalHaar) ≤
                                    K := by
  have hi (i : ι) : Integrable (fun y => D.d i (q y)) μ :=
    hqμ.integrable_comp_of_integrable ((D.d i).integrable η)
  have hmass (i : ι) : (∫ y, D.d i (q y) ∂μ) = 1 := by
    rw [← md i, ← hqμ.map_eq]
    exact (integral_map hqμ.aemeasurable (D.d i).continuous.aestronglyMeasurable).symm
  filter_upwards [thin_for_all (ι := ι) hδ] with k hk
  have hcell₁ (i : ι) :
    |(1 - (D.blend k).cellResponse J σ q hq (ContinuousLinearMap.proj j) η 1 i) / m -
          (v i).1| ≤
      ε := by
    rw [D.blend_cellResponse_eq_separate J σ q hq η j]
    exact cell₁ i
  have hcell₂ (i : ι) :
    |(1 - (D.blend k).cellResponse J σ q hq (ContinuousLinearMap.proj j) η 2 i) / m -
          (v i).2| ≤
      ε := by
    rw [D.blend_cellResponse_eq_separate J σ q hq η j]
    exact cell₂ i
  have haff (p : Plane) (hp : p ∈ disk A p₀ target m R) :
    (D.blend k).ideal v p = A (p - p₀) := by
    rw [D.blend_ideal_eq_at_zero]
    exact aff p hp
  have hit :=
    (D.blend k).exact_stationary_selector J σ q hq (ContinuousLinearMap.proj j) η md (bad ι k)
      (bad_measurable k) hk (rate_pure k) hm v hcell₁ hcell₂ A p₀ target hR haff budget
  filter_upwards [hit] with γ hγ
  obtain ⟨p, hp, hpγ, h₁, h₂, hprob, hstation⟩ := hγ
  let S := D.coefficients J σ q smooth ell k p hpγ
  exact
    ⟨p, hp, hpγ, h₁, h₂, hprob, hstation, D.literal_density J σ q smooth ell k p hpγ,
      S.density_smooth, S.current_smooth, S.mobility_smooth, fun x =>
      ⟨S.density_pos x, S.mobility_posDef x, S.fluxDivergence_eq_zero x⟩,
      S.density_integral μ hi hmass, S.visible_mobility_integral μ j m hmob,
      (S.integrated_entropy_le μ).trans (cost p hp)⟩

end Cells
end C201.AppendixB.Selector
