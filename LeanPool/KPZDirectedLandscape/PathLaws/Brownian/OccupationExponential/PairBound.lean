/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.OccupationExponential.ExponentialIntegrability
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.OccupationExponential.FiniteHolder

/-! The finite-pair Hölder extension of [BI-4.2]. -/

@[expose] public section

namespace PathLaws.OccupationExponential

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- Nonnegative integration commutes with the finite sum of pair
potentials, as used before Hölder in [BI-4.2]. -/
theorem potentialOccupation_pair_sum
    {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ≥0}
    (V : ℝ → ℝ≥0) (hV : Measurable V) (edges : Finset (ι × ι))
    (X : Iic T → ι → ℝ) (hX : Measurable X) :
    potentialOccupation (pairOccupationPotential V edges) X =
      ∑ e ∈ edges, potentialOccupation V (fun u => X u e.2 - X u e.1) := by
  unfold potentialOccupation pairOccupationPotential
  simp only [ENNReal.ofNNReal_finsetSum]
  exact lintegral_finsetSum edges fun e _ =>
    (hV.comp (((measurable_pi_apply e.2).comp hX).sub
      ((measurable_pi_apply e.1).comp hX))).coe_nnreal_ennreal

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {T : ℝ≥0} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- Hölder for finitely many pairs gives the same scalar constant at
`card(edges) * α`, even when edges overlap. Self-pairs are excluded;
otherwise distinct pairs need no independence. Choosing the six unordered
pairs of four independent coordinates gives exactly the `C(T,6α)` bound
used in [BI-4.2], [BI-4.6] and [BI-4.8]. -/
theorem _root_.PathLaws.brownian_pair_potentialOccupationExponential_le_provider
    {Bv : Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ (1 : Matrix ι ι ℝ) T Bv P)
    (V : ℝ → ℝ≥0) (hV : Measurable V)
    (hmass : (∫⁻ y : ℝ, (V y : ℝ≥0∞)) = 1)
    (edges : Finset (ι × ι)) (hedges : ∀ e ∈ edges, e.1 ≠ e.2)
    (x : ι → ℝ) (α : ℝ≥0) :
    (∀ᵐ ω ∂P,
      Integrable
        (fun u => (pairOccupationPotential V edges (fun i => x i + Bv u ω i) : ℝ))
        (occupationTimeMeasure T) ∧
      potentialOccupation (pairOccupationPotential V edges)
        (fun u i => x i + Bv u ω i) ≠ ⊤) ∧
    (∫⁻ ω, potentialOccupationExponential α (pairOccupationPotential V edges)
      (fun u i => x i + Bv u ω i) ∂P) ≤
      ENNReal.ofReal (occupationExponentialBound T ((edges.card : ℝ≥0) * α)) ∧
    Integrable (fun ω => Real.exp ((α : ℝ) *
      (potentialOccupation (pairOccupationPotential V edges)
        (fun u i => x i + Bv u ω i)).toReal)) P ∧
    (∫ ω, Real.exp ((α : ℝ) *
      (potentialOccupation (pairOccupationPotential V edges)
        (fun u i => x i + Bv u ω i)).toReal) ∂P) ≤
      occupationExponentialBound T ((edges.card : ℝ≥0) * α) := by
  let := hB.probability
  let D := fun e : ι × ι => brownianCoordinateDifference Bv e.1 e.2
  let d := fun e : ι × ι => x e.2 - x e.1
  let O := fun e ω => potentialOccupation V (fun u => d e + D e u ω 0)
  let F := fun e ω => potentialOccupationExponential α V (fun u => d e + D e u ω 0)
  let OP := fun ω => potentialOccupation (pairOccupationPotential V edges) (fun u i => x i + Bv u ω
    i)
  let C := occupationExponentialBound T ((edges.card : ℝ≥0) * α)
  have hD (e : ι × ι) (he : e ∈ edges) : IsBrownianVectorOn ℱ
      ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) T (D e) P :=
    hB.difference_provider e.1 e.2 (hedges e he)
  have hpath (e : ι × ι) (ω : Ω) :
      (fun u => (x e.2 + Bv u ω e.2) - (x e.1 + Bv u ω e.1)) =
        (fun u => d e + D e u ω 0) := by
    funext u
    dsimp only [d, D, brownianCoordinateDifference]
    rw [PiLp.toLp_apply]
    ring
  have hmO (e : ι × ι) (he : e ∈ edges) : AEMeasurable (O e) P := by
    have hm := (brownian_ordered_moment_le (hD e he) V hV hmass (d e) 1).1
    apply hm.congr
    filter_upwards [(PathLaws.brownian_potentialOccupation_factorial_moments_provider (hD e he) V hV
      hmass (d e) 1).1]
      with ω hω
    simpa only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] using hω.symm
  -- Each coordinate difference has variance rate two, irrespective of overlap.
  have hgood : ∀ᵐ ω ∂P, ∀ e ∈ edges,
      Integrable (fun u => (V ((x e.2 + Bv u ω e.2) - (x e.1 + Bv u ω e.1)) : ℝ))
        (occupationTimeMeasure T) ∧ O e ω ≠ ⊤ := by
    apply ae_all_iff.mpr
    intro e
    apply ae_all_iff.mpr
    intro he
    filter_upwards [(PathLaws.brownian_potentialOccupation_first_moment_provider (hD e he) V hV
      hmass (d e)).2] with ω hω
    refine ⟨hω.1.congr (Filter.Eventually.of_forall fun u => ?_), hω.2⟩
    exact congrArg (fun r => (V r : ℝ)) (congrFun (hpath e ω) u).symm
  have hsum : OP =ᵐ[P] fun ω => ∑ e ∈ edges, O e ω := by
    filter_upwards [hB.continuous] with ω hω
    have hp : Measurable (fun u i => x i + Bv u ω i) :=
      (continuous_pi fun i => continuous_const.add
        ((by fun_prop : Continuous fun z : EuclideanSpace ℝ ι => z i).comp hω)).measurable
    calc
      _ = ∑ e ∈ edges, potentialOccupation V
          (fun u => (x e.2 + Bv u ω e.2) - (x e.1 + Bv u ω e.1)) :=
        potentialOccupation_pair_sum V hV edges _ hp
      _ = _ := Finset.sum_congr rfl fun e _ => congrArg (potentialOccupation V) (hpath e ω)
  have hfin : ∀ᵐ ω ∂P, OP ω ≠ ⊤ := by
    filter_upwards [hsum, hgood] with ω hω hgoodω
    rw [hω]
    exact ENNReal.sum_ne_top.mpr fun e he => (hgoodω e he).2
  have hint : ∀ᵐ ω ∂P,
      Integrable (fun u => (pairOccupationPotential V edges (fun i => x i + Bv u ω i) : ℝ))
        (occupationTimeMeasure T) ∧ OP ω ≠ ⊤ := by
    filter_upwards [hgood, hfin] with ω hω hfinω
    refine ⟨?_, hfinω⟩
    have hi := integrable_finsetSum edges (fun e he => (hω e he).1)
    exact hi.congr (Filter.Eventually.of_forall fun u =>
      (NNReal.coe_sum edges (fun e => V ((x e.2 + Bv u ω e.2) - (x e.1 + Bv u ω e.1)))).symm)
  have hmOP : AEMeasurable OP P :=
    (edges.aemeasurable_fun_sum fun e he => hmO e he).congr hsum.symm
  have hmF (e : ι × ι) (he : e ∈ edges) : AEMeasurable (F e) P :=
    EReal.measurable_exp.comp_aemeasurable (((hmO e he).const_mul (α : ℝ≥0∞)).coe_ereal_ennreal)
  -- Exponential additivity and equal-exponent Hölder give the common scalar bound.
  have hprod : (fun ω => potentialOccupationExponential α (pairOccupationPotential V edges)
      (fun u i => x i + Bv u ω i)) =ᵐ[P] fun ω => ∏ e ∈ edges, F e ω := by
    filter_upwards [hsum] with ω hω
    change EReal.exp (((α : ℝ≥0∞) * OP ω).toEReal) = _
    rw [hω]
    exact exp_occupation_finsetSum edges (α : ℝ≥0∞) (fun e => O e ω)
  have hb : (∫⁻ ω, potentialOccupationExponential α (pairOccupationPotential V edges)
      (fun u i => x i + Bv u ω i) ∂P) ≤ ENNReal.ofReal C := by
    rw [lintegral_congr_ae hprod]
    by_cases he : edges.Nonempty
    · apply lintegral_finsetProd_le_common_moment edges he F hmF
      intro e he
      have hb := (PathLaws.brownian_potentialOccupationExponential_le_provider (hD e he) V hV hmass
        (d e) ((edges.card : ℝ≥0) * α)).2.1
      have hpow (ω : Ω) : F e ω ^ edges.card =
          potentialOccupationExponential ((edges.card : ℝ≥0) * α) V (fun u => d e + D e u ω 0) := by
        unfold F potentialOccupationExponential
        rw [exp_occupation_pow, ENNReal.coe_mul, ENNReal.coe_natCast]
      simpa only [hpow] using hb
    · have hempty : edges = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
      have hC : (1 : ℝ) ≤ C := by
        change 1 ≤ occupationExponentialBound T ((edges.card : ℝ≥0) * α)
        unfold occupationExponentialBound
        exact one_le_pow₀ (by norm_num)
      simpa only [hempty, Finset.prod_empty, lintegral_const, measure_univ, one_mul,
        ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hC
  have hC : 0 ≤ C := by dsimp [C]; unfold occupationExponentialBound; positivity
  have hr := integrable_real_exponential_of_lintegral_le OP hmOP hfin α C hC hb
  exact ⟨hint, hb, hr.1, hr.2⟩


end PathLaws.OccupationExponential
