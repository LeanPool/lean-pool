/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.WalkCost
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Statements

/-! # Exponential bounds for cheap self-avoiding paths and prescribed edge sets -/

public section

open MeasureTheory ProbabilityTheory CurvatureVariance CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal

namespace FPPLattice

/-- **Kesten's length bound** in the drafts' form (corridors.tex l.142, lattice.tex l.134): from a
specified vertex, a self-avoiding path with `k ≥ l` edges and cost `≤ c₁ k`. -/
theorem measure_exists_isPath_walkCost_le_mul_length_le (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (h0 : F {0} < ENNReal.ofReal (bondCriticalProb 1)) :
    ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C ∧
      ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
        ∀ (x : Vertex 1) (l : ℕ),
          P {ω | ∃ (y : Vertex 1) (γ : (latticeGraph 1).Walk x y), γ.IsPath ∧ l ≤ γ.length ∧
              (walkCost ω γ : ℝ) ≤ c₁ * γ.length} ≤
            ENNReal.ofReal (C * Real.exp (-(c₂ * l))) := by
  obtain ⟨a, c, ha, hc, hcheap⟩ := (kestenEstimate le_rfl F h0).exists_cheapPaths
  have hq : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  refine ⟨a, c, (1 - Real.exp (-c))⁻¹, ha, hc, inv_pos.mpr (sub_pos.mpr hq), ?_⟩
  intro P _ hP x l
  let B (j : ℕ) : Set (Config 1) :=
    {ω | ∃ (y : Vertex 1) (γ : (latticeGraph 1).Walk x y), γ.IsPath ∧
      γ.length = l + j ∧ (walkCost ω γ : ℝ) ≤ a * ((l + j : ℕ) : ℝ)}
  have hsub : {ω | ∃ (y : Vertex 1) (γ : (latticeGraph 1).Walk x y), γ.IsPath ∧
      l ≤ γ.length ∧ (walkCost ω γ : ℝ) ≤ a * γ.length} ⊆ ⋃ j, B j := by
    rintro ω ⟨y, γ, hγ, hl, hcost⟩
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hl
    exact Set.mem_iUnion.mpr ⟨j, y, γ, hγ, hj, hj ▸ hcost⟩
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  have hj (j : ℕ) : P (B j) ≤
      ENNReal.ofReal (Real.exp (-(c * l)) * Real.exp (-c) ^ j) := by
    refine (hcheap P hP x (l + j)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  refine (tsum_le_tsum hj).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    ((summable_geometric_of_lt_one (Real.exp_nonneg _) hq).mul_left _),
    tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _) hq, mul_comm]

private theorem lattice_measure_ge_sum_weight_le {F : Measure ℝ≥0} {P : Measure (Config 1)}
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) {b : ℝ} (hb : 0 ≤ b)
    (hexp : Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) (S : Finset (Edge 1)) (t : ℝ) :
    P {ω | t ≤ ∑ e ∈ S, (ω e : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-b * t) * (∫ x, Real.exp (b * x) ∂F) ^ S.card) := by
  let X (e : Edge 1) (ω : Config 1) : ℝ := ω e
  have hX : ∀ e, Measurable (X e) := fun e => (measurable_pi_apply e).coe_nnreal_real
  have hind : iIndepFun X P := IsIIDWeights.iIndepFun_real hP
  have hint : Integrable (fun ω => Real.exp (b * (∑ e ∈ S, X e) ω)) P :=
    hind.integrable_exp_mul_sum hX fun e _ =>
      ((IsIIDWeights.identDistrib hP e).comp (measurable_const_mul b).exp).integrable_iff.mpr hexp
  have hmgf : mgf (∑ e ∈ S, X e) P b = (∫ x, Real.exp (b * x) ∂F) ^ S.card := by
    rw [hind.mgf_sum hX]
    exact Finset.prod_eq_pow_card fun e _ =>
      mgf_congr_of_identDistrib _ _ (IsIIDWeights.identDistrib hP e) _
  have h := measure_ge_le_exp_mul_mgf t hb hint
  rw [hmgf] at h
  have h' := ENNReal.ofReal_le_ofReal h
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h'
  simpa only [Finset.sum_apply] using h'

/-- **Prescribed edge sets** (lattice.tex eq. `fixedpath`): `P(Σ_S τ > C|S| + s) ≤ C e^{−c(|S|+s)}`.
-/
theorem measure_sum_weight_gt_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
      IsIIDWeights P F → ∀ (S : Finset (Edge 1)) (s : ℝ), 0 ≤ s →
        P {ω | C * S.card + s < ∑ e ∈ S, (ω e : ℝ)} ≤
          ENNReal.ofReal (C * Real.exp (-(c * (S.card + s)))) := by
  obtain ⟨b, hb, hi⟩ := hexp
  let M := ∫ x : ℝ≥0, Real.exp (b * x) ∂F
  have hM : 1 ≤ M := by
    calc 1 = ∫ _ : ℝ≥0, (1 : ℝ) ∂F := by simp
      _ ≤ M := integral_mono (integrable_const _) hi fun x =>
        Real.one_le_exp_iff.mpr (mul_nonneg hb.le x.coe_nonneg)
  let C := max 1 ((Real.log M + b) / b)
  have hC : 1 ≤ C := le_max_left _ _
  have hcoef : Real.log M + b ≤ b * C := by
    have h : (Real.log M + b) / b ≤ C := le_max_right _ _
    rw [mul_comm]
    exact (div_le_iff₀ hb).mp h
  refine ⟨C, b, by linarith, hb, fun P _ hP S s _hs => ?_⟩
  refine (measure_mono (fun ω hω => (show C * S.card + s < ∑ e ∈ S, (ω e : ℝ) from hω).le)).trans
    ((lattice_measure_ge_sum_weight_le hP hb.le hi S (C * S.card + s)).trans
      (ENNReal.ofReal_le_ofReal ?_))
  change Real.exp (-b * (C * S.card + s)) * M ^ S.card ≤ _
  rw [← Real.exp_log (by linarith : 0 < M), ← Real.exp_natCast_mul, ← Real.exp_add]
  calc Real.exp (-b * (C * S.card + s) + S.card * Real.log M)
      ≤ Real.exp (-(b * (S.card + s))) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg S.card : (0 : ℝ) ≤
        S.card)]
    _ ≤ C * Real.exp (-(b * (S.card + s))) := le_mul_of_one_le_left (Real.exp_nonneg _) hC

/-- **Prescribed paths** (lattice.tex eq. `fixedpath`, for a walk with distinct edges). -/
theorem measure_walkCost_gt_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
      IsIIDWeights P F → ∀ {x y : Vertex 1} (γ : (latticeGraph 1).Walk x y), γ.IsTrail →
        ∀ s : ℝ, 0 ≤ s →
          P {ω | C * γ.length + s < (walkCost ω γ : ℝ)} ≤
            ENNReal.ofReal (C * Real.exp (-(c * (γ.length + s)))) := by
  classical
  obtain ⟨C, c, hC, hc, h⟩ := measure_sum_weight_gt_le F hexp
  refine ⟨C, c, hC, hc, fun P _ hP x y γ hγ s hs => ?_⟩
  let S := Finset.univ.image (dartEdge γ)
  have hinj := injective_dartEdge γ hγ.edges_nodup
  have hcard : S.card = γ.length := by
    simp [S, Finset.card_image_of_injective _ hinj]
  have hcost (ω : Config 1) : (walkCost ω γ : ℝ) = ∑ e ∈ S, (ω e : ℝ) := by
    rw [coe_walkCost_eq_sum, Finset.sum_image (fun _ _ _ _ h => hinj h)]
  simpa only [hcard, ← hcost] using h P hP S s hs

end FPPLattice
