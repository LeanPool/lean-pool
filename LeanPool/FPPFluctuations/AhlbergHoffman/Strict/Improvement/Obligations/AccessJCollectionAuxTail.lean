/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccessJCollectionAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutExcessTailSumAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutExcessTailSumAuxLocal
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutTail

/-! # Uniform bounded-travel estimates for translated cut excesses -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.AccessJCollectionAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- Nonnegative-real version of a translated excess field. -/
noncomputable def excess (π : RoadPair P g n) (ap : AccessParams) (d : ℤ × ℤ)
    (z : ℤ × ℤ) (x : World π.U (Bool × ℤ)) : ℝ≥0 :=
  (cutExcess π ap (z + d) x).toNNReal

theorem measurable_tails (π : RoadPair P g n) (ap : AccessParams) (d : ℤ × ℤ) (R : ℕ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    Measurable (tails (excess π ap d) R) := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  apply Measurable.iSup
  intro l
  apply Measurable.iSup_Prop
  apply Finset.measurable_sum
  intro z _
  have hm : Measurable (excess π ap d z) :=
    (CutExcessStationaryAux.measurable_cutExcess π ap (z + d)).ennreal_toNNReal
  exact Measurable.ite (measurableSet_lt measurable_const hm.coe_nnreal_real)
    hm.coe_nnreal_ennreal measurable_const

/-- The constant in the translated list estimate precedes the geometry and the translation. -/
theorem translated_excess_bound
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (p : ℝ) (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞)) (hμ : IsShapeNorm P μ)
    (r₀ S rObs K Hw m : ℕ) (hm : 4 < m) (hH : Hw = 4 * (m + 2))
    (hK : 20 * (Hw + r₀ + 10) < K) (C : ℝ) (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n),
      2 * latticeConstant g ≤ (n : ℝ) →
      let ap : AccessParams := ⟨S, rObs, K, Hw, m, π.value + (n : ℝ) ^ (9 / 10 : ℝ)⟩
      letI := worldMeasurableSpace π.U (Bool × ℤ)
      (∀ z, (∀ ℓ, ∫⁻ x, cutControl π ap.S ap.rObs ap.K ap.H ap.aₙ z ℓ x
          ∂(worldLaw P π.U (Bool × ℤ)) ≤ ENNReal.ofReal C) ∧
        ∀ t : ℝ, 0 < t → worldLaw P π.U (Bool × ℤ)
          {x | ENNReal.ofReal t < cutExcess π ap z x} ≤
            4 * min 1 (ENNReal.ofReal (C / t) ^ m)) →
      ∀ d : ℤ × ℤ, ∀ R : ℕ,
        ∫⁻ x, tails (excess π ap d) R x ∂(worldLaw P π.U (Bool × ℤ)) ≤
          ENNReal.ofReal (D * ((R : ℝ) + 1)) := by
  classical
  let ρ := 4 * K + rObs + Hw + r₀ + 12
  let colors : ℕ+ := ⟨(2 * ρ + 2) ^ 2, by positivity⟩
  obtain ⟨C₀, hC₀, hlist⟩ := CutExcessTailSumAux.polynomial_lists colors
  let a : ℝ := -(m : ℝ) / 2
  let B : ℝ := 2 * (C ^ m + 1)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ha : a < -1 := by
    have hm' : (4 : ℝ) < m := by exact_mod_cast hm
    dsimp [a]
    linarith only [hm']
  have hcoef : 0 ≤ 1 - 1 / (a + 1) := by
    have hh : 1 / (a + 1) ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith only [ha])
    linarith only [hh]
  refine ⟨C₀ * (B * (1 - 1 / (a + 1))),
    mul_nonneg hC₀.le (mul_nonneg hB hcoef), ?_⟩
  intro g n π hn ap ht d R
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have := WorldLawIndep.isProbabilityMeasure_worldLaw P π.U (Bool × ℤ)
  let U := excess π ap d
  have hUm : ∀ z, Measurable (U z) := fun z =>
    (CutExcessStationaryAux.measurable_cutExcess π ap (z + d)).ennreal_toNNReal
  obtain ⟨col, hcol⟩ := CutExcessTailSumAux.locality_coloring (g := g) (n := n) ρ
  let col' : ℤ × ℤ → Fin colors := fun z => col (z + d)
  have hind : ∀ r : Fin colors,
      iIndepFun (fun z : {z : ℤ × ℤ // col' z = r} => U z) (worldLaw P π.U (Bool × ℤ)) := by
    intro r
    apply worldLaw_indep_disjoint P F hPF π.U
      (fun z : {z : ℤ × ℤ // col' z = r} => observationRegion g n ρ (z.val + d))
      (fun z z' hne => hcol (z.property.trans z'.property.symm)
        (fun he => hne (Subtype.ext (add_right_cancel he))))
      (fun z : {z : ℤ × ℤ // col' z = r} => U z.val)
    · exact fun z => hUm z.val
    · intro z
      filter_upwards [CutExcessTailSumAux.ae_local F hPF p hp hMoment hAtom hμ
        π ap r₀ hm hH hK hn (z.val + d)] with x hx
      filter_upwards [hx] with y hy
      exact congrArg ENNReal.toNNReal hy
  have hUt : ∀ z t, 1 ≤ t → worldLaw P π.U (Bool × ℤ) {x | t < (U z x : ℝ)} ≤
      ENNReal.ofReal ((B * t ^ a) ^ 2) := by
    intro z t ht₁
    have ht₀ : 0 < t := lt_of_lt_of_le zero_lt_one ht₁
    have hsub : {x | t < (U z x : ℝ)} ⊆
        {x | ENNReal.ofReal t < cutExcess π ap (z + d) x} := by
      intro x hx
      exact lt_of_lt_of_le ((ENNReal.ofReal_lt_coe_iff ht₀.le).2 hx)
        ENNReal.coe_toNNReal_le_self
    exact (measure_mono hsub).trans (((ht (z + d)).2 t ht₀).trans
      (CutExcessTailSumAux.cut_tail_power hC ht₀ m))
  simpa only [tails, SparsePathAux.travel, U, Real.one_rpow, mul_one] using
    hlist (worldLaw P π.U (Bool × ℤ)) U hUm col' hind B a hB ha hUt 1 le_rfl R

end AhlbergHoffman.Strict.Improvement.AccessJCollectionAux
