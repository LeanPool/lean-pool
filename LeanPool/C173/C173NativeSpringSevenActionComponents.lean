/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringTranslatedAction
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Seven Action Components -/

@[expose] public section
noncomputable section
open Matrix Set MeasureTheory
open scoped NNReal BigOperators

namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call38

/-- The clamped bright path divided by the original sixteen-site count. -/
def nativeSpringExtendedBright {H : ℝ≥0}
    (y : Call34.BrightPath H) (t : ℝ) : ℝ :=
  y (projIcc 0 (H : ℝ) H.coe_nonneg t)/16

/-- The sum of site powers of the extended original dark path. -/
def nativeSpringExtendedDarkPower {H : ℝ≥0}
    (z : StatePath Site H) (j : ℕ) (t : ℝ) : ℝ :=
  ∑ i : Site, (extendPath H.coe_nonneg z t i) ^ j

/-- The true H,R,U bright-coupled/uncoupled bulk forms from the
physical quartic action, respectively. -/
def nativeSpringExtendedH {H : ℝ≥0}
    (G : PairGraph) (α κ : ℝ) (z : StatePath Site H) (t : ℝ) : ℝ :=
  let Z := extendPath H.coe_nonneg z t
  ∑ i : Site, Z i * ((pairStiffness G α κ *ᵥ Z) i + α * Z i)

/-- The cubic dark form in the original bright/dark quartic-action expansion. -/
def nativeSpringExtendedR {H : ℝ≥0}
    (G : PairGraph) (α κ : ℝ) (z : StatePath Site H) (t : ℝ) : ℝ :=
  let Z := extendPath H.coe_nonneg z t
  ∑ i : Site, (3 * (Z i) ^ 2 * (pairStiffness G α κ *ᵥ Z) i + α * (Z i) ^ 3)

/-- The dark quartic force form in the original action expansion. -/
def nativeSpringExtendedU {H : ℝ≥0}
    (G : PairGraph) (α κ : ℝ) (z : StatePath Site H) (t : ℝ) : ℝ :=
  let Z := extendPath H.coe_nonneg z t
  ∑ i : Site, (Z i) ^ 3 * (pairStiffness G α κ *ᵥ Z) i

/-- The bright-only endpoint and bulk part of the original action. -/
def nativeSpringActionDeterministic {H : ℝ≥0}
    (α T : ℝ) (y : Call34.BrightPath H) : ℝ :=
  let m := nativeSpringExtendedBright y
  16 * m 0 ^ 4 + 16 * m H ^ 4+
    4 * (∫ t in 0..(H : ℝ), 16 * α * m t ^ 4)-
    12 * T * (∫ t in 0..(H : ℝ), 16 * m t ^ 2)

/-- The seven original endpoint and bulk bright/dark action components. -/
def nativeSpringSevenActionComponents {H : ℝ≥0}
    (G : PairGraph) (α κ T : ℝ) (y : Call34.BrightPath H)
    (j : Fin 7) (z : StatePath Site H) : ℝ :=
  let m := nativeSpringExtendedBright y
  let Q := nativeSpringExtendedDarkPower z
  ![6 * m 0 ^ 2 * Q 2 0,
    4 * m 0 * Q 3 0,
    6 * m H ^ 2 * Q 2 H,
    4 * m H * Q 3 H,
    12 * (∫ t in 0..(H : ℝ), m t ^ 2 * nativeSpringExtendedH G α κ z t),
    4 * (∫ t in 0..(H : ℝ), m t * nativeSpringExtendedR G α κ z t),
    Q 4 0 + Q 4 H + 4 * (∫ t in 0..(H : ℝ), nativeSpringExtendedU G α κ z t)-
      12 * T * (∫ t in 0..(H : ℝ), Q 2 t)] j

/-- Exact decomposition of the entire action depending on the observed
path into four endpoint components, two ordinary force-clock components,
and a bright-independent dark action. The remaining scalar is purely
deterministic for fixed y and can therefore be removed from dark variance. -/
theorem native_spring_translated_action_seven_sum {H : ℝ≥0}
    (G : PairGraph) (α κ : ℝ) {T : ℝ} (hT : 0 < T)
    (z : StatePath Site H) (y : Call34.BrightPath H)
    (hz : ∀ v : Horizon (H : ℝ), (∑ i : Site, z v i) = 0) :
    8 * T * physicalActionA (pairStiffness G α κ) T H
      (extendPath H.coe_nonneg (z + Call34.brightLift y)) =
      nativeSpringActionDeterministic α T y+
        ∑ j : Fin 7, nativeSpringSevenActionComponents G α κ T y j z := by
  let m := nativeSpringExtendedBright y
  let Q := nativeSpringExtendedDarkPower z
  let Hf := nativeSpringExtendedH G α κ z
  let R := nativeSpringExtendedR G α κ z
  let U := nativeSpringExtendedU G α κ z
  let Z := extendPath H.coe_nonneg z
  have zC : Continuous Z := z.continuous.comp continuous_projIcc
  have mC : Continuous m := (y.continuous.comp continuous_projIcc).div_const 16
  have ZC (i : Site) : Continuous (fun t => Z t i) := (continuous_apply i).comp zC
  have MZC (i : Site) :
      Continuous (fun t => (pairStiffness G α κ *ᵥ Z t) i) := by
    unfold mulVec dotProduct
    exact continuous_finsetSum _ (fun j _ => (ZC j).const_mul _)
  have qC (j : ℕ) : Continuous (Q j) :=
    continuous_finsetSum _ fun i _ => (ZC i).pow j
  have hC : Continuous Hf := by
    change Continuous (fun t => ∑ i : Site, Z t i * ((pairStiffness G α κ *ᵥ Z t) i + α * Z t i))
    exact continuous_finsetSum _ (fun i _ => (ZC i).mul ((MZC i).add ((ZC i).const_mul α)))
  have rC : Continuous R := by
    change Continuous (fun t => ∑ i : Site,
      (3 * (Z t i) ^ 2 * (pairStiffness G α κ *ᵥ Z t) i + α * (Z t i) ^ 3))
    exact continuous_finsetSum _ (fun i _ => (((ZC i).pow 2).const_mul 3 |>.mul (MZC i)).add
      (((ZC i).pow 3).const_mul α))
  have uC : Continuous U := by
    change Continuous (fun t => ∑ i : Site, (Z t i) ^ 3 * (pairStiffness G α κ *ᵥ Z t) i)
    exact continuous_finsetSum _ (fun i _ => ((ZC i).pow 3).mul (MZC i))
  let d₄ (t : ℝ) := 16 * α * m t ^ 4
  let f₂ (t : ℝ) := 3 * m t ^ 2 * Hf t
  let f₁ (t : ℝ) := m t * R t
  let d₂ (t : ℝ) := 16 * m t ^ 2
  have hd₄ : Continuous d₄ := (mC.pow 4).const_mul (16 * α)
  have hf₂ : Continuous f₂ := ((mC.pow 2).const_mul 3).mul hC
  have hf₁ : Continuous f₁ := mC.mul rC
  have hd₂ : Continuous d₂ := (mC.pow 2).const_mul 16
  have hsplitF :
      (∫ t in 0..(H : ℝ), d₄ t + f₂ t + f₁ t + U t) =
        (∫ t in 0..(H : ℝ), d₄ t) + (∫ t in 0..(H : ℝ), f₂ t)+
          (∫ t in 0..(H : ℝ), f₁ t)+∫ t in 0..(H : ℝ), U t := by
    have h₃ := intervalIntegral.integral_add (((hd₄.add hf₂).add hf₁).intervalIntegrable (μ
      := MeasureTheory.volume) 0 (H : ℝ))
      (uC.intervalIntegrable (μ := MeasureTheory.volume) 0 (H : ℝ))
    have h₂' := intervalIntegral.integral_add ((hd₄.add hf₂).intervalIntegrable (μ :=
      MeasureTheory.volume) 0 (H : ℝ))
      (hf₁.intervalIntegrable (μ := MeasureTheory.volume) 0 (H : ℝ))
    have h₁ := intervalIntegral.integral_add (hd₄.intervalIntegrable (μ :=
      MeasureTheory.volume) 0 (H : ℝ)) (hf₂.intervalIntegrable (μ := MeasureTheory.volume) 0
      (H : ℝ))
    simp only [Pi.add_apply] at h₃ h₂' h₁
    rw [h₃, h₂', h₁]
  have hsplitQ :
      (∫ t in 0..(H : ℝ), d₂ t + Q 2 t) =
        (∫ t in 0..(H : ℝ), d₂ t)+∫ t in 0..(H : ℝ), Q 2 t :=
    intervalIntegral.integral_add (hd₂.intervalIntegrable _ _) ((qC 2).intervalIntegrable _ _)
  have h₂ :
      (∫ t in 0..(H : ℝ), f₂ t) =
        3 * (∫ t in 0..(H : ℝ), m t ^ 2 * Hf t) := by
    calc
      _ = ∫ t in 0..(H : ℝ), 3 * (m t ^ 2 * Hf t) := by
        apply intervalIntegral.integral_congr
        intro t _
        exact mul_assoc 3 _ _
      _ = _ := intervalIntegral.integral_const_mul 3 _
  have h := native_spring_translated_physical_action G α κ hT z y hz
  change 8 * T * physicalActionA (pairStiffness G α κ) T H
      (extendPath H.coe_nonneg (z + Call34.brightLift y)) =
    (16 * m 0 ^ 4 + 6 * m 0 ^ 2 * Q 2 0 + 4 * m 0 * Q 3 0 + Q 4 0)+
    (16 * m H ^ 4 + 6 * m H ^ 2 * Q 2 H + 4 * m H * Q 3 H + Q 4 H)+
    4 * (∫ t in 0..(H : ℝ), d₄ t + f₂ t + f₁ t + U t)-
    12 * T * (∫ t in 0..(H : ℝ), d₂ t + Q 2 t) at h
  rw [h, hsplitF, hsplitQ, h₂]
  simp only [nativeSpringSevenActionComponents, nativeSpringActionDeterministic,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
  change _ = 16 * m 0 ^ 4 + 16 * m H ^ 4 + 4 * (∫ t in 0..(H : ℝ), d₄ t)-
    12 * T * (∫ t in 0..(H : ℝ), d₂ t) + _
  dsimp only [f₁]
  ring

/-- Exactly which entries of the actual seven-by-seven covariance
readback can remain after endpoint, one-slot, (1,1), and parity tests. -/
theorem native_spring_seven_action_pair_cases (i j : Fin 7) :
    i.val < 4 ∨ j.val < 4 ∨ i = 6 ∨ j = 6 ∨
      (i = 5 ∧ j = 5) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) ∨
      (i = 4 ∧ j = 4) := by
  fin_cases i <;> fin_cases j <;> decide

end C173.SpringBridge
