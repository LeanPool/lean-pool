/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173RookFourthDensity
public import LeanPool.C173.C173HierarchyMixedAction
import Mathlib.Tactic.Ring

/-! # Exact q₄ pairing reduced to the original fourth-action tuples -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory
open scoped NNReal ENNReal
namespace C173.Call47

open Pathwise RootDensity Hierarchy RookPath
open Call38 (Site PairGraph pairStiffness)
open Call40 Call44

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- Literal physical four-vertex tuple expression of the conditional
quartic action, with every original endpoint atom and bulk clock,
including its Taylor factorial. -/
def nativeProfileActualFourthTuple {K : Matrix Site Site ℝ} {T : ℝ} {H : ℝ≥0}
    (R : GibbsQuarticPath P K 0 0 T) (y : Call34.BrightPath H) : ℝ :=
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y
  ((words (List.replicate 4 linearKinds)).map (fun w ↦
    ∫ t, hierarchyTupleIntegrand K T μ w.get t ∂tupleTimeMeasure H w.get)).sum/24

/-- The original fourth coefficient leaf is exactly the fully ordered
conditional physical tuple expansion, with no approximation in the
window or the diagonal time. -/
theorem nativeProfile_fourth_pure_eq_actual_fourth_tuple {K : Matrix Site Site ℝ} {T : ℝ}
    (hK : K.PosDef) (hT : 0 < T) {H : ℝ≥0} (hH : 0 < H)
    (R : GibbsQuarticPath P K 0 0 T) (hiR : R.InitialNoiseIndependent) (y : Call34.BrightPath H) :
    observedFourthPure (H := H) R y = nativeProfileActualFourthTuple (H := H) R y := by
  have h := (native_mixed_action_integral_words K hK hT R hiR hH y 4 0).2
  simp only [pow_zero, mul_one, List.replicate_zero, List.append_nil] at h
  exact congrArg (fun q : ℝ ↦ q/24) h

private theorem pair_stiffness_pos (G : PairGraph) {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) :
    (pairStiffness G α κ).PosDef := by
  rw [StaticEq30.pairStiffness_eq_harmonicGraphMatrix]
  exact harmonicGraphMatrix_posDef (StaticEq30.pairSimpleGraph G) hα hκ

/-- Under the original harmonic readout, a centered square-integrable
witness pairs with exactly the frozen Rook-minus-Shrikhande fourth
physical tuple contrast. The original normalizer drops out by the
measured centering; all time types and weighted endpoint atoms remain. -/
theorem nativeProfile_q4_pairing_eq_physical_tuples {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hRi : R.InitialNoiseIndependent) (hSi : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) :
    let ν := homogeneousObservedLaw (H := H) R
    ∀ (W : Call34.BrightPath H → ℝ), MemLp W 2 ν → (∫ y, W y ∂ν) = 0 →
      (∫ y, W y * nativePathFourth (H := H) R S y ∂ν) =
        ∫ y, W y * (nativeProfileActualFourthTuple (H := H) R y -
          nativeProfileActualFourthTuple (H := H) S y) ∂ν := by
  let ν := homogeneousObservedLaw (H := H) R
  let q := observedFourthPure (H := H) R - observedFourthPure (H := H) S
  let c := ∫ y, q y ∂ν
  dsimp only
  intro W hW h0
  have hq : MemLp q 2 ν := (native_pair_fourth_raw_error hα hκ hT R S hRi hSi hH).1
  have hI : Integrable (fun y ↦ W y * q y) ν := hW.integrable_mul hq
  let : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have hIW : Integrable W ν := hW.integrable (by norm_num)
  change (∫ y, W y * (q y-c) ∂ν) = _
  calc
    _ = ∫ y, W y * q y-W y * c ∂ν := by simp_rw [mul_sub]
    _ = ∫ y, W y * q y ∂ν := by rw [integral_sub hI (hIW.mul_const c), integral_mul_const,
      h0, zero_mul, sub_zero]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      change W y * (observedFourthPure (H := H) R y-observedFourthPure (H := H) S y) = _
      rw [nativeProfile_fourth_pure_eq_actual_fourth_tuple (pair_stiffness_pos .rook hα hκ)
        hT hH R hRi,
        nativeProfile_fourth_pure_eq_actual_fourth_tuple (pair_stiffness_pos .shrikhande hα
          hκ) hT hH S hSi]

end C173.Call47
