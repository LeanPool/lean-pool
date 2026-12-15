/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileCommonBaseline
public import LeanPool.C173.C173NativeProfileE1ActionIntegral
public import LeanPool.C173.C173NativeProfileE1GibbsMean
import Mathlib.Tactic.Ring

/-! # Native B5 homogeneous action slope and Gibbs singleton quotient -/
@[expose] public section
noncomputable section
open Matrix MeasureTheory Set
open scoped NNReal ENNReal
namespace C173.Call47
open Pathwise RootDensity Call38 Call46 StaticEq30

private theorem zero_stiffness (G : SimpleGraph Site) [DecidableRel G.Adj] :
    harmonicGraphMatrix G 0 0 = 0 := by
  simp [harmonicGraphMatrix]

private theorem quartic_unit_potential (G : SimpleGraph Site) [DecidableRel G.Adj]
    (x : Site → ℝ) :
    quarticPotential (fun _ ↦ 1) 0 (harmonicGraphMatrix G 0 0) x = (∑ i, x i ^ 4)/4 := by
  rw [zero_stiffness]
  simp [quarticPotential]

/-- The signed quartic slope in the B5 chart, at its harmonic reference,
is minus the original physical homogeneous action A. -/
theorem nativeProfile_quartic_slope_eq_neg_action (G : PairGraph) (α k : ℝ)
    {T : ℝ} (hT : 0 < T) {H : ℝ≥0} (x : StatePath Site H) :
    let Γ := pairSimpleGraph G
    let K := harmonicGraphMatrix Γ α k
    nativeGraphActionSlope Γ H.coe_nonneg x K T (α, k, 0) (0, 0, 1) =
      -physicalActionA K T H (extendPath H.coe_nonneg x) := by
  let Γ := pairSimpleGraph G
  let K : Site → Site → ℝ := harmonicGraphMatrix Γ α k
  let z := extendPath H.coe_nonneg x
  let U (i : Site) (t : ℝ) := (z t i) ^ 3 * quarticForce K 0 0 (z t) i
  have hz : Continuous z := x.continuous.comp continuous_projIcc
  have hU (i : Site) : Continuous (U i) :=
    (((continuous_apply i).comp hz).pow 3).mul
      ((continuous_apply i).comp ((continuous_quarticForce K 0 0).comp hz))
  have hI (i : Site) : Continuous (fun t : ℝ ↦ (z t i) ^ 2) :=
    ((continuous_apply i).comp hz).pow 2
  have hSumU : (∫ t in 0..(H : ℝ), ∑ i, U i t) = ∑ i, ∫ t in 0..(H : ℝ), U i t :=
    intervalIntegral.integral_finsetSum (fun i _ ↦ (hU i).intervalIntegrable _ _)
  have hSum2 : (∫ t in 0..(H : ℝ), ∑ i, (z t i) ^ 2) =
      ∑ i, ∫ t in 0..(H : ℝ), (z t i) ^ 2 :=
    intervalIntegral.integral_finsetSum (fun i _ ↦ (hI i).intervalIntegrable _ _)
  change mixedActionLinearScore K K (harmonicGraphMatrix Γ 0 0) T 0 1 H z =
    -physicalActionA K T H z
  unfold mixedActionLinearScore
  rw [quartic_unit_potential, quartic_unit_potential]
  have hs : ((harmonicGraphMatrix Γ 0 0 : Matrix Site Site ℝ) : Site → Site → ℝ) = 0 := by
    rw [zero_stiffness]
  have he (t : ℝ) (i : Site) : extraForce K K 0 (z t) i = 0 := by
    simp [extraForce, Call33.deltaForce]
  simp only [hs, he, mixedDirectionalForce, Matrix.zero_apply, zero_mul, one_mul, zero_add,
    mul_zero, zero_div, add_zero, Finset.sum_const_zero, radiusSq]
  change -((∑ i, z 0 i ^ 4)/4 + (∑ i, z H i ^ 4)/4)/(2 * T) +
    (3 * (1 : ℝ)/2) * (∫ t in 0..(H : ℝ), ∑ i, (z t i) ^ 2) -
    (∫ t in 0..(H : ℝ), ∑ i, U i t)/(2 * T) = _
  rw [hSumU, hSum2]
  unfold physicalActionA
  simp only [U, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  field_simp [hT.ne']
  ring

/-- The native normalized Gibbs singleton coefficient is minus the
actual harmonic mean of the quartic initial potential divided by T. -/
theorem nativeProfile_quartic_partition_ratio_eq (G : PairGraph) {α k T : ℝ}
    (hα : 0 < α) (hk : 0 ≤ k) (hT : 0 < T) :
    nativeGraphPartitionRatio (pairSimpleGraph G) T [(0, 0, 1)] (α, k, 0) =
      -(∫ x, Call36.staticQuartic T x ∂initialReference G α k T) := by
  let Γ := pairSimpleGraph G
  let K : Site → Site → ℝ := harmonicGraphMatrix Γ α k
  let Z := gibbsNormalizer 0 0 K T
  let f := Call36.staticQuartic (ι := Site) T
  have hZ : 0 < Z := by
    have hh := nativeGraphMixedPartitionJet_nil_pos Γ hT (α, k, 0) hα hk le_rfl
    rw [nativeGraphMixedPartitionJet_nil] at hh
    exact hh
  have hf (x : Site → ℝ) : nativeGraphPartitionMultiplier Γ T [(0, 0, 1)] x = -f x := by
    simp only [nativeGraphPartitionMultiplier, nativeGraphPotential, quartic_unit_potential,
      mul_one]
    unfold f Call36.staticQuartic
    ring
  unfold nativeGraphPartitionRatio
  rw [nativeGraphMixedPartitionJet_nil]
  change nativeGraphMixedPartitionJet Γ T [(0, 0, 1)] (α, k, 0) / Z =
    -(∫ x, f x ∂initialReference G α k T)
  unfold nativeGraphMixedPartitionJet
  simp only [hf]
  have hQ : initialReference G α k T = gibbsMeasure 0 0 K T := by
    unfold initialReference
    rw [pairStiffness_eq_harmonicGraphMatrix]
  have hm : Measurable (fun x ↦ gibbsWeight 0 0 K T x / Z) :=
    ((continuous_gibbsWeight 0 0 K T).div_const _).measurable
  rw [hQ, gibbsMeasure, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_div, ← integral_neg]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x ↦ by
    have hp : 0 ≤ gibbsWeight 0 0 K T x / Z :=
      div_nonneg (Real.exp_pos _).le hZ.le
    change -f x * gibbsWeight 0 0 K T x / Z =
      -((ENNReal.ofReal (gibbsWeight 0 0 K T x / Z)).toReal • f x)
    rw [ENNReal.toReal_ofReal hp, smul_eq_mul]
    ring

/-- At its own harmonic chart point, the first true mixed-root word is half
the singleton observed-density coefficient. This is the same native
posterior, not a statement about an unrelated surrogate density. -/
theorem nativeProfile_quartic_root_word_eq_half (G : PairGraph) {H : ℝ}
    (hH : 0 ≤ H) (μ : Measure (StatePath Site H)) [IsFiniteMeasure μ]
    {α k T : ℝ} (hα : 0 < α) (hk : 0 ≤ k) (hT : 0 < T) (y : C(Horizon H, ℝ)) :
    let Γ := pairSimpleGraph G
    let K := harmonicGraphMatrix Γ α k
    nativeGraphConditionalMixedRootJet Γ hH μ K T [(0, 0, 1)] (α, k, 0) y =
      (1/2) * nativeGraphConditionalMixedJet Γ hH μ K T [(0, 0, 1)] (α, k, 0) y := by
  let Γ := pairSimpleGraph G
  let K : Site → Site → ℝ := harmonicGraphMatrix Γ α k
  have h (p : StatePath Site H) : nativeGraphPathDensity Γ hH p K T (α, k, 0) = 1 :=
    nativeGraphPathDensity_baseline_eq_one Γ hH hα hk hT p
  have h₀ : nativeGraphConditionalMixedJet Γ hH μ K T [] (α, k, 0) y = 1 := by
    unfold nativeGraphConditionalMixedJet
    simp only [nativeGraphPathMixedScore, NativeMixedScorePoly.score,
      NativeMixedScorePoly.eval, mul_one]
    simp only [h, integral_const, probReal_univ, smul_eq_mul, one_mul]
  change nativeGraphConditionalMixedRootJet Γ hH μ K T [(0, 0, 1)] (α, k, 0) y =
    (1/2) * nativeGraphConditionalMixedJet Γ hH μ K T [(0, 0, 1)] (α, k, 0) y
  simp only [nativeGraphConditionalMixedRootJet, NativeMixedScorePoly.observedScore,
    NativeMixedScorePoly.diff, NativeMixedScorePoly.eval, h₀, div_one, Real.sqrt_one,
      mul_one, one_mul, zero_add]

end C173.Call47
