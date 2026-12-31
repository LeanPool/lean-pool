/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.Lattice.PowTransfer.Moment
import LeanPool.FPPFluctuations.Lattice.PowTree.Strip
import LeanPool.FPPFluctuations.Lattice.PowTree.Tangent
import LeanPool.FPPFluctuations.Lattice.StripCompare
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPFluctuations.Lattice.Convex.Defs
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Symmetry
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import LeanPool.FPPFluctuations.Lattice.RegFlat.Geometry
import LeanPool.FPPFluctuations.Lattice.RegFlat.Support
import LeanPool.FPPFluctuations.Lattice.RegFlat.Symmetry
import LeanPool.FPPFluctuations.Lattice.RegGreedy
import LeanPool.FPPFluctuations.Lattice.RegGreedy.Fields
import LeanPool.FPPFluctuations.Lattice.StripCompare.Boxes
import LeanPool.FPPFluctuations.Lattice.StripCompare.LocalTests
import LeanPool.FPPFluctuations.Lattice.ThmD
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.StrongLaw

/-! The mean reduced cost of a greedy strip crossing, from regularity.tex:188–192. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private theorem regFlatMean_identDistrib (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t b : ℝ) (a a' x : ℤ) {n : ℕ} (hn : 0 < n) (hw : |a' - a| = n) :
    IdentDistrib (regFlat μ t b a a' x) (regFlat μ t b 0 n 0) P P := by
  have hforward (a x : ℤ) :
      IdentDistrib (regFlat μ t b a (a + n) x) (regFlat μ t b 0 n 0) P P := by
    have he (ω : Config 1) :
        regFlat μ t b 0 n 0 (translate (vtx a x) ω) = regFlat μ t b a (a + n) x ω := by
      conv_rhs => rw [regFlat, ← Equiv.iInf_comp (Equiv.addLeft x)]
      simp only [regFlat, show ∀ y : ℤ, Equiv.addLeft x y = x + y from fun _ => rfl,
        regGreedy_cost_translate μ t b a (Int.natCast_nonneg n), add_comm (n : ℤ) a]
    have hm := regFlat_measurable μ t b 0 n 0
    have hp := IsIIDWeights.measurePreserving_translate hP (vtx a x)
    have hlaw : IdentDistrib (translate (vtx a x)) id P P :=
      ⟨hp.measurable.aemeasurable, measurable_id.aemeasurable, hp.map_eq.trans Measure.map_id.symm⟩
    simpa only [Function.comp_def, id_eq, he] using hlaw.comp hm
  by_cases ha : a ≤ a'
  · rw [abs_of_nonneg (sub_nonneg.mpr ha)] at hw
    rw [show a' = a + (n : ℤ) by omega]
    exact hforward a x
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge ha))] at hw
    have href := identDistrib_regFlat_neg F P hP μ t b (a := -a) (a' := -a')
      (by omega) (-x)
    rw [neg_neg, neg_neg, neg_neg] at href
    rw [show -a' = -a + (n : ℤ) by omega] at href
    exact href.trans (hforward (-a) (-x))

private theorem regFlatMean_differentiableAt (μ : PtNorm 1) {α : ℝ}
    (hC1 : IsC1HolderOnCircle μ α) (t : ℝ) : DifferentiableAt ℝ (slopeCost μ) t := by
  have hchart : (fun s : ℝ => pt2 1 s) = fun s => pt2 1 0 + s • pt2 0 1 := by
    funext s
    apply ptCoord_injective
    funext k
    rw [ptCoord_add, ptCoord_smul]
    cases k <;> simp [ptCoord, pt2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hne : pt2 1 t ≠ 0 := by
    intro h
    have hh := congrFun (congrArg ptCoord h) none
    change (1 : ℝ) = 0 at hh
    exact one_ne_zero hh
  have hdiff : DifferentiableAt ℝ (fun s : ℝ => pt2 1 s) t := by
    rw [hchart]
    fun_prop
  exact (hC1.1 _ hne).comp t hdiff

private def regFlatMean_count (j : ℕ) : ℕ := (j + 1) ^ 2

private theorem regFlatMean_count_pos (j : ℕ) : 1 ≤ regFlatMean_count j := by
  exact one_le_pow₀ (by omega : 1 ≤ j + 1)

private theorem regFlatMean_count_tendsto : Tendsto regFlatMean_count atTop atTop := by
  apply tendsto_atTop_mono (f := fun j : ℕ => j) _ tendsto_id
  intro j
  dsimp [regFlatMean_count]
  nlinarith

-- Square-indexed boxes give an exponential bound in the subsequence index.
private theorem regFlatMean_ae_box (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ ω ∂P, ∀ M : ℕ, ∀ᶠ j in atTop,
      ∀ z : Vertex 1, ‖point z - point 0‖ ≤ (M : ℝ) * regFlatMean_count j →
        |(passageTime ω 0 z : ℝ) - μ.val (point z - point 0)| ≤
          K * ((M + 1 : ℝ) * regFlatMean_count j) ^ (3 / 4 : ℝ) := by
  obtain ⟨K, hK, htest⟩ :=
    measure_exists_abs_passageTime_sub_timeConstant_gt_of_mem_finset_le F hW
  refine ⟨K, hK, ae_all_iff.mpr fun M => ?_⟩
  let S (j : ℕ) := stripCompareBox 0 (M * regFlatMean_count j)
  let E (j : ℕ) := {ω | ∃ x ∈ S j, ∃ y ∈ S j,
    K * (max (regFlatMean_count j : ℝ) ‖point y - point x‖) ^ (3 / 4 : ℝ) <
      |(passageTime ω x y : ℝ) - μ.val (point y - point x)|}
  let g (j : ℕ) := (2 * (M : ℝ) + 1) ^ 4 * ((j : ℝ) + 1) ^ 8 * Real.exp (-(j : ℝ) - 1)
  have hg (j : ℕ) : 0 ≤ g j := by dsimp [g]; positivity
  have hs : Summable g := by
    refine (((summable_nat_add_iff 1).2
      (Real.summable_pow_mul_exp_neg_nat_mul 8 zero_lt_one)).mul_left
        ( (2 * (M : ℝ) + 1) ^ 4 )).congr fun j => ?_
    dsimp [g]
    push_cast
    rw [mul_assoc, show -1 * ((j : ℝ) + 1) = -(j : ℝ) - 1 by ring]
  have hE (j : ℕ) : P (E j) ≤ ENNReal.ofReal (g j) := by
    have hk : (1 : ℝ) ≤ regFlatMean_count j := by exact_mod_cast regFlatMean_count_pos j
    refine (htest P hP μ hμ _ hk (S j)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hcard : ((S j).card : ℝ) ≤ (2 * (M : ℝ) * regFlatMean_count j + 1) ^ 2 := by
      rw [mul_assoc]
      exact_mod_cast stripCompare_card_box_le (0 : Vertex 1) (M * regFlatMean_count j)
    have hcard' : ((S j).card : ℝ) ≤
        ((2 * (M : ℝ) + 1) * ((j : ℝ) + 1) ^ 2) ^ 2 := by
      apply hcard.trans
      apply pow_le_pow_left₀ (by positivity)
      have hk' : (regFlatMean_count j : ℝ) = ((j : ℝ) + 1) ^ 2 := by
        simp [regFlatMean_count]
      rw [← hk']
      nlinarith only [hk]
    rw [show (regFlatMean_count j : ℝ) = ((j : ℝ) + 1) ^ 2 by simp [regFlatMean_count],
      Real.sqrt_sq (by positivity)]
    calc
      _ ≤ (((2 * (M : ℝ) + 1) * ((j : ℝ) + 1) ^ 2) ^ 2) ^ 2 *
          Real.exp (-((j : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcard' _) (by positivity)
      _ = g j := by dsimp [g]; rw [show -((j : ℝ) + 1) = -(j : ℝ) - 1 by ring]; ring
  have hfin : (∑' j, P (E j)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    exact (tsum_le_tsum hE).trans_eq (ENNReal.ofReal_tsum_of_nonneg hg hs).symm
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  filter_upwards [hω] with j hj z hz
  have h0 : (0 : Vertex 1) ∈ S j :=
    stripCompare_mem_box (by rw [sub_self, norm_zero]; positivity)
  have hz' : z ∈ S j := stripCompare_mem_box (by simpa only [Nat.cast_mul] using hz)
  have htest' : |(passageTime ω 0 z : ℝ) - μ.val (point z - point 0)| ≤
      K * (max (regFlatMean_count j : ℝ) ‖point z - point 0‖) ^ (3 / 4 : ℝ) :=
    le_of_not_gt fun h => hj ⟨0, h0, z, hz', h⟩
  have hk₀ : (0 : ℝ) ≤ regFlatMean_count j := by positivity
  have hm₀ : (0 : ℝ) ≤ M := by positivity
  have hmax : max (regFlatMean_count j : ℝ) ‖point z - point 0‖ ≤
      ((M : ℝ) + 1) * regFlatMean_count j :=
    max_le (by nlinarith only [mul_nonneg hm₀ hk₀])
      (hz.trans (by linarith only [hk₀]))
  exact htest'.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (le_trans hk₀ (le_max_left _ _)) hmax (by norm_num)) hK.le)

private theorem regFlatMean_origin_nonneg (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t b : ℝ) (ht : |t| ≤ 7 / 4)
    (hb : ∀ u : ℝ, slopeCost μ t + b * (u - t) ≤ slopeCost μ u)
    (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ ∫ ω, (regFlat μ t b 0 n 0 ω).toReal ∂P := by
  obtain ⟨Y, _, hY, hinc⟩ :=
    exists_reg_greedy_strip_crossings_of_atom_lt_half F hexp hatom P hP μ hμ t b ht hb n hn
  dsimp only at hinc
  let inc (j : ℕ) (ω : Config 1) :=
    ((regStripCost μ t b ((n : ℤ) * j) ((n : ℤ) * (j + 1))
      (Y j ω) (Y (j + 1) ω) ω).toReal, Y (j + 1) ω - Y j ω)
  rcases hinc with ⟨hI, hL, hflat, hint, hcompare⟩
  let X (j : ℕ) (ω : Config 1) : ℝ := (inc j ω).1
  let Z (j : ℕ) (ω : Config 1) : ℝ := (inc j ω).2
  have hmx : Measurable (Prod.fst : ℝ × ℤ → ℝ) := measurable_fst
  have hmz : Measurable (fun p : ℝ × ℤ => (p.2 : ℝ)) := (measurable_of_countable (fun z : ℤ =>
    (z : ℝ))).comp measurable_snd
  have hX := strong_law_ae X (hint 0).1
    (fun _ _ hij => (hI.comp (fun _ => Prod.fst) (fun _ => hmx)).indepFun hij)
    (fun j => (hL j).comp hmx)
  have hZ := strong_law_ae Z (hint 0).2
    (fun _ _ hij => (hI.comp (fun _ p => (p.2 : ℝ)) (fun _ => hmz)).indepFun hij)
    (fun j => (hL j).comp hmz)
  have hsum (ω : Config 1) (k : ℕ) : ∑ j ∈ Finset.range k, Z j ω = (Y k ω : ℝ) := by
    induction k with
    | zero => simp [hY]
    | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        change (Y k ω : ℝ) + ((Y (k + 1) ω - Y k ω : ℤ) : ℝ) = _
        push_cast
        ring
  obtain ⟨K, hK, hbox⟩ := regFlatMean_ae_box F (assumptionW_of_atom_lt_half F hexp hatom)
    P hP μ hμ
  rw [← (hflat 0).integral_eq]
  have hae : ∀ᵐ ω ∂P, 0 ≤ ∫ η, X 0 η ∂P := by
    filter_upwards [hX, hZ, hbox, hcompare] with ω hx hz hB hcmp
    have hz' : Tendsto (fun k : ℕ => (k : ℝ)⁻¹ * (Y k ω : ℝ)) atTop
        (𝓝 (∫ η, Z 0 η ∂P)) := by simpa only [smul_eq_mul, hsum] using hz
    obtain ⟨M, hM⟩ := exists_nat_gt ((n : ℝ) + |∫ η, Z 0 η ∂P| + 1)
    have hmajor : ∀ᶠ j in atTop, |(regFlatMean_count j : ℝ)⁻¹ * (Y (regFlatMean_count j) ω : ℝ)| <
        (M : ℝ) - n := (hz'.comp regFlatMean_count_tendsto).abs.eventually
      (gt_mem_nhds (by linarith only [hM]))
    have hlim : Tendsto (fun j : ℕ => -(K * (M + 1 : ℝ) ^ (3 / 4 : ℝ)) *
        (regFlatMean_count j : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using ((tendsto_rpow_neg_atTop (by norm_num : (0 :
        ℝ) < 1 / 4)).comp
        (tendsto_natCast_atTop_atTop.comp regFlatMean_count_tendsto)).const_mul
          (-(K * (M + 1 : ℝ) ^ (3 / 4 : ℝ)))
    apply le_of_tendsto_of_tendsto hlim ((hx.comp regFlatMean_count_tendsto))
    filter_upwards [hmajor, hB M] with j hj hboxj
    let k := regFlatMean_count j
    let z := vtx ((n : ℤ) * k) (Y k ω)
    have hk : 1 ≤ k := regFlatMean_count_pos j
    have hk₀ : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hYbound : |(Y k ω : ℝ)| ≤ ((M : ℝ) - n) * k := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hk₀.le), ← div_eq_inv_mul] at hj
      exact ((div_lt_iff₀ hk₀).mp hj).le
    have hd : ‖point z - point 0‖ ≤ (M : ℝ) * k := by
      have hh := reg_vtx_norm_sub_le 0 ((n : ℤ) * k) 0 (Y k ω)
      simp only [Int.cast_mul, Int.cast_natCast, Int.cast_zero, sub_zero, abs_of_nonneg
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hk₀.le)] at hh
      exact hh.trans (by linarith only [hYbound])
    have hfree := (neg_abs_le ((passageTime ω 0 z : ℝ) - μ.val (point z - point 0))).trans'
      (neg_le_neg (hboxj z hd))
    change -(K * ((M + 1 : ℝ) * k) ^ (3 / 4 : ℝ)) ≤
      (passageTime ω 0 z : ℝ) - μ.val (point z - point 0) at hfree
    have hlin := regLinear_le_timeConstant μ t b hb 0 ((n : ℤ) * k) 0 (Y k ω)
    have hs : -(K * ((M + 1 : ℝ) * k) ^ (3 / 4 : ℝ)) ≤ ∑ j ∈ Finset.range k, X j ω :=
      (show _ ≤ (passageTime ω 0 z : ℝ) - regLinear μ t b 0 z by
        change regLinear μ t b 0 z ≤ μ.val (point z - point 0) at hlin
        linarith only [hfree, hlin]).trans (hcmp k hk).2
    change -(K * (M + 1 : ℝ) ^ (3 / 4 : ℝ)) * (k : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, X j ω
    have hpow : (k : ℝ) ^ (3 / 4 : ℝ) * (k : ℝ)⁻¹ = (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hk₀]
      congr 1
      norm_num
    calc
      _ = (k : ℝ)⁻¹ * -(K * ((M + 1 : ℝ) * k) ^ (3 / 4 : ℝ)) := by
        rw [Real.mul_rpow (by positivity) hk₀.le, ← hpow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hk₀.le)
  exact hae.exists.choose_spec

/-- The expected flat crossing cost is nonnegative, conditional on intrinsic regularity. -/
theorem reg_integral_flat_nonneg_of_atom_lt_half_of_inputs
    (h_int_scaleR_growth_and_isC1HolderOnCircle : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        IsC1HolderOnCircle μ (1 / 2) ∧
          ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
            c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
            scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
            c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t : ℝ) (ht : |t| ≤ 7 / 4) (a a' x : ℤ) (ha : 2 ≤
      |a' - a|) :
    0 ≤ ∫ ω, (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal ∂P := by
  let n := (a' - a).natAbs
  have hw : |a' - a| = (n : ℤ) := (Int.natCast_natAbs _).symm
  have hn : 2 ≤ n := by exact_mod_cast (hw ▸ ha)
  have hb := reg_deriv_supporting_slope μ
    (regFlatMean_differentiableAt μ (h_int_scaleR_growth_and_isC1HolderOnCircle F hexp hatom P hP μ
      hμ).1 t)
  have hlaw := ((regFlatMean_identDistrib F P hP μ t (deriv (slopeCost μ) t)
    a a' x (by omega) hw).comp measurable_ereal_toReal).integral_eq
  simp only [Function.comp_def] at hlaw
  rw [hlaw]
  exact regFlatMean_origin_nonneg F hexp hatom P hP μ hμ t _ ht hb n hn

-- Take the square root after normalization to apply the exponential-tail moment estimate.
private theorem regFlatMean_exists_restricted_moment :
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] {X : Ω → ℝ}, Measurable X → (∀ ω, 0 ≤ X ω) →
      ∀ a : ℝ, 0 < a →
        (∀ x : ℝ, 1 ≤ x → P {ω | a * x ^ 2 < X ω} ≤ ENNReal.ofReal (Real.exp (-x))) →
        ∀ E : Set Ω, MeasurableSet E →
          (∫⁻ ω in E, ENNReal.ofReal (X ω) ∂P) ≤
            ENNReal.ofReal (a * B) * (P E) ^ (1 / 2 : ℝ) := by
  obtain ⟨B, hB, hmoment⟩ :=
    powTransfer_exists_restricted_second_moment 1 1 zero_lt_one zero_lt_one
  refine ⟨B, hB, fun P _ X hX hn a ha htail E hE => ?_⟩
  let Y (ω : _) := Real.sqrt (X ω / a)
  have hY : Measurable Y := (hX.div_const a).sqrt
  have ht (x : ℝ) (hx : 1 ≤ x) :
      P {ω | x < Y ω} ≤ ENNReal.ofReal (1 * Real.exp (-1 * x)) := by
    simp only [one_mul, neg_one_mul]
    refine (measure_mono ?_).trans (htail x hx)
    intro ω hω
    have hh := (Real.lt_sqrt (zero_le_one.trans hx)).mp hω
    change a * x ^ 2 < X ω
    simpa only [mul_comm (x ^ 2) a] using (lt_div_iff₀ ha).mp hh
  have hme := hmoment P hY (fun _ => Real.sqrt_nonneg _) ht E hE
  have hXY (ω : _) : X ω = a * Y ω ^ 2 := by
    rw [show Y ω ^ 2 = X ω / a from Real.sq_sqrt (div_nonneg (hn ω) ha.le)]
    field_simp
  calc
    _ = ENNReal.ofReal a * (∫⁻ ω in E, ENNReal.ofReal (Y ω ^ 2) ∂P) := by
      rw [← lintegral_const_mul _ (hY.pow_const 2).ennreal_ofReal]
      apply lintegral_congr
      intro ω
      rw [← ENNReal.ofReal_mul ha.le, ← hXY]
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul ha.le, mul_assoc]
      exact mul_le_mul_right hme _

private theorem regFlatMean_posPart_le_trial (μ : PtNorm 1) (t b : ℝ) (n : ℕ) (hn : 2 ≤ n)
    (y : ℤ) (ω : Config 1) :
    max 0 (regFlat μ t b 0 n 0 ω).toReal ≤
      max 0 ((stripTime 0 n ω 0 (vtx n y)).toReal - regLinear μ t b 0 (vtx n y)) := by
  let X := regFlat μ t b 0 n 0 ω
  by_cases hx : X = ⊥
  · rw [show regFlat μ t b 0 n 0 ω = ⊥ from hx, EReal.toReal_bot, max_self]
    exact le_max_left _ _
  apply max_le_max_left
  have hn₀ : (0 : ℤ) ≤ n := Int.natCast_nonneg _
  have hn' : 2 ≤ |(n : ℤ) - 0| := by
    rw [sub_zero, abs_of_nonneg hn₀]
    exact_mod_cast hn
  have hle : X ≤ regStripCost μ t b 0 n 0 y ω := iInf_le _ y
  rw [regStripCost_eq_coe μ t b hn' 0 y ω, min_eq_left hn₀, max_eq_right hn₀,
    regForwardCharge, ite_eq_left hn₀, show vtx 0 0 = 0 from rfl] at hle
  exact (EReal.toReal_le_toReal hle hx (EReal.coe_ne_top _)).trans_eq (EReal.toReal_coe _)

private theorem regFlatMean_restricted_strip {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : Ω → ℝ}
    {A D B : ℝ} (hA : 0 ≤ A)
    (hmoment : ∀ E : Set Ω, MeasurableSet E →
      (∫⁻ ω in E, ENNReal.ofReal (max 0 (d ω - A)) ∂P) ≤
        ENNReal.ofReal (D * B) * (P E) ^ (1 / 2 : ℝ))
    (E : Set Ω) (hE : MeasurableSet E) :
    (∫⁻ ω in E, ENNReal.ofReal (d ω) ∂P) ≤
      ENNReal.ofReal A * P E + ENNReal.ofReal (D * B) := by
  calc
    _ ≤ ∫⁻ ω in E, ENNReal.ofReal A + ENNReal.ofReal (max 0 (d ω - A)) ∂P := by
      apply lintegral_mono
      intro ω
      change ENNReal.ofReal (d ω) ≤ ENNReal.ofReal A + ENNReal.ofReal (max 0 (d ω - A))
      rw [← ENNReal.ofReal_add hA (le_max_left _ _)]
      exact ENNReal.ofReal_le_ofReal (by linarith only [le_max_right 0 (d ω - A)])
    _ ≤ _ := by
      rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ]
      apply add_le_add_right
      refine (hmoment E hE).trans ?_
      simpa only [ENNReal.one_rpow, mul_one] using mul_le_mul_right
        (ENNReal.rpow_le_rpow (prob_le_one : P E ≤ 1) (by norm_num : (0 : ℝ) ≤ 1 / 2))
        (ENNReal.ofReal (D * B))

/-- The statement assumed as `h_int_scaleR_growth_and_isC1HolderOnCircle` in
`reg_integral_flat_posPart_le_of_atom_lt_half_of_inputs`. -/
private abbrev IntScaleRGrowthAndIsC1HolderOnCircleInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        IsC1HolderOnCircle μ (1 / 2) ∧
          ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
            c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
            scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
            c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

/-- The statement assumed as `h_reg_scaleR_bounds_wide_chart` in
`reg_integral_flat_posPart_le_of_atom_lt_half_of_inputs`. -/
private abbrev RegScaleRBoundsWideChartInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ c C ξ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
          ∀ t : ℝ, |t| ≤ 2 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
            c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
            scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
            c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t ∧
            scaleR μ s t ≤ C * s ^ ((1 : ℝ) / 2 - ξ)

/-- The statement assumed as `h_reg_passageTime_scaleR_bounds_wide_chart` in
`reg_integral_flat_posPart_le_of_atom_lt_half_of_inputs`. -/
private abbrev RegPassageTimeScaleRBoundsWideChartInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ t : ℝ, |t| ≤ 2 → ∀ n : ℕ, n₀ ≤ n →
          AEMeasurable (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ∧
          ENNReal.ofReal ((c * scaleR μ n t) ^ 2) ≤
              evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ∧
          evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ≤
              ENNReal.ofReal ((C * scaleR μ n t) ^ 2) ∧
          (∀ x : ℝ, 1 ≤ x →
            P {ω | C * x ^ 2 * scaleR μ n t <
                |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
              ENNReal.ofReal (Real.exp (-x))) ∧
          ENNReal.ofReal c ≤
            P {ω | (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) <
                n * slopeCost μ t - c * scaleR μ n t}

/-- The proof of `reg_integral_flat_posPart_le_of_atom_lt_half_of_inputs`, stated with names for
its long hypotheses. -/
private theorem reg_integral_flat_posPart_le_of_atom_lt_half_of_inputs_core
    (h_int_scaleR_growth_and_isC1HolderOnCircle : IntScaleRGrowthAndIsC1HolderOnCircleInput)
    (h_reg_scaleR_bounds_wide_chart : RegScaleRBoundsWideChartInput)
    (h_reg_passageTime_scaleR_bounds_wide_chart : RegPassageTimeScaleRBoundsWideChartInput)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ t : ℝ, |t| ≤ 7 / 4 → ∀ n : ℕ, N ≤ n → ∀ a a' x : ℤ, |a' - a| = n →
        (∫ ω, max 0 (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal ∂P) ≤
          C * scaleR μ n t := by
  have hW := assumptionW_of_atom_lt_half F hexp hatom
  have hS := strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ
  have hC1 := (h_int_scaleR_growth_and_isC1HolderOnCircle F hexp hatom P hP μ hμ).1
  obtain ⟨_, J, _, hJ, N₀, hprior⟩ :=
    h_reg_passageTime_scaleR_bounds_wide_chart F hexp hatom P hP μ hμ
  obtain ⟨c, _, _, hc, _, _, _, hscale⟩ := h_reg_scaleR_bounds_wide_chart F hexp hatom P hP μ hμ
  obtain ⟨L, hL, hcmp⟩ :=
    measure_stripTime_gt_passageTime_add_le_of_isC1HolderOnCircle F hW P hP μ hμ hS
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hC1 3 (by norm_num)
  obtain ⟨H, hH, hcmp⟩ := hcmp 2
  obtain ⟨A, D, hA, hD, hpath⟩ := powTree_strip_path_tail F hexp P hP
  obtain ⟨B, hB, hmoment⟩ := regFlatMean_exists_restricted_moment
  let R := μ.val (pt2 0 1) / 2
  have hR : 0 ≤ R := div_nonneg (apply_nonneg _ _) (by norm_num)
  have hlogNat : ∀ᶠ n : ℕ in atTop, ‖Real.log n ^ L‖ ≤ 1 * ‖(n : ℝ) ^ (1 / 4 : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_rpow_atTop L (by norm_num : (0 : ℝ) < 1 / 4)).def zero_lt_one)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hlogNat
  let C := (J * B) + (L + R + (5 * A * H + D * B)) / c
  refine ⟨C, by dsimp [C]; positivity, max 2 (max N₀ N₁), le_max_left .., ?_⟩
  intro t ht n hn a a' x hw
  have hn₂ : 2 ≤ n := (le_max_left ..).trans hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
  have ht₂ : |t| ≤ 2 := ht.trans (by norm_num)
  let b := deriv (slopeCost μ) t
  let y := round ((n : ℝ) * t)
  let q := scaleR μ n t
  have hq₀ : c * (n : ℝ) ^ (1 / 4 : ℝ) ≤ q := (hscale t ht₂ 1 n le_rfl hn₁).2.2.1
  have hcq : c ≤ q := (le_mul_of_one_le_right hc.le (Real.one_le_rpow hn₁ (by norm_num))).trans hq₀
  have hq : 0 < q := hc.trans_le hcq
  have hround : |(y : ℝ) - n * t| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round _
  have hy : |(y : ℝ)| ≤ 3 * n := by
    calc
      _ ≤ |(y : ℝ) - n * t| + |(n : ℝ) * t| := by
        simpa only [sub_zero] using abs_sub_le (y : ℝ) (n * t) 0
      _ ≤ _ := by
        rw [abs_mul, abs_of_pos hn₀]
        nlinarith only [hround, hn₁, mul_le_mul_of_nonneg_left ht hn₀.le]
  have hcenter : |regLinear μ t b 0 (vtx n y) - n * slopeCost μ t| ≤ R := by
    rw [show (0 : Vertex 1) = vtx 0 0 from rfl, regLinear_vtx]
    simp only [Int.cast_natCast, Int.cast_zero, sub_zero]
    rw [show (slopeCost μ t - b * t) * n + b * (y : ℝ) - n * slopeCost μ t =
      b * ((y : ℝ) - n * t) by ring, abs_mul]
    change |b| * |(y : ℝ) - n * t| ≤ (μ.val (pt2 0 1)) / 2
    rw [div_eq_mul_inv]
    exact mul_le_mul (powTree_abs_deriv_le μ t)
      (by simpa only [one_div] using hround) (abs_nonneg _) (apply_nonneg _ _)
  let d (ω : Config 1) := (stripTime 0 n ω 0 (vtx n y)).toReal
  let T (ω : Config 1) := (passageTime ω 0 (vtx n y) : ℝ)
  let X (ω : Config 1) := |T ω - n * slopeCost μ t|
  let g := L * Real.log n ^ L
  let E : Set (Config 1) := {ω |
    (passageTime ω 0 (vtx n y) : ℝ≥0∞) + ENNReal.ofReal g < stripTime 0 n ω 0 (vtx n y)}
  have hg : 0 ≤ g := by dsimp [g]; positivity
  have hmd : Measurable d := (measurable_stripTime 0 n 0 (vtx n y)).ennreal_toReal
  have hmT : Measurable T := measurable_passageTime_real 0 (vtx n y)
  have hmX : Measurable X := (hmT.sub_const _).norm
  have hmE : MeasurableSet E :=
    measurableSet_lt ((measurable_passageTime 0 (vtx n y)).coe_nnreal_ennreal.add_const _)
      (measurable_stripTime 0 n 0 (vtx n y))
  have hpE : P E ≤ ENNReal.ofReal (H * (n : ℝ) ^ (-(2 : ℝ))) := by
    simpa only [Int.zero_add, show vtx 0 0 = 0 from rfl, g] using hcmp n hn₂ 0 0 y
      (by simpa only [Int.cast_zero, sub_zero] using hy)
  have hXtail (u : ℝ) (hu : 1 ≤ u) :
      P {ω | (J * q) * u ^ 2 < X ω} ≤ ENNReal.ofReal (Real.exp (-u)) := by
    rw [mul_right_comm]
    exact (hprior t ht₂ n ((le_max_left N₀ N₁).trans ((le_max_right 2 _).trans hn))).2.2.2.1 u hu
  have hXint : (∫⁻ ω, ENNReal.ofReal (X ω) ∂P) ≤ ENNReal.ofReal (J * q * B) := by
    simpa only [Measure.restrict_univ, measure_univ, ENNReal.one_rpow, mul_one] using
      hmoment P hmX (fun _ => abs_nonneg _) (J * q) (mul_pos hJ hq) hXtail univ MeasurableSet.univ
  have hdTail (u : ℝ) (hu : 1 ≤ u) :
      P {ω | D * u ^ 2 < max 0 (d ω - 5 * A * n)} ≤ ENNReal.ofReal (Real.exp (-u)) := by
    have hu₂ : 0 < D * u ^ 2 := mul_pos hD (pow_pos (zero_lt_one.trans_le hu) _)
    refine (measure_mono ?_).trans (hpath n hn₂ 0 0 y u hu)
    intro ω hω
    change D * u ^ 2 < max 0 (d ω - 5 * A * n) at hω
    have hw' := (lt_max_iff.mp hω).resolve_left hu₂.not_gt
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
    simp only [Int.zero_add, Int.cast_zero, sub_zero]
    change A * (n + |(y : ℝ)| + 2) + D * u ^ 2 < d ω
    nlinarith only [hw', mul_le_mul_of_nonneg_left (show (n : ℝ) + |(y : ℝ)| + 2 ≤ 5 * n by
    linarith) hA.le]
  have hdInt := regFlatMean_restricted_strip P (show 0 ≤ 5 * A * (n : ℝ) by positivity)
     (hmoment P (measurable_const.max (hmd.sub_const _)) (fun _ => le_max_left _ _) D hD hdTail) E
     hmE
  have hpInt : ENNReal.ofReal (5 * A * (n : ℝ)) * P E ≤ ENNReal.ofReal (5 * A * H) := by
    refine (mul_le_mul_right hpE _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_neg hn₀.le, Real.rpow_two]
    apply ENNReal.ofReal_le_ofReal
    have hne : (n : ℝ) ≠ 0 := hn₀.ne'
    calc
      5 * A * (n : ℝ) * (H * ((n : ℝ) ^ 2)⁻¹) = (5 * A * H) / n := by field_simp
      _ ≤ _ := div_le_self (by positivity) hn₁
  have hcost (ω : Config 1) :
      max 0 (regFlat μ t b 0 n 0 ω).toReal ≤ X ω + (g + R) + E.indicator d ω := by
    have htrial := regFlatMean_posPart_le_trial μ t b n hn₂ y ω
    apply htrial.trans
    have hlower : -(R) ≤ regLinear μ t b 0 (vtx n y) - n * slopeCost μ t :=
      (neg_le_neg hcenter).trans (neg_abs_le _)
    have hX₀ : 0 ≤ X ω := abs_nonneg _
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω]
      have hd₀ : 0 ≤ d ω := ENNReal.toReal_nonneg
      have hμ₀ : 0 ≤ slopeCost μ t := apply_nonneg _ _
      exact max_le (by positivity)
        (by linarith only [hlower, hX₀, hg, mul_nonneg hn₀.le hμ₀])
    · rw [indicator_of_notMem hω, add_zero]
      have hc' : d ω ≤ T ω + g := by
        have hω' : stripTime 0 n ω 0 (vtx n y) ≤
            (passageTime ω 0 (vtx n y) : ℝ≥0∞) + ENNReal.ofReal g := le_of_not_gt hω
        have htop : (passageTime ω 0 (vtx n y) : ℝ≥0∞) + ENNReal.ofReal g ≠ ⊤ := by simp
        have h := ENNReal.toReal_mono htop hω'
        simpa only [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
          ENNReal.coe_toReal, ENNReal.toReal_ofReal hg] using h
      have hdev : T ω - n * slopeCost μ t ≤ X ω := le_abs_self _
      exact max_le (by positivity) (by linarith only [hc', hlower, hdev])
  let V (ω : Config 1) := max 0 (regFlat μ t b 0 n 0 ω).toReal
  have hmV : Measurable V := measurable_const.max (regFlat_measurable μ t b 0 n 0).ereal_toReal
  have hI : (∫⁻ ω, ENNReal.ofReal (V ω) ∂P) ≤
      ENNReal.ofReal (J * q * B + (g + R) + (5 * A * H + D * B)) := by
    calc
      _ ≤ ∫⁻ ω, (ENNReal.ofReal (X ω) + ENNReal.ofReal (g + R)) +
          E.indicator (fun ω => ENNReal.ofReal (d ω)) ω ∂P := by
        apply lintegral_mono
        intro ω
        have hind : E.indicator (fun ω => ENNReal.ofReal (d ω)) ω =
            ENNReal.ofReal (E.indicator d ω) := by
          by_cases h : ω ∈ E <;> simp [h]
        change ENNReal.ofReal (V ω) ≤ ENNReal.ofReal (X ω) + ENNReal.ofReal (g + R) +
          E.indicator (fun ω => ENNReal.ofReal (d ω)) ω
        rw [hind, ← ENNReal.ofReal_add (abs_nonneg _) (add_nonneg hg hR),
          ← ENNReal.ofReal_add (add_nonneg (abs_nonneg _) (add_nonneg hg hR))
            (indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) _)]
        exact ENNReal.ofReal_le_ofReal (hcost ω)
      _ ≤ _ := by
        let f (ω : Config 1) := ENNReal.ofReal (X ω) + ENNReal.ofReal (g + R)
        have hf : Measurable f := hmX.ennreal_ofReal.add measurable_const
        have hfi : (∫⁻ ω, f ω ∂P) ≤ ENNReal.ofReal (J * q * B + (g + R)) := by
          dsimp only [f]
          rw [lintegral_add_left hmX.ennreal_ofReal, lintegral_const, measure_univ, mul_one,
            ENNReal.ofReal_add (show 0 ≤ J * q * B by positivity) (add_nonneg hg hR)]
          exact add_le_add_left hXint _
        change (∫⁻ ω, f ω + E.indicator (fun ω => ENNReal.ofReal (d ω)) ω ∂P) ≤ _
        rw [lintegral_add_left hf, lintegral_indicator hmE,
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity : 0 ≤ 5 * A * H) (by positivity : 0 ≤ D * B)]
        exact add_le_add hfi (hdInt.trans (add_le_add_left hpInt _))
  have hbasic : (∫ ω, V ω ∂P) ≤ J * q * B + (g + R) + (5 * A * H + D * B) := by
    have hV₀ : 0 ≤ᵐ[P] V := ae_of_all P fun ω => show 0 ≤ V ω from le_max_left _ _
    rw [integral_eq_lintegral_of_nonneg_ae hV₀ hmV.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hI
  have hlog : Real.log n ^ L ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hh := hN₁ n ((le_max_right N₀ N₁).trans ((le_max_right 2 _).trans hn))
    simpa only [Function.comp_def, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg
      (Real.log_nonneg hn₁) _), Real.norm_of_nonneg (Real.rpow_nonneg hn₀.le _)] using hh
  have hgq : g ≤ (L / c) * q := by
    refine (mul_le_mul_of_nonneg_left hlog hL.le).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith only [mul_le_mul_of_nonneg_left hq₀ hL.le]
  have hconst : R + (5 * A * H + D * B) ≤ ((R + (5 * A * H + D * B)) / c) * q := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith only [mul_le_mul_of_nonneg_left hcq (show 0 ≤ R + (5 * A * H + D * B) by positivity)]
  have hlaw := ((regFlatMean_identDistrib F P hP μ t b a a' x (by omega) hw).comp
    (measurable_const.max measurable_ereal_toReal : Measurable (fun r : EReal => max 0
    r.toReal))).integral_eq
  simp only [Function.comp_def] at hlaw
  change _ ≤ C * q
  rw [hlaw]
  change (∫ ω, V ω ∂P) ≤ C * q
  refine hbasic.trans ?_
  dsimp only [C]
  rw [add_assoc L R, add_div L, add_mul, add_mul]
  nlinarith only [hgq, hconst]

/-- The expected positive part of the flat crossing cost is at most a constant times
the intrinsic scale, conditional on intrinsic regularity and the wide-chart estimates. -/
theorem reg_integral_flat_posPart_le_of_atom_lt_half_of_inputs
    (h_int_scaleR_growth_and_isC1HolderOnCircle : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        IsC1HolderOnCircle μ (1 / 2) ∧
          ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
            c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
            scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
            c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_reg_scaleR_bounds_wide_chart : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ c C ξ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
          ∀ t : ℝ, |t| ≤ 2 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
            c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
            scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
            c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t ∧
            scaleR μ s t ≤ C * s ^ ((1 : ℝ) / 2 - ξ))
    (h_reg_passageTime_scaleR_bounds_wide_chart : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ t : ℝ, |t| ≤ 2 → ∀ n : ℕ, n₀ ≤ n →
          AEMeasurable (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ∧
          ENNReal.ofReal ((c * scaleR μ n t) ^ 2) ≤
              evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ∧
          evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ≤
              ENNReal.ofReal ((C * scaleR μ n t) ^ 2) ∧
          (∀ x : ℝ, 1 ≤ x →
            P {ω | C * x ^ 2 * scaleR μ n t <
                |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
              ENNReal.ofReal (Real.exp (-x))) ∧
          ENNReal.ofReal c ≤
            P {ω | (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) <
                n * slopeCost μ t - c * scaleR μ n t})
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ t : ℝ, |t| ≤ 7 / 4 → ∀ n : ℕ, N ≤ n → ∀ a a' x : ℤ, |a' - a| = n →
        (∫ ω, max 0 (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal ∂P) ≤
          C * scaleR μ n t :=
  reg_integral_flat_posPart_le_of_atom_lt_half_of_inputs_core
    h_int_scaleR_growth_and_isC1HolderOnCircle h_reg_scaleR_bounds_wide_chart
    h_reg_passageTime_scaleR_bounds_wide_chart F hexp hatom P hP μ hμ

end FPPLattice
