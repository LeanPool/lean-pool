/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import LeanPool.FPPFluctuations.Lattice.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Curvature.Profile.Double.Greedy
import LeanPool.FPPFluctuations.Lattice.PowTransfer.Moment
import LeanPool.FPPFluctuations.Lattice.PowTree.Strip
import LeanPool.FPPFluctuations.Lattice.PowTree.Tangent
import LeanPool.FPPFluctuations.Lattice.StripCompare
import LeanPool.FPPFluctuations.Lattice.RegFlat.Geometry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Upper bounds for the positive part of the flat crossing cost

Test the rounded endpoint and use prescribed path moments on the
exceptional set of the strip comparison. The proof adapts
Lattice/RegFlatMean.lean for fixed wide-chart inputs.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice CurvatureVariance.Infra.FPP

-- Take the square root after normalization to apply the exponential-tail moment estimate.
private theorem double_flat_exists_restricted_moment :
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

private theorem double_flat_posPart_le_trial (μ : PtNorm 1) (t b : ℝ) (n : ℕ) (hn : 2 ≤ n)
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

private theorem double_flat_restricted_strip {Ω : Type} [MeasurableSpace Ω]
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

/-- Wide-chart positive-part estimate once the logarithmic transfer cost is below the scale. -/
theorem double_flat_posPart_le_large (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (hC1 : IsC1HolderOnCircle μ (1 / 2))
    {c J : ℝ} (hc : 0 < c) (hJ : 0 < J)
    (hquarter : ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, |t| ≤ 2 →
      c * (n : ℝ) ^ (1 / 4 : ℝ) ≤ scaleR μ n t)
    (hprior : ∀ t : ℝ, |t| ≤ 2 → ∀ n : ℕ, 1 ≤ n → ∀ u : ℝ, 1 ≤ u →
      P {ω | J * u ^ 2 * scaleR μ n t <
          |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
        ENNReal.ofReal (Real.exp (-u))) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ t : ℝ, |t| ≤ 7 / 4 → ∀ n : ℕ, N ≤ n → ∀ a a' x : ℤ, |a' - a| = n →
        (∫ ω, max 0 (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal ∂P) ≤
          C * scaleR μ n t := by
  obtain ⟨L, hL, hcmp⟩ := measure_stripTime_gt_passageTime_add_le_of_isC1HolderOnCircle F hW P hP μ
    hμ
    hS (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hC1 3 (by norm_num)
  obtain ⟨H, hH, hcmp⟩ := hcmp 2
  obtain ⟨A, D, hA, hD, hpath⟩ := powTree_strip_path_tail F hW.1 P hP
  obtain ⟨B, hB, hmoment⟩ := double_flat_exists_restricted_moment
  let R := μ.val (pt2 0 1) / 2
  have hR : 0 ≤ R := div_nonneg (apply_nonneg _ _) (by norm_num)
  have hlogNat : ∀ᶠ n : ℕ in atTop, ‖Real.log n ^ L‖ ≤ 1 * ‖(n : ℝ) ^ (1 / 4 : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_rpow_atTop L (by norm_num : (0 : ℝ) < 1 / 4)).def zero_lt_one)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hlogNat
  let C := (J * B) + (L + R + (5 * A * H + D * B)) / c
  refine ⟨C, by dsimp [C]; positivity, max 2 N₁, le_max_left .., ?_⟩
  intro t ht n hn a a' x hw
  have hn₂ : 2 ≤ n := (le_max_left ..).trans hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
  have ht₂ : |t| ≤ 2 := ht.trans (by norm_num)
  let b := deriv (slopeCost μ) t
  let y := round ((n : ℝ) * t)
  let q := scaleR μ n t
  have hq₀ : c * (n : ℝ) ^ (1 / 4 : ℝ) ≤ q := hquarter n (by omega) t ht₂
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
    exact hprior t ht₂ n (by omega) u hu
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
    nlinarith only [hw', mul_le_mul_of_nonneg_left (show (n : ℝ) + |(y : ℝ)| + 2 ≤
      5 * n by linarith) hA.le]
  have hdInt := double_flat_restricted_strip P (show 0 ≤ 5 * A * (n : ℝ) by positivity)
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
    have htrial := double_flat_posPart_le_trial μ t b n hn₂ y ω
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
    have hh := hN₁ n ((le_max_right 2 N₁).trans hn)
    simpa only [Function.comp_def, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg
      (Real.log_nonneg hn₁) _), Real.norm_of_nonneg (Real.rpow_nonneg hn₀.le _)] using hh
  have hgq : g ≤ (L / c) * q := by
    refine (mul_le_mul_of_nonneg_left hlog hL.le).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith only [mul_le_mul_of_nonneg_left hq₀ hL.le]
  have hconst : R + (5 * A * H + D * B) ≤ ((R + (5 * A * H + D * B)) / c) * q := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith only [mul_le_mul_of_nonneg_left hcq (show 0 ≤ R + (5 * A * H + D * B) by positivity)]
  have hlaw := ((double_flat_identDistrib F P hP μ t b a a' x (by omega) hw).comp
    (measurable_const.max measurable_ereal_toReal : Measurable (fun r : EReal =>
      max 0 r.toReal))).integral_eq
  simp only [Function.comp_def] at hlaw
  change _ ≤ C * q
  rw [hlaw]
  change (∫ ω, V ω ∂P) ≤ C * q
  refine hbasic.trans ?_
  dsimp only [C]
  rw [add_assoc L R, add_div L, add_mul, add_mul]
  nlinarith only [hgq, hconst]

/-- The same-height prescribed path gives a uniform bound when widths are bounded. -/
theorem double_flat_posPart_le_bounded (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (N : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, |t| ≤ 7 / 4 → ∀ n : ℕ, 2 ≤ n → n ≤ N →
      ∀ a a' x : ℤ, |a' - a| = n →
        (∫ ω, max 0 (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal ∂P) ≤ B := by
  obtain ⟨A, D, hA, hD, hpath⟩ := powTree_strip_path_tail F hW.1 P hP
  obtain ⟨B, hB, hmoment⟩ := double_flat_exists_restricted_moment
  let L := μ.val (pt2 0 1)
  have hL : 0 ≤ L := apply_nonneg _ _
  let M := A * ((N : ℝ) + 2)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨M + D * B + 2 * L * N, by positivity, ?_⟩
  intro t ht n hn hnN a a' x hw
  let b := deriv (slopeCost μ) t
  let d (ω : Config 1) := (stripTime 0 n ω 0 (vtx n 0)).toReal
  let V (ω : Config 1) := max 0 (regFlat μ t b 0 n 0 ω).toReal
  have hnR : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hd : Measurable d := (measurable_stripTime 0 n 0 (vtx n 0)).ennreal_toReal
  have hV : Measurable V := measurable_const.max (regFlat_measurable μ t b 0 n 0).ereal_toReal
  have htail (u : ℝ) (hu : 1 ≤ u) :
      P {ω | D * u ^ 2 < max 0 (d ω - M)} ≤ ENNReal.ofReal (Real.exp (-u)) := by
    refine (measure_mono ?_).trans (hpath n hn 0 0 0 u hu)
    intro ω hω
    change D * u ^ 2 < max 0 (d ω - M) at hω
    have hu₂ : 0 < D * u ^ 2 := mul_pos hD (pow_pos (zero_lt_one.trans_le hu) _)
    have h := (lt_max_iff.mp hω).resolve_left hu₂.not_gt
    simp only [Int.zero_add, Int.cast_zero, sub_zero, abs_zero, add_zero]
    change A * (n + 2) + D * u ^ 2 < d ω
    have hle : A * ((n : ℝ) + 2) ≤ M :=
      mul_le_mul_of_nonneg_left (add_le_add_left hnR _) hA.le
    linarith only [h, hle]
  have hmoment' := hmoment P (measurable_const.max (hd.sub_const M))
    (fun _ => le_max_left _ _) D hD htail
  have hdint := double_flat_restricted_strip P hM hmoment' univ MeasurableSet.univ
  simp only [Measure.restrict_univ, measure_univ, mul_one, ← ENNReal.ofReal_add hM (by positivity :
    0 ≤ D * B)]
    at hdint
  have hline : -(2 * L * N) ≤ regLinear μ t b 0 (vtx n 0) := by
    rw [show (0 : Vertex 1) = vtx 0 0 from rfl, regLinear_vtx]
    simp only [Int.cast_natCast, Int.cast_zero, sub_zero, mul_zero, add_zero, sub_mul]
    have hbt : b * t ≤ 2 * L :=
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact (mul_le_mul (powTree_abs_deriv_le μ t) (ht.trans (by norm_num))
          (abs_nonneg _) hL).trans_eq (mul_comm _ _))
    have hg : 0 ≤ slopeCost μ t := apply_nonneg _ _
    calc
      _ ≤ -(2 * L * n) := neg_le_neg (mul_le_mul_of_nonneg_left hnR (by positivity))
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_right hbt (Nat.cast_nonneg (α := ℝ) n),
          mul_nonneg hg (Nat.cast_nonneg (α := ℝ) n)]
  have hcost (ω : Config 1) : V ω ≤ d ω + 2 * L * N :=
    (double_flat_posPart_le_trial μ t b n hn 0 ω).trans
      (max_le (by dsimp [d]; positivity) (by linarith only [hline]))
  have hVint : (∫⁻ ω, ENNReal.ofReal (V ω) ∂P) ≤ ENNReal.ofReal (M + D * B + 2 * L * N) := by
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal (d ω) + ENNReal.ofReal (2 * L * N) ∂P := by
        apply lintegral_mono
        intro ω
        change ENNReal.ofReal (V ω) ≤ ENNReal.ofReal (d ω) + ENNReal.ofReal (2 * L * N)
        rw [← ENNReal.ofReal_add (show 0 ≤ d ω from ENNReal.toReal_nonneg) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hcost ω)
      _ ≤ _ := by
        rw [lintegral_add_left hd.ennreal_ofReal, lintegral_const, measure_univ, mul_one,
          ENNReal.ofReal_add (by positivity) (by positivity)]
        exact add_le_add_left hdint _
  have hlaw := ((double_flat_identDistrib F P hP μ t b a a' x (by omega) hw).comp
    (measurable_const.max measurable_ereal_toReal : Measurable (fun r : EReal =>
      max 0 r.toReal))).integral_eq
  simp only [Function.comp_def] at hlaw
  change _ ≤ M + D * B + 2 * L * N
  rw [hlaw]
  change (∫ ω, V ω ∂P) ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => show 0 ≤ V ω from le_max_left _ _)
    hV.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hVint

end FPPCurvature
