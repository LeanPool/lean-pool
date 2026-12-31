/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.PowTree.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Curvature.Upper.Scales.Bounds
import LeanPool.FPPFluctuations.Curvature.Upper.Smooth.Useful
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import Mathlib.Analysis.Convex.Deriv
import LeanPool.FPPFluctuations.Lattice.PowTree.Tangent
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import LeanPool.FPPFluctuations.Lattice.StripCompare.PathTests
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.Interval

/-! The wide-window obstruction from the pinned small-ball estimate (pl:1661–1679). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem obst_error_scale_lower (μ : PtNorm 1) (T C₀ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (t w : ℝ), 1 ≤ n → |t| ≤ T →
      0 ≤ w → w ≤ C₀ * n → DifferentiableAt ℝ (slopeCost μ) t →
      c * (n : ℝ) ^ (1 / 10 : ℝ) ≤ powErrorScale μ n t w := by
  obtain ⟨c, _, hc, _, hB⟩ :=
    envelopeB_bounds_of_abs_le μ (ρ := 1 / 10) (by norm_num) (by norm_num) (T + C₀ / 2)
  refine ⟨c, hc, fun n t w hn ht hw hwn hd => ?_⟩
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let d : ℝ := w / (2 * n)
  have hd₀ : 0 ≤ d := by dsimp [d]; positivity
  have hd₁ : d ≤ C₀ / 2 := by
    apply (div_le_iff₀ (show 0 < (2 : ℝ) * n by positivity)).2
    linarith only [hwn]
  have hl := (hB (t - d) ((abs_sub _ _).trans (by rw [abs_of_nonneg hd₀]; linarith only [ht, hd₁]))
    1 n le_rfl hn₁).1
  have hr := (hB (t + d) ((abs_add_le _ _).trans (by rw [abs_of_nonneg hd₀]; linarith only [ht,
    hd₁]))
    1 n le_rfl hn₁).1
  simp only [one_pow, mul_one] at hl hr
  have he : 0 ≤ slopeCost μ (t - d) - slopeCost μ t + deriv (slopeCost μ) t * d := by
    have hs := powTree_slope_support μ hd (t - d)
    rw [sub_sub_cancel_left, mul_neg] at hs
    linarith only [hs]
  have hE := mul_nonneg (Nat.cast_nonneg n)
    (he.trans (le_max_left _ (slopeCost μ (t + d) - slopeCost μ t - deriv (slopeCost μ) t * d)))
  have hb : 0 ≤ c * (n : ℝ) ^ (1 / 10 : ℝ) := by positivity
  unfold powErrorScale
  linarith only [hl, hr, hE, hb]

private theorem obst_deriv_near (μ : PtNorm 1)
    (hm : Monotone (deriv (slopeCost μ))) {n : ℕ} (hn : 0 < (n : ℝ))
    {t w y δ : ℝ} (hy : |y - n * t| ≤ w / 2)
    (hl : |deriv (slopeCost μ) (t - w / (2 * n)) - deriv (slopeCost μ) t| ≤ δ)
    (hr : |deriv (slopeCost μ) (t + w / (2 * n)) - deriv (slopeCost μ) t| ≤ δ) :
    |deriv (slopeCost μ) (y / n) - deriv (slopeCost μ) t| ≤ δ := by
  have hmul : w / (2 * (n : ℝ)) * n = w / 2 := by field_simp
  have h₁ : t - w / (2 * n) ≤ y / n := by
    apply (le_div_iff₀ hn).2
    rw [sub_mul, hmul]
    linarith only [(abs_le.mp hy).1]
  have h₂ : y / n ≤ t + w / (2 * n) := by
    apply (div_le_iff₀ hn).2
    rw [add_mul, hmul]
    linarith only [(abs_le.mp hy).2]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hl).1, hm h₁],
    by linarith only [(abs_le.mp hr).2, hm h₂]⟩

private theorem obst_pin_eq_iInf (n : ℕ) (p b : ℝ) (i a : ℤ) (ω : Config 1) :
    pinCost n p b i a ω = ⨅ y : ℤ, (stripTime 0 n ω (vtx 0 i) (vtx n y) : EReal) +
      ↑(-(p * ((y : ℝ) - i)) + (Real.log n ^ 3)⁻¹ * |(y : ℝ) - a| - b) := by
  unfold pinCost termCost
  let f : ℤ → EReal := fun y => (stripTime 0 n ω (vtx 0 i) (vtx n y) : EReal) +
    ↑(-(p * ((y : ℝ) - i)) + (Real.log n ^ 3)⁻¹ * |(y : ℝ) - a|)
  change (⨅ y, f y) - (b : EReal) = _
  have h : (⨅ y, f y) + ((-b : ℝ) : EReal) = ⨅ y, f y + ((-b : ℝ) : EReal) := by
    refine le_antisymm (le_iInf fun y => add_le_add_left (iInf_le f y) _) ?_
    apply (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot (-b)))
      (Or.inl (EReal.coe_ne_top (-b)))).mp
    refine le_iInf fun y => ?_
    apply (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot (-b)))
      (Or.inl (EReal.coe_ne_top (-b)))).mpr
    exact iInf_le _ y
  rw [sub_eq_add_neg, ← EReal.coe_neg, h]
  exact iInf_congr fun y => by
    dsimp only [f]
    rw [add_assoc, ← EReal.coe_add, ← sub_eq_add_neg]

private theorem obst_pin_measurable (n : ℕ) (p b : ℝ) (i a : ℤ) :
    Measurable (pinCost n p b i a) := by
  change Measurable (fun ω => pinCost n p b i a ω)
  simp_rw [obst_pin_eq_iInf]
  exact Measurable.iInf fun y =>
    (measurable_stripTime 0 n (vtx 0 i) (vtx n y)).coe_ereal_ennreal.add_const _

private theorem obst_markov {P : Measure (Config 1)} [IsProbabilityMeasure P]
    {X : Config 1 → ℝ} (hint : Integrable X P) {H : ℝ} (hH : 0 < H)
    (hmean : (∫ ω, |X ω| ∂P) ≤ H / 800) :
    P {ω | H / 8 < |X ω|} ≤ ENNReal.ofReal (1 / 100) := by
  let B : Set (Config 1) := {ω | H / 8 ≤ |X ω|}
  have hb : H / 8 * (P B).toReal ≤ ∫ ω, |X ω| ∂P :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => abs_nonneg (X ω)) hint.abs _
  refine (measure_mono (show {ω | H / 8 < |X ω|} ⊆ B from fun _ h => le_of_lt (show H / 8 < _ from
    h))).trans ?_
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P B) (by norm_num)).2
  apply (mul_le_mul_iff_right₀ (show 0 < H / 8 by positivity)).mp
  calc
    H / 8 * (P B).toReal ≤ H / 800 := hb.trans hmean
    _ = H / 8 * (1 / 100) := by ring

private theorem obst_mass {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {G B : Set Ω} (hG : MeasurableSet G)
    (hsub : Gᶜ ⊆ B) (hB : P B ≤ ENNReal.ofReal (4 / 100)) :
    (19 / 20 : ℝ≥0∞) ≤ P G := by
  have htotal : P G + P Gᶜ = 1 := by rw [measure_add_measure_compl hG, measure_univ]
  have hbad : P Gᶜ ≤ 1 / 25 := (measure_mono hsub).trans (hB.trans_eq (by
    norm_num [ENNReal.ofReal_div_of_pos]))
  by_contra! h
  have hlt : P G + P Gᶜ < (19 / 20 : ℝ≥0∞) + 1 / 25 :=
    ENNReal.add_lt_add_of_lt_of_le (by finiteness) h hbad
  have hs : (19 / 20 : ℝ≥0∞) + 1 / 25 ≤ 1 := by
    calc
      _ = ENNReal.ofReal (19 / 20 : ℝ) + ENNReal.ofReal (1 / 25 : ℝ) := by
        norm_num [ENNReal.ofReal_div_of_pos]
      _ = ENNReal.ofReal (19 / 20 + 1 / 25 : ℝ) := by rw [ENNReal.ofReal_add (by norm_num) (by
        norm_num)]
      _ ≤ 1 := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  exact (not_lt_of_ge hs) (htotal ▸ hlt)

private theorem obst_connections
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ a : ℤ,
      let L := ⌈Real.log n ^ 16⌉₊
      P {ω | ∃ y : ℤ, |(y : ℝ) - a| ≤ L ∧ ENNReal.ofReal (A * L) <
        stripTime 0 n ω (vtx n a) (vtx n y)} ≤ ENNReal.ofReal (1 / 100) := by
  classical
  obtain ⟨A, B, c, hA, hB, hc, hconn⟩ :=
    exists_measure_stripTime_gt_of_mem_finset_le F hU.assumptionW
  let L (n : ℕ) : ℕ := ⌈Real.log n ^ 16⌉₊
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hL : Tendsto (fun n => (L n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => Nat.le_ceil _) ?_
    have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 16)).comp hlog
    rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num] at h
    simpa only [Function.comp_def, Real.rpow_natCast] using h
  have hexp : Tendsto (fun R : ℝ => (3 * B) * (R ^ (1 : ℝ) * Real.exp (-(c * R))))
      atTop (𝓝 0) := by
    simpa only [mul_zero, neg_mul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc).const_mul (3 * B)
  have he := (hexp.comp hL).eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 100))
  refine ⟨A, hA, ?_⟩
  filter_upwards [hL.eventually_ge_atTop 1, he, eventually_ge_atTop (2 : ℕ)] with n hnL hne hn a
  change (3 * B) * ((L n : ℝ) ^ (1 : ℝ) * Real.exp (-(c * L n))) ≤ 1 / 100 at hne
  let S := (Finset.Icc (a - (L n : ℤ)) (a + L n)).image (vtx n)
  have hcard : (S.card : ℝ) ≤ 3 * (L n : ℝ) := by
    have hl := Finset.card_image_le (s := Finset.Icc (a - (L n : ℤ)) (a + L n)) (f := vtx n)
    have hcast : ((Finset.Icc (a - (L n : ℤ)) (a + L n)).card : ℤ) =
        a + L n + 1 - (a - L n) := Int.card_Icc_of_le _ _ (by omega)
    have hi : (S.card : ℤ) ≤ 2 * (L n : ℤ) + 1 := by
      have hh : (S.card : ℤ) ≤ ((Finset.Icc (a - (L n : ℤ)) (a + L n)).card : ℤ) := by
        exact_mod_cast hl
      omega
    have hh : (S.card : ℝ) ≤ 2 * (L n : ℝ) + 1 := by exact_mod_cast hi
    linarith only [hh, hnL]
  have hgap : (0 : ℤ) + 2 ≤ n := by exact_mod_cast hn
  have hin (y : ℤ) : InStrip 0 n (vtx n y) := ⟨Int.natCast_nonneg _, le_rfl⟩
  refine (measure_mono ?_).trans ((hconn P hP 0 n hgap _ (hin a) (L n) hnL S).trans ?_)
  · rintro ω ⟨y, hy, hcost⟩
    refine ⟨vtx n y, Finset.mem_image.mpr ⟨y, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩,
      hin y, ?_, hcost⟩
    · exact_mod_cast (show (a : ℝ) - (L n : ℝ) ≤ y by linarith only [(abs_le.mp hy).1])
    · exact_mod_cast (show (y : ℝ) ≤ a + (L n : ℝ) by linarith only [(abs_le.mp hy).2])
    · rw [powTree_point_vtx_sub, sub_self, apGeom_pt2_norm, zero_pow (by decide : 2 ≠ 0),
        zero_add, Real.sqrt_sq_eq_abs]
      exact hy
  · apply ENNReal.ofReal_le_ofReal
    calc
      (S.card : ℝ) * B * Real.exp (-(c * L n)) ≤
          3 * (L n : ℝ) * B * Real.exp (-(c * L n)) := by gcongr
      _ ≤ 1 / 100 := by
        rw [Real.rpow_one] at hne
        convert hne using 1
        ring

private theorem obst_pin_in_interval {n : ℕ} (hn : 2 ≤ n) (ω : Config 1)
    (p b : ℝ) (i a y : ℤ) {H R A : ℝ} (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hlam : 0 ≤ (Real.log n ^ 3)⁻¹)
    (hopt : (stripTime 0 n ω (vtx 0 i) (vtx n y) : EReal) +
        ↑(-(p * ((y : ℝ) - i)) + (Real.log n ^ 3)⁻¹ * |(y : ℝ) - a| - b) =
      pinCost n p b i a ω)
    (hy : |(y : ℝ) - a| ≤ R) (hconn : stripTime 0 n ω (vtx n a) (vtx n y) ≤
      ENNReal.ofReal (A * R))
    (hX : |(stripTime 0 n ω (vtx 0 i) (vtx n a)).toReal - (b + p * ((a : ℝ) - i))| ≤ H / 8)
    (herr : (A + |p|) * R ≤ H / 8) :
    pinCost n p b i a ω ∈ Icc (((-(H / 4)) : ℝ) : EReal) ((H / 4 : ℝ) : EReal) := by
  have hgap : (0 : ℤ) + 2 ≤ n := by exact_mod_cast hn
  have hs : InStrip 0 n (vtx 0 i) := ⟨le_rfl, Int.natCast_nonneg _⟩
  have hf (x : ℤ) : InStrip 0 n (vtx n x) := ⟨Int.natCast_nonneg _, le_rfl⟩
  let D (x : ℤ) := stripTime 0 n ω (vtx 0 i) (vtx n x)
  have hfin (x : ℤ) : D x ≠ ⊤ := (stripTime_lt_top hgap ω hs (hf x)).ne
  have hcost : D a ≤ D y + ENNReal.ofReal (A * R) := by
    refine (stripTime_triangle 0 n ω (vtx 0 i) (vtx n y) (vtx n a)).trans ?_
    rw [stripTime_symm 0 n ω (vtx n y) (vtx n a)]
    exact add_le_add_right hconn _
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin y, ENNReal.ofReal_ne_top⟩) hcost
  rw [ENNReal.toReal_add (hfin y) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (mul_nonneg hA hR)]
    at hreal
  have hp : p * ((y : ℝ) - a) ≤ |p| * R := by
    calc
      _ ≤ |p * ((y : ℝ) - a)| := le_abs_self _
      _ = |p| * |(y : ℝ) - a| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  have hpen := mul_nonneg hlam (abs_nonneg ((y : ℝ) - a))
  have hlower : -(H / 4) ≤
      (D y).toReal + (-(p * ((y : ℝ) - i)) + (Real.log n ^ 3)⁻¹ * |(y : ℝ) - a| - b) := by
    rw [add_mul] at herr
    linarith only [(abs_le.mp hX).1, hreal, hp, hpen, herr]
  have hupper : pinCost n p b i a ω ≤ ((D a).toReal - (b + p * ((a : ℝ) - i)) : ℝ) := by
    rw [obst_pin_eq_iInf]
    refine (iInf_le _ a).trans_eq ?_
    rw [← EReal.coe_ennreal_toReal (hfin a), ← EReal.coe_add]
    congr 1
    simp only [sub_self, abs_zero, mul_zero, add_zero]
    ring
  refine ⟨?_, hupper.trans (EReal.coe_le_coe_iff.mpr ?_)⟩
  · rw [← hopt]
    change _ ≤ (D y : EReal) + _
    rw [← EReal.coe_ennreal_toReal (hfin y), ← EReal.coe_add]
    exact EReal.coe_le_coe_iff.mpr hlower
  · have hh := (abs_le.mp hX).2
    have hH := (abs_nonneg _).trans hX
    linarith only [hh, hH]

private theorem obst_log_window_eventually {D d : ℝ} (hD : 0 < D) (hd : 0 < d) :
    let L (n : ℕ) : ℕ := ⌈Real.log n ^ 16⌉₊
    ∀ᶠ n : ℕ in atTop, D * (L n : ℝ) ≤ d * (n : ℝ) ^ (1 / 10 : ℝ) := by
  intro L
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp hnat
  have hsmall := ((isLittleO_log_rpow_rpow_atTop 16
    (by norm_num : (0 : ℝ) < 1 / 10)).comp_tendsto hnat).bound
      (show 0 < d / (2 * D) by positivity)
  filter_upwards [hlog.eventually_ge_atTop 1, hsmall] with n hnlog hsmall
  change ‖Real.log n ^ (16 : ℝ)‖ ≤ d / (2 * D) * ‖(n : ℝ) ^ (1 / 10 : ℝ)‖ at hsmall
  rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hsmall
  have hL : (L n : ℝ) ≤ 2 * Real.log n ^ (16 : ℕ) :=
    Nat.ceil_le_two_mul ((by norm_num : (2 : ℝ)⁻¹ ≤ 1).trans
      (one_le_pow₀ hnlog))
  calc
    D * (L n : ℝ) ≤ D * (2 * Real.log n ^ (16 : ℕ)) := by gcongr
    _ ≤ D * (2 * (d / (2 * D) * (n : ℝ) ^ (1 / 10 : ℝ))) := by gcongr
    _ = _ := by field_simp

private theorem obst_window_bounds {a w : ℝ} (ha : 9 ≤ a) (hw : a ^ 2 ≤ w) :
    81 ≤ w ∧ a ≤ w / 9 ∧ w / 9 + 1 ≤ w / 7 := by
  have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9) ha 2
  have h81 : 81 ≤ w := (by norm_num : (81 : ℝ) = 9 ^ 2) ▸ hh.trans hw
  have hamul := mul_le_mul_of_nonneg_right ha (show 0 ≤ a by linarith only [ha])
  exact ⟨h81, (le_div_iff₀ (by norm_num : (0 : ℝ) < 9)).mpr (by nlinarith only [hamul, hw]),
    by linarith only [h81]⟩

private theorem obst_four_failure_masses :
    ENNReal.ofReal (1 / 100) + ENNReal.ofReal (1 / 100) +
      (ENNReal.ofReal (1 / 100) + ENNReal.ofReal (1 / 100)) =
        ENNReal.ofReal (4 / 100) := by
  have hδ : 0 ≤ (1 / 100 : ℝ) := by norm_num
  rw [← ENNReal.ofReal_add hδ hδ,
    ← ENNReal.ofReal_add (add_nonneg hδ hδ) (add_nonneg hδ hδ)]
  congr 1
  norm_num

/-- The statement assumed as `h_pin_small_of_contactBound` in
`obstruction_of_contactBound_of_inputs`. -/
private abbrev PinSmallOfContactBoundInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (c₀ C₀ κ : ℝ) (_hc₀ : 0 < c₀) (_hC₀ : 0 < C₀) (_hκ : 0 < κ),
        ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ (a : ℝ) (movementParameter : Option ℕ),
        (match movementParameter with | none => 0 < a | some m => a = 200 ∧ m₀ ≤ m) →
        ContactBound P μ a →
        ∃ c : ℝ, 0 < c ∧ ∃ H₀ ε : ℝ, 0 < H₀ ∧ 0 < ε ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        ∀ (l : ℝ) (a₀ : ℤ) (p b₀ H : ℝ),
          (n : ℝ) ^ c₀ ≤ l → l ≤ C₀ * n → |(a₀ : ℝ)| ≤ C₀ * n →
          |p| ≤ μ.val (pt2 0 1) - 2 * κ →
          (∀ y : ℝ, |y - a₀| ≤ 3 * l →
            |deriv (slopeCost μ) (y / n) - p| ≤ (Real.log n ^ 40)⁻¹) →
          H₀ ≤ H → H ≤ ε * l →
          (∀ i a : ℤ, |(i : ℝ)| ≤ l → |(a : ℝ) - a₀| ≤ l →
            (19 / 20 : ℝ≥0∞) ≤ P {ω | pinCost n p b₀ i a ω ∈
              Set.Icc (((-(H / 4)) : ℝ) : EReal) ((H / 4 : ℝ) : EReal)}) →
          c * l / (planarMovement movementParameter n : ℝ) ≤ H ^ 2

/-- The statement assumed as `h_common_endpoint_of_useful` in
`obstruction_of_contactBound_of_inputs`. -/
private abbrev CommonEndpointOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (c₀ C₀ κ : ℝ) (_hc₀ : 0 < c₀) (_hC₀ : 0 < C₀) (_hκ : 0 < κ),
        ∀ θ : ℝ, 0 < θ → ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
        ∀ (l : ℝ) (a₀ : ℤ) (p b₀ : ℝ),
          (n : ℝ) ^ c₀ ≤ l → l ≤ C₀ * n → |(a₀ : ℝ)| ≤ C₀ * n →
          |p| ≤ μ.val (pt2 0 1) - 2 * κ →
          (∀ y : ℝ, |y - a₀| ≤ 3 * l →
            |deriv (slopeCost μ) (y / n) - p| ≤ (Real.log n ^ 40)⁻¹) →
          ∀ i j a : ℤ, -l ≤ i → i < j → j ≤ l → |(a : ℝ) - a₀| ≤ l →
            let price : ℤ → ℤ → ℝ := fun k y =>
              -(p * ((y : ℝ) - k)) + (Real.log n ^ 3)⁻¹ * |(y : ℝ) - a| - b₀
            P {ω | ¬ ∃ y : ℤ,
                (stripTime 0 n ω (vtx 0 i) (vtx n y) : EReal) + ↑(price i y) =
                  pinCost n p b₀ i a ω ∧
                (stripTime 0 n ω (vtx 0 j) (vtx n y) : EReal) + ↑(price j y) ≤
                  pinCost n p b₀ j a ω + 1} ≤ ENNReal.ofReal θ ∧
            P {ω | ∃ y : ℤ, (⌈Real.log n ^ 16⌉₊ : ℝ) < |(y : ℝ) - a| ∧
                (stripTime 0 n ω (vtx 0 i) (vtx n y) : EReal) + ↑(price i y) =
                  pinCost n p b₀ i a ω} ≤ ENNReal.ofReal θ

/-- The statement assumed as `h_integral_abs_stripTime_sub_tangent_le` in
`obstruction_of_contactBound_of_inputs`. -/
private abbrev IntegralAbsStripTimeSubTangentLeInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (c₀ C₀ κ T : ℝ) (_hc₀ : 0 < c₀) (_hC₀ : 0 < C₀) (_hκ : 0 < κ) (_hT : 0 < T),
        ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ t w : ℝ,
        |t| ≤ T → (n : ℝ) ^ c₀ ≤ w → w ≤ C₀ * n →
        |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - 2 * κ →
        |deriv (slopeCost μ) (t - w / (2 * n)) - deriv (slopeCost μ) t| ≤ (Real.log n ^ 40)⁻¹ →
        |deriv (slopeCost μ) (t + w / (2 * n)) - deriv (slopeCost μ) t| ≤ (Real.log n ^ 40)⁻¹ →
        ∀ i a : ℤ, |(i : ℝ)| ≤ w / 8 → |(a : ℝ) - n * t| ≤ w / 8 →
          let X := fun ω : Config 1 => (stripTime 0 n ω (vtx 0 i) (vtx n a)).toReal -
            (n * slopeCost μ t + deriv (slopeCost μ) t * ((a : ℝ) - i - n * t))
          Integrable X P ∧ (∫ ω, |X ω| ∂P) ≤ C * powErrorScale μ n t w

/-- The conclusion of `obstruction_of_contactBound_of_inputs`. -/
private abbrev ObstructionOfContactBoundOfInputsConclusion (P : Measure (Config 1))
    (μ : PtNorm 1) (c₀ C₀ κ T : ℝ) : Prop :=
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ (a : ℝ) (movementParameter : Option ℕ),
      (match movementParameter with | none => 0 < a | some m => a = 200 ∧ m₀ ≤ m) →
      ContactBound P μ a →
      ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ t w : ℝ,
        |t| ≤ T → (n : ℝ) ^ c₀ ≤ w → w ≤ C₀ * n →
        |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - 2 * κ →
        |deriv (slopeCost μ) (t - w / (2 * n)) - deriv (slopeCost μ) t| ≤ (Real.log n ^ 40)⁻¹ →
        |deriv (slopeCost μ) (t + w / (2 * n)) - deriv (slopeCost μ) t| ≤ (Real.log n ^ 40)⁻¹ →
        c * w / (planarMovement movementParameter n : ℝ) ≤ powErrorScale μ n t w ^ 2

private theorem obstruction_of_contactBound_of_inputs_core_part1 (μ : PtNorm (1 : ℕ)) (κ : ℝ)
    (hκ : (0 : ℝ) < κ) (Nsame : ℕ) (C : ℝ) (hC : (0 : ℝ) < C) (Ntwo : ℕ) (A : ℝ)
    (hA : (0 : ℝ) < A) (d : ℝ) (_hd₀ : (0 : ℝ) < d) :
    let K : ℝ := (800 : ℝ) * C + (8 : ℝ)
    let D : ℝ := A + ((↑μ : Seminorm ℝ (Pt (1 : ℕ))) : Pt (1 : ℕ) → ℝ) (pt2 (0 : ℝ) (1 : ℝ))
    let L : ℕ → ℕ := fun (n : ℕ) ↦ ⌈Real.log (↑n : ℝ) ^ (16 : ℕ)⌉₊
    ∀ (Npin : ℕ) (N : ℕ),
    let n₀ : ℕ := max (2 : ℕ) (max N (max Npin (max Nsame Ntwo)))
    ∀ (n : ℕ) (_hn : n₀ ≤ n) (t : ℝ) (w : ℝ)
      (_hp : |deriv (slopeCost μ) t| ≤ ((↑μ : Seminorm ℝ (Pt (1 : ℕ))) : Pt (1 : ℕ) → ℝ) (pt2 (0 :
          ℝ) (1 : ℝ)) - (2 : ℝ) * κ) (_hn₂ : (2 : ℕ) ≤ n)
      (_hpoly : D * (↑((fun (n : ℕ) ↦ ⌈Real.log (↑n : ℝ) ^ (16 : ℕ)⌉₊) n) : ℝ) ≤ d * (↑n : ℝ) ^ (1
          / 10 : ℝ)) (_hnlog : (1 : ℝ) ≤ (Real.log ∘ Nat.cast) n),
    let Q : ℝ := powErrorScale μ n t w
    ∀ (_hQ : d * (↑n : ℝ) ^ (1 / 10 : ℝ) ≤ Q) (_hQpos : (0 : ℝ) < Q),
    let H : ℝ := K * Q
    let p : ℝ := deriv (slopeCost μ) t
    let b : ℝ := (↑n : ℝ) * (slopeCost μ t - p * t)
    ∀ (i : ℤ) (j : ℤ),
    let X : Config (1 : ℕ) → ℝ := fun (ω : Config (1 : ℕ)) ↦ (stripTime (0 : ℤ) (↑n : ℤ) ω (vtx (0
        : ℤ) i) (vtx (↑n : ℤ) j)).toReal - ((↑n : ℝ) * slopeCost μ t + p * ((↑j : ℝ) - (↑i : ℝ) -
        (↑n : ℝ) * t))
    let price : ℤ → ℤ → ℝ := fun (k y : ℤ) ↦ -(p * ((↑y : ℝ) - (↑k : ℝ))) + (Real.log (↑n : ℝ) ^
        (3 : ℕ))⁻¹ * |(↑y : ℝ) - (↑j : ℝ)| - b
    let B₁ : Set (Config (1 : ℕ)) := {ω : Config (1 : ℕ) | ¬∃ (y : ℤ), (↑(stripTime (0 : ℤ) (↑n :
        ℤ) ω (vtx (0 : ℤ) i) (vtx (↑n : ℤ) y)) : EReal) + (↑(price i y) : EReal) = pinCost n p b i
        j ω ∧ (↑(stripTime (0 : ℤ) (↑n : ℤ) ω (vtx (0 : ℤ) (i + (1 : ℤ))) (vtx (↑n : ℤ) y)) :
        EReal) + (↑(price (i + (1 : ℤ)) y) : EReal) ≤ pinCost n p b (i + (1 : ℤ)) j ω + (1 :
        EReal)}
    let B₂ : Set (Config (1 : ℕ)) := {ω : Config (1 : ℕ) | ∃ (y : ℤ), (↑(L n) : ℝ) < |(↑y : ℝ) -
        (↑j : ℝ)| ∧ (↑(stripTime (0 : ℤ) (↑n : ℤ) ω (vtx (0 : ℤ) i) (vtx (↑n : ℤ) y)) : EReal) +
        (↑(price i y) : EReal) = pinCost n p b i j ω}
    let B₃ : Set (Config (1 : ℕ)) := {ω : Config (1 : ℕ) | ∃ (y : ℤ), |(↑y : ℝ) - (↑j : ℝ)| ≤ (↑(L
        n) : ℝ) ∧ ENNReal.ofReal (A * (↑(L n) : ℝ)) < stripTime (0 : ℤ) (↑n : ℤ) ω (vtx (↑n : ℤ)
        j) (vtx (↑n : ℤ) y)}
    let B₄ : Set (Config (1 : ℕ)) := {ω : Config (1 : ℕ) | H / (8 : ℝ) < |X ω|}
    ∀ (ω : Config (1 : ℕ))
      (_hω : ω ∈ {ω : Config (1 : ℕ) | pinCost n p b i j ω ∈ Icc (↑(-(H / (4 : ℝ))) : EReal) (↑(H
          / (4 : ℝ)) : EReal)}ᶜ),
    ω ∈ B₁ ∪ B₂ ∪ (B₃ ∪ B₄) := by
  intro K D L Npin N n₀ n hn t w hp hn₂ hpoly hnlog Q hQ hQpos H p b i j X price B₁ B₂ B₃ B₄ ω hω
  by_contra hb
  have hn₁ : ω ∉ B₁ := fun he => hb (Or.inl (Or.inl he))
  have hnfar : ω ∉ B₂ := fun he => hb (Or.inl (Or.inr he))
  have hn₃ : ω ∉ B₃ := fun he => hb (Or.inr (Or.inl he))
  have hn₄ : ω ∉ B₄ := fun he => hb (Or.inr (Or.inr he))
  obtain ⟨y, hy, _⟩ := not_not.mp (show ¬ ¬ ∃ y : ℤ,
    (stripTime 0 n ω (vtx 0 i) (vtx n y) : EReal) + ↑(price i y) = pinCost n p b i j ω ∧
    (stripTime 0 n ω (vtx 0 (i + 1)) (vtx n y) : EReal) + ↑(price (i + 1) y) ≤
      pinCost n p b (i + 1) j ω + 1 from hn₁)
  have hdist : |(y : ℝ) - j| ≤ L n := le_of_not_gt fun h => hnfar ⟨y, h, hy⟩
  have hback : stripTime 0 n ω (vtx n j) (vtx n y) ≤ ENNReal.ofReal (A * L n) :=
    le_of_not_gt fun h => hn₃ ⟨y, hdist, h⟩
  have hx : |X ω| ≤ H / 8 := le_of_not_gt (show ¬ H / 8 < |X ω| from hn₄)
  have heq : n * slopeCost μ t + p * ((j : ℝ) - i - n * t) = b + p * ((j : ℝ) - i) := by
    dsimp only [b]
    ring
  dsimp only [X] at hx
  rw [heq] at hx
  apply hω
  apply obst_pin_in_interval hn₂ ω p b i j y (Nat.cast_nonneg _) hA.le (inv_nonneg.mpr
  (pow_nonneg (zero_le_one.trans hnlog) _)) hy hdist hback hx
  have hp' : |p| ≤ μ.val (pt2 0 1) := by linarith only [hp, hκ]
  calc
    (A + |p|) * (L n : ℝ) ≤ D * (L n : ℝ) :=
      mul_le_mul_of_nonneg_right (add_le_add_right hp' A) (Nat.cast_nonneg _)
    _ ≤ Q := hpoly.trans hQ
    _ ≤ H / 8 := by dsimp [H, K]; nlinarith only [mul_nonneg hC.le hQpos.le]

/-- The proof of `obstruction_of_contactBound_of_inputs`, stated with names for its long
hypotheses and its conclusion. -/
private theorem obstruction_of_contactBound_of_inputs_core
    (h_pin_small_of_contactBound : PinSmallOfContactBoundInput)
    (h_common_endpoint_of_useful : CommonEndpointOfUsefulInput)
    (h_integral_abs_stripTime_sub_tangent_le : IntegralAbsStripTimeSubTangentLeInput)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (c₀ C₀ κ T : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hκ : 0 < κ) (hT : 0 < T) :
    ObstructionOfContactBoundOfInputsConclusion P μ c₀ C₀ κ T := by
  unfold ObstructionOfContactBoundOfInputsConclusion
  obtain ⟨_, _, hd, _⟩ :=
    secondDiff_le_rpow_and_isC1HolderOnCircle F hU P hP μ hμ (1 / 4) (by norm_num) (by norm_num)
  have hmono : Monotone (deriv (slopeCost μ)) :=
    fun s t hst => (slopeCost_convexOn μ).monotoneOn_deriv (fun u _ => hd u)
      (mem_univ s) (mem_univ t) hst
  let C' := C₀ + T + 1
  let s := c₀ / 2
  have hC' : 0 < C' := by dsimp [C']; positivity
  have hs : 0 < s := half_pos hc₀
  obtain ⟨m₀, hm₀, hpin⟩ :=
    h_pin_small_of_contactBound F hU P hP μ hμ s C' κ hs hC' hκ
  obtain ⟨Nsame, _, hsame⟩ :=
    h_common_endpoint_of_useful F hU P hP μ hμ s C' κ hs hC' hκ (1 / 100) (by norm_num)
  obtain ⟨C, hC, Ntwo, _, htwo⟩ :=
    h_integral_abs_stripTime_sub_tangent_le F hU P hP μ hμ c₀ C₀ κ T hc₀ hC₀ hκ hT
  obtain ⟨A, hA, hconn⟩ := obst_connections F hU P hP
  obtain ⟨d, hd₀, hscale⟩ := obst_error_scale_lower μ T C₀
  let K := 800 * C + 8
  let D := A + μ.val (pt2 0 1)
  have hK : 0 < K := by dsimp [K]; positivity
  have hD : 0 < D := add_pos_of_pos_of_nonneg hA (apply_nonneg _ _)
  let L (n : ℕ) : ℕ := ⌈Real.log n ^ 16⌉₊
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp hnat
  have hpoly := obst_log_window_eventually hD hd₀
  refine ⟨m₀, hm₀, fun a movementParameter hchoice hcontact => ?_⟩
  obtain ⟨cp, hcp, Hmin, ε, hHmin, hε, Npin, hsmall⟩ := hpin a movementParameter hchoice hcontact
  have hgrow : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ planarMovement movementParameter n := by
    cases movementParameter with
    | none => exact firstMove_asymptotics.1.eventually_ge_atTop 1
    | some m =>
        exact Filter.Eventually.of_forall fun n => by
          change (1 : ℝ) ≤ m
          exact_mod_cast hm₀.trans hchoice.2
  have hbig := ((tendsto_rpow_atTop hs).comp hnat).eventually_ge_atTop (max 9 (9 * K / ε))
  have hQbig := (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
    hnat).const_mul_atTop hd₀).eventually_ge_atTop (Hmin / K)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hconn.and (hpoly.and (hgrow.and (hbig.and (hQbig.and (hlog.eventually_ge_atTop 1))))))
  let c := min 1 (cp / (9 * K ^ 2))
  have hc : 0 < c := lt_min one_pos (by positivity)
  let n₀ := max 2 (max N (max Npin (max Nsame Ntwo)))
  refine ⟨c, hc, n₀, le_max_left _ _, ?_⟩
  intro n hn t w ht hwlow hwup hp hlo hhi
  have hn₂ : 2 ≤ n := (le_max_left _ _).trans hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hNN : N ≤ n := by dsimp [n₀] at hn; omega
  have hNP : Npin ≤ n := by dsimp [n₀] at hn; omega
  have hNS : Nsame ≤ n := by dsimp [n₀] at hn; omega
  have hNT : Ntwo ≤ n := by dsimp [n₀] at hn; omega
  obtain ⟨hconn, hpoly, hm, hnwide, hHn, hnlog⟩ := hN n hNN
  change max 9 (9 * K / ε) ≤ (n : ℝ) ^ s at hnwide
  have hsq : ((n : ℝ) ^ s) ^ 2 ≤ w := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
    simpa [s] using hwlow
  have h9 : (9 : ℝ) ≤ (n : ℝ) ^ s := (le_max_left _ _).trans hnwide
  have h81 := (obst_window_bounds h9 hsq).1
  have hw : 0 ≤ w := by linarith only [h81]
  let Q := powErrorScale μ n t w
  have hQ := hscale n t w (by omega) ht hw hwup (hd t)
  change d * (n : ℝ) ^ (1 / 10 : ℝ) ≤ Q at hQ
  have hQpos : 0 < Q := (by positivity : 0 < d * (n : ℝ) ^ (1 / 10 : ℝ)).trans_le hQ
  by_cases hQw : Q ≤ Real.sqrt w
  swap
  · have hsqrt := Real.sq_sqrt hw
    have hsqQ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_of_not_ge hQw) (2 : ℕ)
    apply (div_le_iff₀ (zero_lt_one.trans_le hm)).2
    have hc₁ : c ≤ 1 := min_le_left _ _
    calc
      c * w ≤ w := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc₁ hw
      _ ≤ Q ^ 2 := hsqrt ▸ hsqQ
      _ ≤ Q ^ 2 * (planarMovement movementParameter n : ℝ) :=
        le_mul_of_one_le_right (sq_nonneg _) hm
  let H := K * Q
  let l := w / 9
  let l' := w / 7
  let a₀ := round ((n : ℝ) * t)
  let p := deriv (slopeCost μ) t
  let b := n * (slopeCost μ t - p * t)
  have hH : 0 < H := mul_pos hK hQpos
  have hra : |(a₀ : ℝ) - n * t| ≤ 1 / 2 := by
    simpa only [a₀, abs_sub_comm] using abs_sub_round ((n : ℝ) * t)
  obtain ⟨_, hl, hll'⟩ : 81 ≤ w ∧ (n : ℝ) ^ s ≤ l ∧ l + 1 ≤ l' := obst_window_bounds h9 hsq
  have hl' : (n : ℝ) ^ s ≤ l' := hl.trans (by linarith only [hll'])
  have hln' : l' ≤ C' * n := by
    have h := mul_nonneg (show 0 ≤ C' - C₀ by dsimp [C']; linarith only [hT]) hnpos.le
    dsimp [l']
    nlinarith only [h, hw, hwup]
  have hln : l ≤ C' * n := (show l ≤ l' by linarith only [hll']).trans hln'
  have ha₀ : |(a₀ : ℝ)| ≤ C' * n := by
    have hnt : |(n : ℝ) * t| ≤ n * T := by rw [abs_mul, abs_of_nonneg hnpos.le]; gcongr
    have h := abs_add_le ((a₀ : ℝ) - n * t) (n * t)
    rw [sub_add_cancel] at h
    dsimp [C']
    nlinarith only [h, hra, hnt, hn₁, mul_nonneg hC₀.le hnpos.le]
  have hnear (y : ℝ) (hy : |y - a₀| ≤ 3 * l') :
      |deriv (slopeCost μ) (y / n) - p| ≤ (Real.log n ^ 40)⁻¹ := by
    apply obst_deriv_near μ hmono hnpos _ hlo hhi
    have hh := abs_sub_le y (a₀ : ℝ) (n * t)
    dsimp only [l'] at hy
    linarith only [hh, hy, hra, h81]
  have hmin : Hmin ≤ H := by
    change Hmin / K ≤ d * (n : ℝ) ^ (1 / 10 : ℝ) at hHn
    exact (div_le_iff₀ hK).1 ((hHn.trans hQ)) |>.trans_eq (mul_comm _ _)
  have hmax : H ≤ ε * l := by
    have hroot : (n : ℝ) ^ s ≤ Real.sqrt w := (Real.le_sqrt (by positivity) hw).2 hsq
    have hr := ((div_le_iff₀ hε).1 ((le_max_right _ _).trans (hnwide.trans hroot)))
    have hh := mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg w)
    rw [mul_comm (Real.sqrt w) ε, mul_assoc ε, ← pow_two, Real.sq_sqrt hw] at hh
    have hq := mul_le_mul_of_nonneg_left hQw hK.le
    dsimp only [H, l]
    linarith only [hq, hh]
  have hprob : ∀ i j : ℤ, |(i : ℝ)| ≤ l → |(j : ℝ) - a₀| ≤ l →
      (19 / 20 : ℝ≥0∞) ≤ P {ω | pinCost n p b i j ω ∈
        Icc (((-(H / 4)) : ℝ) : EReal) ((H / 4 : ℝ) : EReal)} := by
    intro i j hi hj
    have hi' : -l' ≤ (i : ℝ) := by linarith only [(abs_le.mp hi).1, hll']
    have hsucc : ((i + 1 : ℤ) : ℝ) ≤ l' := by
      push_cast
      linarith only [(abs_le.mp hi).2, hll']
    have hj' : |(j : ℝ) - a₀| ≤ l' := by linarith only [hj, hll']
    have hje : |(j : ℝ) - n * t| ≤ w / 8 := by
      have hh := abs_sub_le (j : ℝ) (a₀ : ℝ) (n * t)
      dsimp only [l] at hj
      linarith only [hh, hj, hra, h81]
    obtain ⟨hno, hfar⟩ := hsame n hNS l' a₀ p b hl' hln' ha₀ hp hnear i (i + 1) j hi'
      (by omega) hsucc hj'
    let X (ω : Config 1) := (stripTime 0 n ω (vtx 0 i) (vtx n j)).toReal -
      (n * slopeCost μ t + p * ((j : ℝ) - i - n * t))
    obtain ⟨hint, hmean⟩ :=
      htwo n hNT t w ht hwlow hwup hp hlo hhi i j (by dsimp only [l] at hi; linarith only [hi, hw])
      hje
    change Integrable X P at hint
    change (∫ ω, |X ω| ∂P) ≤ C * Q at hmean
    have hmark := obst_markov hint hH (hmean.trans (by dsimp [H, K]; nlinarith only [hQpos]))
    let price (k y : ℤ) : ℝ := -(p * ((y : ℝ) - k)) +
      (Real.log n ^ 3)⁻¹ * |(y : ℝ) - j| - b
    let B₁ : Set (Config 1) := {ω | ¬ ∃ y : ℤ,
      (stripTime 0 n ω (vtx 0 i) (vtx n y) : EReal) + ↑(price i y) = pinCost n p b i j ω ∧
      (stripTime 0 n ω (vtx 0 (i + 1)) (vtx n y) : EReal) + ↑(price (i + 1) y) ≤
        pinCost n p b (i + 1) j ω + 1}
    let B₂ : Set (Config 1) := {ω | ∃ y : ℤ, (L n : ℝ) < |(y : ℝ) - j| ∧
      (stripTime 0 n ω (vtx 0 i) (vtx n y) : EReal) + ↑(price i y) = pinCost n p b i j ω}
    let B₃ : Set (Config 1) := {ω | ∃ y : ℤ, |(y : ℝ) - j| ≤ L n ∧ ENNReal.ofReal (A * L n) <
        stripTime 0 n ω (vtx n j) (vtx n y)}
    let B₄ : Set (Config 1) := {ω | H / 8 < |X ω|}
    refine obst_mass P (obst_pin_measurable n p b i j measurableSet_Icc)
      (B := (B₁ ∪ B₂) ∪ (B₃ ∪ B₄)) ?_ ?_
    · intro ω hω
      exact obstruction_of_contactBound_of_inputs_core_part1 μ κ hκ Nsame C hC Ntwo A hA d hd₀
        Npin N n hn t w hp hn₂ hpoly hnlog hQ hQpos i j ω hω
    · refine (measure_union_le _ _).trans ((add_le_add (measure_union_le _ _) (measure_union_le _
    _)).trans ?_)
      refine (add_le_add (add_le_add hno hfar) (add_le_add (hconn j) hmark)).trans_eq ?_
      exact obst_four_failure_masses
  have hnarrow := hsmall n hNP l a₀ p b H hl hln ha₀ hp
    (fun y hy => hnear y (hy.trans (by linarith only [hll']))) hmin hmax hprob
  apply (div_le_iff₀ (zero_lt_one.trans_le hm)).2
  have hsmall' := (div_le_iff₀ (zero_lt_one.trans_le hm)).1 hnarrow
  have hcc : c * (9 * K ^ 2) ≤ cp := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hK₂ : 0 < K ^ 2 := by positivity
  apply (mul_le_mul_iff_right₀ hK₂).mp
  change _ ≤ (K * Q) ^ 2 * (planarMovement movementParameter n : ℝ) at hsmall'
  rw [mul_pow] at hsmall'
  calc
    K ^ 2 * (c * w) = (c * (9 * K ^ 2)) * l := by dsimp [l]; ring
    _ ≤ cp * l := mul_le_mul_of_nonneg_right hcc (by dsimp [l]; positivity)
    _ ≤ K ^ 2 * Q ^ 2 * (planarMovement movementParameter n : ℝ) := hsmall'
    _ = _ := mul_assoc _ _ _

/-- The obstruction for both schedules (pl:1661–1679), conditional on the pinned small-ball
estimate, common endpoints with confinement, and the two-chord first moment bound. -/
theorem obstruction_of_contactBound_of_inputs
    (h_pin_small_of_contactBound :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (c₀ C₀ κ : ℝ) (_hc₀ : 0 < c₀) (_hC₀ : 0 < C₀) (_hκ : 0 < κ),
        ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ (a : ℝ) (movementParameter : Option ℕ),
        (match movementParameter with | none => 0 < a | some m => a = 200 ∧ m₀ ≤ m) →
        ContactBound P μ a →
        ∃ c : ℝ, 0 < c ∧ ∃ H₀ ε : ℝ, 0 < H₀ ∧ 0 < ε ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        ∀ (l : ℝ) (a₀ : ℤ) (p b₀ H : ℝ),
          (n : ℝ) ^ c₀ ≤ l → l ≤ C₀ * n → |(a₀ : ℝ)| ≤ C₀ * n →
          |p| ≤ μ.val (pt2 0 1) - 2 * κ →
          (∀ y : ℝ, |y - a₀| ≤ 3 * l →
            |deriv (slopeCost μ) (y / n) - p| ≤ (Real.log n ^ 40)⁻¹) →
          H₀ ≤ H → H ≤ ε * l →
          (∀ i a : ℤ, |(i : ℝ)| ≤ l → |(a : ℝ) - a₀| ≤ l →
            (19 / 20 : ℝ≥0∞) ≤ P {ω | pinCost n p b₀ i a ω ∈
              Set.Icc (((-(H / 4)) : ℝ) : EReal) ((H / 4 : ℝ) : EReal)}) →
          c * l / (planarMovement movementParameter n : ℝ) ≤ H ^ 2)
    (h_common_endpoint_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (c₀ C₀ κ : ℝ) (_hc₀ : 0 < c₀) (_hC₀ : 0 < C₀) (_hκ : 0 < κ),
        ∀ θ : ℝ, 0 < θ → ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
        ∀ (l : ℝ) (a₀ : ℤ) (p b₀ : ℝ),
          (n : ℝ) ^ c₀ ≤ l → l ≤ C₀ * n → |(a₀ : ℝ)| ≤ C₀ * n →
          |p| ≤ μ.val (pt2 0 1) - 2 * κ →
          (∀ y : ℝ, |y - a₀| ≤ 3 * l →
            |deriv (slopeCost μ) (y / n) - p| ≤ (Real.log n ^ 40)⁻¹) →
          ∀ i j a : ℤ, -l ≤ i → i < j → j ≤ l → |(a : ℝ) - a₀| ≤ l →
            let price : ℤ → ℤ → ℝ := fun k y =>
              -(p * ((y : ℝ) - k)) + (Real.log n ^ 3)⁻¹ * |(y : ℝ) - a| - b₀
            P {ω | ¬ ∃ y : ℤ,
                (stripTime 0 n ω (vtx 0 i) (vtx n y) : EReal) + ↑(price i y) =
                  pinCost n p b₀ i a ω ∧
                (stripTime 0 n ω (vtx 0 j) (vtx n y) : EReal) + ↑(price j y) ≤
                  pinCost n p b₀ j a ω + 1} ≤ ENNReal.ofReal θ ∧
            P {ω | ∃ y : ℤ, (⌈Real.log n ^ 16⌉₊ : ℝ) < |(y : ℝ) - a| ∧
                (stripTime 0 n ω (vtx 0 i) (vtx n y) : EReal) + ↑(price i y) =
                  pinCost n p b₀ i a ω} ≤ ENNReal.ofReal θ)
    (h_integral_abs_stripTime_sub_tangent_le :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (c₀ C₀ κ T : ℝ) (_hc₀ : 0 < c₀) (_hC₀ : 0 < C₀) (_hκ : 0 < κ) (_hT : 0 < T),
        ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ t w : ℝ,
        |t| ≤ T → (n : ℝ) ^ c₀ ≤ w → w ≤ C₀ * n →
        |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - 2 * κ →
        |deriv (slopeCost μ) (t - w / (2 * n)) - deriv (slopeCost μ) t| ≤ (Real.log n ^ 40)⁻¹ →
        |deriv (slopeCost μ) (t + w / (2 * n)) - deriv (slopeCost μ) t| ≤ (Real.log n ^ 40)⁻¹ →
        ∀ i a : ℤ, |(i : ℝ)| ≤ w / 8 → |(a : ℝ) - n * t| ≤ w / 8 →
          let X := fun ω : Config 1 => (stripTime 0 n ω (vtx 0 i) (vtx n a)).toReal -
            (n * slopeCost μ t + deriv (slopeCost μ) t * ((a : ℝ) - i - n * t))
          Integrable X P ∧ (∫ ω, |X ω| ∂P) ≤ C * powErrorScale μ n t w)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (c₀ C₀ κ T : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hκ : 0 < κ) (hT : 0 < T) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ (a : ℝ) (movementParameter : Option ℕ),
      (match movementParameter with | none => 0 < a | some m => a = 200 ∧ m₀ ≤ m) →
      ContactBound P μ a →
      ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ t w : ℝ,
        |t| ≤ T → (n : ℝ) ^ c₀ ≤ w → w ≤ C₀ * n →
        |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - 2 * κ →
        |deriv (slopeCost μ) (t - w / (2 * n)) - deriv (slopeCost μ) t| ≤ (Real.log n ^ 40)⁻¹ →
        |deriv (slopeCost μ) (t + w / (2 * n)) - deriv (slopeCost μ) t| ≤ (Real.log n ^ 40)⁻¹ →
        c * w / (planarMovement movementParameter n : ℝ) ≤ powErrorScale μ n t w ^ 2 :=
  obstruction_of_contactBound_of_inputs_core h_pin_small_of_contactBound
    h_common_endpoint_of_useful h_integral_abs_stripTime_sub_tangent_le F hU P hP μ hμ c₀ C₀ κ T
    hc₀ hC₀ hκ hT

end FPPCurvature
