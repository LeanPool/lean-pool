/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.IntCaps.Chain
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates.Frame
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPFluctuations.Lattice.ScCell.Estimate
public import LeanPool.FPPFluctuations.Lattice.ScPair.Defs
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.PairTail
import LeanPool.FPPFluctuations.Lattice.IntCaps.Edge
import LeanPool.FPPFluctuations.Lattice.ScScale.Decay
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Free connections to caps on a bounded slope chart

The rounded links use displacement slopes bounded by `2 * T` (pl:1876–1886).
-/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators
open CurvatureVariance FPPLattice

open CurvatureVariance.Infra.FPP

private theorem intCaps_pair_weight_le {Q w t s k n y : ℝ} (hQ : 0 < Q) (hw : 0 < w)
    (hsn : 0 ≤ s / n) (hwQ : w ≤ Q ^ 2) (hr : |k - t * s - w * y| ≤ 3) :
    Q * (intTimeFactor (s / n) + Real.sqrt (|(k - t * s) / Q ^ 2|)) ≤
      2 * (scPairWeight (1 / 10) (s / n) y * Q + max 1 ((s / n) ^ ((1 - (1 / 10 : ℝ)) / 4))) := by
  rw [abs_div, abs_of_nonneg (sq_nonneg Q), Real.sqrt_div (abs_nonneg _), Real.sqrt_sq hQ.le]
  have ht : intTimeFactor (s / n) ≤ scTimeFactor (1 / 10) (s / n) := by
    unfold intTimeFactor scTimeFactor
    split_ifs with h
    · exact le_rfl
    · rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (by norm_num)
  have he : |k - t * s| ≤ 3 + Q ^ 2 * |y| := calc
    _ ≤ |k - t * s - w * y| + |w * y| := by
      simpa only [sub_add_cancel] using abs_add_le (k - t * s - w * y) (w * y)
    _ ≤ _ := by
      rw [abs_mul, abs_of_pos hw]
      exact add_le_add hr (mul_le_mul_of_nonneg_right hwQ (abs_nonneg _))
  have hsqrt : Real.sqrt |k - t * s| ≤ Q * Real.sqrt |y| + 2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, he.trans ?_⟩
    have hcross := mul_nonneg hQ.le (Real.sqrt_nonneg |y|)
    nlinarith only [Real.sq_sqrt (abs_nonneg y), hcross]
  have hmax : 1 ≤ max 1 ((s / n) ^ ((1 - (1 / 10 : ℝ)) / 4)) := le_max_left _ _
  have hprod := mul_le_mul_of_nonneg_right hmax (Real.sqrt_nonneg |y|)
  have hnonneg : 0 ≤ scTimeFactor (1 / 10) (s / n) := by
    unfold scTimeFactor
    split <;> exact Real.rpow_nonneg hsn _
  rw [mul_add, mul_div_cancel₀ _ hQ.ne', scPairWeight]
  calc
    _ ≤ Q * scTimeFactor (1 / 10) (s / n) + (Q * Real.sqrt |y| + 2) :=
      add_le_add (mul_le_mul_of_nonneg_left ht hQ.le) hsqrt
    _ ≤ Q * scTimeFactor (1 / 10) (s / n) +
        (Q * (max 1 ((s / n) ^ ((1 - (1 / 10 : ℝ)) / 4)) * Real.sqrt |y|) +
          2 * max 1 ((s / n) ^ ((1 - (1 / 10 : ℝ)) / 4))) := by
      have htwo := mul_le_mul_of_nonneg_left hmax (by norm_num : (0 : ℝ) ≤ 2)
      rw [mul_one] at htwo
      exact add_le_add le_rfl (add_le_add
        (mul_le_mul_of_nonneg_left (by simpa only [one_mul] using hprod) hQ.le) htwo)
    _ ≤ _ := by
      have h := mul_nonneg hQ.le (add_nonneg hnonneg
        (mul_nonneg (zero_le_one.trans hmax) (Real.sqrt_nonneg |y|)))
      linarith only [h]

/-- A rounded cap link on `|t| ≤ T` uses the pair tail on displacement slopes at most `2 * T`. -/
theorem intCaps_link_tail_of_abs_le
    {P : Measure (Config 1)} (μ : PtNorm 1)
    {n : ℕ} {t w Q D L a θ T : ℝ} (hT : 1 ≤ T) (ht : |t| ≤ T) (hw : 0 < w)
    (hwn : w ≤ n) (hwQ : w ≤ Q ^ 2) (hQ : 0 < Q) (hD : 0 < D)
    (ha : 0 < a) (hθ : θ ≤ 1 / 8)
    (htail : ∀ i j : ℤ, ∀ m : ℕ, 1 ≤ m → ∀ k : ℤ, |(k : ℝ) / m| ≤ 2 * T →
      ∀ u : ℝ, 1 ≤ u →
      P {ω | D * Q * u ^ 2 * (intTimeFactor ((m : ℝ) / n) +
          Real.sqrt (|(k - t * m) / Q ^ 2|)) <
        |(passageTime ω (vtx i j) (vtx (i + m) (j + k)) : ℝ) -
          m * slopeCost μ ((k : ℝ) / m)|} ≤ ENNReal.ofReal (Real.exp (-u)))
    (hthreshold : ∀ j : ℕ, ∀ s k y u : ℝ, 1 ≤ u → 32 ≤ (n : ℝ) * scCellScale a j →
      (n : ℝ) * scCellScale a j / 4 ≤ s → s ≤ 2 * n * scCellScale a j →
      |y| ≤ θ * scCellScale a j → |k - t * s - w * y| ≤ 3 →
      (2 * D) * scCellTail 1 u *
          (scPairWeight (1 / 10) (s / n) y * Q + max 1 ((s / n) ^ ((1 - (1 / 10 : ℝ)) / 4))) +
        (s * slopeCost μ (k / s) -
          (s * slopeCost μ t + symmSecant μ t (w / n) * (k - t * s))) ≤
        2 * θ * scCellScale a j * Q + L * (scCellScale a j) ^ (1 / 10 : ℝ) * Q * scCellTail 1 u)
    (o : Vertex 1) (back : Bool) (j : ℕ) (p z : Vertex 1) (y u : ℝ) (hu : 1 ≤ u)
    (hj : 32 ≤ (n : ℝ) * scCellScale a j)
    (hgeom : intCapsEdgeFits n t w θ (scCellScale a j) (z - p) y) :
    P {ω | 2 * θ * scCellScale a j * Q +
        L * (scCellScale a j) ^ (1 / 10 : ℝ) * Q * scCellTail 1 u <
      intCapsCost μ t (symmSecant μ t (w / n)) o back ω p z} ≤ ENNReal.ofReal (Real.exp (-u)) := by
  obtain ⟨hs, hs', hy, hr, _⟩ := hgeom
  let d := z - p
  let s := d.1.toNat
  let k := d.2 0
  let l := if back then intCapsPlace o back z else intCapsPlace o back p
  have hdpos : 8 ≤ (d.1 : ℝ) := by linarith only [hs, hj]
  have hdpos' : 8 ≤ d.1 := by exact_mod_cast hdpos
  have his : (s : ℤ) = d.1 := Int.toNat_of_nonneg (by omega)
  have hsr : (s : ℝ) = d.1 := by exact_mod_cast his
  have hsNat : 1 ≤ s := by omega
  have hs₀ : 0 < (s : ℝ) := by positivity
  have hd : vtx s k = d := by rw [his, scCell_vtx_self]
  have hr' : |(k : ℝ) - t * s - w * y| ≤ 3 := by rw [hsr]; exact hr
  have hδ := (scCellScale_pos ha j).le
  have hwy : w * |y| ≤ (s : ℝ) / 2 := by
    have h := mul_le_mul_of_nonneg_left (hy.trans (mul_le_mul_of_nonneg_right hθ hδ)) hw.le
    have hw' := mul_le_mul_of_nonneg_right hwn (show 0 ≤ 1 / 8 * scCellScale a j by positivity)
    rw [← hsr] at hs
    linarith only [h, hw', hs]
  have hk : |(k : ℝ) / s| ≤ 2 * T := by
    rw [abs_div, abs_of_pos hs₀, div_le_iff₀ hs₀]
    have h := abs_add_le ((k : ℝ) - t * s - w * y) (t * s + w * y)
    rw [show (k : ℝ) - t * s - w * y + (t * s + w * y) = k by ring] at h
    have h' := abs_add_le (t * (s : ℝ)) (w * y)
    rw [abs_mul, abs_mul, abs_of_pos hs₀, abs_of_pos hw] at h'
    have h8 : 8 ≤ (s : ℝ) := hsr.symm ▸ hdpos
    have hTs := mul_le_mul_of_nonneg_right hT hs₀.le
    linarith only [h, h', hr', hwy, h8, hTs, mul_le_mul_of_nonneg_right ht hs₀.le]
  have hpass (ω : Config 1) : passageTime ω (intCapsPlace o back p) (intCapsPlace o back z) =
      passageTime ω (vtx l.1 (l.2 0)) (vtx (l.1 + s) (l.2 0 + k)) := by
    rw [scCell_vtx_self]
    have htarget : vtx (l.1 + s) (l.2 0 + k) = l + vtx s k := by
      apply Prod.ext
      · rfl
      · funext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        rfl
    rw [htarget, hd]
    exact intCaps_passage_eq o back ω p z
  have hlin : scLinear μ t (symmSecant μ t (w / n)) (z - p) =
      (s : ℝ) * slopeCost μ t + symmSecant μ t (w / n) * ((k : ℝ) - t * s) := by
    unfold scLinear
    rw [hsr]
  have hwt := intCaps_pair_weight_le hQ hw (by positivity : 0 ≤ (s : ℝ) / n) hwQ hr'
  have hscaled := mul_le_mul_of_nonneg_left hwt (show 0 ≤ D * u ^ 2 by positivity)
  have htail' : scCellTail 1 u = u ^ 2 := by
    rw [scCellTail, div_one, max_eq_right (by nlinarith only [hu, sq_nonneg (u - 1)])]
  have hbound := hthreshold j s k y u hu hj (hsr.symm ▸ hs) (hsr.symm ▸ hs') hy hr'
  rw [htail'] at hbound
  refine (measure_mono fun ω hω => ?_).trans (htail l.1 (l.2 0) s hsNat k hk u hu)
  change _ < intCapsCost μ t (symmSecant μ t (w / n)) o back ω p z at hω
  rw [intCapsCost, hpass, hlin, htail'] at hω
  have habs := le_abs_self ((passageTime ω (vtx l.1 (l.2 0))
    (vtx (l.1 + s) (l.2 0 + k)) : ℝ) - (s : ℝ) * slopeCost μ ((k : ℝ) / s))
  change D * Q * u ^ 2 * _ < _
  linarith only [hω, habs, hbound, hscaled, show
    D * Q * u ^ 2 * (intTimeFactor ((s : ℝ) / n) + Real.sqrt (|(k - t * s) / Q ^ 2|)) =
      (D * u ^ 2) * (Q * (intTimeFactor ((s : ℝ) / n) + Real.sqrt (|(k - t * s) / Q ^ 2|))) by ring,
    show (D * u ^ 2) * (2 * (scPairWeight (1 / 10) ((s : ℝ) / n) y * Q +
      max 1 (((s : ℝ) / n) ^ ((1 - (1 / 10 : ℝ)) / 4)))) =
        (2 * D) * u ^ 2 * (scPairWeight (1 / 10) ((s : ℝ) / n) y * Q +
          max 1 (((s : ℝ) / n) ^ ((1 - (1 / 10 : ℝ)) / 4))) by ring]

/-- The free cap estimate on `|t| ≤ T ≤ 2`, given the central tail and strict convexity. -/
theorem measure_free_connect_of_abs_le_of_inputs
    (h_measure_abs_passageTime_sub_gt_le_envelopeB :
      ∀ (F : Measure ℝ≥0)
            [_instF : IsProbabilityMeasure F] (_hF : UsefulLaw F) (P : Measure (Config 1)) [_instP
              : IsProbabilityMeasure P]
            (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
            (_hρ' : ρ < 1 / 2) (K : ℝ),
        ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ K * n → ∀ x : ℝ, 1 ≤ x →
              P {ω | C * x ^ 2 * envelopeB μ ρ 1 n ((y : ℝ) / n) <
                  |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
                ENNReal.ofReal (Real.exp (-x)))
    (h_strictConvex_timeConstant_of_useful :
      ∀ (F : Measure ℝ≥0) [_instF : IsProbabilityMeasure F]
            (_hU : UsefulLaw F) (P : Measure (Config 1)) [_instP : IsProbabilityMeasure P]
            (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (T : ℝ) (hT : 1 ≤ T) (hT₂ : T ≤ 2)
    (K : ℝ) (hK : 1 ≤ K) :
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ ≤ 1 / 32 ∧
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ T →
        ∀ n : ℕ, n₀ ≤ n → ∀ q w : ℝ, ∀ hq : 0 < q,
        0 < w → scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t →
        envelopeB μ (1 / 10) 1 n t ≤ K * q →
        (n : ℝ) * secondDiff μ t (w / n) = q →
        ∀ x : Vertex 1, ∀ v : ℝ, 1 ≤ v →
          P {ω | ∃ d : Vertex 1, |(d.1 : ℝ) - a * n| ≤ θ * a * n ∧
            |(d.2 0 : ℝ) - t * d.1| ≤ θ * a * w ∧
            (C * a ^ (1 / 10 : ℝ) * v ^ 2 <
                intFreeCost μ t (symmSecant μ t (w / n)) q hq ω x (x + d) ∨
              C * a ^ (1 / 10 : ℝ) * v ^ 2 <
                intFreeCost μ t (symmSecant μ t (w / n)) q hq ω (x - d) x)} ≤
            ENNReal.ofReal (C * Real.exp (-v)) := by
  have hK₀ := zero_lt_one.trans_le hK
  have hρ : (0 : ℝ) < 1 / 10 := by norm_num
  have hρ' : (1 / 10 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨D, hD, hpair⟩ := measure_pair_tail_of_abs_le_of_inputs
    h_measure_abs_passageTime_sub_gt_le_envelopeB F hF P hP μ hμ T hT K hK
  obtain ⟨c, _, hc, _, hQlow⟩ := envelopeB_bounds μ hρ hρ'.le
  obtain ⟨L, hL, hthreshold⟩ := scCell_edge_threshold μ hρ hρ' (div_pos hc hK₀)
    (show 0 < 2 * D by positivity)
  obtain ⟨C, hC, hsum⟩ := scCell_sum_thresholds hρ hL
  have hC₀ := zero_lt_one.trans_le hC
  have hS := h_strictConvex_timeConstant_of_useful F hF P hP μ hμ
  obtain ⟨s₀, _, hwidth⟩ := envelopeB_le_mul_sqrt μ hS hρ hρ' (inv_pos.mpr hK₀)
  let θ : ℝ := 1 / 32
  have hθ : 0 < θ := by norm_num [θ]
  have hθ' : θ ≤ 1 / 8 := by norm_num [θ]
  refine ⟨2 * C, θ, by positivity, hθ, le_rfl, ?_⟩
  intro a ha ha₁
  obtain ⟨N, hN⟩ := exists_nat_ge (max s₀ (32 / a))
  refine ⟨max 1 N, le_max_left .., ?_⟩
  intro t ht n hn q w hq hw hR hqu hql heq x v hv
  let b := symmSecant μ t (w / n)
  have hn₁ : 1 ≤ n := (le_max_left ..).trans hn
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn₁
  have hn₀ := zero_lt_one.trans_le hnR
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast (le_max_right 1 N).trans hn
  have hphys : 32 ≤ (n : ℝ) * a := by
    have hh := (div_le_iff₀ ha).1 ((le_max_right s₀ (32 / a)).trans (hN.trans hNn))
    linarith only [hh]
  have ht₄ := ht.trans (hT₂.trans (by norm_num : (2 : ℝ) ≤ 4))
  have hB := (hwidth n ((le_max_left s₀ (32 / a)).trans (hN.trans hNn)) t ht₄).2
  have hq' : q ≤ Real.sqrt n := calc
    _ ≤ K * envelopeB μ (1 / 10) 1 n t := hqu
    _ ≤ K * (K⁻¹ * Real.sqrt n) := mul_le_mul_of_nonneg_left hB hK₀.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hK₀.ne', one_mul]
  have hwq := (int_width_bounds μ hn₀ hw t hR heq).2.1.trans
    (int_width_bounds μ hn₀ hw t hR heq).2.2
  have hwn : w ≤ (n : ℝ) := hwq.trans ((pow_le_pow_left₀ hq.le hq' 2).trans_eq
    (Real.sq_sqrt hn₀.le))
  have hlow : c / K * (1 * 1) ^ 2 * (n : ℝ) ^ (1 / 10 : ℝ) ≤ q := by
    have hh := ((hQlow t ht₄ 1 n le_rfl hnR).1).trans hql
    rw [mul_comm K q] at hh
    have hh' := (div_le_iff₀ hK₀).2 hh
    simpa only [one_mul, one_pow, div_mul_eq_mul_div, mul_one] using hh'
  have hb : |b| + q / w ≤ μ.val (pt2 0 1) :=
    intCaps_abs_secant_add_le μ hn₀ hw heq
  let threshold := 2 * C * a ^ (1 / 10 : ℝ) * v ^ 2
  have hcore (back : Bool) :
      P {ω | ∃ d : Vertex 1, |scCoordR n d - a| ≤ θ * a ∧ |scCoordY t w d| ≤ θ * a ∧
        threshold * q < intCapsCost μ t b x back ω 0 d} ≤ ENNReal.ofReal (Real.exp (-v)) := by
    let H (j : ℕ) := 2 * θ * scCellScale a j * q +
      L * (scCellScale a j) ^ (1 / 10 : ℝ) * q * scCellTail 1 (v + scCellTrialRate * (j + 1))
    have hbudget (J : ℕ) : (∑ j ∈ Finset.range (J + 1), H j) ≤ threshold * q := by
      refine (hsum ha hθ.le hq le_rfl hv J).trans ?_
      have hv₂ : 1 ≤ v ^ 2 := one_le_pow₀ hv
      have htail' : scCellTail 1 v = v ^ 2 := by
        rw [scCellTail, div_one, max_eq_right (by nlinarith only [hv, sq_nonneg (v - 1)])]
      have hap : a ≤ a ^ (1 / 10 : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ha ha₁
          (by norm_num : (1 / 10 : ℝ) ≤ 1)
      have hax : θ * a ≤ a ^ (1 / 10 : ℝ) * v ^ 2 := calc
        _ ≤ a := mul_le_of_le_one_left ha.le (by norm_num [θ])
        _ ≤ _ := hap.trans (le_mul_of_one_le_right (by positivity) hv₂)
      rw [htail']
      apply mul_le_mul_of_nonneg_right _ hq.le
      dsimp only [threshold]
      linarith only [mul_le_mul_of_nonneg_left hax hC₀.le]
    refine intCaps_connector_cover x back hn₀ hw hwn (ht.trans hT₂) ha hθ.le hθ' hphys
      H hbudget ?_
    intro j p z y hj hgeom
    have hlink := hpair t ht n hn₁ q (q ^ 2) hq (by positivity) hql le_rfl
    refine intCaps_link_tail_of_abs_le μ hT ht hw hwn hwq hq hD ha hθ' hlink ?_ x back j p z y
      (v + scCellTrialRate * (j + 1)) (scCell_trial_parameter_ge hv j) hj hgeom
    intro k s z' y' u hu hk hs hs' hy hr
    have hh := hthreshold hn₀ hw hlow le_rfl le_rfl hu heq (Or.inl rfl) hb
      (scCellScale_pos ha k) ((scCellScale_le ha.le k).trans ha₁) hk hθ' hs hs' hy hr
    simpa only [one_mul] using hh
  let E (back : Bool) := {ω | ∃ d : Vertex 1, |scCoordR n d - a| ≤ θ * a ∧
    |scCoordY t w d| ≤ θ * a ∧ threshold * q < intCapsCost μ t b x back ω 0 d}
  refine (measure_mono (t := E false ∪ E true) ?_).trans
    ((measure_union_le _ _).trans ((add_le_add (hcore false) (hcore true)).trans ?_))
  · rintro ω ⟨d, hdx, hdy, hbad⟩
    have hX : |scCoordR n d - a| ≤ θ * a := by
      rw [scCoordR, div_sub' hn₀.ne', abs_div, abs_of_pos hn₀, div_le_iff₀ hn₀, mul_comm (n : ℝ) a]
      exact hdx
    have hY : |scCoordY t w d| ≤ θ * a := by
      rw [scCoordY, abs_div, abs_of_pos hw, div_le_iff₀ hw]
      exact hdy
    rcases hbad with hf | hr
    · left
      refine ⟨d, hX, hY, ?_⟩
      simpa only [intFreeCost, lt_div_iff₀ hq, intCapsCost, intCaps_place_zero, intCapsPlace,
        Bool.false_eq_true, ite_false, add_zero, add_sub_cancel_left, sub_zero, threshold] using hf
    · right
      refine ⟨d, hX, hY, ?_⟩
      simpa only [intFreeCost, lt_div_iff₀ hq, intCapsCost, intCaps_place_zero, intCapsPlace,
        ite_true, sub_sub_cancel, sub_zero, passageTime_symm ω x (x - d), threshold] using hr
  · rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _), ← two_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith only [hC])
      (Real.exp_nonneg _))

end FPPCurvature
