/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.ApCells.Defs
import LeanPool.FPPFluctuations.Lattice.ApLarge.Lower
import LeanPool.FPPFluctuations.Lattice.ApLarge.Upper
import LeanPool.FPPFluctuations.Lattice.ApCells.Extend
import LeanPool.FPPFluctuations.Lattice.ApCells.Size
import LeanPool.FPPFluctuations.Lattice.ApRecord.Admissible
import LeanPool.FPPFluctuations.Lattice.ApRecord.Passage
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.RegFlat.Support
import LeanPool.FPPFluctuations.Lattice.SumTail
import LeanPool.FPPFluctuations.Lattice.ThmD
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! Large aperture deviations and boundedness of the record tail parameter
(aperture.tex, lines 427–477). -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

private theorem apLarge_lower_choose_cap (C : ℝ) (hC : 0 < C) :
    ∃ M : ℕ, 1 ≤ M ∧ 30 + 21 * C * (3 * (M : ℝ) + 6) ^ ((4 : ℝ) / 5) ≤ (M : ℝ) / 10 := by
  let L : ℝ := 21 * C * 9 ^ ((4 : ℝ) / 5)
  have hlim : Tendsto (fun M : ℕ => L * (M : ℝ) ^ (-(1 : ℝ) / 5)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply, neg_div] using
      ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1 : ℝ) / 5)).comp
        tendsto_natCast_atTop_atTop).const_mul L
  obtain ⟨M, hM, hpow⟩ := ((eventually_ge_atTop (600 : ℕ)).and
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20)))).exists
  have hMr : 600 ≤ (M : ℝ) := by exact_mod_cast hM
  have hMp : 0 < (M : ℝ) := by linarith only [hMr]
  have hMpow : (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 5) = (M : ℝ) ^ ((4 : ℝ) / 5) := by
    conv_lhs => lhs; rw [← Real.rpow_one (M : ℝ)]
    rw [← Real.rpow_add hMp]
    norm_num
  have hle : (3 * (M : ℝ) + 6) ^ ((4 : ℝ) / 5) ≤ 9 ^ ((4 : ℝ) / 5) * (M : ℝ) ^ ((4 : ℝ) / 5) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 9) hMp.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith only [hMr]) (by norm_num)
  have hpow' : 21 * C * (3 * (M : ℝ) + 6) ^ ((4 : ℝ) / 5) ≤ (M : ℝ) / 20 := calc
    _ ≤ 21 * C * (9 ^ ((4 : ℝ) / 5) * (M : ℝ) ^ ((4 : ℝ) / 5)) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (M : ℝ) * (L * (M : ℝ) ^ (-(1 : ℝ) / 5)) := by rw [← hMpow]; dsimp [L]; ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left (le_of_lt hpow) hMp.le]
  exact ⟨M, by omega, by linarith only [hpow', hMr]⟩

private theorem apLarge_slopeCost_pos (μ : PtNorm 1) (t : ℝ) : 0 < slopeCost μ t := by
  apply lt_of_le_of_ne (apply_nonneg μ.val _)
  intro h
  have hz := congrArg (fun p : Pt 1 => (WithLp.ofLp p).1) (μ.property _ h.symm)
  exact one_ne_zero hz

private theorem apLarge_secant_abs_le (c : ApertureChart) (μ : PtNorm 1) :
    |c.secant μ| ≤ μ.val (pt2 0 1) := by
  have hw : 0 < c.widthSlope μ := by
    have h := c.width_pos μ
    unfold ApertureChart.width at h
    exact pos_of_mul_pos_right h c.length_pos.le
  unfold ApertureChart.secant symmSecant
  have hp : 0 < 2 * c.widthSlope μ := by positivity
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have h := abs_slopeCost_sub_le μ (c.slope + c.widthSlope μ) (c.slope - c.widthSlope μ)
  rwa [show c.slope + c.widthSlope μ - (c.slope - c.widthSlope μ) = 2 * c.widthSlope μ by ring,
    abs_of_pos hp] at h

private theorem apLarge_drift_eventually {μ : PtNorm 1} {c : ℕ → ApertureChart}
    {t : ℝ} (ht : Tendsto (fun j => (c j).slope) atTop (𝓝 t))
    (hQ : Tendsto (fun j => (c j).Q / (c j).length) atTop (𝓝 0))
    (hw : Tendsto (fun j => (c j).widthSlope μ) atTop (𝓝 0)) {T : ℝ} (hT : 0 ≤ T) :
    ∀ᶠ j in atTop, ∀ b, |b - (c j).secant μ| * (c j).width μ ≤ (c j).Q →
      2000 * T * (|b * (c j).width μ / (c j).Q| + 1) ≤
        (c j).length * slopeCost μ (c j).slope / (c j).Q := by
  let L := μ.val (pt2 0 1)
  have hcont : Continuous (slopeCost μ) := by
    apply (LipschitzWith.of_dist_le' (K := L) _).continuous
    intro x y
    simpa only [Real.dist_eq] using abs_slopeCost_sub_le μ x y
  have hg := apLarge_slopeCost_pos μ t
  have hgl := hcont.continuousAt.tendsto.comp ht
  have hlim : Tendsto (fun j => 2000 * T * (L * (c j).widthSlope μ + 2 * ((c j).Q / (c j).length)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using ((hw.const_mul L).add (hQ.const_mul 2)).const_mul (2000 *
      T)
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hg)),
    hgl.eventually (lt_mem_nhds (show slopeCost μ t / 2 < slopeCost μ t by linarith only [hg]))]
    with j hupper hlower b hb
  let a := c j
  have hp := a.length_pos
  have hq := a.Q_pos
  have hβ : |b| * a.width μ ≤ L * a.width μ + a.Q := by
    have hnorm := abs_add_le (b - a.secant μ) (a.secant μ)
    rw [sub_add_cancel] at hnorm
    have hh := mul_le_mul_of_nonneg_right hnorm (a.width_pos μ).le
    rw [add_mul] at hh
    linarith only [hh, hb, mul_le_mul_of_nonneg_right (apLarge_secant_abs_le a μ) (a.width_pos
      μ).le]
  have hβ' : (|b * a.width μ / a.Q| + 1) * (a.Q / a.length) ≤
      L * a.widthSlope μ + 2 * (a.Q / a.length) := by
    rw [abs_div, abs_of_pos hq, abs_mul, abs_of_pos (a.width_pos μ)]
    rw [show (|b| * a.width μ / a.Q + 1) * (a.Q / a.length) =
      (|b| * a.width μ + a.Q) / a.length by field_simp [hq.ne', hp.ne']]
    apply (div_le_iff₀ hp).mpr
    have hhe : (L * a.widthSlope μ + 2 * (a.Q / a.length)) * a.length =
        L * a.width μ + 2 * a.Q := by
      unfold ApertureChart.width
      field_simp [hp.ne']
    rw [hhe]
    linarith only [hβ]
  have hscale := mul_le_mul_of_nonneg_left hβ' (show 0 ≤ 2000 * T by positivity)
  have hle : 2000 * T * ((|b * a.width μ / a.Q| + 1) * (a.Q / a.length)) ≤
      slopeCost μ a.slope := hscale.trans (le_of_lt (hupper.trans hlower))
  change 2000 * T * (|b * a.width μ / a.Q| + 1) ≤ a.length * slopeCost μ a.slope / a.Q
  apply (le_of_mul_le_mul_right ?_ (div_pos hq hp))
  convert hle using 1 <;> field_simp [hq.ne', hp.ne']

/-- Lower part of the contradiction with edge-disjoint first-hit pieces. -/
theorem apertureRecord_lower_ratio_tendsto_zero (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ))
    (S : ApertureRecordSeq P μ t₀) (hx : Tendsto S.x atTop atTop)
    (d : ℝ) (hd : 0 < d) :
    Tendsto (fun j => (P {ω | d * S.Q j <
        (S.n j : ℝ) * slopeCost μ ((S.y j : ℝ) / S.n j) -
          (passageTime ω 0 (vtx (S.n j) (S.y j)) : ℝ)}).toReal / Real.exp (-S.x j))
      atTop (𝓝 0) := by
  have hQ := apertureRecordQ_pos F hexp hzero P hP μ hμ t₀ S
  let c := S.chart hQ
  obtain ⟨_, _, hsizes⟩ := apertureRecord_sizes_of_bounds F hexp hzero P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  obtain ⟨_, hQn, hslope, _, hwidth, hu, _⟩ := hsizes S hQ
  obtain ⟨C, θ₀, hC, hθ₀, hext⟩ := exists_measure_aperture_extend_le F hexp hzero P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  obtain ⟨M, hM, hbig⟩ := apLarge_lower_choose_cap C hC
  let A := apertureLowerTailFactor C
  have hA := apertureLowerTailFactor_pos hC
  let D := d / (2 * A)
  have hD : 0 < D := by dsimp [D]; positivity
  have hMr : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  obtain ⟨ρ, hρ, hsum⟩ := exists_measure_sum_ge_le_of_tail M D 1 hMr hD one_pos le_rfl
  have hdiv : Tendsto (fun k : ℕ => ρ * (k : ℝ) ^ ((1 : ℝ) / 21)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : 0 < (1 : ℝ) / 21)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hρ
  obtain ⟨k, hk, hrate⟩ := ((eventually_ge_atTop (4 : ℕ)).and
    (hdiv.eventually_ge_atTop 2)).exists
  let rate := ρ * (k : ℝ) ^ ((1 : ℝ) / 21)
  obtain ⟨K, hK, hsumk⟩ := hsum k (max 1 C) (by omega) (le_max_left _ _)
  let cap := M * k
  let T := 3 * (M : ℝ) + 6
  let h := 1 / (k : ℝ)
  let θ := min θ₀ (min (1 / 5) (min (1 / C) (5 * d / ((M : ℝ) * C))))
  let s := θ * (h / 20)
  let ε := d / (4 * A * (cap : ℝ))
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hcap : 0 < (cap : ℝ) := by dsimp [cap]; positivity
  have hh : 0 < h := by dsimp [h]; positivity
  have hh₁ : h ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ₁ : θ ≤ 1 / 5 := (min_le_right _ _).trans (min_le_left _ _)
  have hθ₂ : θ ≤ 1 / C := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθ₃ : θ ≤ 5 * d / ((M : ℝ) * C) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hs : 0 < s := by dsimp [s]; positivity
  have hsk : s ≤ h / 100 := by
    have H := mul_le_mul_of_nonneg_right hθ₁ (by positivity : 0 ≤ h / 20)
    dsimp only [s]
    linarith only [H]
  have hCs : C * s ≤ h / 20 := by
    have ht := (le_div_iff₀ hC).mp hθ₂
    have H := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ h / 20)
    dsimp [s]
    linarith only [H]
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : A * (D + (cap : ℝ) * ε) + (cap : ℝ) * (C * s) ≤ d := by
    have hm := (le_div_iff₀ (mul_pos hMr hC)).mp hθ₃
    have hs' : (cap : ℝ) * (C * s) = θ * ((M : ℝ) * C) / 20 := by
      dsimp [cap, s, h]
      push_cast
      field_simp [hkR.ne']
    have he : A * (D + (cap : ℝ) * ε) = 3 * d / 4 := by
      have hA' : A ≠ 0 := hA.ne'
      dsimp only [D, ε]
      field_simp [hA', hcap.ne']
      ring
    rw [hs', he]
    linarith only [hm]
  have hv := (hx.atTop_mul_const (show 0 < apertureLowerRate k ε by
    unfold apertureLowerRate
    exact lt_min (by positivity) (by positivity))).eventually_ge_atTop 1
  have hn : Tendsto (fun j => (c j).length) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp S.strictMono.tendsto_atTop
  have ht := hslope.abs.eventually (gt_mem_nhds (show |t₀| < 3 / 2 by linarith only [ht₀]))
  have hU : Tendsto (fun j => (c j).widthSlope μ * T) atTop (𝓝 0) := by
    simpa only [zero_mul] using hu.mul_const T
  have hdft := apLarge_drift_eventually hslope hQn hu (show 0 ≤ T by dsimp [T]; positivity)
  have hE := hext S hQ (h / 20) θ (by positivity) (by linarith only [hh₁]) hθ (min_le_left _ _)
  have hE' := hext S hQ 1 s one_pos le_rfl hs
    ((show s ≤ θ by
      dsimp [s]
      exact mul_le_of_le_one_right hθ.le (by linarith only [hh₁])).trans (min_le_left _ _))
  let E (j : ℕ) := {ω | d * S.Q j < (S.n j : ℝ) * slopeCost μ ((S.y j : ℝ) / S.n j) -
    (passageTime ω 0 (vtx (S.n j) (S.y j)) : ℝ)}
  have hp : ∀ᶠ j in atTop, P (E j) ≤ ENNReal.ofReal
      ((apertureLowerListCount M k s : ℝ) * (K * Real.exp (-(rate * S.x j)) + C * Real.exp (-(4 *
        S.x j)))) := by
    filter_upwards [hv, hn.eventually_ge_atTop (40 / h), hwidth.eventually_ge_atTop (100 / h), ht,
      hU.eventually (gt_mem_nhds (show 0 < h / 80 by positivity)), hdft, hE, hE'] with j hj hjn hjw
        hjt hju hjd he he'
    obtain ⟨b, hb⟩ := reg_exists_supporting_slope μ (c j).slope
    have hε₁ : 1 / (c j).length ≤ h / 40 := by
      apply (div_le_iff₀ (c j).length_pos).mpr
      linarith only [(div_le_iff₀ hh).mp hjn]
    have hε₂ : (1 + |(c j).slope|) / (c j).width μ ≤ h / 40 := by
      apply (div_le_iff₀ ((c j).width_pos μ)).mpr
      linarith only [(div_le_iff₀ hh).mp hjw, hjt]
    have hn' : 0 < (S.n j : ℝ) := (c j).length_pos
    have hsl : (c j).slope * (S.n j : ℝ) = S.y j := div_mul_cancel₀ _ hn'.ne'
    have hlen : (c j).length = S.n j := rfl
    have hu₀ : (c j).coords μ (0 : Vertex 1) = (0, 0) := by
      simp [ApertureChart.coords, vtxY]
    have hv₀ : (c j).coords μ (vtx (S.n j) (S.y j)) = (1, 0) := by
      simp [ApertureChart.coords, vtx, vtxY, hlen, hsl, hn'.ne']
    refine (measure_mono (t := {ω | (c j).reduced μ ((c j).secant μ) 0 (vtx (S.n j) (S.y j))
        (passageTime ω 0 (vtx (S.n j) (S.y j)) : ℝ) < -d}) ?_).trans ?_
    · intro ω hω
      change d * S.Q j < _ at hω
      simp only [mem_ofPred_eq, ApertureChart.reduced, div_lt_iff₀ (c j).Q_pos]
      have hlinear : (c j).linear μ ((c j).secant μ) 0 (vtx (S.n j) (S.y j)) =
          (S.n j : ℝ) * slopeCost μ ((S.y j : ℝ) / S.n j) := by
        simp only [ApertureChart.linear, vtx, vtxY, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
          Int.cast_zero, Int.cast_natCast, sub_zero, hsl, sub_self, mul_zero, add_zero]
        rfl
      rw [hlinear]
      change _ < -d * S.Q j
      linarith only [hω]
    · refine measure_aperture_lower_of_cuts P hP (c j) μ b C s ε D d (S.x j) K rate M k
        hC hM hk hs hsk hCs hε.le (S.one_le_x j) hj hK.le hjt.le hju.le hε₁ hε₂ hjd hb
        hbig hsmall ?_ ?_ hu₀ hv₀
      · rintro a (rfl | rfl) z z' v b' hv' hb'
        · exact he z z' v b' hv' hb'
        · simpa only [one_mul, mul_one] using he' z z' v b' hv' hb'
      · intro m hm Z hZ htail
        have hm' : (m : ℝ) ≤ (M : ℝ) * k := by exact_mod_cast hm
        refine hsumk P m Z (S.x j) hm' (S.one_le_x j) hZ (fun u _ => ?_)
        simpa only [Real.rpow_one, apertureLowerRate] using htail u
  let N := (apertureLowerListCount M k s : ℝ)
  have hbound : ∀ᶠ j in atTop, (P (E j)).toReal / Real.exp (-S.x j) ≤
      N * (K + C) * Real.exp (-S.x j) := by
    filter_upwards [hp] with j hj
    have hh' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hj
    rw [ENNReal.toReal_ofReal (by positivity)] at hh'
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    refine hh'.trans ?_
    rw [mul_assoc (N * (K + C)), ← Real.exp_add]
    have hxr := mul_le_mul_of_nonneg_right hrate (zero_le_one.trans (S.one_le_x j))
    have hx₀ := zero_le_one.trans (S.one_le_x j)
    calc
      _ ≤ N * (K * Real.exp (-S.x j + -S.x j) + C * Real.exp (-S.x j + -S.x j)) := by
        gcongr <;> linarith only [hxr, hx₀]
      _ = _ := by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall (fun _ => by positivity)) hbound
  simpa only [mul_zero, Function.comp_apply] using
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hx)).const_mul (N * (K + C))


private theorem apLarge_third_le_half (t₀ t n z : ℝ) (hn : 0 ≤ n) (hz : 0 ≤ z) :
    (1 / 3 : ℝ) * apertureQ t₀ n t z ≤ apertureQ t₀ n t (z / 2) := by
  have hp : (1 / 3 : ℝ) ≤ (1 / 2 : ℝ) ^ ((7 : ℝ) / 10) :=
    (by norm_num : (1 / 3 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 : ℝ)).trans
      (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num))
  rw [show z / 2 = z * (1 / 2) by ring, apertureQ, apertureQ,
    Real.mul_rpow hz (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_add]
  calc
    _ ≤ (1 / 2) * (n ^ ((1 : ℝ) / 3) * z) +
        (1 / 2 : ℝ) ^ ((7 : ℝ) / 10) *
          (n ^ ((8 : ℝ) / 15) * |t - t₀| ^ ((3 : ℝ) / 5) * z ^ ((7 : ℝ) / 10)) :=
      add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
        (mul_le_mul_of_nonneg_right hp (by positivity))
    _ = _ := by ring

/-- Every record has bounded x, by passing to a diverging subsequence if necessary. -/
theorem bddAbove_apertureRecord_x (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ))
    (S : ApertureRecordSeq P μ t₀) :
    BddAbove (Set.range S.x) := by
  by_contra hb
  have hf (i : ℕ) : ∃ᶠ j in atTop, (i : ℝ) ≤ S.x j := by
    rw [frequently_atTop']
    intro N
    obtain ⟨B, hB⟩ := ((Set.finite_Iic N).image S.x).bddAbove
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := not_bddAbove_iff.mp hb (max B (i : ℝ))
    refine ⟨j, lt_of_not_ge (fun h => ?_), (le_max_right _ _).trans hj.le⟩
    exact (not_lt_of_ge (hB ⟨j, h, rfl⟩)) ((le_max_left _ _).trans_lt hj)
  obtain ⟨φ, hφ, hφx⟩ := extraction_forall_of_frequently hf
  let R : ApertureRecordSeq P μ t₀ :=
    { n := S.n ∘ φ
      strictMono := S.strictMono.comp hφ
      one_le := fun j => S.one_le (φ j)
      tendsto := S.tendsto.comp hφ.tendsto_atTop
      reg := fun j => S.reg (φ j)
      y := S.y ∘ φ
      abs_y_le := fun j => S.abs_y_le (φ j)
      x := S.x ∘ φ
      one_le_x := fun j => S.one_le_x (φ j)
      fail := fun j => S.fail (φ j) }
  have hx : Tendsto R.x atTop atTop := tendsto_atTop_mono hφx tendsto_natCast_atTop_atTop
  have hup := apertureRecord_upper_ratio_tendsto_zero F hexp hzero P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG R hx (1 / 3) (by norm_num)
  have hlo := apertureRecord_lower_ratio_tendsto_zero F hexp hzero P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG R hx (1 / 3) (by norm_num)
  obtain ⟨j, hUp, hLo⟩ := ((hup.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
    (hlo.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
  obtain ⟨_, _, htrial⟩ := exists_apertureA_le F ⟨hexp, hzero⟩
  have hA := (isApertureAdmissible_apertureA P μ t₀ (R.n j) (R.one_le j)
    ⟨_, htrial P hP μ hμ t₀ (R.n j) (R.one_le j)⟩).1
  have hz : 0 ≤ R.z j := mul_nonneg (zero_le_one.trans hA) (zero_le_one.trans (R.one_le_x j))
  let wt (ω : Config 1) := (passageTime ω 0 (vtx (R.n j) (R.y j)) : ℝ) -
    (R.n j : ℝ) * slopeCost μ ((R.y j : ℝ) / R.n j)
  let a := Real.exp (-R.x j)
  let q := (1 / 3 : ℝ) * R.Q j
  let U := {ω | q < wt ω}
  let L := {ω | q < -wt ω}
  have hU : (P U).toReal < a / 2 := by
    have hu : (P U).toReal / a < 1 / 2 := hUp
    have hh := (div_lt_iff₀ (Real.exp_pos (-R.x j))).mp hu
    linarith only [hh]
  have hL : (P L).toReal < a / 2 := by
    have hl : (P L).toReal / a < 1 / 2 := by
      simpa only [L, wt, neg_sub, a, q] using hLo
    have hh := (div_lt_iff₀ (Real.exp_pos (-R.x j))).mp hl
    linarith only [hh]
  have hq := apLarge_third_le_half t₀ ((R.y j : ℝ) / R.n j) (R.n j) (R.z j) (by positivity) hz
  have hz_half : R.z j / 2 = apertureA P μ t₀ (R.n j) / 2 * R.x j := by
    unfold ApertureRecordSeq.z
    ring
  rw [hz_half] at hq
  have hfail : ENNReal.ofReal a < P (U ∪ L) := by
    refine (R.fail j).trans_le (measure_mono ?_)
    intro ω hω
    have hlt : q < |wt ω| := hq.trans_lt hω
    by_cases h : q < wt ω
    · exact Or.inl h
    · right
      change q < -wt ω
      by_contra! h'
      exact (not_lt_of_ge (abs_le.mpr ⟨by linarith only [h'], le_of_not_gt h⟩)) hlt
  have hh : a < (P (U ∪ L)).toReal := by
    have h := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top P (U ∪ L))).mpr hfail
    rwa [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h
  have hsum' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P U, measure_ne_top P
    L⟩)
    (measure_union_le U L)
  rw [ENNReal.toReal_add (measure_ne_top P U) (measure_ne_top P L)] at hsum'
  linarith only [hU, hL, hh, hsum']

end FPPLattice
