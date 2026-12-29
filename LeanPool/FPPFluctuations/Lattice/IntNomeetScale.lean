/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntNomeetFrame
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Convex.Strict
import LeanPool.FPPFluctuations.Lattice.IntNomeetScale.Offers
import LeanPool.FPPFluctuations.Lattice.IntPowerScale
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Lattice.ThmD
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Scale powers and ordered offers for the no-meeting estimate

At reference height scale `q²`, the scale equation makes the symmetric secant
error at most `1 / q`. The two scale bounds in `intrinsic.tex`, lines 165–173,
and the physical estimates in lines 188–203, 266–273 and 307–311 supply the
length, tilt, and offer bounds for the strip competition.

The ordered-offer estimates use only the lower power bound to choose the
large-length threshold. They hold for every cutoff exponent because both
source populations use the same entrance domain, and the offer inequalities
hold at every height.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter CurvatureVariance CurvatureVariance.Infra.FPP
open scoped ENNReal NNReal Topology

namespace FPPLattice

/-- Evaluating the general scale test at second-difference exponent `5 / 4`
gives the lower power `1 / 6`. -/
private theorem int_nomeet_scale_growth (μ : PtNorm 1) {C : ℝ} (hC : 0 < C)
    (hsecond : ∀ t : ℝ, |t| ≤ 2 → ∀ u : ℝ, 0 < u → u ≤ 1 →
      secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - 1 / 4)) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
      c * s ^ (1 / 6 : ℝ) ≤ scaleR μ s t := by
  obtain ⟨c, hc, hgrowth⟩ :=
    int_scaleR_growth_ge_of_secondDiff_le μ (p := (3 : ℝ) / 2 - 1 / 4)
      (by norm_num) hC zero_lt_one (fun t ht => hsecond t (ht.trans (by norm_num)))
  refine ⟨c, hc, fun t ht s hs => ?_⟩
  have h := hgrowth t ht s hs
  rwa [show (((3 : ℝ) / 2 - 1 / 4) - 1) / (2 * (3 / 2 - 1 / 4) - 1) =
    1 / 6 by norm_num] at h

/-- Uniform power bounds on the intrinsic scale. -/
theorem int_nomeet_scale_bounds_of_atom_lt_half_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_secondDiff_le_rpow_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ)
        (_hε : 0 < ε) (_hε' : ε < 1 / 2),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ u : ℝ, 0 < u → u ≤ 1 →
          secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε))
    (h_pow_scaleB_le_rpow_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ C ξ : ℝ, 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
          ∀ t : ℝ, |t| ≤ 1 → ∀ r : ℝ, 1 ≤ r →
            envelopeB μ (1 / 10) 1 r t ≤ C * r ^ ((1 : ℝ) / 2 - ξ))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c C ξ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
      ∀ n : ℕ+, ∀ t : ℝ, |t| ≤ 1 →
        c * ((n : ℕ) : ℝ) ^ (1 / 6 : ℝ) ≤ scaleR μ (n : ℕ) t ∧
        scaleR μ (n : ℕ) t ≤ C * ((n : ℕ) : ℝ) ^ (1 / 2 - ξ) := by
  obtain ⟨B, hB, hsecond⟩ :=
    h_secondDiff_le_rpow_of_atom_lt_half F hexp hatom P hP μ hμ (1 / 4)
      (by norm_num) (by norm_num)
  obtain ⟨c, hc, hgrowth⟩ := int_nomeet_scale_growth μ hB hsecond
  obtain ⟨C, ξ, hC, hξ, hξmax, hupper⟩ :=
    h_pow_scaleB_le_rpow_of_atom_lt_half F hexp hatom P hP μ hμ
  refine ⟨c, C, ξ, hc, hC, hξ, hξmax, fun n t ht => ?_⟩
  have hn : (1 : ℝ) ≤ (n : ℕ) := by exact_mod_cast n.pos
  refine ⟨hgrowth t ht _ hn, ?_⟩
  calc
    scaleR μ (n : ℕ) t = scaleRA μ 1 (n : ℕ) t := (scaleRA_one μ _ t).symm
    _ ≤ envelopeB μ (1 / 10) 1 (n : ℕ) t :=
      scaleRA_le_envelopeB μ (by norm_num) zero_lt_one hn t
    _ ≤ C * ((n : ℕ) : ℝ) ^ (1 / 2 - ξ) := hupper t ht _ hn

/-- Differentiability identifies the support slope used by the secant estimate. -/
private theorem int_nomeet_deriv_support (μ : PtNorm 1) {t : ℝ}
    (hd : DifferentiableAt ℝ (slopeCost μ) t) (s : ℝ) :
    slopeCost μ t + deriv (slopeCost μ) t * (s - t) ≤ slopeCost μ s := by
  have hc := slopeCost_convexOn μ
  rcases lt_trichotomy s t with hst | rfl | hts
  · have hs := hc.slope_le_deriv (mem_univ _) (mem_univ _) hst hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hst)] at hs
    linarith only [hs]
  · rw [sub_self, mul_zero, add_zero]
  · have hs := hc.deriv_le_slope (mem_univ _) (mem_univ _) hts hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hts)] at hs
    linarith only [hs]

/-- Both the secant error and the additional tilt cost at most `1 / q`,
using the defining scale equation for the secant. -/
private theorem int_nomeet_tilt_error (μ : PtNorm 1) (n : ℕ+) {t γ : ℝ}
    (hd : DifferentiableAt ℝ (slopeCost μ) t) (hγ : |γ| ≤ 1) :
    |intNomeetTilt μ n t γ - deriv (slopeCost μ) t| ≤ 2 / scaleR μ (n : ℕ) t := by
  have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  obtain ⟨hq, hroot⟩ := scaleR_spec μ hn t
  let q := scaleR μ (n : ℕ) t
  let u := q ^ 2 / ((n : ℕ) : ℝ)
  have hu : 0 < u := div_pos (pow_pos hq 2) hn
  have hratio : secondDiff μ t u / u = 1 / q := by
    have hsecond : secondDiff μ t u = q / ((n : ℕ) : ℝ) :=
      (eq_div_iff_mul_eq hn.ne').2 (by simpa only [mul_comm] using hroot)
    rw [hsecond]
    dsimp only [u]
    field_simp [hn.ne', hq.ne']
  have hsecant := abs_symmSecant_sub_le μ hu (int_nomeet_deriv_support μ hd)
  rw [hratio] at hsecant
  have hpert : |γ / q| ≤ 1 / q := by
    rw [abs_div, abs_of_pos hq]
    exact div_le_div_of_nonneg_right hγ hq.le
  change |symmSecant μ t u + γ / q - deriv (slopeCost μ) t| ≤ 2 / q
  rw [add_sub_right_comm]
  calc
    _ ≤ |symmSecant μ t u - deriv (slopeCost μ) t| + |γ / q| := abs_add_le _ _
    _ ≤ 1 / q + 1 / q := add_le_add hsecant hpert
    _ = _ := by rw [← add_div]; norm_num

private theorem int_nomeet_pnat_cast_tendsto :
    Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop

private theorem int_nomeet_length_eventually_ge_two {h : ℝ} (hh : 0 < h) :
    ∀ᶠ n : ℕ+ in atTop, 2 ≤ intNomeetLength n h := by
  have ht := int_nomeet_pnat_cast_tendsto.const_mul_atTop hh
  filter_upwards [ht.eventually_ge_atTop (2 : ℝ)] with n hn
  exact Nat.le_floor hn

/-- Any fixed threshold is eventually below the chart-uniform scale minorant. -/
private theorem int_nomeet_scale_growth_eventually_ge {c : ℝ} (hc : 0 < c) (L : ℝ) :
    ∀ᶠ n : ℕ+ in atTop, L ≤ c * ((n : ℕ) : ℝ) ^ (1 / 6 : ℝ) := by
  have he : 0 < (1 / 6 : ℝ) := by norm_num
  have ht := (tendsto_rpow_atTop he).comp int_nomeet_pnat_cast_tendsto
  exact (ht.const_mul_atTop hc).eventually_ge_atTop L

private theorem int_nomeet_perturbation_eventually_le {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ n : ℕ+ in atTop, intNomeetPerturbation n ≤ κ := by
  have he : 0 < (4 : ℝ) := by norm_num
  have ht := (tendsto_rpow_atTop he).comp int_nomeet_pnat_cast_tendsto
  filter_upwards [ht.eventually_ge_atTop κ⁻¹] with n hn
  have hpow : κ⁻¹ ≤ ((n : ℕ) : ℝ) ^ 4 := by
    exact hn.trans_eq (Real.rpow_natCast _ 4)
  change (((n : ℕ) : ℝ) ^ 4)⁻¹ ≤ κ
  simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hκ) hpow

/-- The uniform large-length estimates for the physical strip competition.

One fifth of the subgradient gap leaves a fourfold margin for the perturbed
tilt. Both the tilted secant error and the distance correction tend to zero
uniformly on the chart.
-/
theorem int_nomeet_ordered_offers_of_atom_lt_half_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_strictConvex : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (h_secondDiff_le_rpow_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ)
        (_hε : 0 < ε) (_hε' : ε < 1 / 2),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ u : ℝ, 0 < u → u ≤ 1 →
          secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε))
    (h_slopeCost_deriv_holder_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ)
        (_hε : 0 < ε) (_hε' : ε < 1 / 2),
        (∀ t : ℝ, |t| ≤ 2 → DifferentiableAt ℝ (slopeCost μ) t) ∧
          ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-2 : ℝ) 2, ∀ t ∈ Icc (-2 : ℝ) 2,
            |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ ((1 : ℝ) / 2 - ε))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ η : ℝ, 0 < η →
      ∀ (h M : ℝ), 0 < h → 10 ≤ M →
      ∀ᶠ n : ℕ+ in atTop, ∀ (t γ ξ : ℝ), |t| ≤ 1 → |γ| ≤ 1 →
      ∀ (Y : Set ℝ) (a b d e : ℝ), a ≤ b → b < d → d ≤ e →
        let N := intNomeetLength n h
        let p := intNomeetTilt μ n t γ
        let K := intNomeetCompetition μ n t γ h ξ M 0 (Icc a b) (Icc d e) Y
        2 ≤ N ∧ |p| ≤ μ.val (pt2 0 1) - 4 * κ ∧
        |p - deriv (slopeCost μ) t| ≤ η ∧
        (∀ i j : ℤ, |(K.F i + p * i) - (K.F j + p * j)| ≤ η * |(i : ℝ) - j|) ∧
        PowOrderedOffers μ κ K.I₁ K.I₂ K.G₁ K.G₂ K.F := by
  have hS := h_strictConvex F hexp hatom P hP μ hμ
  obtain ⟨gap, hgap, hsupport⟩ := exists_abs_subgradient_le_of_strictConvex μ hS 1
  let κ := gap / 5
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hd := (h_slopeCost_deriv_holder_of_atom_lt_half F hexp hatom P hP μ hμ
    (1 / 4) (by norm_num) (by norm_num)).1
  obtain ⟨B, hB, hsecond⟩ :=
    h_secondDiff_le_rpow_of_atom_lt_half F hexp hatom P hP μ hμ (1 / 4)
      (by norm_num) (by norm_num)
  obtain ⟨c, hc, hgrowth⟩ := int_nomeet_scale_growth μ hB hsecond
  refine ⟨κ, hκ, fun η hη h M hh hM => ?_⟩
  let δ := min η κ
  have hδ : 0 < δ := lt_min hη hκ
  filter_upwards [int_nomeet_length_eventually_ge_two hh,
    int_nomeet_scale_growth_eventually_ge hc (max (2 / δ) (M / δ)),
    int_nomeet_perturbation_eventually_le hκ] with n hN hnlarge hε
  intro t γ ξ ht hγ Y a b d e hab hbd hde
  let q := scaleR μ (n : ℕ) t
  have hn : (1 : ℝ) ≤ (n : ℕ) := by exact_mod_cast n.pos
  have hq : 0 < q := (scaleR_spec μ (zero_lt_one.trans_le hn) t).1
  have hthreshold : max (2 / δ) (M / δ) ≤ q :=
    hnlarge.trans (hgrowth t ht _ hn)
  have hdiv (x : ℝ) (hx : x / δ ≤ q) : x / q ≤ δ :=
    (div_le_iff₀ hq).2 (by simpa only [mul_comm] using (div_le_iff₀ hδ).1 hx)
  have htDiff := hd t (ht.trans (by norm_num))
  have herr := (int_nomeet_tilt_error μ n htDiff hγ).trans
    (hdiv 2 ((le_max_left ..).trans hthreshold))
  have hpderiv := hsupport t ht _ (int_nomeet_deriv_support μ htDiff)
  have hp : |intNomeetTilt μ n t γ| ≤ μ.val (pt2 0 1) - 4 * κ := by
    calc
      _ ≤ |intNomeetTilt μ n t γ - deriv (slopeCost μ) t| + |deriv (slopeCost μ) t| := by
        simpa only [sub_add_cancel] using
          abs_add_le (intNomeetTilt μ n t γ - deriv (slopeCost μ) t) (deriv (slopeCost μ) t)
      _ ≤ μ.val (pt2 0 1) - 4 * κ := by
        have hδκ : δ ≤ κ := min_le_right _ _
        have hgapκ : gap = 5 * κ := by dsimp only [κ]; ring
        linarith only [herr, hpderiv, hδκ, hgapκ]
  have hdist := hdiv M ((le_max_right ..).trans hthreshold)
  have hsmall : M / q + intNomeetPerturbation n ≤ 3 * κ := by
    have hδκ : δ ≤ κ := min_le_right _ _
    linarith only [hdist, hε, hδκ, hκ]
  exact ⟨hN, hp, herr.trans (min_le_left _ _),
    int_nomeet_competition_offers μ n t γ h ξ M κ η Y a b d e hab hbd hde
      ((by norm_num : (0 : ℝ) ≤ 10).trans hM) hq hp (hdist.trans (min_le_left _ _)) hsmall⟩

end FPPLattice
