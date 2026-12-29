/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.IsC1HolderOnCircle
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.SecondDiff
import LeanPool.FPPFluctuations.Curvature.Lower.Dual.Forward
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.PowWidth.Regularity
import LeanPool.FPPFluctuations.Lattice.Symm
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Derivative window bounds

The endpoints, width and exponentially weighted envelope of the derivative window
are controlled uniformly for the centers of pl:1680–1694.
-/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open CurvatureVariance FPPLattice

private theorem width_continuous_of_quarter_holder {g : ℝ → ℝ} {H : ℝ} (hH : 0 < H)
    (hholder : ∀ s t : ℝ, |g s - g t| ≤ H * |s - t| ^ (1 / 4 : ℝ)) : Continuous g := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨(ε / H) ^ (4 : ℕ), pow_pos (div_pos hε hH) _, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have heq : ((ε / H) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = ε / H := by
    rw [← Real.rpow_natCast (ε / H), ← Real.rpow_mul (div_nonneg hε.le hH.le)]
    norm_num
  have hlt := Real.rpow_lt_rpow (abs_nonneg _) hy (by norm_num : (0 : ℝ) < 1 / 4)
  rw [heq] at hlt
  exact (hholder y x).trans_lt ((mul_lt_mul_of_pos_left hlt hH).trans_eq
    (by rw [mul_div_cancel₀ _ hH.ne']))

private theorem width_endpoints (μ : PtNorm 1) {q l : ℝ}
    (hc : Continuous (deriv (slopeCost μ))) (hm : Monotone (deriv (slopeCost μ)))
    (ha : BddAbove (derivWindow μ q l)) (hb : BddBelow (derivWindow μ q l))
    (hlevels : ∀ p : ℝ, |p - q| ≤ Real.exp (-l) →
      ∃ s : ℝ, deriv (slopeCost μ) s = p) :
    deriv (slopeCost μ) (sSup (derivWindow μ q l)) = q + Real.exp (-l) ∧
    deriv (slopeCost μ) (sInf (derivWindow μ q l)) = q - Real.exp (-l) := by
  obtain ⟨right, hright⟩ := hlevels (q + Real.exp (-l)) (by
    rw [add_sub_cancel_left, abs_of_pos (Real.exp_pos _)])
  obtain ⟨left, hleft⟩ := hlevels (q - Real.exp (-l)) (by
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos (Real.exp_pos _)])
  have hrightmem : right ∈ derivWindow μ q l := by
    change |deriv (slopeCost μ) right - q| ≤ _
    rw [hright, add_sub_cancel_left, abs_of_pos (Real.exp_pos _)]
  have hleftmem : left ∈ derivWindow μ q l := by
    change |deriv (slopeCost μ) left - q| ≤ _
    rw [hleft, sub_sub_cancel_left, abs_neg, abs_of_pos (Real.exp_pos _)]
  have hne : (derivWindow μ q l).Nonempty := ⟨right, hrightmem⟩
  have hclosed : IsClosed (derivWindow μ q l) :=
    isClosed_le (hc.sub continuous_const).abs continuous_const
  have hsup := abs_le.mp (show |_ - q| ≤ Real.exp (-l) from hclosed.csSup_mem hne ha)
  have hinf := abs_le.mp (show |_ - q| ≤ Real.exp (-l) from hclosed.csInf_mem hne hb)
  have hupper := hm (le_csSup ha hrightmem)
  have hlower := hm (csInf_le hb hleftmem)
  exact ⟨by linarith only [hright, hupper, hsup.2], by linarith only [hleft, hlower, hinf.1]⟩

private theorem width_lower_of_endpoints (μ : PtNorm 1) {q l H : ℝ} (hH : 0 < H)
    (hholder : ∀ s t : ℝ, |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤
      H * |s - t| ^ (1 / 4 : ℝ))
    (hw : 0 ≤ windowWidth μ q l)
    (hsup : deriv (slopeCost μ) (sSup (derivWindow μ q l)) = q + Real.exp (-l))
    (hinf : deriv (slopeCost μ) (sInf (derivWindow μ q l)) = q - Real.exp (-l)) :
    (2 / H) ^ (4 : ℕ) * Real.exp (-4 * l) ≤ windowWidth μ q l := by
  have h := hholder (sSup (derivWindow μ q l)) (sInf (derivWindow μ q l))
  change |deriv (slopeCost μ) _ - deriv (slopeCost μ) _| ≤
    H * |windowWidth μ q l| ^ (1 / 4 : ℝ) at h
  rw [hsup, hinf, show q + Real.exp (-l) - (q - Real.exp (-l)) = 2 * Real.exp (-l) by ring,
    abs_of_pos (by positivity), abs_of_nonneg hw] at h
  have hroot : (2 / H) * Real.exp (-l) ≤ windowWidth μ q l ^ (1 / 4 : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hH, mul_comm _ H]
    exact h
  have hfour : (windowWidth μ q l ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = windowWidth μ q l := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hw]
    norm_num
  have hpow := pow_le_pow_left₀ (by positivity) hroot 4
  rwa [mul_pow, hfour, ← Real.exp_natCast_mul,
    show (4 : ℕ) * (-l) = -4 * l by push_cast; ring] at hpow

private theorem width_envelope_bounds (μ : PtNorm 1) {q l₀ C : ℝ}
    (hnonneg : ∀ j, l₀ ≤ j → 0 ≤ windowWidth μ q j)
    (hwidth : ∀ j, l₀ ≤ j → windowWidth μ q j ≤ C)
    (hanti : AntitoneOn (windowWidth μ q) (Ici l₀)) :
    ∀ l, l₀ ≤ l → windowWidth μ q l ≤ windowEnvelope μ q l₀ l ∧
      windowEnvelope μ q l₀ l ≤ C ∧
      ∀ l', l₀ ≤ l' → l' ≤ l → windowEnvelope μ q l₀ l ≤ windowEnvelope μ q l₀ l' := by
  let values (l : ℝ) := (fun j : ℝ => Real.exp (-(l - j)) * windowWidth μ q j) '' Icc l₀ l
  have hmem {l : ℝ} (hl : l₀ ≤ l) : windowWidth μ q l ∈ values l := by
    refine ⟨l, ⟨hl, le_rfl⟩, ?_⟩
    simp only [sub_self, neg_zero, Real.exp_zero, one_mul]
  have hle {l j : ℝ} (hj : j ∈ Icc l₀ l) :
      Real.exp (-(l - j)) * windowWidth μ q j ≤ windowWidth μ q j :=
    mul_le_of_le_one_left (hnonneg j hj.1) (Real.exp_le_one_iff.mpr (by linarith only [hj.2]))
  have hbound (l : ℝ) : ∀ x ∈ values l, x ≤ C := by
    rintro _ ⟨j, hj, rfl⟩
    exact (hle hj).trans (hwidth j hj.1)
  have hself {l : ℝ} (hl : l₀ ≤ l) : windowWidth μ q l ≤ sSup (values l) :=
    le_csSup ⟨C, hbound l⟩ (hmem hl)
  intro l hl
  change _ ≤ sSup (values l) ∧ sSup (values l) ≤ C ∧
    ∀ l', l₀ ≤ l' → l' ≤ l → sSup (values l) ≤ sSup (values l')
  refine ⟨hself hl, csSup_le ⟨_, hmem hl⟩ (hbound l), fun l' hl' hl'l => ?_⟩
  apply csSup_le ⟨_, hmem hl⟩
  rintro _ ⟨j, hj, rfl⟩
  by_cases hj' : j ≤ l'
  · refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hnonneg j hj.1)).trans
      (le_csSup ⟨C, hbound l'⟩ ⟨j, ⟨hj.1, hj'⟩, rfl⟩)
    linarith only [hl'l]
  · exact (hle hj).trans ((hanti hl' hj.1 (le_of_not_ge hj')).trans (hself hl'))

/-- `f:West`, `f:widthbd` (pl:1680–1694), given the CB-SMOOTH regularity and vertical bound. -/
theorem windowWidth_bounds_of_useful_of_inputs
    (h_secondDiff_le_rpow_and_isC1HolderOnCircle :
      ∀ (F : Measure ℝ≥0)
        [IsProbabilityMeasure F] (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure
          P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
        (_hε' : ε < 1 / 2),
        (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, 0 < u → u ≤ 1 →
          secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε)) ∧
        IsC1HolderOnCircle μ (1 / 2 - ε) ∧
        (∀ t : ℝ, DifferentiableAt ℝ (slopeCost μ) t) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
          |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ ((1 : ℝ) / 2 - ε))
    (h_exists_abs_deriv_slopeCost_le_vertical :
      ∀ (F : Measure ℝ≥0)
        [IsProbabilityMeasure F] (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure
          P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, |t| ≤ 1 →
          DifferentiableAt ℝ (slopeCost μ) t ∧
          |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - 4 * κ)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ κ l₀ c C : ℝ, 0 < κ ∧ 1 ≤ l₀ ∧ 0 < c ∧ 0 < C ∧ ∀ s₀ : ℝ, |s₀| ≤ 1 →
      let q := deriv (slopeCost μ) s₀
      ∀ l : ℝ, l₀ ≤ l →
        (derivWindow μ q l).Nonempty ∧ BddAbove (derivWindow μ q l) ∧
        BddBelow (derivWindow μ q l) ∧
        deriv (slopeCost μ) (sSup (derivWindow μ q l)) = q + Real.exp (-l) ∧
        deriv (slopeCost μ) (sInf (derivWindow μ q l)) = q - Real.exp (-l) ∧
        (∀ s ∈ derivWindow μ q l, |deriv (slopeCost μ) s| ≤ μ.val (pt2 0 1) - 3 * κ) ∧
        c * Real.exp (-4 * l) ≤ windowWidth μ q l ∧ windowWidth μ q l ≤ C ∧
        windowWidth μ q l ≤ windowEnvelope μ q l₀ l ∧ windowEnvelope μ q l₀ l ≤ C ∧
        ∀ l' : ℝ, l₀ ≤ l' → l' ≤ l →
          windowWidth μ q l ≤ windowWidth μ q l' ∧
          windowEnvelope μ q l₀ l ≤ windowEnvelope μ q l₀ l' := by
  obtain ⟨_, hcircle, _, _⟩ :=
    h_secondDiff_le_rpow_and_isC1HolderOnCircle F hU P hP μ hμ (1 / 4)
      (by norm_num) (by norm_num)
  have hC1 : IsC1HolderOnCircle μ (1 / 4) := by convert hcircle using 1; norm_num
  obtain ⟨hd, H, hH, hholder⟩ := pow_slopeCost_deriv_holder μ hC1
  have hc := width_continuous_of_quarter_holder hH hholder
  have hmono : Monotone (deriv (slopeCost μ)) :=
    fun s t hst => (slopeCost_convexOn μ).monotoneOn_deriv (fun u _ => hd u)
      (mem_univ s) (mem_univ t) hst
  obtain ⟨κ, hκ, hvertical⟩ := h_exists_abs_deriv_slopeCost_le_vertical F hU P hP μ hμ
  obtain ⟨T, hT, hslope⟩ := exists_deriv_slopeCost_eq_bounded μ (by norm_num) hC1
    (timeConstant_refl F P hP μ hμ) (3 * κ) (by positivity)
  obtain ⟨B, hB⟩ := eventually_atTop.1
    (Real.tendsto_exp_neg_atTop_nhds_zero (Iio_mem_nhds hκ))
  let l₀ := max 1 B
  refine ⟨κ, l₀, (2 / H) ^ (4 : ℕ), 2 * T, hκ, le_max_left _ _, by positivity, by positivity, ?_⟩
  intro s₀ hs₀
  let q := deriv (slopeCost μ) s₀
  change ∀ l, l₀ ≤ l → _
  have hq : |q| ≤ μ.val (pt2 0 1) - 4 * κ := (hvertical s₀ hs₀).2
  have hband (l : ℝ) (hl : l₀ ≤ l) (p : ℝ) (hp : |p - q| ≤ Real.exp (-l)) :
      |p| ≤ μ.val (pt2 0 1) - 3 * κ := by
    have hexp : Real.exp (-l) < κ := hB l ((le_max_right _ _).trans hl)
    have habs : |p| ≤ |p - q| + |q| := by simpa only [sub_add_cancel] using abs_add_le (p - q) q
    linarith only [hq, hexp, hp, habs]
  have hne (l : ℝ) : (derivWindow μ q l).Nonempty :=
    ⟨s₀, by change |q - q| ≤ _; rw [sub_self, abs_zero]; exact (Real.exp_pos _).le⟩
  have hbounded (l : ℝ) (hl : l₀ ≤ l) (s : ℝ) (hs : s ∈ derivWindow μ q l) : |s| ≤ T :=
    (hslope _ (hband l hl _ hs)).2 s rfl
  have habove (l : ℝ) (hl : l₀ ≤ l) : BddAbove (derivWindow μ q l) :=
    ⟨T, fun s hs => (abs_le.mp (hbounded l hl s hs)).2⟩
  have hbelow (l : ℝ) (hl : l₀ ≤ l) : BddBelow (derivWindow μ q l) :=
    ⟨-T, fun s hs => (abs_le.mp (hbounded l hl s hs)).1⟩
  have hnonneg (l : ℝ) (hl : l₀ ≤ l) : 0 ≤ windowWidth μ q l := by
    obtain ⟨s, hs⟩ := hne l
    exact sub_nonneg.mpr ((csInf_le (hbelow l hl) hs).trans (le_csSup (habove l hl) hs))
  have hwidth (l : ℝ) (hl : l₀ ≤ l) : windowWidth μ q l ≤ 2 * T := by
    have hu := csSup_le (hne l) fun s hs => (abs_le.mp (hbounded l hl s hs)).2
    have hd' := le_csInf (hne l) fun s hs => (abs_le.mp (hbounded l hl s hs)).1
    unfold windowWidth
    linarith only [hu, hd']
  have hanti : AntitoneOn (windowWidth μ q) (Ici l₀) := by
    intro l' hl' l _hl hl'l
    have hsub : derivWindow μ q l ⊆ derivWindow μ q l' :=
      fun _ hs => (show |_ - q| ≤ Real.exp (-l) from hs).trans
        (Real.exp_le_exp.mpr (neg_le_neg hl'l))
    exact sub_le_sub (csSup_le_csSup (habove l' hl') (hne l) hsub)
      (csInf_le_csInf (hbelow l' hl') (hne l) hsub)
  intro l hl
  obtain ⟨hsup, hinf⟩ := width_endpoints μ hc hmono (habove l hl) (hbelow l hl)
    fun p hp => (hslope p (hband l hl p hp)).1
  obtain ⟨hUV, hVC, hVanti⟩ := width_envelope_bounds μ hnonneg hwidth hanti l hl
  exact ⟨hne l, habove l hl, hbelow l hl, hsup, hinf, fun s hs => hband l hl _ hs,
    width_lower_of_endpoints μ hH hholder (hnonneg l hl) hsup hinf,
    hwidth l hl, hUV, hVC, fun l' hl' hl'l => ⟨hanti hl' hl hl'l, hVanti l' hl' hl'l⟩⟩

end FPPCurvature
