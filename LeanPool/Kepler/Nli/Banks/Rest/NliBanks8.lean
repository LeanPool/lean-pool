/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: NliBanks12, NliBanks13, NliBanks8
module

public import LeanPool.Kepler.Nli.Banks.Rest.NliBanks5
public import LeanPool.Kepler.Nli.Core.Monotone
public import LeanPool.Kepler.Nli.Kernels.TextBridges.IneqClosureDefs

/-! ## 0. Generic helper

`nb12_nonneg_of_deriv` now lives in `Kepler.Nli.Core.Monotone` (same full name);
this module imports it from there. -/

@[expose] public section

/-! ### Section: `NliBanks12` -/
section
namespace Kepler.NliBanks12
open Kepler.Text
open Filter
open scoped Topology

/-! ## 1. Series brackets for `arctan` and `artanh` -/

/-- `arctan s ≤ s` for `s ≥ 0`. -/
theorem nb12_arctan_le_self {s : ℝ} (hs : 0 ≤ s) : Real.arctan s ≤ s := by
  have h := nb12_nonneg_of_deriv (f := fun x : ℝ => x - Real.arctan x)
    (hC := continuous_id.sub Real.continuous_arctan)
    (hD := differentiable_id.sub Real.differentiable_arctan)
    (h0 := by simp)
    (hd := by
      intro x _
      have hderiv : HasDerivAt (fun y : ℝ => y - Real.arctan y) (1 - 1 / (1 + x ^ 2)) x :=
        (hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)
      rw [hderiv.deriv]
      have : 1 - 1 / (1 + x ^ 2) = x ^ 2 / (1 + x ^ 2) := by
        field_simp
        ring
      rw [this]
      positivity) s hs
  linarith

/-- **`arctan` to fifth order**: `arctan s ≤ s - s³/3 + s⁵/5` for `s ≥ 0`
(alternating-series truncation; the derivative of the difference is
`s⁶/(1+s²) ≥ 0`). -/
theorem nb12_arctan_le_sub5 {s : ℝ} (hs : 0 ≤ s) :
    Real.arctan s ≤ s - s ^ 3 / 3 + s ^ 5 / 5 := by
  have h := nb12_nonneg_of_deriv
    (f := fun x : ℝ => x - x ^ 3 / 3 + x ^ 5 / 5 - Real.arctan x)
    (hC := ((continuous_id.sub ((continuous_pow 3).div_const 3)).add
      ((continuous_pow 5).div_const 5)).sub Real.continuous_arctan)
    (hD := ((differentiable_id.sub ((differentiable_pow 3).div_const 3)).add
      ((differentiable_pow 5).div_const 5)).sub Real.differentiable_arctan)
    (h0 := by simp)
    (hd := by
      intro x _
      have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (x ^ 2) x := by
        have := (hasDerivAt_pow 3 x).div_const 3
        simpa [pow_succ] using this
      have h5 : HasDerivAt (fun y : ℝ => y ^ 5 / 5) (x ^ 4) x := by
        have := (hasDerivAt_pow 5 x).div_const 5
        simpa [pow_succ] using this
      have hderiv : HasDerivAt (fun y : ℝ => y - y ^ 3 / 3 + y ^ 5 / 5 - Real.arctan y)
          (1 - x ^ 2 + x ^ 4 - 1 / (1 + x ^ 2)) x :=
        (((hasDerivAt_id x).sub h3).add h5).sub (Real.hasDerivAt_arctan x)
      rw [hderiv.deriv]
      have : 1 - x ^ 2 + x ^ 4 - 1 / (1 + x ^ 2) = x ^ 6 / (1 + x ^ 2) := by
        field_simp
        ring
      rw [this]
      positivity) s hs
  linarith

/-- Derivative of `s ↦ log((1+s)/(1-s))/2` (i.e. `artanh`) is `1/(1-s²)`. -/
theorem nb12_hasDerivAt_artanh {s : ℝ} (h1 : s ≠ 1) (h2 : s ≠ -1) :
    HasDerivAt (fun u : ℝ => Real.log ((1 + u) / (1 - u)) / 2) (1 / (1 - s ^ 2)) s := by
  have hden : (1 : ℝ) - s ≠ 0 := by intro h; exact h1 (by linarith)
  have hnum : (1 : ℝ) + s ≠ 0 := by intro h; exact h2 (by linarith)
  have hquot : HasDerivAt (fun u : ℝ => (1 + u) / (1 - u))
      ((1 * (1 - s) - (1 + s) * (-1)) / (1 - s) ^ 2) s :=
    ((hasDerivAt_id s).const_add 1).div ((hasDerivAt_id s).const_sub 1) hden
  have hval : (1 + s) / (1 - s) ≠ 0 := div_ne_zero hnum hden
  have hlog := hquot.log hval
  have hfin := hlog.div_const 2
  have hq : (1 * (1 - s) - (1 + s) * (-1)) / (1 - s) ^ 2 = 2 / (1 - s) ^ 2 := by ring
  rw [hq] at hfin
  refine hfin.congr_deriv ?_
  have hs : (1 : ℝ) - s ^ 2 = (1 - s) * (1 + s) := by ring
  rw [hs]
  have hne : (1 - s) * (1 + s) ≠ 0 := mul_ne_zero hden hnum
  field_simp

/-- Continuity of `u ↦ log((1+u)/(1-u))/2` on `[0, s]` for `s < 1`. -/
theorem nb12_continuousOn_logRatio {s : ℝ} (hs1 : s < 1) :
    ContinuousOn (fun u : ℝ => Real.log ((1 + u) / (1 - u)) / 2) (Set.Icc 0 s) := by
  intro u hu
  have hu1 : u < 1 := lt_of_le_of_lt hu.2 hs1
  have hden : (1 : ℝ) - u ≠ 0 := by intro h; linarith [sub_eq_zero.mp h]
  have hval : (1 + u) / (1 - u) ≠ 0 := div_ne_zero (by linarith [hu.1]) hden
  have hnumc : ContinuousAt (fun v : ℝ => (1 : ℝ) + v) u := by fun_prop
  have hdenc : ContinuousAt (fun v : ℝ => (1 : ℝ) - v) u := by fun_prop
  exact (((hnumc.div hdenc hden).log hval).div_const 2).continuousWithinAt

/-- **`artanh` lower bracket**: `s + s³/3 ≤ log((1+s)/(1-s))/2` for `0 ≤ s < 1`
(the derivative of the gap is `s⁴/(1-s²) ≥ 0`, value `0` at `s = 0`). -/
theorem nb12_artanh_ge {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) :
    s + s ^ 3 / 3 ≤ Real.log ((1 + s) / (1 - s)) / 2 := by
  have hcont : ContinuousOn (fun u : ℝ => Real.log ((1 + u) / (1 - u)) / 2 - u - u ^ 3 / 3)
      (Set.Icc 0 s) :=
    ((nb12_continuousOn_logRatio hs1).sub continuous_id.continuousOn).sub
      ((continuous_pow 3).div_const 3).continuousOn
  have hdiff : ∀ u ∈ Set.Ioo (0 : ℝ) s,
      HasDerivAt (fun u : ℝ => Real.log ((1 + u) / (1 - u)) / 2 - u - u ^ 3 / 3)
        (u ^ 4 / (1 - u ^ 2)) u := by
    intro u hu
    have hu1 : u < 1 := lt_trans hu.2 hs1
    have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (u ^ 2) u := by
      have := (hasDerivAt_pow 3 u).div_const 3
      simpa [pow_succ] using this
    have := ((nb12_hasDerivAt_artanh (ne_of_lt hu1) (ne_of_gt (by linarith [hu.1] : (-1 : ℝ) <
      u))).sub
      (hasDerivAt_id u)).sub h3
    refine this.congr_deriv ?_
    have hu2 : (1 : ℝ) - u ^ 2 ≠ 0 := by
      intro hh; nlinarith [hu.1, hu1]
    field_simp
    ring
  have hmono : MonotoneOn (fun u : ℝ => Real.log ((1 + u) / (1 - u)) / 2 - u - u ^ 3 / 3)
      (Set.Icc 0 s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s) hcont ?_ ?_
    · intro u hu
      rw [interior_Icc] at hu
      exact (hdiff u hu).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu0 : (0 : ℝ) < u := hu.1
      have hu1 : u < 1 := lt_trans hu.2 hs1
      rw [(hdiff u hu).deriv]
      have hd : (0 : ℝ) < 1 - u ^ 2 := by nlinarith
      positivity
  have h0 : (fun u : ℝ => Real.log ((1 + u) / (1 - u)) / 2 - u - u ^ 3 / 3) 0 = 0 := by
    norm_num
  have := hmono (Set.mem_Icc.mpr ⟨le_rfl, hs⟩) (Set.mem_Icc.mpr ⟨hs, le_rfl⟩) hs
  rw [h0] at this
  linarith

/-- **`artanh` upper bracket on `[0, 1/2]`**:
`log((1+s)/(1-s))/2 ≤ s + s³/3 + 4s⁵/15` (the gap's derivative is
`s⁴(1-4s²)/(3(1-s²)) ≥ 0` on `[0,1/2]`, value `0` at `s = 0`). -/
theorem nb12_artanh_le {s : ℝ} (hs : 0 ≤ s) (hs2 : s ≤ 1 / 2) :
    Real.log ((1 + s) / (1 - s)) / 2 ≤ s + s ^ 3 / 3 + 4 * s ^ 5 / 15 := by
  have hs1 : s < 1 := by linarith
  have hcont : ContinuousOn
      (fun u : ℝ => u + u ^ 3 / 3 + 4 * u ^ 5 / 15 - Real.log ((1 + u) / (1 - u)) / 2)
      (Set.Icc 0 s) :=
    ((continuous_id.continuousOn.add ((continuous_pow 3).div_const 3).continuousOn).add
      (((continuous_pow 5).const_mul 4).div_const 15).continuousOn).sub
      (nb12_continuousOn_logRatio hs1)
  have hdiff : ∀ u ∈ Set.Ioo (0 : ℝ) s,
      HasDerivAt
        (fun u : ℝ => u + u ^ 3 / 3 + 4 * u ^ 5 / 15 - Real.log ((1 + u) / (1 - u)) / 2)
        (u ^ 4 * (1 - 4 * u ^ 2) / (3 * (1 - u ^ 2))) u := by
    intro u hu
    have hu1 : u < 1 := lt_trans hu.2 hs1
    have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (u ^ 2) u := by
      have := (hasDerivAt_pow 3 u).div_const 3
      simpa [pow_succ] using this
    have h5 : HasDerivAt (fun y : ℝ => 4 * y ^ 5 / 15) (4 * u ^ 4 / 3) u := by
      have h := ((hasDerivAt_pow 5 u).const_mul 4).div_const 15
      refine h.congr_deriv ?_
      push_cast
      ring
    have := ((hasDerivAt_id u).add h3).add h5 |>.sub
      (nb12_hasDerivAt_artanh (ne_of_lt hu1) (ne_of_gt (by linarith [hu.1] : (-1 : ℝ) < u)))
    refine this.congr_deriv ?_
    have hu2 : (1 : ℝ) - u ^ 2 ≠ 0 := by
      intro hh; nlinarith [hu.1, hu1]
    field_simp
    ring
  have hmono : MonotoneOn
      (fun u : ℝ => u + u ^ 3 / 3 + 4 * u ^ 5 / 15 - Real.log ((1 + u) / (1 - u)) / 2)
      (Set.Icc 0 s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s) hcont ?_ ?_
    · intro u hu
      rw [interior_Icc] at hu
      exact (hdiff u hu).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu0 : (0 : ℝ) < u := hu.1
      have hu1 : u < 1 := lt_trans hu.2 hs1
      have hus : u ≤ 1 / 2 := le_trans (le_of_lt hu.2) hs2
      rw [(hdiff u hu).deriv]
      have hd : (0 : ℝ) < 1 - u ^ 2 := by nlinarith
      have hnum : (0 : ℝ) ≤ u ^ 4 * (1 - 4 * u ^ 2) := by
        have h1 : 0 ≤ 1 - 4 * u ^ 2 := by nlinarith
        have h2 : (0 : ℝ) ≤ u ^ 4 := by positivity
        exact mul_nonneg h2 h1
      exact div_nonneg hnum (by positivity)
  have h0 : (fun u : ℝ => u + u ^ 3 / 3 + 4 * u ^ 5 / 15 -
      Real.log ((1 + u) / (1 - u)) / 2) 0 = 0 := by norm_num
  have := hmono (Set.mem_Icc.mpr ⟨le_rfl, hs⟩) (Set.mem_Icc.mpr ⟨hs, le_rfl⟩) hs
  rw [h0] at this
  linarith

/-! ## 2. Two-sided quadratic brackets for `matan` on `|t| ≤ 1/4` -/

/-- `matan` on the positive branch, quadratic two-sided bracket. -/
theorem nb12_matan_pos_bracket {t : ℝ} (ht : 0 < t) :
    1 - t / 3 ≤ matan t ∧ matan t ≤ 1 - t / 3 + t ^ 2 / 5 := by
  have hs : (0 : ℝ) < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hs2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hs5 : (Real.sqrt t) ^ 5 = Real.sqrt t * t ^ 2 := by
    calc (Real.sqrt t) ^ 5 = Real.sqrt t * (Real.sqrt t ^ 2) ^ 2 := by ring
      _ = Real.sqrt t * t ^ 2 := by rw [hs2]
  have hs3 : (Real.sqrt t) ^ 3 = Real.sqrt t * t := by
    calc (Real.sqrt t) ^ 3 = Real.sqrt t * Real.sqrt t ^ 2 := by ring
      _ = Real.sqrt t * t := by rw [hs2]
  unfold matan
  simp only [ne_of_gt ht, ht, ↓reduceIte, div_le_iff₀ hs, le_div_iff₀ hs]
  constructor
  · have hge : Real.sqrt t - Real.sqrt t ^ 3 / 3 ≤ Real.arctan (Real.sqrt t) :=
      nb12_arctan_ge_sub hs.le
    rw [hs3] at hge
    calc (1 - t / 3) * Real.sqrt t = Real.sqrt t - Real.sqrt t * t / 3 := by ring
      _ ≤ Real.arctan (Real.sqrt t) := hge
  · have hle : Real.arctan (Real.sqrt t) ≤ Real.sqrt t - Real.sqrt t ^ 3 / 3 +
        (Real.sqrt t) ^ 5 / 5 := nb12_arctan_le_sub5 hs.le
    rw [hs3, hs5] at hle
    calc Real.arctan (Real.sqrt t)
        ≤ Real.sqrt t - Real.sqrt t * t / 3 + Real.sqrt t * t ^ 2 / 5 := hle
      _ = (1 - t / 3 + t ^ 2 / 5) * Real.sqrt t := by ring

/-- `matan` on the negative branch, quadratic two-sided bracket (`|t| ≤ 1/4`). -/
theorem nb12_matan_neg_bracket {t : ℝ} (ht : t < 0) (ht4 : -(1 / 4) ≤ t) :
    1 - t / 3 ≤ matan t ∧ matan t ≤ 1 - t / 3 + 4 * t ^ 2 / 15 := by
  have hpos : (0 : ℝ) < -t := by linarith
  have hs : (0 : ℝ) < Real.sqrt (-t) := Real.sqrt_pos.mpr hpos
  have hs2 : Real.sqrt (-t) ^ 2 = -t := Real.sq_sqrt hpos.le
  have hsle : Real.sqrt (-t) ≤ 1 / 2 := by
    have h1 : -t ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
    calc Real.sqrt (-t) ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 1 / 2 := by
        rw [show ((1 / 2 : ℝ) ^ 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs1 : Real.sqrt (-t) < 1 := by linarith
  have hs5 : (Real.sqrt (-t)) ^ 5 = Real.sqrt (-t) * t ^ 2 := by
    calc (Real.sqrt (-t)) ^ 5 = Real.sqrt (-t) * (Real.sqrt (-t) ^ 2) ^ 2 := by ring
      _ = Real.sqrt (-t) * t ^ 2 := by rw [hs2]; ring
  have hs3 : (Real.sqrt (-t)) ^ 3 = Real.sqrt (-t) * (-t) := by
    calc (Real.sqrt (-t)) ^ 3 = Real.sqrt (-t) * Real.sqrt (-t) ^ 2 := by ring
      _ = Real.sqrt (-t) * (-t) := by rw [hs2]
  have hL : Real.sqrt (-t) + (Real.sqrt (-t)) ^ 3 / 3 ≤
      Real.log ((1 + Real.sqrt (-t)) / (1 - Real.sqrt (-t))) / 2 := nb12_artanh_ge hs.le hs1
  have hU : Real.log ((1 + Real.sqrt (-t)) / (1 - Real.sqrt (-t))) / 2 ≤
      Real.sqrt (-t) + (Real.sqrt (-t)) ^ 3 / 3 + 4 * (Real.sqrt (-t)) ^ 5 / 15 :=
    nb12_artanh_le hs.le hsle
  rw [hs3] at hL
  rw [hs3, hs5] at hU
  unfold matan
  simp only [ne_of_lt ht, not_lt.mpr ht.le, ↓reduceIte]
  constructor
  · rw [show Real.log ((1 + Real.sqrt (-t)) / (1 - Real.sqrt (-t))) / (2 * Real.sqrt (-t)) =
        (Real.log ((1 + Real.sqrt (-t)) / (1 - Real.sqrt (-t))) / 2) / Real.sqrt (-t) by
      field_simp]
    rw [le_div_iff₀ hs]
    calc (1 - t / 3) * Real.sqrt (-t) = Real.sqrt (-t) + Real.sqrt (-t) * (-t) / 3 := by ring
      _ ≤ Real.log ((1 + Real.sqrt (-t)) / (1 - Real.sqrt (-t))) / 2 := hL
  · rw [show Real.log ((1 + Real.sqrt (-t)) / (1 - Real.sqrt (-t))) / (2 * Real.sqrt (-t)) =
        (Real.log ((1 + Real.sqrt (-t)) / (1 - Real.sqrt (-t))) / 2) / Real.sqrt (-t) by
      field_simp]
    rw [div_le_iff₀ hs]
    calc Real.log ((1 + Real.sqrt (-t)) / (1 - Real.sqrt (-t))) / 2
        ≤ Real.sqrt (-t) + Real.sqrt (-t) * (-t) / 3
            + 4 * (Real.sqrt (-t) * t ^ 2) / 15 := hU
      _ = (1 - t / 3 + 4 * t ^ 2 / 15) * Real.sqrt (-t) := by ring

/-- **`matan` quadratic bracket** (both branches, `|t| ≤ 1/4`):
`|matan t - (1 - t/3)| ≤ (4/15)·t²`. -/
theorem nb12_matan_bracket {t : ℝ} (ht : -(1 / 4) ≤ t) (ht' : t ≤ 1 / 4) :
    |matan t - (1 - t / 3)| ≤ 4 * t ^ 2 / 15 := by
  rcases lt_trichotomy t 0 with h | h | h
  · obtain ⟨h1, h2⟩ := nb12_matan_neg_bracket h ht
    have ht2 : (0 : ℝ) < t ^ 2 := by nlinarith
    rw [abs_le]
    constructor <;> nlinarith
  · subst h
    unfold matan
    simp only [↓reduceIte]
    norm_num
  · obtain ⟨h1, h2⟩ := nb12_matan_pos_bracket h
    have ht2 : (0 : ℝ) < t ^ 2 := by nlinarith
    have h5 : t ^ 2 / 5 ≤ 4 * t ^ 2 / 15 := by nlinarith
    rw [abs_le]
    constructor <;> nlinarith

/-! ## 3. Axiom audit -/

end Kepler.NliBanks12
end

/-! ### Section: `NliBanks13` -/
section
namespace Kepler.NliBanks13
open Kepler.Text
open Kepler.NliBanks12
open Filter
open scoped Topology

/-! ## 3. The three-branch derivative -/

/-- Positive branch of `matan'`: `(√t - (1+t) arctan √t) / (2 (√t)³ (1+t))`. -/
noncomputable def matanDerivPos (t : ℝ) : ℝ :=
  (Real.sqrt t - (1 + t) * Real.arctan (Real.sqrt t)) / (2 * (Real.sqrt t) ^ 3 * (1 + t))

/-- Negative branch of `matan'`:
`log((1+√-t)/(1-√-t)) / (4 (√-t)³) - 1 / (2 (-t) (1+t))`. -/
noncomputable def matanDerivNeg (t : ℝ) : ℝ :=
  Real.log ((1 + Real.sqrt (-t)) / (1 - Real.sqrt (-t))) / (4 * (Real.sqrt (-t)) ^ 3) -
    1 / (2 * (-t) * (1 + t))

/-- **`matan'` at `0` is `-1/3`** (the removable-singularity stitch): the slope
is squeezed by the quadratic bracket, `|slope - (-1/3)| ≤ (4/15)|t|`. -/
theorem nb13_hasDerivAt_matan_zero : HasDerivAt matan (-(1 / 3)) 0 := by
  have hval : matan 0 = 1 := by unfold matan; simp only [↓reduceIte]
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun y : ℝ => 4 * |y| / 15)
    (Filter.Eventually.of_forall (fun y => by positivity)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4))]
      with y hyne hyball
    have hyabs : |y| < 1 / 4 := by
      have h := Metric.mem_ball.mp hyball
      simpa [Real.dist_eq, sub_zero] using h
    obtain ⟨h1, h2⟩ := abs_lt.mp hyabs
    have hb := nb12_matan_bracket h1.le h2.le
    rw [slope_def_field, hval, sub_zero]
    have hy' : y ≠ 0 := hyne
    have hden : (0 : ℝ) < |y| := abs_pos.mpr hy'
    rw [show (matan y - 1) / y - (-(1 / 3)) = (matan y - (1 - y / 3)) / y by
      field_simp; ring]
    rw [Real.norm_eq_abs, abs_div, div_le_iff₀ hden]
    calc |matan y - (1 - y / 3)| ≤ 4 * y ^ 2 / 15 := hb
      _ = 4 * |y| / 15 * |y| := by rw [← sq_abs]; ring
  · have hc : Continuous fun y : ℝ => 4 * |y| / 15 := by fun_prop
    have ht := hc.tendsto (0 : ℝ)
    have h0 : (4 * |(0 : ℝ)| / 15) = 0 := by norm_num
    rw [h0] at ht
    exact ht.mono_left nhdsWithin_le_nhds

/-- The pure-arithmetic core of the positive-branch chain rule. -/
theorem nb13_pos_deriv_alg {s t : ℝ} (hs : s ≠ 0) (hs2 : s ^ 2 = t) (ht : 1 + t ≠ 0) :
    ((1 / (1 + t) * (1 / (2 * s)) * s - Real.arctan s * (1 / (2 * s))) / s ^ 2) =
      (s - (1 + t) * Real.arctan s) / (2 * s ^ 3 * (1 + t)) := by
  subst hs2
  field_simp

/-- **`matan'` on the positive branch.** -/
theorem nb13_hasDerivAt_matan_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt matan (matanDerivPos t) t := by
  have hs : Real.sqrt t ≠ 0 := Real.sqrt_ne_zero'.mpr ht
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have h1 : HasDerivAt (fun u : ℝ => Real.sqrt u) (1 / (2 * Real.sqrt t)) t :=
    Real.hasDerivAt_sqrt (ne_of_gt ht)
  have h2 : HasDerivAt (fun u : ℝ => Real.arctan (Real.sqrt u))
      (1 / (1 + t) * (1 / (2 * Real.sqrt t))) t := by
    have h := HasDerivAt.comp (h := fun u : ℝ => Real.sqrt u) (x := t)
      (Real.hasDerivAt_arctan (Real.sqrt t)) h1
    refine h.congr_deriv ?_
    show 1 / (1 + Real.sqrt t ^ 2) * (1 / (2 * Real.sqrt t)) =
      1 / (1 + t) * (1 / (2 * Real.sqrt t))
    rw [hsq]
  have h3 := h2.div h1 hs
  have hbase : HasDerivAt (fun u : ℝ => Real.arctan (Real.sqrt u) / Real.sqrt u)
      ((Real.sqrt t - (1 + t) * Real.arctan (Real.sqrt t)) /
        (2 * (Real.sqrt t) ^ 3 * (1 + t))) t := by
    refine h3.congr_deriv ?_
    have ht1 : (1 + t) ≠ 0 := by positivity
    exact nb13_pos_deriv_alg hs hsq ht1
  refine hbase.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with u hu
  unfold matan
  simp only [ne_of_gt hu, hu, ↓reduceIte]

/-- The pure-arithmetic core of the negative-branch chain rule. -/
theorem nb13_neg_deriv_alg {s u : ℝ} (hs : s ≠ 0) (hs2 : s ^ 2 = -u) (hs1 : s ≠ 1)
    (hsm : s ≠ -1) :
    (-(1 / (s * (1 - s) ^ 2)) / ((1 + s) / (1 - s)) * (2 * s) -
        Real.log ((1 + s) / (1 - s)) * -(1 / s)) / (2 * s) ^ 2 =
      Real.log ((1 + s) / (1 - s)) / (4 * s ^ 3) - 1 / (2 * -u * (1 + u)) := by
  have hu : u = -s ^ 2 := by linarith
  subst hu
  have h1s : (1 : ℝ) - s ≠ 0 := by intro h; exact hs1 (by linarith)
  have h1s' : (1 : ℝ) + s ≠ 0 := by intro h; exact hsm (by linarith)
  have hfac : (1 : ℝ) - s ^ 2 = (1 - s) * (1 + s) := by ring
  simp only [neg_neg]
  rw [show (1 : ℝ) + -(s ^ 2) = (1 - s) * (1 + s) from by ring]
  field_simp
  ring

/-- **`matan'` on the negative branch** (`-1 < t < 0`; the `log` branch has its
pole at `t = -1`). -/
theorem nb13_hasDerivAt_matan_neg {t : ℝ} (ht : t < 0) (ht1 : -1 < t) :
    HasDerivAt matan (matanDerivNeg t) t := by
  have hpos : (0 : ℝ) < -t := by linarith
  have hs : Real.sqrt (-t) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hs1 : Real.sqrt (-t) ≠ 1 := by
    intro h
    have h2 : (-t) = 1 := by rw [← Real.sq_sqrt hpos.le, h]; norm_num
    linarith
  have hsq : Real.sqrt (-t) ^ 2 = -t := Real.sq_sqrt hpos.le
  have h1 : HasDerivAt (fun u : ℝ => Real.sqrt (-u)) (-(1 / (2 * Real.sqrt (-t)))) t := by
    have h := HasDerivAt.comp (h := fun u : ℝ => -u) (x := t)
      (Real.hasDerivAt_sqrt (ne_of_gt hpos)) (hasDerivAt_id t).neg
    refine h.congr_deriv ?_
    change 1 / (2 * Real.sqrt (-t)) * (-1) = -(1 / (2 * Real.sqrt (-t)))
    ring
  have hq : HasDerivAt (fun u : ℝ => (1 + Real.sqrt (-u)) / (1 - Real.sqrt (-u)))
      (-(1 / (Real.sqrt (-t) * (1 - Real.sqrt (-t)) ^ 2))) t := by
    have hnum : HasDerivAt (fun u : ℝ => (1 : ℝ) + Real.sqrt (-u))
        (-(1 / (2 * Real.sqrt (-t)))) t := h1.const_add 1
    have hden : HasDerivAt (fun u : ℝ => (1 : ℝ) - Real.sqrt (-u))
        (1 / (2 * Real.sqrt (-t))) t := by
      simpa using h1.const_sub 1
    have hdenne : (1 - Real.sqrt (-t)) ≠ 0 := by
      intro h; exact hs1 (sub_eq_zero.mp h).symm
    have := hnum.div hden hdenne
    refine this.congr_deriv ?_
    have hsne : Real.sqrt (-t) ≠ 0 := hs
    field_simp
    ring
  have hqval : (1 + Real.sqrt (-t)) / (1 - Real.sqrt (-t)) ≠ 0 := by
    intro h; rw [div_eq_zero_iff] at h
    rcases h with h | h
    · linarith [Real.sqrt_nonneg (-t)]
    · exact hs1 (sub_eq_zero.mp h).symm
  have hlog := hq.log hqval
  have h2s : HasDerivAt (fun u : ℝ => 2 * Real.sqrt (-u)) (-(1 / Real.sqrt (-t))) t := by
    have h := h1.const_mul 2
    refine h.congr_deriv ?_
    field_simp
  have h2sne : (2 * Real.sqrt (-t)) ≠ 0 := by positivity
  have hfin := hlog.div h2s h2sne
  have hbase : HasDerivAt
      (fun u : ℝ => Real.log ((1 + Real.sqrt (-u)) / (1 - Real.sqrt (-u))) /
        (2 * Real.sqrt (-u))) (matanDerivNeg t) t := by
    refine hfin.congr_deriv ?_
    unfold matanDerivNeg
    exact nb13_neg_deriv_alg hs hsq hs1 (by intro h; linarith [Real.sqrt_nonneg (-t)])
  refine hbase.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht1 ht] with u hu
  have hu1 : Real.sqrt (-u) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by linarith [hu.2]) (by linarith [hu.1])
  have hne : (1 - Real.sqrt (-u)) ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; linarith
  unfold matan
  simp only [ne_of_lt hu.2, not_lt.mpr hu.2.le, ↓reduceIte]

/-- The three-branch x-space derivative of `matan`. -/
noncomputable def matanDeriv (t : ℝ) : ℝ :=
  if t = 0 then -(1 / 3) else if 0 < t then matanDerivPos t else matanDerivNeg t

/-- **The unified x-space derivative**: `HasDerivAt matan (matanDeriv t) t` for
every `t > -1` (`matan` is discontinuous at `t = -1`).  This is the `t<0 / t=0 /
t>0` stitch required when the argument changes sign inside a box. -/
theorem nb13_hasDerivAt_matan {t : ℝ} (ht : -1 < t) :
    HasDerivAt matan (matanDeriv t) t := by
  rcases lt_trichotomy t 0 with h | h | h
  · unfold matanDeriv
    simp only [ne_of_lt h, not_lt.mpr h.le, ↓reduceIte]
    exact nb13_hasDerivAt_matan_neg h ht
  · subst h
    unfold matanDeriv
    simp only [↓reduceIte]
    exact nb13_hasDerivAt_matan_zero
  · unfold matanDeriv
    simp only [ne_of_gt h, h, ↓reduceIte]
    exact nb13_hasDerivAt_matan_pos h

/-! ## 4. Consumer-facing corollaries -/

theorem nb13_matanDeriv_zero : matanDeriv 0 = -(1 / 3) := by
  unfold matanDeriv; simp only [↓reduceIte]

theorem nb13_matanDeriv_pos {t : ℝ} (ht : 0 < t) :
    matanDeriv t = matanDerivPos t := by
  unfold matanDeriv; simp only [ne_of_gt ht, ht, ↓reduceIte]

theorem nb13_matanDeriv_neg {t : ℝ} (ht : t < 0) :
    matanDeriv t = matanDerivNeg t := by
  unfold matanDeriv; simp only [ne_of_lt ht, not_lt.mpr ht.le, ↓reduceIte]

/-- `matan` is continuous on its analytic domain `(-1, ∞)` (at `t = 0` the two
branches meet; at `t = -1` the `log` branch has a pole: `matan` jumps to the
junk value `0`). -/
theorem nb13_continuousAt_matan {t : ℝ} (ht : -1 < t) : ContinuousAt matan t := by
  rcases lt_trichotomy t 0 with h | h | h
  · have ht1 : -1 < t := ht
    have hev : matan =ᶠ[𝓝 t]
        (fun u : ℝ => Real.log ((1 + Real.sqrt (-u)) / (1 - Real.sqrt (-u))) /
          (2 * Real.sqrt (-u))) := by
      filter_upwards [Ioo_mem_nhds ht1 h] with u hu
      have hu1 : Real.sqrt (-u) < 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by linarith [hu.2]) (by linarith [hu.1])
      have hne : (1 - Real.sqrt (-u)) ≠ 0 := by
        intro hh; rw [sub_eq_zero] at hh; linarith
      unfold matan
      simp only [ne_of_lt hu.2, not_lt.mpr hu.2.le, ↓reduceIte]
    have hc : ContinuousAt
        (fun u : ℝ => Real.log ((1 + Real.sqrt (-u)) / (1 - Real.sqrt (-u))) /
          (2 * Real.sqrt (-u))) t := by
      have hff : ContinuousAt (fun u : ℝ => Real.sqrt (-u)) t :=
        (Real.continuous_sqrt.comp continuous_neg).continuousAt
      have hs1 : Real.sqrt (-t) < 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
      refine ContinuousAt.div (f := fun u : ℝ => Real.log ((1 + Real.sqrt (-u)) / (1 - Real.sqrt
        (-u))))
        (g := fun u : ℝ => 2 * Real.sqrt (-u)) ?_ ?_ ?_
      · refine ContinuousAt.log
          (f := fun u : ℝ => (1 + Real.sqrt (-u)) / (1 - Real.sqrt (-u))) ?_ ?_
        · refine ContinuousAt.div (f := fun u : ℝ => 1 + Real.sqrt (-u))
            (g := fun u : ℝ => 1 - Real.sqrt (-u)) ?_ ?_ ?_
          · exact hff.const_add 1
          · exact hff.const_sub 1
          · intro hh; rw [sub_eq_zero] at hh; linarith
        · intro hh
          rw [div_eq_zero_iff] at hh
          rcases hh with hh | hh
          · linarith [Real.sqrt_nonneg (-t)]
          · linarith [hs1]
      · exact hff.const_mul 2
      · exact mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.mpr (by linarith : (0 : ℝ) < -t))
    exact ContinuousAt.congr hc hev.symm
  · subst h
    have hval : matan 0 = 1 := by unfold matan; simp only [↓reduceIte]
    rw [ContinuousAt, hval, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun y : ℝ => |y|)
      (Filter.Eventually.of_forall (fun y => by positivity)) ?_ ?_
    · filter_upwards [(Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4))] with y hyball
      have hyabs : |y| < 1 / 4 := by
        have h := Metric.mem_ball.mp hyball
        simpa [Real.dist_eq, sub_zero] using h
      obtain ⟨h1, h2⟩ := abs_lt.mp hyabs
      have hb := nb12_matan_bracket h1.le h2.le
      calc |matan y - 1| = |(matan y - (1 - y / 3)) + (-(y / 3))| := by congr 1; ring
        _ ≤ |matan y - (1 - y / 3)| + |-(y / 3)| := abs_add_le _ _
        _ ≤ 4 * y ^ 2 / 15 + |y| / 3 := by
            have h3 : |-(y / 3)| = |y| / 3 := by rw [abs_neg, abs_div]; norm_num
            linarith [hb, abs_nonneg (matan y - (1 - y / 3))]
        _ ≤ |y| := by
            rw [← sq_abs]
            have h4 : |y| ≤ 1 / 4 := le_of_lt hyabs
            nlinarith [abs_nonneg y]
    · have hc : Continuous fun y : ℝ => |y| := by fun_prop
      have ht2 := hc.tendsto (0 : ℝ)
      simpa using ht2
  · have hev : matan =ᶠ[𝓝 t]
        (fun u : ℝ => Real.arctan (Real.sqrt u) / Real.sqrt u) := by
      filter_upwards [lt_mem_nhds h] with u hu
      unfold matan
      simp only [ne_of_gt hu, hu, ↓reduceIte]
    have hc : ContinuousAt (fun u : ℝ => Real.arctan (Real.sqrt u) / Real.sqrt u) t := by
      refine ContinuousAt.div ?_ Real.continuous_sqrt.continuousAt ?_
      · exact Real.continuous_arctan.continuousAt.comp Real.continuous_sqrt.continuousAt
      · exact Real.sqrt_ne_zero'.mpr h
    exact ContinuousAt.congr hc hev.symm

/-- `matan` is continuous on `(-1, ∞)`. -/
theorem nb13_continuousOn_matan : ContinuousOn matan (Set.Ioi (-1)) := by
  intro t ht
  exact (nb13_continuousAt_matan ht).continuousWithinAt

/-! ## 6. Axiom audit -/

end Kepler.NliBanks13
end

/-! ### Section: `NliBanks8` -/
section
/-!
Kepler.NliBanks8 — W3 lane `nli-unknown-w3`, task 3 (GCKBQEA), part 3.

Core positivity of `gckbP = 4·x1·deltaX − (0.6936)²·(deltaX4)²` on the box
(concavity in `x2 … x6` reduces to the 32 vertex lines of `Kepler.NliBanks6`),
the three `dihXf` branch lemmas, and `nliRestGCKBQEA`.
-/

namespace Kepler.NliBanks8
open Kepler.Text
open Kepler.NliBanks3
open Kepler.NliBanks6
open Kepler.NliBanks7

/-- `gckbP > 0` on `x1 ∈ [6.06883225, 7.02674064]`, `x2 … x6 ∈ [4, 8]`. -/
theorem gckbP_pos (x1 x2 x3 x4 x5 x6 : ℝ)
    (h1l : (6.06883225 : ℝ) ≤ x1) (h1h : x1 ≤ 7.02674064)
    (h2 : (4 : ℝ) ≤ x2) (h2h : x2 ≤ 8) (h3 : (4 : ℝ) ≤ x3) (h3h : x3 ≤ 8)
    (h4 : (4 : ℝ) ≤ x4) (h4h : x4 ≤ 8) (h5 : (4 : ℝ) ≤ x5) (h5h : x5 ≤ 8)
    (h6 : (4 : ℝ) ≤ x6) (h6h : x6 ≤ 8) :
    (0 : ℝ) < gckbP x1 x2 x3 x4 x5 x6 := by
  let c (b : Bool) : ℝ := if b then 4 else 8
  have hc_lo : ∀ b : Bool, (4 : ℝ) ≤ c b := fun b => by cases b <;> norm_num [c]
  have hc_hi : ∀ b : Bool, c b ≤ (8 : ℝ) := fun b => by cases b <;> norm_num [c]
  have hlines : ∀ b2 b3 b4 b5 b6 : Bool,
      (0 : ℝ) < gckbP x1 (c b2) (c b3) (c b4) (c b5) (c b6) := by
    intro b2 b3 b4 b5 b6
    cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> dsimp only [c] <;>
      first
      | exact line_44444 x1 h1l h1h | exact line_44448 x1 h1l h1h
      | exact line_44484 x1 h1l h1h | exact line_44488 x1 h1l h1h
      | exact line_44844 x1 h1l h1h | exact line_44848 x1 h1l h1h
      | exact line_44884 x1 h1l h1h | exact line_44888 x1 h1l h1h
      | exact line_48444 x1 h1l h1h | exact line_48448 x1 h1l h1h
      | exact line_48484 x1 h1l h1h | exact line_48488 x1 h1l h1h
      | exact line_48844 x1 h1l h1h | exact line_48848 x1 h1l h1h
      | exact line_48884 x1 h1l h1h | exact line_48888 x1 h1l h1h
      | exact line_84444 x1 h1l h1h | exact line_84448 x1 h1l h1h
      | exact line_84484 x1 h1l h1h | exact line_84488 x1 h1l h1h
      | exact line_84844 x1 h1l h1h | exact line_84848 x1 h1l h1h
      | exact line_84884 x1 h1l h1h | exact line_84888 x1 h1l h1h
      | exact line_88444 x1 h1l h1h | exact line_88448 x1 h1l h1h
      | exact line_88484 x1 h1l h1h | exact line_88488 x1 h1l h1h
      | exact line_88844 x1 h1l h1h | exact line_88848 x1 h1l h1h
      | exact line_88884 x1 h1l h1h | exact line_88888 x1 h1l h1h
  have p6 : ∀ b2 b3 b4 b5 : Bool, (0 : ℝ) < gckbP x1 (c b2) (c b3) (c b4) (c b5) x6 :=
    fun b2 b3 b4 b5 => lt_of_lt_of_le (lt_min (hlines b2 b3 b4 b5 true) (hlines b2 b3 b4 b5 false))
      (P_concave_6 x1 (c b2) (c b3) (c b4) (c b5) h1l h1h (hc_lo b2) (hc_hi b2)
        (hc_lo b3) (hc_hi b3) (hc_lo b4) (hc_hi b4) (hc_lo b5) (hc_hi b5)
        4 8 x6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h6 h6h)
  have p5 : ∀ b2 b3 b4 : Bool, (0 : ℝ) < gckbP x1 (c b2) (c b3) (c b4) x5 x6 :=
    fun b2 b3 b4 => lt_of_lt_of_le (lt_min (p6 b2 b3 b4 true) (p6 b2 b3 b4 false))
      (P_concave_5 x1 (c b2) (c b3) (c b4) x6 h1l h1h (hc_lo b2) (hc_hi b2)
        (hc_lo b3) (hc_hi b3) (hc_lo b4) (hc_hi b4) h6 h6h
        4 8 x5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h5 h5h)
  have p4 : ∀ b2 b3 : Bool, (0 : ℝ) < gckbP x1 (c b2) (c b3) x4 x5 x6 :=
    fun b2 b3 => lt_of_lt_of_le (lt_min (p5 b2 b3 true) (p5 b2 b3 false))
      (P_concave_4 x1 (c b2) (c b3) x5 x6 h1l h1h (hc_lo b2) (hc_hi b2)
        (hc_lo b3) (hc_hi b3) h5 h5h h6 h6h
        4 8 x4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h4 h4h)
  have p3 : ∀ b2 : Bool, (0 : ℝ) < gckbP x1 (c b2) x3 x4 x5 x6 :=
    fun b2 => lt_of_lt_of_le (lt_min (p4 b2 true) (p4 b2 false))
      (P_concave_3 x1 (c b2) x4 x5 x6 h1l h1h (hc_lo b2) (hc_hi b2)
        h4 h4h h5 h5h h6 h6h
        4 8 x3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h3 h3h)
  exact lt_of_lt_of_le (lt_min (p3 true) (p3 false))
    (P_concave_2 x1 x3 x4 x5 x6 h1l h1h h3 h3h h4 h4h h5 h5h h6 h6h
      4 8 x2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h2 h2h)

/-! ## `dihXf` branch lemmas -/

theorem dihXf_gt_pi_div_two {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 < x1)
    (hd : 0 < deltaX x1 x2 x3 x4 x5 x6) (h4 : deltaX4 x1 x2 x3 x4 x5 x6 < 0) :
    Real.pi / 2 < dihXf x1 x2 x3 x4 x5 x6 := by
  have hX : (0 : ℝ) < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) :=
    Real.sqrt_pos.mpr (by positivity)
  have hY : (0 : ℝ) < -(deltaX4 x1 x2 x3 x4 x5 x6) := by linarith
  unfold dihXf
  have hpos : (0 : ℝ) < atn2 (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))
      (-(deltaX4 x1 x2 x3 x4 x5 x6)) := by
    rw [atn2]
    split_ifs with hc
    · exact Real.arctan_pos.mpr (div_pos hY hX)
    · have := Real.arctan_lt_pi_div_two (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) /
        (-(deltaX4 x1 x2 x3 x4 x5 x6)))
      linarith
  linarith

theorem dihXf_ge_pi_div_four {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 < x1)
    (hd : 0 < deltaX x1 x2 x3 x4 x5 x6) (h4 : 0 ≤ deltaX4 x1 x2 x3 x4 x5 x6)
    (hle : deltaX4 x1 x2 x3 x4 x5 x6 ≤ Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) :
    Real.pi / 4 ≤ dihXf x1 x2 x3 x4 x5 x6 := by
  have hX : (0 : ℝ) < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) :=
    Real.sqrt_pos.mpr (by positivity)
  unfold dihXf
  have hlow : -(Real.pi / 4) ≤ atn2 (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))
      (-(deltaX4 x1 x2 x3 x4 x5 x6)) := by
    rw [atn2]
    split_ifs with hc hY0 hYneg
    · have harg : (-(1 : ℝ)) ≤ (-(deltaX4 x1 x2 x3 x4 x5 x6)) /
          Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) := by
        have h2 : deltaX4 x1 x2 x3 x4 x5 x6 /
            Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) ≤ 1 := by
          rw [div_le_one hX]; exact hle
        rw [neg_div]
        linarith
      have := Real.arctan_le_arctan_iff.mpr harg
      rwa [Real.arctan_neg, Real.arctan_one] at this
    · linarith
    · have h2 : |(-(deltaX4 x1 x2 x3 x4 x5 x6))| = deltaX4 x1 x2 x3 x4 x5 x6 := by
        rw [abs_neg, abs_of_nonneg h4]
      rw [h2] at hc
      have hAX : deltaX4 x1 x2 x3 x4 x5 x6 = Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) := by
        linarith
      have hratio : Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) /
          (-(deltaX4 x1 x2 x3 x4 x5 x6)) = -1 := by
        rw [hAX]; field_simp
      rw [hratio, Real.arctan_neg, Real.arctan_one]
      linarith
    · linarith [Real.pi_pos]
  linarith

theorem dihXf_eq_arctan {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 < x1)
    (hd : 0 < deltaX x1 x2 x3 x4 x5 x6)
    (hlt : Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) < deltaX4 x1 x2 x3 x4 x5 x6) :
    dihXf x1 x2 x3 x4 x5 x6 =
      Real.arctan (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) / deltaX4 x1 x2 x3 x4 x5 x6) := by
  have hX : (0 : ℝ) < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) :=
    Real.sqrt_pos.mpr (by positivity)
  have hA : (0 : ℝ) < deltaX4 x1 x2 x3 x4 x5 x6 := by linarith
  unfold dihXf
  rw [atn2]
  split_ifs with hc1 hc2 hc3
  · rw [abs_neg, abs_of_pos hA] at hc1; linarith
  · linarith
  · rw [show Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) / (-(deltaX4 x1 x2 x3 x4 x5 x6))
        = -(Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) / deltaX4 x1 x2 x3 x4 x5 x6) by
      field_simp]
    rw [Real.arctan_neg]
    ring
  · linarith

/-! ## GCKBQEA -/

/-- W3-3: `nliRestGCKBQEA` (`dihY > 0.606` on `[2hmin,2hplus]×[2,√8]⁵`). -/
theorem nliRestGCKBQEA : bank_GCKBQEA := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hm : (1.23175 : ℝ) ≤ hminus := hminus_ge_123175
  have hx1l : (6.06883225 : ℝ) ≤ y1*y1 := by
    have h2 : (2*1.23175 : ℝ) ≤ y1 := by linarith
    nlinarith [sq_nonneg (y1 - 2*1.23175)]
  have hx1h : y1*y1 ≤ 7.02674064 := sq_le_hplus y1 (by linarith [mi_hminus_prop.1, h1l]) h1h
  have hx2l : (4 : ℝ) ≤ y2*y2 := sq_ge_4 y2 h2l
  have hx2h : y2*y2 ≤ 8 := sq_le_8 y2 (by linarith) h2h
  have hx3l : (4 : ℝ) ≤ y3*y3 := sq_ge_4 y3 h3l
  have hx3h : y3*y3 ≤ 8 := sq_le_8 y3 (by linarith) h3h
  have hx4l : (4 : ℝ) ≤ y4*y4 := sq_ge_4 y4 h4l
  have hx4h : y4*y4 ≤ 8 := sq_le_8 y4 (by linarith) h4h
  have hx5l : (4 : ℝ) ≤ y5*y5 := sq_ge_4 y5 h5l
  have hx5h : y5*y5 ≤ 8 := sq_le_8 y5 (by linarith) h5h
  have hx6l : (4 : ℝ) ≤ y6*y6 := sq_ge_4 y6 h6l
  have hx6h : y6*y6 ≤ 8 := sq_le_8 y6 (by linarith) h6h
  have hΔ : (50 : ℝ) ≤ deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) :=
    Kepler.NliBanks5.dX_box_ge_wide _ _ _ _ _ _ (by linarith) hx1h hx2l hx2h hx3l hx3h
      hx4l hx4h hx5l hx5h hx6l hx6h
  have hP : (0 : ℝ) < gckbP (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) :=
    gckbP_pos _ _ _ _ _ _ hx1l hx1h hx2l hx2h hx3l hx3h hx4l hx4h hx5l hx5h hx6l hx6h
  set X := Real.sqrt (4 * (y1*y1) * deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6))
  have hXsq : X^2 = 4 * (y1*y1) * deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) :=
    Real.sq_sqrt (by positivity)
  have hXpos : (0 : ℝ) < X := Real.sqrt_pos.mpr (by positivity)
  have hP' : (0.6936 : ℝ)^2 * (deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6))^2
      < 4 * (y1*y1) * deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := by
    have := hP
    unfold gckbP at this
    linarith
  have hlt : (0.6936 : ℝ) * |deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)| < X := by
    have hsq : ((0.6936 : ℝ) * |deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)|)^2 < X^2 :=
      by
      rw [hXsq]
      have e : ((0.6936 : ℝ) * |deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)|)^2
          = (0.6936 : ℝ)^2 * (deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6))^2 := by
        rw [mul_pow, sq_abs]
      rw [e]
      exact hP'
    have hnn : (0 : ℝ) ≤ (0.6936 : ℝ) * |deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)| :=
      mul_nonneg (by norm_num) (abs_nonneg _)
    nlinarith [hsq, hnn, hXpos]
  have h1 : (0 : ℝ) < y1*y1 := by linarith
  by_cases hneg : deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) < 0
  · have hb := dihXf_gt_pi_div_two h1 (by linarith) hneg
    unfold dihY
    linarith [Real.pi_gt_d2]
  · push Not at hneg
    by_cases hle : deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) ≤ X
    · have hb := dihXf_ge_pi_div_four h1 (by linarith) hneg hle
      unfold dihY
      linarith [Real.pi_gt_d2]
    · push Not at hle
      have heq := dihXf_eq_arctan h1 (by linarith) hle
      have hApos : (0 : ℝ) < deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := by
        linarith [hXpos]
      have hratio : (0.6936 : ℝ) < X / deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := by
        rw [lt_div_iff₀ hApos]
        have habs : |deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)|
            = deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := abs_of_pos hApos
        rw [habs] at hlt
        linarith
      have hmem : (0.606 : ℝ) ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) :=
        ⟨by linarith [Real.pi_gt_d2], by linarith [Real.pi_gt_d2]⟩
      have hmono := Real.strictMonoOn_tan.lt_iff_lt hmem
        (Real.arctan_mem_Ioo (X / deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)))
      rw [Real.tan_arctan] at hmono
      have harc : (0.606 : ℝ) < Real.arctan (X / deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5)
        (y6*y6)) :=
        hmono.mp (by linarith [tan0606_lt, hratio])
      unfold dihY
      rw [heq]
      exact harc

end Kepler.NliBanks8
end
