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
public import LeanPool.FPPFluctuations.Lattice.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import Mathlib.Analysis.Convex.Segment
import LeanPool.FPPFluctuations.Lattice.Dual.Support
import LeanPool.FPPFluctuations.CurvatureVariance.Paper.Proofs.Localization.RadiusCore
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Straightness of minimizing lattice walks under the logarithmic directional inverse
in the proof of the improved rate secants (pinned `power.tex`, lines 687–700). -/

public section

open Filter Set SimpleGraph
open scoped NNReal Topology

namespace FPPLattice

open CurvatureVariance

private theorem pow_tube_triangle_excess (μ : PtNorm 1) {ω : Config 1}
    {u v x : Vertex 1} (γ : (latticeGraph 1).Walk u v)
    (hcost : walkCost ω γ = passageTime ω u v) (hx : x ∈ γ.support) {E : ℝ}
    (hfit : ∀ a ∈ γ.support, ∀ b ∈ γ.support,
      |(passageTime ω a b : ℝ) - μ.val (point b - point a)| ≤ E) :
    μ.val (point x - point u) + μ.val (point v - point x) - μ.val (point v - point u) ≤
      3 * E := by
  have ht := CurvatureVariance.Paper.Localization.Radius.passageTime_add_le_walkCost ω γ hx
  simp only [CurvatureVariance.Paper.passageTimeReal, hcost] at ht
  linarith only [ht,
    (abs_le.mp (hfit u γ.start_mem_support x hx)).1,
    (abs_le.mp (hfit x hx v γ.end_mem_support)).1,
    (abs_le.mp (hfit u γ.start_mem_support v γ.end_mem_support)).2]

private theorem pow_tube_unit_support_gap (μ : PtNorm 1) (hC1 : IsC1HolderOnCircle μ (1 / 4))
    {p q w : Pt 1} (hw : p + q = w) (hp : 0 < ‖p‖) (hw₀ : 0 < ‖w‖)
    {E : ℝ} (hexcess : μ.val p + μ.val q - μ.val w ≤ E) :
    μ.val (‖p‖⁻¹ • p) -
        fderiv ℝ (fun z => μ.val z) (‖w‖⁻¹ • w) (‖p‖⁻¹ • p) ≤ E / ‖p‖ := by
  let L := fderiv ℝ (fun z => μ.val z) w
  have hne := norm_pos_iff.mp hw₀
  have hd := hC1.1 w hne
  have heuler : L w = μ.val w := fderiv_apply_self μ hne hd
  have hsupport : L q ≤ μ.val q := fderiv_apply_le_norm μ hne hd q
  have hadd : L p + L q = L w := by rw [← map_add, hw]
  have hgap : μ.val p - L p ≤ E := by linarith only [hexcess, heuler, hsupport, hadd]
  rw [fderiv_smul_eq μ (inv_pos.mpr hw₀)]
  change μ.val (‖p‖⁻¹ • p) - L (‖p‖⁻¹ • p) ≤ _
  rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
    map_smul, smul_eq_mul, ← mul_sub, mul_comm, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hgap hp.le

private theorem pow_tube_eventually_scales (M : ℝ) :
    ∀ᶠ s : ℝ in atTop, 2 ≤ s ∧ 0 < Real.log s ∧
      s ^ (9 / 10 : ℝ) ≤ s / Real.log s ^ M ∧
      (3 * s ^ (3 / 4 : ℝ)) / s ^ (9 / 10 : ℝ) ≤ s ^ (-(1 / 10) : ℝ) := by
  have hlog := (isLittleO_log_rpow_rpow_atTop M
    (by norm_num : (0 : ℝ) < 1 / 10)).bound (show (0 : ℝ) < 1 by norm_num)
  have hpow : Tendsto (fun s : ℝ => 3 * s ^ (-(1 / 20) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).const_mul (3 : ℝ)
  filter_upwards [eventually_ge_atTop (2 : ℝ), hlog,
    hpow.eventually (eventually_lt_nhds one_pos)] with s hs hlog' hpow'
  have hs₀ : 0 < s := by linarith only [hs]
  have hlogs : 0 < Real.log s := Real.log_pos (by linarith only [hs])
  have hlogM := Real.rpow_pos_of_pos hlogs M
  refine ⟨hs, hlogs, (le_div_iff₀ hlogM).mpr ?_, ?_⟩
  · have hs₁ := Real.rpow_nonneg hs₀.le (1 / 10 : ℝ)
    rw [Real.norm_of_nonneg hlogM.le, Real.norm_of_nonneg hs₁, one_mul] at hlog'
    calc
      _ ≤ s ^ (9 / 10 : ℝ) * s ^ (1 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_left hlog' (Real.rpow_nonneg hs₀.le _)
      _ = s := by
        rw [← Real.rpow_add hs₀, show (9 / 10 : ℝ) + 1 / 10 = 1 by norm_num, Real.rpow_one]
  · calc
      _ = (3 * s ^ (-(1 / 20) : ℝ)) * s ^ (-(1 / 10) : ℝ) := by
        rw [mul_div_assoc, ← Real.rpow_sub hs₀, mul_assoc, ← Real.rpow_add hs₀]
        congr 2
        norm_num
      _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg hs₀.le _) hpow'.le

private theorem pow_tube_segment_witness {a b x : Pt 1}
    (hb : 0 < ‖b - a‖) (hx : 0 < ‖x - a‖) (hle : ‖x - a‖ ≤ ‖b - a‖) :
    ∃ d ∈ segment ℝ a b, ‖x - d‖ =
      ‖x - a‖ * ‖‖x - a‖⁻¹ • (x - a) - ‖b - a‖⁻¹ • (b - a)‖ := by
  let t := ‖x - a‖ / ‖b - a‖
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hx.le hb.le, (div_le_one hb).mpr hle⟩
  refine ⟨AffineMap.lineMap a b t, lineMap_mem_segment ℝ a b ht, ?_⟩
  rw [← norm_smul_of_nonneg hx.le, smul_sub,
    smul_smul, smul_smul, mul_inv_cancel₀ hx.ne', one_smul, AffineMap.lineMap_apply_module']
  change ‖x - (t • (b - a) + a)‖ = ‖(x - a) - t • (b - a)‖
  rw [add_comm _ a, sub_sub]

/-- At sufficiently large scales, each point of a minimizing first-exit piece lies within
the stated logarithmically thin neighborhood of its finite chord. -/
theorem pow_walk_straight_in_tube_of_log_direction
    (μ : PtNorm 1) (hC1 : IsC1HolderOnCircle μ (1 / 4))
    (hdir : ∀ γ K : ℝ, 0 < γ → 0 < K →
      ∀ᶠ s : ℝ in atTop, ∀ e e' : Pt 1, ‖e‖ = 1 → ‖e'‖ = 1 →
        μ.val e - fderiv ℝ (fun z => μ.val z) e' e ≤ s ^ (-γ) → ‖e - e'‖ ≤ (Real.log s) ^ (-K)) :
    ∀ M : ℝ, 0 < M → ∃ s₀ : ℕ, 2 ≤ s₀ ∧ ∀ s : ℕ, s₀ ≤ s →
      ∀ (ω : Config 1) (u v : Vertex 1) (γ : (latticeGraph 1).Walk u v),
        walkCost ω γ = passageTime ω u v →
        (s : ℝ) ≤ ‖point v - point u‖ → ‖point v - point u‖ ≤ (s : ℝ) + 1 →
        (∀ i : ℕ, i < γ.length → ‖point (γ.getVert i) - point u‖ ≤ s) →
        (∀ x ∈ γ.support, ∀ y ∈ γ.support,
          |(passageTime ω x y : ℝ) - μ.val (point y - point x)| ≤ (s : ℝ) ^ (3 / 4 : ℝ)) →
        ∀ x ∈ γ.support, ∃ d ∈ segment ℝ (point u) (point v),
          ‖point x - d‖ ≤ (s : ℝ) / Real.log s ^ M := by
  intro M hM
  obtain ⟨S, hS⟩ := eventually_atTop.mp
    ((pow_tube_eventually_scales M).and (hdir (1 / 10) M (by norm_num) hM))
  refine ⟨max 2 ⌈S⌉₊, le_max_left _ _, ?_⟩
  intro s hs ω u v γ hcost hchord _hchordUpper hradius hfit x hx
  have hsS : S ≤ (s : ℝ) :=
    (Nat.le_ceil S).trans (by exact_mod_cast (le_max_right 2 ⌈S⌉₊).trans hs)
  obtain ⟨⟨hs₂, hlog, hshort, hscale⟩, hdirS⟩ := hS s hsS
  have hs₀ : 0 < (s : ℝ) := by linarith only [hs₂]
  obtain ⟨i, hi, hilen⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  by_cases hend : i = γ.length
  · rw [hend, Walk.getVert_length] at hi
    subst x
    exact ⟨point v, right_mem_segment ℝ _ _, by
      rw [sub_self, norm_zero]
      exact div_nonneg hs₀.le (Real.rpow_nonneg hlog.le _)⟩
  let p := point x - point u
  let w := point v - point u
  have hp_le : ‖p‖ ≤ (s : ℝ) := by
    simpa only [p, hi] using hradius i (lt_of_le_of_ne hilen hend)
  by_cases hp : ‖p‖ ≤ (s : ℝ) ^ (9 / 10 : ℝ)
  · exact ⟨point u, left_mem_segment ℝ _ _, hp.trans hshort⟩
  have hpl := le_of_lt (lt_of_not_ge hp)
  have hp₀ : 0 < ‖p‖ := (Real.rpow_pos_of_pos hs₀ _).trans_le hpl
  have hw₀ : 0 < ‖w‖ := hs₀.trans_le hchord
  have hexcess := pow_tube_triangle_excess μ γ hcost hx hfit
  have hw : p + (point v - point x) = w := by dsimp only [p, w]; abel
  have hgap := pow_tube_unit_support_gap μ hC1 hw hp₀ hw₀ hexcess
  have hnormalGap : μ.val (‖p‖⁻¹ • p) -
      fderiv ℝ (fun z => μ.val z) (‖w‖⁻¹ • w) (‖p‖⁻¹ • p) ≤
        (s : ℝ) ^ (-(1 / 10) : ℝ) :=
    hgap.trans ((div_le_div_of_nonneg_left (by positivity)
      (Real.rpow_pos_of_pos hs₀ _) hpl).trans hscale)
  have hunit := hdirS (‖p‖⁻¹ • p) (‖w‖⁻¹ • w)
    (norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp hp₀))
    (norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp hw₀)) hnormalGap
  obtain ⟨d, hd, heq⟩ := pow_tube_segment_witness hw₀ hp₀ (hp_le.trans hchord)
  refine ⟨d, hd, ?_⟩
  rw [heq]
  calc
    _ ≤ (s : ℝ) * Real.log (s : ℝ) ^ (-M) :=
      mul_le_mul hp_le hunit (norm_nonneg _) hs₀.le
    _ = _ := by rw [Real.rpow_neg hlog.le, div_eq_mul_inv]

end FPPLattice
