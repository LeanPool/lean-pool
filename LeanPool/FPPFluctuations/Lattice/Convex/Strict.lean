/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict convexity and uniform bounds in the slope chart

Normalize two chart points onto the unit sphere to get a strict midpoint
inequality. Compactness gives the positive minimum of the second difference
(`scales.tex`, Lemma `scalelem`) and a uniform gap for subgradients
(`regularity.tex`, line 180).
-/

public section

namespace FPPLattice

open CurvatureVariance Filter Set
open scoped Topology

private theorem convex_norm_lt_one_of_mem_interior (μ : PtNorm 1) {z : Pt 1}
    (hz : z ∈ interior {x : Pt 1 | μ.val x ≤ 1}) : μ.val z < 1 := by
  have hz' : z ∈ {x : Pt 1 | μ.val x ≤ 1} := interior_subset hz
  have hle : μ.val z ≤ 1 := hz'
  refine lt_of_le_of_ne hle fun heq => ?_
  have hcont : Continuous fun a : ℝ => a • z := continuous_id.smul continuous_const
  have hpre : {a : ℝ | μ.val (a • z) ≤ 1} ∈ 𝓝 (1 : ℝ) := by
    change (fun a : ℝ => a • z) ⁻¹' {x : Pt 1 | μ.val x ≤ 1} ∈ 𝓝 (1 : ℝ)
    apply hcont.continuousAt.preimage_mem_nhds
    rw [one_smul]
    exact mem_interior_iff_mem_nhds.mp hz
  have hpre' := nhdsWithin_le_nhds (s := Ioi (1 : ℝ)) hpre
  obtain ⟨a, ha, hag⟩ := Filter.nonempty_of_mem (inter_mem hpre' self_mem_nhdsWithin)
  change μ.val (a • z) ≤ 1 at ha
  have hap : 1 < a := hag
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hap), heq, mul_one] at ha
  exact hap.not_ge ha

private theorem convex_slopeCost_pos (μ : PtNorm 1) (t : ℝ) : 0 < slopeCost μ t := by
  refine lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm fun hz => ?_)
  have h := congrArg (fun z : Pt 1 => z.fst) (μ.property _ hz)
  change (1 : ℝ) = 0 at h
  exact one_ne_zero h

theorem secondDiff_pos_of_strictConvex (μ : PtNorm 1)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) (t : ℝ) {u : ℝ} (hu : u ≠ 0) :
    0 < secondDiff μ t u := by
  let x := pt2 1 (t + u)
  let y := pt2 1 (t - u)
  let X := μ.val x
  let Y := μ.val y
  have hX : 0 < X := convex_slopeCost_pos μ (t + u)
  have hY : 0 < Y := convex_slopeCost_pos μ (t - u)
  have hsum : 0 < X + Y := add_pos hX hY
  let x₁ := X⁻¹ • x
  let y₁ := Y⁻¹ • y
  have hx₁ : μ.val x₁ = 1 := by
    dsimp only [x₁]
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hX)]
    exact inv_mul_cancel₀ hX.ne'
  have hy₁ : μ.val y₁ = 1 := by
    dsimp only [y₁]
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hY)]
    exact inv_mul_cancel₀ hY.ne'
  have hne : x₁ ≠ y₁ := by
    intro heq
    have hc := congrArg (fun z : Pt 1 => z.fst) heq
    change X⁻¹ * 1 = Y⁻¹ * 1 at hc
    simp only [mul_one] at hc
    have hxy : x = y := by
      have h := congrArg (X • ·) heq
      dsimp only [x₁, y₁] at h
      rw [← hc, smul_smul, smul_smul, mul_inv_cancel₀ hX.ne', one_smul, one_smul] at h
      exact h
    have hz := congrArg (fun z : Pt 1 => z.snd (0 : Fin 1)) hxy
    change t + u = t - u at hz
    exact hu (by linarith only [hz])
  have hadd : X / (X + Y) + Y / (X + Y) = 1 := by
    rw [← add_div, div_self hsum.ne']
  have hi := hS (show x₁ ∈ {z : Pt 1 | μ.val z ≤ 1} from hx₁.le)
    (show y₁ ∈ {z : Pt 1 | μ.val z ≤ 1} from hy₁.le) hne
    (div_pos hX hsum) (div_pos hY hsum) hadd
  have hlt := convex_norm_lt_one_of_mem_interior μ hi
  have hchart : x + y = (2 : ℝ) • pt2 1 t := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · change (1 : ℝ) + 1 = 2 * 1
      ring
    · apply PiLp.ext
      intro i
      change t + u + (t - u) = 2 * t
      ring
  have hnormalize (c : ℝ) (hc : c ≠ 0) : c / (X + Y) * c⁻¹ = (X + Y)⁻¹ := by
    field_simp
  dsimp only [x₁, y₁] at hlt
  rw [smul_smul, smul_smul, hnormalize X hX.ne', hnormalize Y hY.ne', ← smul_add, hchart,
    map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsum), map_smul_eq_mul,
    Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_inv_mul] at hlt
  have h := (div_lt_one hsum).mp hlt
  change 0 < (X + Y) / 2 - μ.val (pt2 1 t)
  linarith only [h]

private theorem convex_slopeCost_continuous (μ : PtNorm 1) : Continuous (slopeCost μ) := by
  apply (LipschitzWith.of_dist_le' (K := μ.val (pt2 0 1)) _).continuous
  intro x y
  simpa only [Real.dist_eq] using abs_slopeCost_sub_le μ x y

/-- scales.tex l.175: `d_t(ε)` has a positive minimum on a compact set of slopes. -/
theorem exists_le_secondDiff_of_strictConvex (μ : PtNorm 1)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) (T ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ T → c ≤ secondDiff μ t ε := by
  by_cases hT : 0 ≤ T
  · have hg := convex_slopeCost_continuous μ
    have hc : Continuous fun t : ℝ => secondDiff μ t ε :=
      (((hg.comp (continuous_id.add continuous_const)).add
        (hg.comp (continuous_id.sub continuous_const))).div_const 2).sub hg
    have hmem : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT, hT⟩
    obtain ⟨t₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, hmem⟩ hc.continuousOn
    exact ⟨secondDiff μ t₀ ε, secondDiff_pos_of_strictConvex μ hS t₀ hε.ne',
      fun t ht => hmin (abs_le.mp ht)⟩
  · exact ⟨1, zero_lt_one, fun t ht => (hT ((abs_nonneg t).trans ht)).elim⟩

private theorem convex_abs_subgradient_lt (μ : PtNorm 1)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) {t b : ℝ}
    (hb : ∀ s : ℝ, slopeCost μ t + b * (s - t) ≤ slopeCost μ s) :
    |b| < μ.val (pt2 0 1) := by
  let L := μ.val (pt2 0 1)
  have hsign (e : ℝ) (he : |e| = 1) : b * e < L := by
    by_contra! hle
    have hlinear (s : ℝ) (hs : 0 ≤ s) :
        slopeCost μ (t + e * s) = slopeCost μ t + L * s := by
      have h1 := hb (t + e * s)
      rw [add_sub_cancel_left, ← mul_assoc] at h1
      have h2 := (le_abs_self (slopeCost μ (t + e * s) - slopeCost μ t)).trans
        (abs_slopeCost_sub_le μ (t + e * s) t)
      rw [add_sub_cancel_left, abs_mul, he, abs_of_nonneg hs, one_mul] at h2
      have h3 := mul_le_mul_of_nonneg_right hle hs
      change _ ≤ L * s at h2
      linarith only [h1, h2, h3]
    have hnz : e ≠ 0 := by
      intro h
      rw [h, abs_zero] at he
      exact zero_ne_one he
    have hd := secondDiff_pos_of_strictConvex μ hS (t + e) hnz
    rw [secondDiff, add_sub_cancel_right, show t + e + e = t + e * 2 by ring,
      hlinear 2 (by norm_num)] at hd
    have hmid := hlinear 1 zero_le_one
    rw [mul_one, mul_one] at hmid
    linarith only [hd, hmid]
  have hneg : -b < L := by simpa only [mul_neg, mul_one] using hsign (-1) (by norm_num)
  exact abs_lt.mpr ⟨neg_lt_of_neg_lt hneg, by simpa only [mul_one] using hsign 1 (by norm_num)⟩

/-- regularity.tex l.180 (and lattice.tex eq. `vcoerc`): every subgradient `b` of `g` at `|t| ≤ T`
has `|b| ≤ μ(e₂) − κ`. -/
theorem exists_abs_subgradient_le_of_strictConvex (μ : PtNorm 1)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) (T : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, |t| ≤ T → ∀ b : ℝ,
      (∀ s : ℝ, slopeCost μ t + b * (s - t) ≤ slopeCost μ s) → |b| ≤ μ.val (pt2 0 1) - κ := by
  let L := μ.val (pt2 0 1)
  let S : Set (ℝ × ℝ) := Icc (-T) T ×ˢ Icc (-L) L ∩
    ⋂ s : ℝ, {p : ℝ × ℝ | slopeCost μ p.1 + p.2 * (s - p.1) ≤ slopeCost μ s}
  have hcompact : IsCompact S := by
    apply (isCompact_Icc.prod isCompact_Icc).inter_right
    refine isClosed_iInter fun s => isClosed_le ?_ continuous_const
    exact ((convex_slopeCost_continuous μ).comp continuous_fst).add
      (continuous_snd.mul (continuous_const.sub continuous_fst))
  have hmem (t b : ℝ) (ht : |t| ≤ T)
      (hb : ∀ s : ℝ, slopeCost μ t + b * (s - t) ≤ slopeCost μ s) : (t, b) ∈ S :=
    ⟨⟨abs_le.mp ht, abs_le.mp (convex_abs_subgradient_lt μ hS hb).le⟩, mem_iInter.mpr hb⟩
  by_cases hne : S.Nonempty
  · obtain ⟨p, hp, hmax⟩ := hcompact.exists_isMaxOn hne continuous_snd.abs.continuousOn
    have hp' : |p.2| < L := convex_abs_subgradient_lt μ hS (mem_iInter.mp hp.2)
    refine ⟨L - |p.2|, sub_pos.mpr hp', fun t ht b hb => ?_⟩
    have h := hmax (hmem t b ht hb)
    change |b| ≤ |p.2| at h
    change |b| ≤ L - (L - |p.2|)
    simpa only [sub_sub_cancel] using h
  · exact ⟨1, zero_lt_one, fun t ht b hb => (hne ⟨(t, b), hmem t b ht hb⟩).elim⟩

end FPPLattice
