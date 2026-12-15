/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Strip.Defs
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.TimeConstant.Bounds
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Labels.Geometry
import Mathlib.Tactic.Linarith

/-! # Metric bounds in the strip and distance to the terminal line -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric
open IsotropicVariance.Infra
open scoped NNReal ENNReal

namespace FPPFluctuations.Strip

/-- The upper density bound is positive whenever the standing density bounds hold. -/
theorem DensityBounds.upper_pos {m M : ℝ} {σ : Pt 1 → ℝ} (hσ : DensityBounds m M σ) :
    0 < M :=
  hσ.pos.trans_le ((hσ.lower (pt 0 0)).trans (hσ.upper (pt 0 0)))

/-- `strip n = (e1Slab 0 n).set`. -/
theorem strip_eq_set (n : ℝ) : strip n = (e1Slab (m := 1) 0 n).set := by
  simp [strip, e1Slab, Paper.Slab.set, AffineIsometryEquiv.constVAdd]

private theorem stripDist_eq_extPassage {M n : ℝ} {σ : Pt 1 → ℝ}
    {x y : Pt 1} (hx : x ∈ strip n) (hy : y ∈ strip n) :
    stripDist M σ n x y = TimeConstant.passage (Infra.Slab.extDensity (e1Slab 0 n) M σ) x y := by
  rw [strip_eq_set] at hx hy
  exact Infra.Slab.passTime_eq_passageTime_extDensity _ _ _ hx hy

private theorem strip_extDensity_bounds {m M : ℝ} {σ : Pt 1 → ℝ}
    (hσ : DensityBounds m M σ) (n : ℝ) (x : Pt 1) :
    m ≤ Infra.Slab.extDensity (e1Slab 0 n) M σ x ∧ Infra.Slab.extDensity (e1Slab 0 n) M σ x ≤ M :=
      by
  refine ⟨?_, Infra.Slab.extDensity_le _ hσ.upper x⟩
  have hmM := (hσ.lower x).trans (hσ.upper x)
  by_cases hx : x ∈ (e1Slab 0 n).set
  · rw [Infra.Slab.extDensity_of_mem _ _ _ hx, Paper.Slab.density]
    split_ifs
    · exact hmM
    · exact hσ.lower x
  · rw [Infra.Slab.extDensity_of_notMem _ _ _ hx]
    exact hmM

/-- Eq. `ell` for `d`, upper half (straight connections, convexity). -/
theorem stripDist_le_mul_dist {m M : ℝ} {σ : Pt 1 → ℝ} (hσ : DensityBounds m M σ) {n : ℝ}
    {x y : Pt 1} (hx : x ∈ strip n) (hy : y ∈ strip n) : stripDist M σ n x y ≤ M * dist x y := by
  rw [stripDist_eq_extPassage hx hy]
  exact (TimeConstant.passage_bounds hσ.pos.le (strip_extDensity_bounds hσ n) x y).2

/-- Eq. `ell` for `d`, lower half. -/
theorem mul_dist_le_stripDist {m M : ℝ} {σ : Pt 1 → ℝ} (hσ : DensityBounds m M σ) {n : ℝ}
    {x y : Pt 1} (hx : x ∈ strip n) (hy : y ∈ strip n) : m * dist x y ≤ stripDist M σ n x y := by
  rw [stripDist_eq_extPassage hx hy]
  exact (TimeConstant.passage_bounds hσ.pos.le (strip_extDensity_bounds hσ n) x y).1

/-- The triangle inequality for `d` in the strip. -/
theorem stripDist_triangle {m M : ℝ} {σ : Pt 1 → ℝ} (hσ : DensityBounds m M σ) {n : ℝ}
    {x y z : Pt 1} (hx : x ∈ strip n) (hy : y ∈ strip n) (hz : z ∈ strip n) :
    stripDist M σ n x z ≤ stripDist M σ n x y + stripDist M σ n y z := by
  rw [stripDist_eq_extPassage hx hz, stripDist_eq_extPassage hx hy, stripDist_eq_extPassage hy hz]
  let ρ := fun w => ENNReal.ofReal (Infra.Slab.extDensity (e1Slab 0 n) M σ w)
  let B : ℝ≥0 := ⟨M, hσ.upper_pos.le⟩
  have hρ : Measurable ρ := (Infra.Slab.measurable_extDensity _ _ hσ.measurable).ennreal_ofReal
  have hb (w : Pt 1) : ρ w ≤ (B : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (strip_extDensity_bounds hσ n w).2
  have hFin := Measurability.passageTime_ne_top hb
  have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hFin x y, hFin y z⟩)
    (Measurability.passageTime_triangle hρ x y z)
  rwa [ENNReal.toReal_add (hFin x y) (hFin y z)] at ht

/-- Every point on the initial line belongs to a strip of nonnegative width. -/
theorem pt_zero_mem_strip {n : ℝ} (hn : 0 ≤ n) (a : ℝ) : pt 0 a ∈ strip n :=
  ⟨le_rfl, hn⟩

private theorem terminal_subset_strip {n : ℝ} (hn : 0 ≤ n) : terminal n ⊆ strip n := by
  intro y hy
  change Pt.lon y = n at hy
  change 0 ≤ Pt.lon y ∧ Pt.lon y ≤ n
  exact ⟨hy ▸ hn, hy.le⟩

private instance stripTerminalNonempty (n : ℝ) : Nonempty (terminal n) :=
  ⟨⟨pt n 0, rfl⟩⟩

private theorem bddBelow_terminal_dist {m M : ℝ} {σ : Pt 1 → ℝ}
    (hσ : DensityBounds m M σ) {n : ℝ} {x : Pt 1} (hx : x ∈ strip n) :
    BddBelow (range fun y : terminal n => stripDist M σ n x y) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact (mul_nonneg hσ.pos.le dist_nonneg).trans
    (mul_dist_le_stripDist hσ hx (terminal_subset_strip (hx.1.trans hx.2) y.property))

/-- `V` is bounded by the longitudinal gap, both ways. -/
theorem toTerminal_bounds {m M : ℝ} {σ : Pt 1 → ℝ} (hσ : DensityBounds m M σ) {n : ℝ}
    {x : Pt 1} (hx : x ∈ strip n) :
    m * (n - Pt.lon x) ≤ toTerminal M σ n x ∧ toTerminal M σ n x ≤ M * (n - Pt.lon x) := by
  have hn := hx.1.trans hx.2
  have hgap := sub_nonneg.mpr hx.2
  constructor
  · apply le_ciInf
    intro y
    have hy : Pt.lon (y : Pt 1) = n := y.property
    have hl := Proofs.Labels.le_dist_of_lon_sub hgap
      (show Pt.lon (y : Pt 1) - Pt.lon x = n - Pt.lon x by rw [hy])
    exact (mul_le_mul_of_nonneg_left hl hσ.pos.le).trans
      (mul_dist_le_stripDist hσ hx (terminal_subset_strip hn y.property))
  · let y : terminal n := ⟨Pt.mk n (Pt.tr x), rfl⟩
    have hy : dist x (y : Pt 1) = n - Pt.lon x := by
      apply (pow_left_inj₀ dist_nonneg hgap two_ne_zero).1
      rw [Proofs.Labels.dist_sq_of_lon_sub (u := x) (v := y) (n := n - Pt.lon x) rfl]
      change _ + ‖Pt.tr x - Pt.tr x‖ ^ 2 = _
      simp
    calc
      toTerminal M σ n x ≤ stripDist M σ n x y := ciInf_le (bddBelow_terminal_dist hσ hx) y
      _ ≤ M * dist x y := stripDist_le_mul_dist hσ hx (terminal_subset_strip hn y.property)
      _ = M * (n - Pt.lon x) := by rw [hy]

/-- `V` is 1-Lipschitz in `d`. -/
theorem toTerminal_le_add {m M : ℝ} {σ : Pt 1 → ℝ} (hσ : DensityBounds m M σ) {n : ℝ}
    {x y : Pt 1} (hx : x ∈ strip n) (hy : y ∈ strip n) :
    toTerminal M σ n x ≤ stripDist M σ n x y + toTerminal M σ n y := by
  have h : toTerminal M σ n x - stripDist M σ n x y ≤ toTerminal M σ n y := by
    apply le_ciInf
    intro z
    have hV : toTerminal M σ n x ≤ stripDist M σ n x z :=
      ciInf_le (bddBelow_terminal_dist hσ hx) z
    have ht := stripDist_triangle hσ hx hy (terminal_subset_strip (hx.1.trans hx.2) z.property)
    linarith only [hV, ht]
  linarith only [h]

end FPPFluctuations.Strip
