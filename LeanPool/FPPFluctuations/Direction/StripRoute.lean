/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Direction.Defs
import LeanPool.FPPFluctuations.Strip.Metric
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Localization.Curves
import Mathlib.Tactic.Linarith

/-! # Cost and length estimates for near-optimal strip routes -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set Metric
open IsotropicVariance.Paper.Proofs.Localization
open scoped ENNReal

namespace FPPFluctuations.Direction

open FPPFluctuations.Strip

private theorem direction_strip_density_bounds {m M : ℝ} {σ : Pt 1 → ℝ}
    (hσ : DensityBounds m M σ) (n : ℝ) (x : Pt 1) :
    m ≤ (e1Slab (m := 1) 0 n).density M σ x ∧ (e1Slab (m := 1) 0 n).density M σ x ≤ M := by
  unfold Slab.density
  split_ifs
  · exact ⟨(hσ.lower x).trans (hσ.upper x), le_rfl⟩
  · exact ⟨hσ.lower x, hσ.upper x⟩

/-- Every point of a strip route lies within the cost upper bound divided by the lower density
bound of its source. -/
theorem direction_strip_radius_le {m M n a tol : ℝ} {σ : Pt 1 → ℝ}
    (hσ : DensityBounds m M σ) (hn : 0 ≤ n) (htol : 0 ≤ tol)
    {γ : RectifiableCurve (Pt 1)} (hγ : IsStripRoute M σ n a tol γ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (γ.toFun t) (pt 0 a) ≤ (M * n + tol) / m := by
  have hflat := (toTerminal_bounds hσ (pt_zero_mem_strip hn a)).2
  change flat M σ n a ≤ M * (n - 0) at hflat
  rw [sub_zero] at hflat
  have hc := hγ.2.2.2.trans (ENNReal.ofReal_le_ofReal (add_le_add_left hflat tol))
  rw [← hγ.1, dist_comm]
  exact dist_start_le hσ.pos (fun x => (direction_strip_density_bounds hσ n x).1)
    (add_nonneg (mul_nonneg hσ.upper_pos.le hn) htol) hc ht

private theorem direction_flat_le_terminal {m M n a : ℝ} {σ : Pt 1 → ℝ}
    (hσ : DensityBounds m M σ) (hn : 0 ≤ n) (w : terminal n) :
    flat M σ n a ≤ stripDist M σ n (pt 0 a) w := by
  apply ciInf_le _ w
  refine ⟨0, ?_⟩
  rintro _ ⟨v, rfl⟩
  have hv : Pt.lon (v : Pt 1) = n := v.property
  have hvS : (v : Pt 1) ∈ strip n := ⟨by rw [hv]; exact hn, hv.le⟩
  exact (mul_nonneg hσ.pos.le dist_nonneg).trans
    (mul_dist_le_stripDist hσ (pt_zero_mem_strip hn a) hvS)

/-- The strip cost to a route's endpoint is bounded by the cost to any terminal competitor
plus the route's allowed tolerance. -/
theorem direction_strip_terminal_cost_le {m M n a tol : ℝ} {σ : Pt 1 → ℝ}
    (hσ : DensityBounds m M σ) (hn : 0 ≤ n) (htol : 0 ≤ tol)
    {γ : RectifiableCurve (Pt 1)} (hγ : IsStripRoute M σ n a tol γ)
    {w : Pt 1} (hw : w ∈ terminal n) :
    stripDist M σ n (pt 0 a) (γ.toFun 1) ≤ stripDist M σ n (pt 0 a) w + tol := by
  have hflat := direction_flat_le_terminal (a := a) hσ hn ⟨w, hw⟩
  have hfin := cost_ne_top (fun x => (direction_strip_density_bounds hσ n x).2) γ
  have hpath : stripDist M σ n (pt 0 a) (γ.toFun 1) ≤
      (γ.cost (fun x => ENNReal.ofReal ((e1Slab 0 n).density M σ x))).toReal := by
    unfold stripDist Slab.passTime restrictedPassageTime
    apply ENNReal.toReal_mono hfin
    refine iInf_le_of_le γ (iInf_le_of_le hγ.1 (iInf_le_of_le rfl (iInf_le _ ?_)))
    simpa only [← strip_eq_set] using hγ.2.2.1
  have hnear := ENNReal.toReal_mono ENNReal.ofReal_ne_top hγ.2.2.2
  have hflat₀ : 0 ≤ flat M σ n a :=
    (mul_nonneg hσ.pos.le (show 0 ≤ n - Pt.lon (pt 0 a) by change 0 ≤ n - 0; rwa [sub_zero])).trans
      (toTerminal_bounds hσ (pt_zero_mem_strip hn a)).1
  rw [ENNReal.toReal_ofReal (add_nonneg hflat₀ htol)] at hnear
  linarith only [hpath, hnear, hflat]

/-- Every ordered triangle formed by a strip route's source and two later points has cost
excess at most the original route tolerance. -/
theorem direction_strip_ordered_defect {m M n a tol : ℝ} {σ : Pt 1 → ℝ}
    (hσ : DensityBounds m M σ) (hn : 0 ≤ n) (htol : 0 ≤ tol)
    {γ : RectifiableCurve (Pt 1)} (hγ : IsStripRoute M σ n a tol γ)
    {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc t 1) :
    stripDist M σ n (pt 0 a) (γ.toFun t) + stripDist M σ n (γ.toFun t) (γ.toFun u) ≤
      stripDist M σ n (pt 0 a) (γ.toFun u) + tol := by
  let δ := (e1Slab (m := 1) 0 n).density M σ
  let ρ := fun x => ENNReal.ofReal (δ x)
  have hρ : Measurable ρ := by
    apply Measurable.ennreal_ofReal
    unfold δ Slab.density
    exact Measurable.ite (measurableSet_le (continuous_infDist_pt _).measurable measurable_const)
      measurable_const hσ.measurable
  have hfin (η : RectifiableCurve (Pt 1)) : η.cost ρ ≠ ⊤ :=
    cost_ne_top (fun x => (direction_strip_density_bounds hσ n x).2) η
  have hsub {v w : ℝ} (hv : 0 ≤ v) (hvw : v ≤ w) (hw : w ≤ 1) :
      stripDist M σ n (γ.toFun v) (γ.toFun w) ≤
        ((γ.subcurve v w hv hvw hw).cost ρ).toReal := by
    unfold stripDist Slab.passTime restrictedPassageTime
    apply ENNReal.toReal_mono (hfin _)
    refine iInf_le_of_le _ (iInf_le_of_le (γ.subcurve_start hv hvw hw)
      (iInf_le_of_le (γ.subcurve_end hv hvw hw) (iInf_le _ ?_)))
    simpa only [← strip_eq_set] using
      subcurve_mem hγ.2.2.1 hv hvw hw
  have hsplit {v w y : ℝ} (hv : 0 ≤ v) (hvw : v ≤ w) (hwy : w ≤ y) (hy : y ≤ 1) :
      ((γ.subcurve v w hv hvw (hwy.trans hy)).cost ρ).toReal +
        ((γ.subcurve w y (hv.trans hvw) hwy hy).cost ρ).toReal =
          ((γ.subcurve v y hv (hvw.trans hwy) hy).cost ρ).toReal := by
    rw [← ENNReal.toReal_add (hfin _) (hfin _), γ.cost_subcurve_add hρ hv hvw hwy hy]
  have hp := hsplit le_rfl ht.1 hu.1 hu.2
  have hfull := hsplit le_rfl (ht.1.trans hu.1) hu.2 le_rfl
  rw [cost_subcurve_zero_one] at hfull
  have hleft := hsub le_rfl ht.1 ht.2
  have hmid := hsub ht.1 hu.1 hu.2
  have hright := hsub (ht.1.trans hu.1) hu.2 le_rfl
  have hnearterminal : (γ.cost ρ).toReal ≤ stripDist M σ n (pt 0 a) (γ.toFun 1) + tol := by
    have hflat := direction_flat_le_terminal (a := a) hσ hn ⟨γ.toFun 1, hγ.2.1⟩
    have hnonneg : 0 ≤ stripDist M σ n (pt 0 a) (γ.toFun 1) + tol :=
      add_nonneg ((mul_nonneg hσ.pos.le dist_nonneg).trans
        (mul_dist_le_stripDist hσ (pt_zero_mem_strip hn a) (hγ.2.2.1 1 ⟨zero_le_one, le_rfl⟩))) htol
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hγ.2.2.2.trans (ENNReal.ofReal_le_ofReal (add_le_add_left hflat tol)))).trans_eq
        (ENNReal.toReal_ofReal hnonneg)
  have htri := stripDist_triangle hσ (pt_zero_mem_strip hn a)
    (hγ.2.2.1 u ⟨ht.1.trans hu.1, hu.2⟩) (hγ.2.2.1 1 ⟨zero_le_one, le_rfl⟩)
  rw [hγ.1] at hleft
  linarith only [hp, hfull, hleft, hmid, hright, hnearterminal, htri]

end FPPFluctuations.Direction
