/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LeanPool.FPPFluctuations.Lattice.C1.Chart
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Convex.Secant
import LeanPool.FPPFluctuations.Lattice.Convex.Strict
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Lattice.Symm
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Symmetry
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # The shape estimate in the regularity assembly -/

public section

namespace FPPLattice

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal Topology BigOperators

private theorem regAssembly_power_bound {u d a β : ℝ} (hu : 0 < u) (hd : 0 < d)
    (ha : 0 < a) (hβ : β < 1 / 2) (h : a * (u / d ^ 2) ^ β ≤ u / d) :
    d ≤ a⁻¹ ^ (1 - 2 * β)⁻¹ * u ^ ((1 - β) / (1 - 2 * β)) := by
  have hp : 0 < 1 - 2 * β := by linarith only [hβ]
  have huβ := Real.rpow_pos_of_pos hu β
  have hdβ := Real.rpow_pos_of_pos hd (2 * β)
  rw [Real.div_rpow hu.le (sq_nonneg d), ← Real.rpow_two d, ← Real.rpow_mul hd.le,
    ← mul_div_assoc] at h
  have hmul := (div_le_div_iff₀ hdβ hd).mp h
  have hquot : d ≤ u * d ^ (2 * β) / (a * u ^ β) :=
    (le_div_iff₀ (mul_pos ha huβ)).mpr (by simpa only [mul_comm d] using hmul)
  have hcancel := div_le_div_of_nonneg_right hquot hdβ.le
  have hdz : d / d ^ (2 * β) = d ^ (1 - 2 * β) := by
    rw [Real.rpow_sub hd, Real.rpow_one]
  rw [hdz] at hcancel
  have hrhs : u * d ^ (2 * β) / (a * u ^ β) / d ^ (2 * β) = a⁻¹ * u ^ (1 - β) := by
    rw [Real.rpow_sub hu, Real.rpow_one]
    field_simp [ha.ne', huβ.ne', hdβ.ne']
  rw [hrhs] at hcancel
  have hroot := (Real.le_rpow_inv_iff_of_pos hd.le (by positivity) hp).2 hcancel
  rw [Real.mul_rpow (inv_nonneg.mpr ha.le) (Real.rpow_nonneg hu.le _),
    ← Real.rpow_mul hu.le, ← div_eq_mul_inv] at hroot
  exact hroot

private theorem regAssembly_secondDiff (μ : PtNorm 1)
    (hstrict : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) {a β : ℝ} (ha : 0 < a)
    (hβ : β < 1 / 2)
    (hgrowth : ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s → a * s ^ β ≤ scaleR μ s t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, 0 < u → u ≤ δ →
      secondDiff μ t u ≤ a⁻¹ ^ (1 - 2 * β)⁻¹ * u ^ ((1 - β) / (1 - 2 * β)) := by
  let L : ℝ := max 1 (μ.val (pt2 0 1))
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨1 / L ^ 2, one_div_pos.mpr (pow_pos hL 2), ?_⟩
  intro t ht u hu huδ
  let d := secondDiff μ t u
  have hd : 0 < d := secondDiff_pos_of_strictConvex μ hstrict t hu.ne'
  have hLip : d ≤ L * u := by
    simpa only [abs_of_pos hu] using (secondDiff_le_mul_abs μ t u).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 (μ.val (pt2 0 1))) (abs_nonneg u))
  have huL := (le_div_iff₀ (pow_pos hL 2)).1 huδ
  have hs : 1 ≤ u / d ^ 2 := by
    rw [le_div_iff₀ (pow_pos hd 2), one_mul]
    calc
      d ^ 2 ≤ (L * u) ^ 2 := pow_le_pow_left₀ hd.le hLip 2
      _ = (u * L ^ 2) * u := by ring
      _ ≤ 1 * u := mul_le_mul_of_nonneg_right huL hu.le
      _ = u := one_mul _
  have hroot := Provider.scaleR_unique μ (div_pos hu (pow_pos hd 2)) t (u / d)
    (div_pos hu hd) (mul_secondDiff_sq_div_eq μ t hu hd)
  have h := hgrowth t ht (u / d ^ 2) hs
  rw [← hroot] at h
  exact regAssembly_power_bound hu hd ha hβ h

private theorem regAssembly_slopeCost_differentiableAt (μ : PtNorm 1) {α : ℝ}
    (hC1 : IsC1HolderOnCircle μ α) (t : ℝ) : DifferentiableAt ℝ (slopeCost μ) t := by
  have hchart : (fun s : ℝ => pt2 1 s) = fun s => pt2 1 0 + s • pt2 0 1 := by
    funext s
    apply ptCoord_injective
    funext k
    rw [ptCoord_add, ptCoord_smul]
    cases k <;> simp [ptCoord, pt2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hne : pt2 1 t ≠ 0 := by
    intro h
    have hh := congrFun (congrArg ptCoord h) none
    change (1 : ℝ) = 0 at hh
    exact one_ne_zero hh
  have hdiff : DifferentiableAt ℝ (fun s : ℝ => pt2 1 s) t := by
    rw [hchart]
    fun_prop
  have hnorm : DifferentiableAt ℝ (fun x => μ.val x) (pt2 1 t) := hC1.1 _ hne
  exact hnorm.comp t hdiff

private theorem regAssembly_abs_deriv_le (μ : PtNorm 1) (t : ℝ) :
    |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) := by
  rw [← Real.norm_eq_abs]
  apply norm_deriv_le_of_lip' (apply_nonneg _ _)
  filter_upwards with s
  simpa only [Real.norm_eq_abs] using abs_slopeCost_sub_le μ s t

private theorem regAssembly_deriv_holder (μ : PtNorm 1)
    (hd : ∀ t : ℝ, DifferentiableAt ℝ (slopeCost μ) t)
    {A δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    (hstep : ∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, 0 < u → u ≤ δ →
      secondDiff μ t u ≤ A * u ^ (α + 1)) :
    ∃ C : ℝ, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ α := by
  let L := μ.val (pt2 0 1)
  let M := max (4 * A) (2 * L / δ ^ α)
  have hL : 0 ≤ L := apply_nonneg _ _
  have hM : 0 ≤ M :=
    (div_nonneg (mul_nonneg (by norm_num) hL) (Real.rpow_nonneg hδ.le _)).trans (le_max_right _ _)
  have hordered (s t : ℝ) (hs : |s| ≤ 1) (ht : |t| ≤ 1) (hst : t < s) :
      |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ M * |s - t| ^ α := by
    let u := s - t
    have hu : 0 < u := sub_pos.mpr hst
    have htu : t + u = s := by dsimp [u]; ring
    rw [abs_of_pos hu]
    by_cases hshort : u ≤ δ
    · have hsec := abs_deriv_sub_deriv_le μ hu (hd t) (hd (t + u))
      rw [htu] at hsec
      calc
        _ ≤ 2 * (secondDiff μ t u + secondDiff μ s u) / u := hsec
        _ ≤ 2 * (A * u ^ (α + 1) + A * u ^ (α + 1)) / u :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (add_le_add (hstep t ht u hu hshort) (hstep s hs u hu hshort)) (by norm_num)) hu.le
        _ = 4 * A * u ^ α := by
          rw [show 2 * (A * u ^ (α + 1) + A * u ^ (α + 1)) =
            4 * A * u ^ (α + 1) by ring, mul_div_assoc, ← Real.rpow_sub_one hu.ne',
              add_sub_cancel_right]
        _ ≤ M * u ^ α :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hu.le _)
    · calc
        _ ≤ |deriv (slopeCost μ) s| + |deriv (slopeCost μ) t| := abs_sub _ _
        _ ≤ L + L := add_le_add (regAssembly_abs_deriv_le μ s) (regAssembly_abs_deriv_le μ t)
        _ = (2 * L / δ ^ α) * δ ^ α := by
          rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hδ _).ne', two_mul]
        _ ≤ M * δ ^ α :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hδ.le _)
        _ ≤ M * u ^ α := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hδ.le (le_of_not_ge hshort) hα.le) hM
  refine ⟨M, fun s hs t ht => ?_⟩
  rcases lt_trichotomy t s with hlt | rfl | hgt
  · exact hordered s t (abs_le.mpr hs) (abs_le.mpr ht) hlt
  · simp only [sub_self, abs_zero, Real.zero_rpow hα.ne', mul_zero, le_refl]
  · simpa only [abs_sub_comm t s, abs_sub_comm (deriv (slopeCost μ) t) (deriv (slopeCost μ) s)]
      using hordered t s (abs_le.mpr ht) (abs_le.mpr hs) hgt

/-- A scale power strictly between a quarter and a third improves the circle exponent. -/
theorem regAssembly_circle_of_scale_growth (μ : PtNorm 1)
    (hstrict : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (hswap : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 b a))
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b)))
    (hC1 : IsC1HolderOnCircle μ (1 / 2)) {a β : ℝ} (ha : 0 < a)
    (hβ : 1 / 4 < β) (hβ' : β < 1 / 3)
    (hgrowth : ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s → a * s ^ β ≤ scaleR μ s t) :
    ∃ ε : ℝ, 0 < ε ∧ IsC1HolderOnCircle μ (1 / 2 + ε) := by
  let α := β / (1 - 2 * β)
  have hp : 0 < 1 - 2 * β := by linarith only [hβ']
  have hα : 1 / 2 < α := (lt_div_iff₀ hp).mpr (by linarith only [hβ])
  have hα' : α ≤ 1 := (div_le_iff₀ hp).mpr (by linarith only [hβ'])
  have hexp : (1 - β) / (1 - 2 * β) = α + 1 := by
    calc
      _ = (β + (1 - 2 * β)) / (1 - 2 * β) := by rw [show 1 - β = β + (1 - 2 * β) by ring]
      _ = _ := by rw [add_div, div_self hp.ne']
  obtain ⟨δ, hδ, hstep⟩ := regAssembly_secondDiff μ hstrict ha (by linarith only [hβ']) hgrowth
  rw [hexp] at hstep
  have hd := regAssembly_slopeCost_differentiableAt μ hC1
  have hpos : 0 < α := by linarith only [hα]
  refine ⟨α - 1 / 2, sub_pos.mpr hα, ?_⟩
  rw [show (1 : ℝ) / 2 + (α - 1 / 2) = α by ring]
  exact isC1HolderOnCircle_of_slopeCost μ hpos hα' hswap hrefl (fun t _ => hd t)
    (regAssembly_deriv_holder μ hd hδ hpos hstep)

end FPPLattice
