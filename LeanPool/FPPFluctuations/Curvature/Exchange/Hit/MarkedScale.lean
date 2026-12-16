/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Scale
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.ApiRadii
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import Mathlib.Tactic.Ring

/-! Scale comparisons and alignment of the row and hole boundaries at marked radii. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Beyond a threshold for the chosen hole, half the radius is an integral number of layers
and the hole radius is a dyadic number of layers. -/
theorem hit_mark_hole_alignment (h₀ h : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000)
    (j : ℕ) (hh : h = (2 : ℝ)⁻¹ ^ j) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ r ∈ markRadii h₀ k, ∃ s q : ℕ,
      0 < s ∧ (r : ℝ) = 2 * s * (k ^ 19 : ℕ) ∧ h * r = (2 : ℝ) ^ q * (k ^ 19 : ℕ) := by
  obtain ⟨k₀, hk₀⟩ := pow_dvd_of_mem_markRadii h₀ hh₀ hh₀' (j + 1)
  refine ⟨k₀, ?_⟩
  intro k hk r hr
  obtain ⟨p, _, hp, _, _⟩ := (mem_markRadii_iff h₀ k r).mp hr
  have hpR : (r : ℝ) = (2 : ℝ) ^ p * (k ^ 19 : ℕ) := by exact_mod_cast hp
  have hdvd := hk₀ k hk r hr 1 (Or.inl rfl) (2 ^ p) (by rw [hpR, one_mul, Nat.cast_pow]; norm_num)
  have hpow := Nat.le_of_dvd (by positivity : 0 < 2 ^ p) hdvd
  have hjp : j + 1 ≤ p := by
    by_contra! hlt
    exact (not_lt_of_ge hpow) (Nat.pow_lt_pow_right (by decide) hlt)
  refine ⟨2 ^ (p - 1), p - j, by positivity, ?_, ?_⟩
  · have heq : p = p - 1 + 1 := by omega
    rw [hpR]
    congr 1
    calc
      (2 : ℝ) ^ p = (2 : ℝ) ^ (p - 1 + 1) := congrArg (fun n : ℕ => (2 : ℝ) ^ n) heq
      _ = 2 * ((2 ^ (p - 1) : ℕ) : ℝ) := by simp only [pow_succ', Nat.cast_pow, Nat.cast_ofNat]
  · have heq : p = j + (p - j) := by omega
    rw [hh, hpR, heq, pow_add, ← mul_assoc, ← mul_assoc, ← mul_pow]
    norm_num

/-- The witness slack and transverse error, divided by the radius scales, are eventually
arbitrarily small. The growth estimate is CD-SWAP's landed w:growth. -/
theorem hit_mark_scales_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h₀ Cpl Bpl η : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000)
    (hC : 0 < Cpl) (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k,
      0 < scaleR μ r t ∧ 0 < scaleW μ r t ∧
      Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleR μ (k ^ 19 : ℕ) t ≤ η * scaleR μ r t ∧
      Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleW μ (k ^ 19 : ℕ) t ≤ η * scaleW μ r t := by
  obtain ⟨c, hc, hg⟩ := scaleR_growth F hU P hP μ hμ 1 le_rfl
  exact sep_mark_polylog μ h₀ Cpl Bpl η c hh₀ hh₀' hC hη hc
    (fun t ht l r hl hlr => ⟨(hg t ht l r hl hlr).1, (hg t ht l r hl hlr).2.2⟩)

/-- The lattice step and the option displacement are at most the transverse scale at a
sufficiently large marked radius. -/
theorem hit_mark_width_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) :
    ∀ᶠ k : ℕ in atTop, ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k,
      1 ≤ scaleW μ r t ∧ (respShift μ k t : ℝ) ≤ scaleW μ r t := by
  obtain ⟨c, hc, hg⟩ := scaleR_growth F hU P hP μ hμ 1 le_rfl
  have hkLarge : ∀ᶠ k : ℕ in atTop, c⁻¹ ≤ (k : ℝ) ^ (1 / 4 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hkLarge, sep_mark_window h₀ 2 1 hh₀ hh₀' (by norm_num) one_pos]
    with k hkc ⟨hk₂, hk⟩ t ht r hr
  have hLr := (hk r hr).1
  have hkL : (k : ℝ) ≤ (k : ℝ) ^ 19 := by
    exact_mod_cast Nat.le_self_pow (by decide : 19 ≠ 0) k
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hL₁ := hk₁.trans hkL
  have hLg := (hg t ht _ _ hL₁ (le_refl ((k : ℝ) ^ 19))).2.2
  have hLQ : 1 ≤ scaleR μ ((k : ℝ) ^ 19) t := calc
    1 = c * c⁻¹ := (mul_inv_cancel₀ hc.ne').symm
    _ ≤ c * (k : ℝ) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hkc hc.le
    _ ≤ c * ((k : ℝ) ^ 19) ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg k) hkL (by norm_num)) hc.le
    _ ≤ _ := hLg
  have hQmono := scaleR_mono μ (zero_lt_one.trans_le hL₁) hLr t
  have hWmono : scaleW μ ((k : ℝ) ^ 19) t ≤ scaleW μ r t :=
    pow_le_pow_left₀ (zero_le_one.trans hLQ) hQmono 2
  exact ⟨(one_le_pow₀ hLQ).trans hWmono, (Nat.floor_le (sq_nonneg _)).trans hWmono⟩

end FPPCurvature
