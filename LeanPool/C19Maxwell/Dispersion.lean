/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMaxwellDerivation. -/
module

public import LeanPool.LatticeDiracDerivation.Core.C19Fourier
public import LeanPool.C19Maxwell.FaceDifferences
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! The full three-dimensional symbol. The finite stencil is not replaced by
a radial continuum dispersion. We use the existing C19 moment estimate. -/

@[expose] public section

namespace LeanEinstein.Wave
noncomputable section
open Filter Topology LeanDirac

/-- Real coordinates in the aligned face frame. -/
abbrev V := Fin 3 → ℝ

/-- Euclidean pairing of spatial triples. -/
def inner3 (x y : V) : ℝ := x 0*y 0 + x 1*y 1 + x 2*y 2

/-- Componentwise scalar multiplication. -/
def scale (r : ℝ) (x : V) : V := fun j => r*x j

/-- Continuum angular frequency from the second moment of C19. -/
def freq (k : V) : ℝ := Real.sqrt (c19QuadraticSymbol k)

theorem freq_sq (k : V) : freq k ^ 2 = 12 * inner3 k k := by
  unfold freq c19QuadraticSymbol inner3
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- The spatial symbol is bounded even at the corners of the Brillouin zone. -/
theorem symbol_ceiling (k : V) : c19TransportSymbol k ≤ 96 := by
  calc
    _ ≤ ∑ d, c19Weight d * 4 := by
      apply Finset.sum_le_sum
      intro d _
      apply mul_le_mul_of_nonneg_left _ (c19_weight_positive d).le
      rw [c19Character, normSq_one_sub_exp_I]
      linarith [Real.neg_one_le_cos (c19PhaseAngle k d)]
    _ = 96 := by norm_num [c19Weight, Fin.sum_univ_succ]

/-- Radius used only to bound the Taylor remainder along a fixed ray. -/
private def box (k : V) := |k 0| + |k 1| + |k 2|

theorem symbol_limit (k : V) :
    Tendsto (fun e : ℝ => c19TransportSymbol (scale e k) / e^2)
      (𝓝[≠] 0) (𝓝 (c19QuadraticSymbol k)) := by
  have b : 0 ≤ box k := by unfold box; positivity
  have ht : Tendsto (fun e : ℝ => e) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have small : ∀ᶠ e : ℝ in 𝓝[≠] 0, 2 * (|e| * box k) ≤ 1 := by
    have s : Tendsto (fun e : ℝ => 2 * (|e| * box k)) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (ht.abs.mul_const (box k)).const_mul 2
    exact s.eventually (ge_mem_nhds (by norm_num))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have top : Tendsto (fun e : ℝ => 40 * box k ^ 4 * e^2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (ht.pow 2).const_mul (40 * box k ^ 4)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [small, self_mem_nhdsWithin] with e he hn
  have nz : e ≠ 0 := hn
  have hb (j : Fin 3) : |scale e k j| ≤ |e| * box k := by
    rw [scale, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    unfold box
    fin_cases j <;> simp <;> linarith [abs_nonneg (k 0), abs_nonneg (k 1), abs_nonneg (k 2)]
  have rem := c19_spatial_remainder_bound (scale e k) _ (by positivity) hb he
  have eq : c19TransportSymbol (scale e k) / e^2 - c19QuadraticSymbol k =
      c19SpatialRemainder (scale e k) / e^2 := by
    unfold c19SpatialRemainder c19QuadraticSymbol scale
    field_simp
  rw [Real.norm_eq_abs, eq, abs_div, abs_of_pos (sq_pos_of_ne_zero nz),
    div_le_iff₀ (sq_pos_of_ne_zero nz)]
  convert rem using 1
  rw [mul_pow, show |e| ^ 4 = e ^ 4 by simpa using (Even.pow_abs (show Even 4 by decide) e)]
  ring

/-- Fixed native time step. -/
abbrev tick : ℝ := ApprovedLight.step

/-- Signed continuation across zero for differentiation. Physical refinement has e > 0. -/
def phaseStep (k : V) (e : ℝ) :=
  2 * Real.arcsin (tick / 2 * (e * Real.sqrt (c19TransportSymbol (scale e k) / e^2)))

private theorem root_sq (k : V) (e : ℝ) :
    (e * Real.sqrt (c19TransportSymbol (scale e k) / e^2))^2 =
      c19TransportSymbol (scale e k) := by
  by_cases he : e = 0
  · subst e
    rw [show scale 0 k = fun _ => 0 by funext j; simp [scale], c19_transport_symbol_zero]
    simp
  rw [mul_pow, Real.sq_sqrt (div_nonneg (c19_transport_symbol_nonnegative _) (sq_nonneg e))]
  field_simp

theorem phase_exact (k : V) (e : ℝ) :
    2*(1-Real.cos (phaseStep k e)) = tick^2 * c19TransportSymbol (scale e k) := by
  let x := tick / 2 * (e * Real.sqrt (c19TransportSymbol (scale e k) / e^2))
  have hx : x^2 = tick^2 * c19TransportSymbol (scale e k) / 4 := by
    unfold x
    rw [mul_pow, root_sq]
    ring
  have b : x^2 ≤ 1 := by
    rw [hx]; norm_num [tick, ApprovedLight.step]; linarith [symbol_ceiling (scale e k)]
  change 2*(1-Real.cos (2*Real.arcsin x)) = _
  rw [Real.cos_two_mul_eq_one_sub, Real.sin_arcsin (by nlinarith) (by nlinarith)]
  linarith

theorem phase_derivative (k : V) :
    HasDerivAt (phaseStep k) (tick * freq k) 0 := by
  let f := fun e : ℝ => e * Real.sqrt (c19TransportSymbol (scale e k) / e^2)
  have hf : HasDerivAt f (freq k) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    apply (symbol_limit k).sqrt.congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    have hn : e ≠ 0 := he
    simp [f, smul_eq_mul, hn]
  have ha : HasDerivAt Real.arcsin 1 (tick / 2 * f 0) := by
    simpa [f] using (Real.hasDerivAt_arcsin (x:=0) (by norm_num) (by norm_num))
  have h := (ha.comp (h := fun e => tick / 2 * f e) 0 (hf.const_mul (tick / 2))).const_mul 2
  rw [show 2 * (1 * (tick / 2 * freq k)) = tick * freq k by ring] at h
  exact h

end
end LeanEinstein.Wave
