/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Fold.OrbitDiam
public import LeanPool.C179Clock.C179Cover.ActualScalarNumeratorNull
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Appendix E: Native Guest Column Orbit. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane Metric Set A62U5.Deck
open scoped MatrixGroups UpperHalfPlane
noncomputable section

theorem original_guest_orbit_real_axis_closure
    (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    {D : ℝ} (hD : DiamLe Λ D) (h0 : 0 ≤ D) (v : ℍ) (x : ℝ) :
    (x : ℂ) ∈ closure (Set.range (fun g : Λ => ((g • v : ℍ) : ℂ))) := by
  apply Metric.mem_closure_iff.2
  intro ε hε
  let C := Real.sinh D + Real.cosh D
  have hC : 0 < C := add_pos_of_nonneg_of_pos (Real.sinh_nonneg_iff.2 h0) (Real.cosh_pos D)
  let y := (ε / 2) / C
  have hy : 0 < y := div_pos (half_pos hε) hC
  let z : ℍ := ⟨⟨x, y⟩, hy⟩
  obtain ⟨g, hg⟩ := orbit_net Λ hD z v
  have hnear : dist (g • v) z ≤ D := by simpa only [dist_comm] using hg
  have hball : dist ((g • v : ℍ) : ℂ) (z.center D) ≤ y * Real.sinh D :=
    UpperHalfPlane.dist_le_iff_dist_coe_center_le.1 hnear
  have hRe : ((z.center D : ℍ) : ℂ).re = (x : ℂ).re :=
    (UpperHalfPlane.center_re z D).trans rfl
  have hVert : dist (z.center D : ℂ) (x : ℂ) = y * Real.cosh D := by
    rw [Complex.dist_of_re_eq hRe]
    change dist (z.center D).im (x : ℂ).im = y * Real.cosh D
    rw [UpperHalfPlane.center_im, Complex.ofReal_im, Real.dist_eq, sub_zero]
    exact abs_of_pos (mul_pos hy (Real.cosh_pos D))
  have hyC : y * C = ε / 2 := div_mul_cancel₀ _ hC.ne'
  refine ⟨((g • v : ℍ) : ℂ), ⟨g, rfl⟩, ?_⟩
  rw [dist_comm]
  calc
    dist ((g • v : ℍ) : ℂ) (x : ℂ) ≤ dist ((g • v : ℍ) : ℂ) (z.center D) +
        dist (z.center D : ℂ) (x : ℂ) := dist_triangle _ _ _
    _ ≤ y * Real.sinh D + y * Real.cosh D := add_le_add hball hVert.le
    _ = y * C := (mul_add y (Real.sinh D) (Real.cosh D)).symm
    _ = ε / 2 := hyC
    _ < ε := by linarith

theorem actual_cleared_port_scale (z : ℍ) :
    clearedPort z.re z.im = (2 * z.im) • futurePort z := by
  have hn : 2 * z.im ≠ 0 := mul_ne_zero two_ne_zero z.im_ne_zero
  funext i
  fin_cases i
  · change z.re ^ 2 + z.im ^ 2 + 1 =
      (2 * z.im) * ((z.re ^ 2 + z.im ^ 2 + 1) / (2 * z.im))
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hn]
  · change 2 * z.re = (2 * z.im) * (z.re / z.im)
    rw [mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ z.im_ne_zero]
  · change z.re ^ 2 + z.im ^ 2 - 1 =
      (2 * z.im) * ((z.re ^ 2 + z.im ^ 2 - 1) / (2 * z.im))
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hn]

private theorem continuous_cleared_complex :
    Continuous (fun z : ℂ => clearedPort z.re z.im) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact ((Complex.continuous_re.pow 2).add (Complex.continuous_im.pow 2)).add continuous_const
  · exact continuous_const.mul Complex.continuous_re
  · exact ((Complex.continuous_re.pow 2).add (Complex.continuous_im.pow 2)).sub continuous_const

theorem original_guest_future_orbit_span
    (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    {D : ℝ} (hD : DiamLe Λ D) (h0 : 0 ≤ D) (v : ℍ) :
    Submodule.span ℝ (Set.range (fun g : Λ => futurePort (g • v))) = ⊤ := by
  let W := Submodule.span ℝ (Set.range (fun g : Λ => futurePort (g • v)))
  change W = ⊤
  have hClosed : IsClosed (W : Set CoverVector) := Submodule.isClosed_of_finiteDimensional W
  let P : ℂ → CoverVector := fun z => clearedPort z.re z.im
  have hSubset : Set.range (fun g : Λ => ((g • v : ℍ) : ℂ)) ⊆ P ⁻¹' (W : Set CoverVector) := by
    rintro _ ⟨g, rfl⟩
    change clearedPort (g • v).re (g • v).im ∈ W
    rw [actual_cleared_port_scale]
    exact W.smul_mem _ (Submodule.subset_span ⟨g, rfl⟩)
  have hBoundary (x : ℝ) : clearedPort x 0 ∈ W := by
    have hh := (closure_minimal hSubset (hClosed.preimage continuous_cleared_complex))
      (original_guest_orbit_real_axis_closure Λ hD h0 v x)
    change P (x : ℂ) ∈ W at hh
    simpa only [P, Complex.ofReal_re, Complex.ofReal_im] using hh
  apply top_unique
  intro e _
  have hsum :
      (-e 2) • clearedPort 0 0 + ((e 0 + e 2 + e 1) / 4) • clearedPort 1 0 +
        ((e 0 + e 2 - e 1) / 4) • clearedPort (-1) 0 ∈ W :=
    W.add_mem (W.add_mem (W.smul_mem _ (hBoundary 0)) (W.smul_mem _ (hBoundary 1)))
      (W.smul_mem _ (hBoundary (-1)))
  have he :
      (-e 2) • clearedPort 0 0 + ((e 0 + e 2 + e 1) / 4) • clearedPort 1 0 +
        ((e 0 + e 2 - e 1) / 4) • clearedPort (-1) 0 = e := by
    funext i
    fin_cases i <;>
      norm_num [clearedPort, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  exact he ▸ hsum

end
end C179Cover
