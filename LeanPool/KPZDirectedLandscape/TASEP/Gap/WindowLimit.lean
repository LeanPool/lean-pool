/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Gap.FiniteVoid2
public import LeanPool.KPZDirectedLandscape.TASEP.Basis.Entries
import LeanPool.KPZDirectedLandscape.TASEP.Marginal.Normalization
import Mathlib.Probability.ConditionalProbability

/-! The finite signed gap determinant converges entrywise after rebasing.
The site gauge cancels on the complementary determinant. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology Matrix

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem tendsto_gap_det_of_entries {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ℤ → Matrix ι ι ℝ) (A : Matrix ι ι ℝ)
    (h : ∀ i j, Tendsto (fun U => M U i j) atTop (𝓝 (A i j))) :
    Tendsto (fun U => (M U).det) atTop (𝓝 A.det) := by
  simp only [Matrix.det_apply]
  refine tendsto_finsetSum _ fun σ _ => tendsto_const_nhds.smul ?_
  exact tendsto_finsetProd _ fun i _ => h (σ i) i

open Classical in
private theorem det_gap_gauge_cancel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℤ) (A : Matrix ι ι ℝ) :
    (1 - Matrix.of (fun i j => (2 : ℝ) ^ (x i - x j) * A i j)).det = (1 - A).det := by
  let d (i : ι) := (2 : ℝ) ^ x i
  let c (i : ι) := (2 : ℝ) ^ (-x i)
  have hc (i : ι) : d i * c i = 1 := by
    dsimp only [d, c]
    rw [← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
  let M := Matrix.of fun i j => c j * (1 - A) i j
  have hm : (1 - Matrix.of (fun i j => (2 : ℝ) ^ (x i - x j) * A i j)) =
      Matrix.of (fun i j => d i * M i j) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.of_apply, M]
    rw [← mul_assoc]
    have hdc : d i * c j = (2 : ℝ) ^ (x i - x j) := by
      dsimp only [d, c]
      rw [← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), sub_eq_add_neg]
    rw [← hdc, mul_sub]
    by_cases hij : i = j
    · subst j
      simp only [hc, Matrix.one_apply_eq, one_mul]
    · simp only [Matrix.one_apply_ne hij, mul_zero]
  rw [hm, Matrix.det_mul_column]
  dsimp only [M]
  rw [Matrix.det_mul_row, ← mul_assoc, ← Finset.prod_mul_distrib]
  simp only [hc, Finset.prod_const_one, one_mul]

open Classical in
theorem bfps_gap_window_det {N m : ℕ} (t : ℝ≥0) (y : Config N)
    (labels : Fin m ↪ Fin N) (a : Fin m → ℝ) (L : ℤ)
    (hL : ∀ j : Fin N, L ≤ y.val j - (N : ℤ)) :
    let K := fun u v : ↥(gapWindow a L) =>
      biorthogonalKernel t y (labels u.val.1, u.val.2) (labels v.val.1, v.val.2)
    (law t y).real {x | ∀ i, a i < (x.val (labels i) : ℝ)} =
      (1 - Matrix.of K).det := by
  dsimp only
  let I := ↥(gapWindow a L)
  let site (u : I) := (labels u.val.1, u.val.2)
  let K : Matrix I I ℝ := Matrix.of fun u v => biorthogonalKernel t y (site u) (site v)
  let A : Matrix I I ℝ := Matrix.of fun u v => (2 : ℝ) ^ (u.val.2 - v.val.2) * K u v
  let F (U : ℤ) : Matrix I I ℝ :=
    if hu : ∀ i, ⌊a i⌋ ≤ U then
      if hz : rectangleSignedMass L U (bfpsTerminal t y) ≠ 0 then
        let e := gapRectangleEmbedding labels a (L := L) hu
        let D := signedLayerKernel rectangleB (rectangleC (bfpsTerminal t y)) (1 - rectangleW)
          rectangle_one_sub_W_det_ne_zero (rectangle_moment_det_ne_zero _ hz)
        D.submatrix e e
      else 0
    else 0
  have hU := eventually_gapRectangle_upper a
  have hZ : ∀ᶠ U : ℤ in atTop, rectangleSignedMass L U (bfpsTerminal t y) ≠ 0 :=
    eventually_bfps_normalizer_ne_zero t y L hL
  have hF (u v : I) : Tendsto (fun U => F U u v) atTop (𝓝 (A u v)) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    have hu : L ≤ (site u).2 := (mem_gapWindow.mp u.property).1
    have hv : L ≤ (site v).2 := (mem_gapWindow.mp v.property).1
    filter_upwards [hU, hZ, eventually_rectangle_kernel_close t y hL (site u) (site v)
      hu hv hδ] with U hUp hZn hc
    obtain ⟨_, _, _, _, hc⟩ := hc
    rw [Real.dist_eq]
    dsimp only [F]
    rw [dite_eq_left hUp, dite_eq_left hZn]
    exact hc
  have hdet := tendsto_gap_det_of_entries (fun U => 1 - F U) (1 - A)
    (fun u v => tendsto_const_nhds.sub (hF u v))
  have heq : (fun U : ℤ => (1 - F U).det) =ᶠ[atTop]
      (fun U => rectangleGapWeight t y labels a L U / rectangleSignedMass L U (bfpsTerminal t y))
        := by
    filter_upwards [hU, hZ] with U hUp hZn
    dsimp only [F]
    rw [dite_eq_left hUp, dite_eq_left hZn]
    exact (rectangle_gap_weight_div t y labels a hUp hZn).symm
  have hlim := tendsto_nhds_unique (tendsto_rectangle_gap_weight_div t y labels a L hL)
    (hdet.congr' heq)
  exact hlim.trans (det_gap_gauge_cancel (fun u : I => u.val.2) K)

end KPZDirectedLandscape.TASEP
