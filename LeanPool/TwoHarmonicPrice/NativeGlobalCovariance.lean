/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeGlobalRow

/-! Joint covariations and a literal mean-square uniform left sum on each real prefix. -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal MeasureTheory Topology InnerProductSpace

namespace C201.AppendixB.Path
namespace Bridge

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 mΩ}

variable [Fintype ι] {X : ι → Proc Ω} {a : Cov Ω ι} {H G : Field Ω ι} {I Y : Proc Ω}

omit [IsFiniteMeasure P] in
theorem AllRows.mg (u : AllRows F P H X I) : Martingale I F P :=
  mg_of_cuts (fun t => (u t).mg)

omit [IsFiniteMeasure P] in
theorem AllRows.cont (u : AllRows F P H X I) : ∀ᵐ ω ∂P, Continuous (fun t => I t ω) :=
  continuous_of_cuts (fun n => (u n).cont)

omit [IsFiniteMeasure P] in
theorem AllRows.zero (u : AllRows F P H X I) : I 0 =ᵐ[P] 0 := by
  simpa only [cut, min_self] using (u 0).zero

omit [IsFiniteMeasure P] in
theorem AllRows.sq (u : AllRows F P H X I) (t : ℝ≥0) : MemLp (I t) 2 P := by
  simpa only [cut, min_self] using (u t).sq t

theorem AllRows.input (u : AllRows F P H X I) (x : VectorMG F P X a) (h : Regular F H)
    (j : ι) : Cross F P I (X j) (area (fun t ω => contract a H t ω j)) := by
  apply mg_of_cuts
  intro t
  have e := native_martingale_deterministic_stop ((u t).input x h j) t
  simpa only [cut, columns, min_assoc, min_self] using! e

theorem AllRows.pair (u : AllRows F P H X I) (v : AllRows F P G X Y) (x : VectorMG F P X a)
    (h : Regular F H) (g : Regular F G) : Cross F P I Y (area (pairField H (contract a G))) := by
  apply mg_of_cuts
  intro t
  simpa only [Cross, cut, min_self] using! (u t).pair (v t) x h g

omit [IsFiniteMeasure P] in
theorem AllRows.equation (u : AllRows F P H X I) (T : ℝ≥0) :
    Tendsto (fun n => ∫ ω, (nativeMartingaleUniformSum T H X (n + 1) ω - I T ω) ^ 2 ∂P) atTop
      (𝓝 0) := by
  have lim := (u T).approx T
  have v := (u T).sq T
  let g := (u T).gs
  let A (n : ℕ) := (g n T).toLp (grid T H X n T)
  let B := v.toLp (cut T I T)
  have e (n : ℕ) :
    dist (A n) B ^ 2 = ∫ ω, (nativeMartingaleUniformSum T H X (n + 1) ω - I T ω) ^ 2 ∂P := by
    rw [dist_eq_norm]
    refine (show ‖A n - B‖ ^ 2 = ∫ ω, ((A n - B) ω) ^ 2 ∂P from ?_).trans ?_
    · simpa only [L2.inner_def, Real.inner_apply, pow_two] using
        (real_inner_self_eq_norm_sq (A n - B)).symm
    · refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (A n) B, (g n T).coeFn_toLp, v.coeFn_toLp] with ω h₁ h₂ h₃
      rw [h₁]
      change (A n ω - B ω) ^ 2 = _
      rw [show A n ω = grid T H X n T ω from h₂, show B ω = cut T I T ω from h₃, grid,
        native_martingale_truncated_grid_terminal, cut, min_self]
  have d : Tendsto (fun n => dist (A n) B) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.mp lim
  simpa only [e, zero_pow (by decide : 2 ≠ 0)] using d.pow 2

end Bridge
end C201.AppendixB.Path
