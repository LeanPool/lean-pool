/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Smooth.Integral

/-! # Iterating differentiation of a compactly indexed smooth family -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
universe u v
variable {E : Type u} {F : Type (max u v)} {H J Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [NormedAddCommGroup J] [NormedSpace ℝ J]
  {I : ModelWithCorners ℝ J H} [TopologicalSpace Y] [ChartedSpace H Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → Y → F} {x : E} {y : Y}
variable [IsManifold I ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
  {μ : Measure Y} {U : Set E} {K : Set Y} {w : Y → ℝ}

theorem compact_integral_nat (o : IsOpen U) (k : IsCompact K) (m : μ K ≠ ⊤)
    (b : Continuous w) (j : x ∈ U) (n : ℕ)
    (a : ∀ z ∈ U, ∀ y ∈ K, ContMDiffAt (𝓘(ℝ, E).prod I) 𝓘(ℝ, F) ∞ f.uncurry (z, y)) :
    ContDiffAt ℝ n (fun z => ∫ y in K, w y • f z y ∂μ) x := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffAt_zero]
    exact ⟨U,o.mem_nhds j,fun _ h =>
      (compact_derivative o k m b a h).continuousAt.continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨_,⟨U,o.mem_nhds j,fun _ h => compact_derivative o k m b a h⟩,?_⟩
    exact ih (F:=E →L[ℝ] F) (f:=fun r y => fderiv ℝ (fun z => f z y) r)
      fun z hz y hy => smooth_partial (a z hz y hy)

theorem compact_integral_smooth {Z : Type v} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {g : E → Y → Z} (o : IsOpen U) (k : IsCompact K) (m : μ K ≠ ⊤)
    (b : Continuous w) (j : x ∈ U)
    (a : ∀ z ∈ U, ∀ y ∈ K, ContMDiffAt (𝓘(ℝ, E).prod I) 𝓘(ℝ, Z) ∞ g.uncurry (z, y)) :
    ContDiffAt ℝ ∞ (fun z => ∫ y in K, w y • g z y ∂μ) x := by
  apply contDiffAt_infty.mpr
  intro n
  cases n with
  | zero =>
    rw [Nat.cast_zero,contDiffAt_zero]
    exact ⟨U,o.mem_nhds j,fun _ h =>
      (compact_derivative o k m b a h).continuousAt.continuousWithinAt⟩
  | succ n =>
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨_,⟨U,o.mem_nhds j,fun _ h => compact_derivative o k m b a h⟩,?_⟩
    exact compact_integral_nat (I:=I) (F:=E →L[ℝ] Z)
      (f:=fun r y => fderiv ℝ (fun z => g z y) r) o k m b j n
      fun z hz y hy => smooth_partial (a z hz y hy)

end
end LiYau
