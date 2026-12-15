/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.FixedBodyPlaneHardLimit
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10OriginalCompactCount
/-! # The fixed-body hard-hole law for compact convex bodies -/
public section
open Set MeasureTheory Filter C182Fredholm
open scoped ENNReal Pointwise Topology
namespace C181Broader
theorem actual_convex_native_hole_law {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F)
    (cA : Convex ℝ A) (cF : Convex ℝ F)
    (a0 : (0 : PhysicalSpace d) ∈ interior A) (f0 : (0 : PhysicalSpace d) ∈ interior F) :
    ∃ J > 0, ∀ (ρ : ℝ → Measure ℕ),
      (∀ R : ℝ, 1 ≤ R → ∀ n : ℕ, Integrable (fun k : ℕ => (k.choose n : ℝ)) (ρ R) ∧
       (∫ k : ℕ, (k.choose n : ℝ) ∂(ρ R)) = coefficient (volume.restrict (R • A))
         (eq10AngularCountKernel F) n) →
      (∀ R : ℝ, 1 ≤ R → 0 < (ρ R).real {0}) ∧
      Tendsto (fun R : ℝ => -Real.log ((ρ R).real {0}) / R^(d + 1)) atTop (𝓝 J) := by
  classical
  obtain ⟨act, _, _, J, _, hJ, action, _, hard, _⟩ :=
    fixedBody_printed_plane_hard_limit hd A F hA hF cA cF a0 f0
  refine ⟨J, hJ, ?_⟩
  intro ρ law
  have exactR (R : ℝ) (r : 1 ≤ R) := eq10Original_compact_count hd A F hA hF r (ρ R) (law R r)
  refine ⟨fun R r => (exactR R r).2.1, hard.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R r
  obtain ⟨I, e, _⟩ := exists_hilbertBasis (𝕜:=ℂ) (E:=Lp ℂ 2 ((volume : Measure (PhysicalSpace
    d)).restrict (R • A)))
  exact congrArg (fun t : ℝ => t / R^(d + 1)) (tendsto_nhds_unique (action R r e) ((exactR R r).2.2
    e))
end C181Broader
