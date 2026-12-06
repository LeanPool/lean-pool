/-
Copyright (c) 2026 Lasse Rempe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lasse Rempe
-/
module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Abel

/-!
# Limits of approximations on expanding neighbourhoods

The approximating functions need only eventually be holomorphic near each point.
The same estimate applies to the entire approximation stages used in the dynamical
constructions.
-/

@[expose] public section

open Set Metric Filter
open scoped Topology

namespace ComplexApproximation

/-- The initial map plus the sum of the successive corrections. -/
noncomputable def correctionLimit (F : ℕ → ℂ → ℂ) (z : ℂ) : ℂ :=
  F 0 z + ∑' n, (F (n + 1) z - F n z)

theorem tendstoUniformlyOn_correctionLimit (F : ℕ → ℂ → ℂ) (A : Set ℂ)
    (ε : ℕ → ℝ) (hε : Summable ε)
    (hbound : ∀ᶠ n : ℕ in atTop, ∀ z ∈ A, ‖F (n + 1) z - F n z‖ ≤ ε n) :
    TendstoUniformlyOn F (correctionLimit F) atTop A := by
  have hsum := tendstoUniformlyOn_tsum_nat_eventually hε hbound
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hsum δ hδ] with n hn z hz
  have H := hn z hz
  have htel : ∑ i ∈ Finset.range n, (F (i + 1) z - F i z) = F n z - F 0 z :=
    Finset.sum_range_sub (fun i => F i z) n
  rw [htel] at H
  have heq : (∑' i, (F (i + 1) z - F i z)) - (F n z - F 0 z) =
      correctionLimit F z - F n z := by unfold correctionLimit; abel
  simpa only [dist_eq_norm, heq] using H

theorem exists_entire_limit_of_eventually_holomorphic_corrections
    (F : ℕ → ℂ → ℂ)
    (hhol : ∀ z : ℂ, ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧
      ∀ᶠ n : ℕ in atTop, DifferentiableOn ℂ (F n) V)
    (hlocal : ∀ z : ℂ, ∃ A ∈ 𝓝 z, ∃ ε : ℕ → ℝ, Summable ε ∧
      ∀ᶠ n : ℕ in atTop, ∀ w ∈ A, ‖F (n + 1) w - F n w‖ ≤ ε n) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ TendstoLocallyUniformly F f atTop := by
  have hconv : TendstoLocallyUniformly F (correctionLimit F) atTop := by
    apply tendstoLocallyUniformly_of_forall_exists_nhds
    intro z
    obtain ⟨A, hA, ε, hε, hbound⟩ := hlocal z
    exact ⟨A, hA, tendstoUniformlyOn_correctionLimit F A ε hε hbound⟩
  refine ⟨correctionLimit F, ?_, hconv⟩
  intro z
  obtain ⟨V, hV, hzV, hFV⟩ := hhol z
  exact (hconv.tendstoLocallyUniformlyOn.differentiableOn hFV hV).differentiableAt
    (hV.mem_nhds hzV)

theorem limit_error_le_tsum {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hconv : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 (f z)))
    (ε : ℕ → ℝ) (hε : Summable ε) (k : ℕ) (A : Set ℂ)
    (hbound : ∀ n ≥ k, ∀ z ∈ A, ‖F (n + 1) z - F n z‖ ≤ ε n) :
    ∀ z ∈ A, ‖f z - F k z‖ ≤ ∑' m, ε (k + m) := by
  intro z hz
  have htail : Tendsto (fun m => F (k + m) z) atTop (𝓝 (f z)) :=
    (hconv z).comp (by simpa only [Nat.add_comm] using tendsto_add_atTop_nat k)
  have hsum : Summable (fun m => ε (k + m)) := hε.comp_injective (add_right_injective k)
  have hdist : ∀ m, dist (F (k + m) z) (F (k + (m + 1)) z) ≤ ε (k + m) := by
    intro m
    simpa only [dist_eq_norm, norm_sub_rev, Nat.add_assoc] using hbound (k + m) (by omega) z hz
  have H := dist_le_tsum_of_dist_le_of_tendsto₀ (fun m => ε (k + m)) hdist hsum htail
  simpa only [Nat.add_zero, dist_eq_norm, norm_sub_rev] using H

end ComplexApproximation
