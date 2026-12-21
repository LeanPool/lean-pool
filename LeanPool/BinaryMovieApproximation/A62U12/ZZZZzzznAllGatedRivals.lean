/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzmCompactBinLimit
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzjMarkedBins
public import LeanPool.BinaryMovieApproximation.A62U12.SGridOrder

/-! Supports the binary-movie formalization, beginning with `all_gates_bin_bound`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X) (b : X → Bool)
variable (g : X → X → ℝ) (hg : ∀ j i, g j i ∈ Icc 0 1)
local notation "P" => palmPass C b g hg
theorem all_gates_bin_bound {Λ B u s : ℝ} (hΛ : 1 ≤ Λ) (peak : ∀ i, exits C i ≤ Λ)
    (hu : 0 < u) (hs : 0 < s) (hl : 0 < B - s) (o : X) (ho : b o = false) (i : Inside b)
    (a : Inside b → X → ℝ) (ha : ∀ i e, a i e ∈ Icc 0 1) :
    (2 * B * (B - s) / (u * s ^ 2)) *
        (A62U12.gap (u * (∫ t in B..B + s, successDensity P a t))
            (u * (∫ t in B - s..B, successDensity P a t))) ^
          2 ≤
      price C b g hg Λ := by
  let Q := wetPass C b g hg
  let bin (l r v : ℝ) := u * (∫ t in l..r, successDensity (Q v) (fun i e => wet v (a i e)) t)
  let lb := fun v =>
    (2 * B * (B - s) / (u * s ^ 2)) * (A62U12.gap (bin B (B + s) v) (bin (B - s) B v)) ^ 2
  let rho := fun v => ∑ i, (Q v).a i
  let ub := fun v =>
    dissipation (smoothRival C v) / 2 + rho v * (1 + Real.log (Λ + |v|)) + 3 / 2
  have cr : Continuous rho := continuous_finsetSum _ fun i _ => wet_a_cont C b g hg i
  have cb (l r : ℝ) (hr : l ≤ r) : Continuous (bin l r) :=
    continuous_const.mul (wet_bin_cont C b g hg a l r hr)
  have cl : Continuous lb := by
    have h1 := cb B (B + s) (by linarith)
    have h2 := cb (B - s) B (by linarith)
    exact continuous_const.mul ((((h1.sqrt.sub h2.sqrt).max continuous_const)).pow 2)
  have nz : Λ + |(0 : ℝ)| ≠ 0 := by simp; linarith
  have cu : ContinuousAt ub 0 :=
    (((smooth_entropy_cont C).div_const 2).add
          (cr.continuousAt.mul
            (continuousAt_const.add
              ((continuous_const.add continuous_abs).continuousAt.log nz)))).add_const
      _
  have ineq (v : ℝ) (hv : 0 < v) : lb v ≤ ub v := by
    apply
      marked_adjacent_inverse (smoothRival C v) b (fun j i => wet v (g j i))
        (fun j i => wet_bounds _ _ (hg j i)) (show 1 ≤ Λ + |v| by linarith [abs_nonneg v])
        (smooth_peak C v Λ peak) hu hs hl _ (fun i e => wet_bounds _ _ (ha i e))
    · intro t ht j; exact wet_live C b g hg hv ht.1 o ho j
    · intro t ht; exact wet_success C b g hg hv (hl.le.trans ht.1) o ho i a ha
  have ne : NeBot (𝓝[>] (0 : ℝ)) := inferInstance
  have h0 : lb 0 ≤ ub 0 :=
    le_of_tendsto_of_tendsto (cl.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (cu.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0) ineq)
  simpa [lb, bin, ub, Q, rho, wet_pass_zero, smooth_zero, wet, price, pastIntensity] using h0
theorem required_entropy_from_signal {Λ B u s m : ℝ} (hΛ : 1 ≤ Λ) (peak : ∀ i, exits C i ≤ Λ)
    (hu : 0 < u) (hs : 0 < s) (hm : 0 < m) (hl : 2 * s ≤ B) (o : X) (ho : b o = false)
    (i : Inside b) (a : Inside b → X → ℝ) (ha : ∀ i e, a i e ∈ Icc 0 1)
    (low : u * (∫ t in B - s..B, successDensity P a t) ≤ u * m * s / 16)
    (high : 9 * (u * m * s) / 16 ≤ u * (∫ t in B..B + s, successDensity P a t)) :
    B ^ 2 * m / (2 * s) - 2 * pastIntensity C b g hg * (1 + Real.log Λ) - 3 ≤ dissipation C := by
  have h :=
    A62U12.edge_inverse_width hu hm hs hl low high
      (all_gates_bin_bound C b g hg hΛ peak hu hs (by linarith) o ho i a ha)
  unfold price at h; rw [show B ^ 2 * m / (2 * s) = 2 * (B ^ 2 * m / (4 * s)) by ring];
  linarith
end A62U12.Ideal
