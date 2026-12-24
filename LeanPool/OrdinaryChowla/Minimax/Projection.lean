/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Raising.Inputs
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Projection onto the hull of the original waves

The words themselves are indexed by the naturals. Compactness in the
product topology gives a closest word on any finite initial interval.
We use the normalized real pairing and squared energy from the row model.
-/

@[expose] public section
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Chowla.Minimax
open Levels Entropy Entropy.Row

/-- Complex word on `N` positions. -/
abbrev Block (N : ℕ) := Fin N → ℂ

/-- Initial block of a word indexed by the natural numbers. -/
def front (N : ℕ) (x : Word) : Block N := fun i => x i.val

variable {N : ℕ}

theorem compact_hull (W : Waves) : IsCompact W.hull := by
  have hc : IsCompact {x : Word | ∀ i, x i ∈ Metric.closedBall (0 : ℂ) 1} :=
    isCompact_pi_infinite (s := fun _ : ℕ => Metric.closedBall (0 : ℂ) 1)
      (fun _ => isCompact_closedBall _ _)
  refine hc.of_isClosed_subset isClosed_closedConvexHull ?_
  exact fun _ hx i => by simpa using Waves.hull_bound hx i

theorem pair_re (x y : Block N) :
    (pair x y).re = avg (uniformLaw _) (fun i => (x i * conj (y i)).re) := by
  simp only [pair, cav, avg, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

theorem energy_nonneg (x : Block N) : 0 ≤ energy x :=
  avg_nonneg uniformLaw_nonneg fun _ => sq_nonneg _

theorem energy_bound (hN : 0 < N) {x : Block N} (hx : ∀ i, ‖x i‖ ≤ 1) : energy x ≤ 1 := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact avg_le uniformLaw_nonneg (sum_uniformLaw _) fun i =>
    (pow_le_pow_left₀ (norm_nonneg _) (hx i) 2).trans_eq (one_pow _)

theorem energy_comm (x y : Block N) : energy (x - y) = energy (y - x) := by
  unfold energy
  exact avg_congr fun _ => by rw [Pi.sub_apply, Pi.sub_apply, norm_sub_rev]

theorem energy_smul (x : Block N) (a : ℝ) : energy (a • x) = a ^ 2 * energy x := by
  simp only [energy, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_avg]

private theorem complex_step (x y : ℂ) (s : ℝ) :
    ‖x + s • y‖^2 = ‖x‖^2 + (2 * s) * (x * conj y).re + s ^ 2 * ‖y‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.real_smul, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem energy_step (x y : Block N) (s : ℝ) :
    energy (x + s • y) = energy x + (2 * s) * (pair x y).re + s ^ 2 * energy y := by
  simp only [energy, pair_re, Pi.add_apply, Pi.smul_apply, complex_step, avg_add, mul_avg]

private theorem variation {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ s : ℝ, 0 < s → s ≤ 1 → 0 ≤ 2 * s * a + s ^ 2 * b) : 0 ≤ a := by
  by_contra! ha
  let s := min 1 (-a / (b + 1))
  have hs : 0 < s := lt_min zero_lt_one (div_pos (neg_pos.mpr ha) (by positivity))
  have he := (le_div_iff₀ (by positivity : 0 < b + 1)).mp
    (show s ≤ -a / (b + 1) from min_le_right _ _)
  have h' : 0 ≤ s * (2 * a + s * b) := by linarith only [h s hs (min_le_left _ _)]
  linarith only [nonneg_of_mul_nonneg_right h' hs, he, hs, ha]

/-- Projection does not increase distance to any comparison in the hull. -/
theorem project (W : Waves) (x : Block N) :
    ∃ y ∈ W.hull, ∀ a ∈ W.hull,
      energy (front N y - front N a) ≤ energy (x - front N a) := by
  let f : Word → ℝ := fun y => energy (front N y - x)
  have hcont : Continuous f := by
    unfold f energy avg
    refine continuous_finsetSum _ fun i _ => ?_
    exact continuous_const.mul (((continuous_apply i.val).sub continuous_const).norm.pow 2)
  obtain ⟨y, hy, hmin⟩ := (compact_hull W).exists_isMinOn ⟨_, W.hull_zero⟩ hcont.continuousOn
  refine ⟨y, hy, ?_⟩
  intro a ha
  let v := front N y - x
  let d := front N a - front N y
  have hpair : 0 ≤ (pair v d).re := by
    refine variation (energy_nonneg d) fun s hs hs' => ?_
    have hc : (1 - s) • y + s • a ∈ W.hull :=
      convex_closedConvexHull hy ha (sub_nonneg.mpr hs') hs.le (by ring)
    have he : f ((1 - s) • y + s • a) = energy (v + s • d) := by
      unfold f
      apply congrArg energy
      funext i
      simp only [v, d, front, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    have hh : f y ≤ f ((1 - s) • y + s • a) := hmin hc
    rw [he, energy_step] at hh
    change energy v ≤ _ at hh
    linarith only [hh]
  have he : front N a - x = v + (1 : ℝ) • d := by
    rw [one_smul, add_comm]
    exact (sub_add_sub_cancel _ _ _).symm
  rw [energy_comm, energy_comm x, he, energy_step]
  change energy d ≤ _
  linarith only [hpair, energy_nonneg v]

end Chowla.Minimax
