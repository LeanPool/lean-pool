/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowPinCore
public import LeanPool.FPPFluctuations.Lattice.PowObstruct.Windows
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Lattice.PowObstruct.Average
import LeanPool.FPPFluctuations.Lattice.PowObstruct.Costs
import LeanPool.FPPFluctuations.Lattice.PowPinMonge

/-! The two finite averages yield the obstruction at a fixed length
(power.tex, lines 542–568). -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators

namespace FPPLattice

open CurvatureVariance

private theorem pow_obstruct_normalize {N R m : ℕ} {w c Q d : ℝ} (hw : 0 < w)
    (hm : 0 < (m : ℝ)) (hN : w / (128 * m) ≤ (N : ℝ)) (hR : w / 32 ≤ (R : ℝ))
    (hQ : 0 ≤ Q) (hd : d ^ 2 / 2 ≤ c / 2)
    (h : (N : ℝ) * (R : ℝ) * c ≤
      (N : ℝ) * (6 * m * Q + R * (d ^ 2 / 2)) + R * (4 * Q)) :
    (c / 2) * w ≤ 704 * m * Q := by
  have hn : 0 < (N : ℝ) := (div_pos hw (by positivity)).trans_le hN
  have hr : 0 < (R : ℝ) := (div_pos hw (by norm_num)).trans_le hR
  let A := (704 * (m : ℝ) * Q) / w
  have hA₁ : 6 * (m : ℝ) * Q ≤ (R : ℝ) * (192 * (m : ℝ) * Q / w) := by
    have hh := mul_le_mul_of_nonneg_right hR (show 0 ≤ 192 * (m : ℝ) * Q by positivity)
    rw [← mul_div_assoc, le_div_iff₀ hw]
    linarith only [hh, show w / 32 * (192 * (m : ℝ) * Q) = 6 * (m : ℝ) * Q * w by ring]
  have hA₂ : 4 * Q ≤ (N : ℝ) * (512 * (m : ℝ) * Q / w) := by
    have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < 128 * (m : ℝ))).mp hN)
      (show 0 ≤ 4 * Q by positivity)
    rw [← mul_div_assoc, le_div_iff₀ hw]
    linarith only [hh, show (N : ℝ) * (128 * (m : ℝ)) * (4 * Q) = N * (512 * (m : ℝ) * Q) by ring]
  have h₁ := mul_le_mul_of_nonneg_left hA₁ hn.le
  have h₂ := mul_le_mul_of_nonneg_left hA₂ hr.le
  have h₃ := mul_le_mul_of_nonneg_left hd (mul_nonneg hn.le hr.le)
  have he : (N : ℝ) * (R : ℝ) * A =
    (N : ℝ) * ((R : ℝ) * (192 * (m : ℝ) * Q / w)) +
      (R : ℝ) * ((N : ℝ) * (512 * (m : ℝ) * Q / w)) := by
    dsimp [A]
    ring
  have hh : (N : ℝ) * (R : ℝ) * (c / 2) ≤ (N : ℝ) * (R : ℝ) * A := by
    rw [he]
    nlinarith only [h, h₁, h₂, h₃]
  exact (le_div_iff₀ hw).mp (le_of_mul_le_mul_left hh (mul_pos hn hr))

theorem pow_obstruct_pointwise
    {P : Measure (Config 1)} [IsProbabilityMeasure P] {μ : PtNorm 1} {n : ℕ} (hn : 2 ≤ n)
    {t w lam H C E c d : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hw : 400 * (m : ℝ) ≤ w) (hH : 0 ≤ H) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hlam : 0 ≤ lam) (hLamMove : lam * m ≤ d) (hd : d ^ 2 / 2 ≤ c / 2) :
    let F k y ω := (powPinCost μ n t (deriv (slopeCost μ) t) lam k y ω).toReal
    (∀ k y, Integrable (F k y) P) →
    (∀ᵐ ω ∂P, ∀ k y : ℤ, ∃ z : ℝ, powPinCost μ n t (deriv (slopeCost μ) t) lam k y ω = z) →
    (∀ k : ℤ, |(k : ℝ)| ≤ w / 8 →
      ∃ V : Config 1 → ℝ, Integrable V P ∧ (∀ᵐ ω ∂P, 0 ≤ V ω) ∧
        (∫ ω, V ω ∂P) ≤ C * E ∧
        (∀ᵐ ω ∂P, ∀ y : ℤ, |(y : ℝ) - n * t| ≤ w / 8 → |F k y ω| ≤ V ω)) →
    (∀ r < powObstructSteps w m, ∀ q < powObstructPins w,
      let a := powObstructLeft (n * t) w + (q : ℤ)
      let k := powObstructStart w m r
      (∫ ω, powHuber H (F k a ω - F 0 a ω) ∂P) + c ≤
      ∫ ω, powHuber H (F (k - (m : ℤ)) (a - (m : ℤ)) ω - F 0 a ω) ∂P) →
    (c / 2) * w ≤ 704 * (m : ℝ) * (H * (C * E)) := by
  dsimp only
  intro hi hfin hsup hg
  let F k y ω := (powPinCost μ n t (deriv (slopeCost μ) t) lam k y ω).toReal
  let b := powObstructLeft (n * t) w
  let N := powObstructSteps w m
  let R := powObstructPins w
  let k := powObstructStart w m
  let a (q : ℕ) := b + (q : ℤ)
  let A r q := ∫ ω, powHuber H (F (k r) (a q) ω - F 0 (a q) ω) ∂P
  let B r q := ∫ ω, powHuber H (F (k r - (m : ℤ)) (a q - (m : ℤ)) ω - F 0 (a q) ω) ∂P
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hw₀ : 0 < w := by linarith only [hw, hm₁]
  have hN := pow_obstruct_steps_lower hm hw
  have hR := pow_obstruct_pins_lower (show 32 ≤ w by linarith only [hw, hm₁])
  have hk (r : ℕ) (hr : r ≤ N) := pow_obstruct_start_bounds hm hw hr
  have hkneg (r : ℕ) (hr : r ≤ N) : k r < 0 := by
    have h := (hk r hr).2
    change w / 100 ≤ -(k r : ℝ) at h
    exact_mod_cast (show (k r : ℝ) < 0 by linarith only [h, hw₀])
  have hy (q : ℕ) (hq : q < R) : |(a q : ℝ) - n * t| ≤ w / 8 :=
    pow_obstruct_pin_bounds (n * t) hw
      (show b - (m : ℤ) ≤ b + (q : ℤ) by omega)
      (show b + (q : ℤ) < b + (R : ℤ) by omega)
  obtain ⟨V0, hV0i, _, hV0μ, hV0dom⟩ := hsup 0 (by rw [Int.cast_zero, abs_zero]; positivity)
  have hEnd (r : ℕ) (hr : r ≤ N) (q : ℕ) (hq : q < R) : |A r q| ≤ 2 * H * (C * E) := by
    obtain ⟨V, hVi, _, hVμ, hVdom⟩ := hsup (k r) (hk r hr).1
    have h := pow_obstruct_huber_mean_abs_le P ((hi (k r) (a q)).sub (hi 0 (a q))) (hVi.add hV0i) hH
      (by
        filter_upwards [hVdom, hV0dom] with ω hω h₀
        exact (abs_sub _ _).trans (add_le_add (hω _ (hy q hq)) (h₀ _ (hy q hq))))
    change |A r q| ≤ H * ∫ ω, V ω + V0 ω ∂P at h
    rw [integral_add hVi hV0i] at h
    exact h.trans (by
      have hh := mul_le_mul_of_nonneg_left (add_le_add hVμ hV0μ) hH
      linarith only [hh])
  have hShift (r : ℕ) (hr : r < N) : (∑ q ∈ Finset.range R, (B r q - A (r + 1) q)) ≤
      6 * (m : ℝ) * (H * (C * E)) + R * (d ^ 2 / 2) := by
    obtain ⟨V, hVi, hVpos, hVμ, hVdom⟩ := hsup (k (r + 1)) (hk _ hr).1
    have h := pow_obstruct_terminal_sum_le P (hi (k (r + 1))) (hi 0) hVi hH b m R
      (by
        filter_upwards [hfin] with ω hω
        intro a b hab
        rcases hab.lt_or_eq with hab | rfl
        · exact pow_pin_monge μ n hn t (deriv (slopeCost μ) t) lam hlam ω hω
            _ _ _ _ (hkneg _ hr) hab
        · exact le_rfl)
      (by
        filter_upwards [hfin] with ω hω
        intro y
        have h := pow_pin_cost_abs_sub_le μ n hn t (deriv (slopeCost μ) t) lam hlam ω
          (k (r + 1)) (y - (m : ℤ)) y (hω _ _) (hω _ _)
        rw [Int.cast_sub, Int.cast_natCast, sub_sub_cancel_left, abs_neg, abs_of_nonneg (show (0 :
          ℝ) ≤ m by positivity)] at h
        exact h.trans hLamMove)
      (by
        filter_upwards [hVdom, hVpos] with ω hω hpos
        exact ⟨hpos, fun y hl hu => hω y (pow_obstruct_pin_bounds (n * t) hw hl hu)⟩)
    have hstep : k (r + 1) = k r - (m : ℤ) := pow_obstruct_start_succ w m r
    have h' : (∑ q ∈ Finset.range R, (B r q - A (r + 1) q)) ≤
        6 * H * (m : ℝ) * (∫ ω, V ω ∂P) + R * (d ^ 2 / 2) := by
      simpa only [A, B, a, ← hstep] using h
    have hh := mul_le_mul_of_nonneg_left hVμ (show 0 ≤ 6 * H * (m : ℝ) by positivity)
    linarith only [h', hh, show 6 * H * (m : ℝ) * (C * E) = 6 * (m : ℝ) * (H * (C * E)) by ring]
  apply pow_obstruct_normalize hw₀ (show 0 < (m : ℝ) by linarith only [hm₁]) hN hR (by positivity)
    hd
  refine pow_obstruct_telescope_le N R A B c _ _ hg hShift (fun q hq => ?_)
  have h₁ := (le_abs_self _).trans (hEnd N le_rfl q hq)
  have h₂ := (neg_le_abs _).trans (hEnd 0 (Nat.zero_le _) q hq)
  linarith only [h₁, h₂]

end FPPLattice
