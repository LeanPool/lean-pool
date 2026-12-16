/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.Speed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Applying the numerical displacement contraction to the cut costs of a near-minimizer. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The cut inequalities at the two halves and the full interval produce the displacement
recurrence.
-/
theorem compact_prefix_speed {μ : PtNorm 1} {t r L γ ρ E H C u ε b : ℝ} {N : ℕ}
    (hL : 0 < L) (hr : 0 < r) (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hE : 0 ≤ E) (hH : 0 ≤ H) (hC : 0 < C)
    (hQ : ∀ l : ℝ, L ≤ l → 0 < scaleR μ l t)
    (hbQ : ∀ l : ℝ, L ≤ l → b ≤ scaleR μ l t)
    (hg : ∀ l : ℝ, L ≤ l → scaleR μ (2 * l) t ≤ 2 * scaleR μ l t)
    (hiter : ∀ l : ℝ, L ≤ l → ∀ w₁ w₂ A₁ A₂ E₁ E₂ E₃ : ℝ,
      0 ≤ E₁ → 0 ≤ E₂ → 0 ≤ E₃ → |w₁| ≤ u * l → |w₂| ≤ u * l →
      (1 - ε) * profileK μ t l w₁ - E₁ ≤ A₁ → (1 - ε) * profileK μ t l w₂ - E₂ ≤ A₂ →
      A₁ + A₂ ≤ (1 + ε) * profileK μ t (2 * l) (w₁ + w₂) + E₃ + b →
      |w₁| / scaleW μ l t ≤ ρ * (|w₁ + w₂| / scaleW μ (2 * l) t) +
        C * (1 + (b + E₁ + E₂ + E₃) / scaleR μ l t))
    (Y : ℕ → ℝ) (S : ℕ → ℕ → ℝ)
    (hslope : ∀ i j : ℕ, i < j → j ≤ N →
      |Y j - Y i| ≤ u * (((j - i : ℕ) : ℝ) * L))
    (hNear : ∀ m : ℕ, 0 < m → 2 * m ≤ N → S 0 m + S m (2 * m) ≤ S 0 (2 * m) + b)
    (hlower : ∀ i j : ℕ, i < j → j ≤ N →
      let l := ((j - i : ℕ) : ℝ) * L
      (1 - ε) * profileK μ t l (Y j - Y i) -
        E * (1 + r / l) ^ γ * scaleR μ l t ≤ S i j)
    (hupper : ∀ m : ℕ, 0 < m → 2 * m ≤ N →
      let l := ((2 * m : ℕ) : ℝ) * L
      S 0 (2 * m) ≤ (1 + ε) * profileK μ t l (Y (2 * m) - Y 0) +
        E * (1 + r / l) ^ γ * scaleR μ l t)
    (hbase : ∀ m : ℕ, 0 < m → m ≤ N → N < 2 * m →
      |Y m - Y 0| / scaleW μ ((m : ℝ) * L) t ≤ H) :
    ∀ m : ℕ, 0 < m → m ≤ N →
      |Y m - Y 0| / scaleW μ ((m : ℝ) * L) t ≤
        (H + C * (2 + 4 * E) / (1 - ρ)) * (1 + r / ((m : ℝ) * L)) ^ γ := by
  let X := fun m : ℕ => |Y m - Y 0| / scaleW μ ((m : ℝ) * L) t
  refine compact_dyadic_speed hL hr hγ hρ hρ'
    (show 0 ≤ C * (2 + 4 * E) by positivity) hH le_rfl hbase ?_
  intro m hm hmN
  let l := (m : ℝ) * L
  let d := (1 + r / l) ^ γ
  let q := scaleR μ l t
  let E₁ := E * d * q
  let w₁ := Y m - Y 0
  let w₂ := Y (2 * m) - Y m
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hl : L ≤ l := le_mul_of_one_le_left hL.le hm₁
  have hlpos : 0 < l := hL.trans_le hl
  have hq : 0 < q := hQ l hl
  have hd : 1 ≤ d := Real.one_le_rpow (le_add_of_nonneg_right (div_nonneg hr.le hlpos.le)) hγ
  have hfull : ((2 * m : ℕ) : ℝ) * L = 2 * l := by simp only [l, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hhalf : 2 * m - m = m := by omega
  have hsum : w₁ + w₂ = Y (2 * m) - Y 0 := by dsimp [w₁, w₂]; ring
  have herror : E * (1 + r / (2 * l)) ^ γ * scaleR μ (2 * l) t ≤ 2 * E₁ := by
    have hd' : (1 + r / (2 * l)) ^ γ ≤ d := by
      apply Real.rpow_le_rpow (by positivity) _ hγ
      exact add_le_add le_rfl (div_le_div_of_nonneg_left hr.le hlpos (by linarith))
    calc
      _ ≤ E * d * (2 * q) := by
        have hq' := (hQ (2 * l) (by linarith)).le
        gcongr
        exact hg l hl
      _ = _ := by dsimp [E₁]; ring
  have hwl : |w₁| ≤ u * l := by simpa only [Nat.sub_zero, w₁, l] using hslope 0 m hm (by omega)
  have hwr : |w₂| ≤ u * l := by
    simpa only [hhalf, w₂, l] using hslope m (2 * m) (by omega) hmN
  have hlow₁ : (1 - ε) * profileK μ t l w₁ - E₁ ≤ S 0 m := by
    simpa only [Nat.sub_zero, l, w₁, E₁, d, q] using hlower 0 m hm (by omega)
  have hlow₂ : (1 - ε) * profileK μ t l w₂ - E₁ ≤ S m (2 * m) := by
    simpa only [hhalf, l, w₂, E₁, d, q] using hlower m (2 * m) (by omega) hmN
  have hupper' := hupper m hm hmN
  dsimp only at hupper'
  rw [hfull, ← hsum] at hupper'
  have hnear := hNear m hm hmN
  have hE₁ : 0 ≤ E₁ := by dsimp [E₁]; positivity
  have hineq := hiter l hl w₁ w₂ (S 0 m) (S m (2 * m)) E₁ E₁ (2 * E₁)
    hE₁ hE₁ (by positivity) hwl hwr hlow₁ hlow₂
    (by linarith only [hnear, hupper', herror])
  rw [hsum, ← hfull] at hineq
  have htolerance : b / q ≤ 1 := (div_le_one hq).mpr (hbQ l hl)
  have hratio : (b + E₁ + E₁ + 2 * E₁) / q = b / q + 4 * E * d := by
    dsimp only [E₁]
    field_simp [hq.ne']
    ring
  calc
    X m ≤ ρ * X (2 * m) + C * (1 + (b + E₁ + E₁ + 2 * E₁) / q) := hineq
    _ ≤ ρ * X (2 * m) + C * (2 + 4 * E) * d := by
      rw [hratio, mul_assoc C (2 + 4 * E) d]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (by nlinarith only [htolerance, hd]) hC.le)

end FPPCurvature
