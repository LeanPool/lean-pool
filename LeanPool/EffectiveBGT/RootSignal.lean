/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootPeak

/-! If the transported covariance has small norm then the active energy
is small. Constants here are independent of both walk speeds. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Spectral Equiv Finset

variable {r : ℝ}

theorem tiny_pow (rp : 0 < r) (small : 10000 * r ≤ 1) {i j : ℕ} (lt : i < j) :
    10000 * r ^ j ≤ r ^ i := by
  have t := pow_le_pow_of_le_one rp.le (by linarith : r ≤ 1) lt
  rw [pow_succ'] at t
  linarith only [mul_le_mul_of_nonneg_left t (by norm_num : (0 : ℝ) ≤ 10000),
    mul_le_mul_of_nonneg_right small (show 0 ≤ r ^ i by positivity)]

theorem tiny_mono (rp : 0 < r) (small : 10000 * r ≤ 1) {i j : ℕ} (le : i ≤ j) :
    r ^ j ≤ r ^ i := pow_le_pow_of_le_one rp.le (by linarith) le

theorem interior {x y : ℝ} (rp : 0 < r) (small : 10000 * r ≤ 1)
    (xn : 0 ≤ x) (le : x ^ 2 / 8 + r ^ 6 * y ^ 2 - r ^ 20 * x - r ^ 20 ≤ x * (3 * r ^ 5)) :
    x ≤ 1 / 10 ∧ y ≤ 1 / 10 := by
  have m := tiny_mono rp small (by decide : 5 ≤ 20)
  have n := tiny_mono rp small (by decide : 10 ≤ 20)
  have e : x ^ 2 / 16 + r ^ 6 * y ^ 2 ≤ 65 * r ^ 10 := by
    linarith only [le, mul_le_mul_of_nonneg_right m xn, n, sq_nonneg (x - 32 * r ^ 5)]
  have l : 10000 * r ^ 10 ≤ r ^ 1 := tiny_pow rp small (by decide)
  have h : 10000 * r ^ 10 ≤ r ^ 7 := tiny_pow rp small (by decide)
  rw [pow_one] at l
  rw [pow_succ] at h
  constructor
  · have a := mul_nonneg (show 0 ≤ r ^ 6 by positivity) (sq_nonneg y)
    nlinarith only [e, a, l, small]
  apply le_of_sq_le_sq _ (by norm_num)
  apply le_of_mul_le_mul_left _ (show 0 < r ^ 6 by positivity)
  linarith only [e, h, sq_nonneg x, mul_le_mul_of_nonneg_left small (show 0 ≤ r ^ 6 by positivity),
    show 0 ≤ r ^ 6 by positivity]

namespace System
variable {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → ℝ} {a b τ θ p d : ℝ}
  (M : System v a b τ) {g : Perm ι} {z : ι → ℝ}

theorem close (rp : 0 < r) (j : M.J ≤ 8 * r ^ 10) : len (M.f - v) ≤ 3 * r ^ 5 := by
  apply le_of_sq_le_sq _ (by positivity)
  unfold J at j
  linarith only [j, M.ep, M.fp, show 0 ≤ r ^ 10 by positivity]

theorem low_energy (rp : 0 < r) (small : 10000 * r ≤ 1) (j : M.J ≤ 8 * r ^ 10)
    (sz : len z ≤ 1 / 10)
    (peak : len z ^ 2 / 8 + r ^ 6 * len (jump M.f g) ^ 2 - r ^ 20 * len z - r ^ 20 ≤
      z ⬝ᵥ shift g *ᵥ (M.f - v))
    (low : M.lap g z (M.primal (r ^ 6)) ≤ r ^ 20) : M.E ≤ r ^ 14 := by
  have e := (abs_le.mp (dot_le (jump M.f g) (shift g *ᵥ (M.f - v)))).2
  rw [moved_len] at e
  have c := e.trans (mul_le_mul_of_nonneg_left (M.close rp j) (len_nn _))
  have b : M.E + M.F + (jump M.f g ⬝ᵥ shift g *ᵥ (M.f - v)) ≤
      13 * r ^ 10 + len (jump M.f g) ^ 2 / 2 := by
    unfold J at j
    linarith only [c, j, sq_nonneg (len (M.f - v)), sq_nonneg (len (jump M.f g) - 3 * r ^ 5),
      show 0 ≤ r ^ 10 by positivity]
  rw [M.lap_primal] at low
  linarith only [low, peak, mul_le_mul_of_nonneg_left b (show 0 ≤ r ^ 6 by positivity),
    mul_le_mul_of_nonneg_left sz (show 0 ≤ r ^ 20 by positivity), sq_nonneg (len z),
    tiny_mono rp small (by decide : 16 ≤ 20), tiny_pow rp small (by decide : 14 < 16),
    show 0 ≤ r ^ 16 by positivity]

theorem signal (N : Net v M.R.dom M.S.dom (r ^ 20) d)
    (rp : 0 < r) (small : 10000 * r ≤ 1) (j : M.J ≤ 8 * r ^ 10)
    (tp : 0 ≤ τ) (hp : 0 < θ) (pp : 0 ≤ p) (p1 : p ≤ 1)
    (tiny : 16 * θ ^ 2 * τ ≤ 1) (cost : θ⁻¹ * d + 8 * θ * τ ≤ r ^ 20)
    (rate : 4 * θ * p + 64 * θ ^ 3 * τ ≤ r ^ 20)
    (act : ∀ s ∈ M.R.dom, len (jump M.f s) ≤ 1 / 10)
    (base : ∀ s ∈ M.S.dom, len (jump M.f s) ≤ 1 / 10)
    (short : ∀ s ∈ M.R.dom, θ * len (jump M.f s) ≤ 1 / 2)
    (low : M.hit ≤ p ^ 2) : M.E ≤ r ^ 14 := by
  have bd := (M.mass_le tp).trans low
  have hit : M.hit ≤ 1 := low.trans (by nlinarith)
  have b := (M.mass_le tp).trans hit
  obtain ⟨g, z, peak⟩ := M.peak_exists N θ (r ^ 6)
  have le : len z ^ 2 / 8 + r ^ 6 * len (jump M.f g) ^ 2 - r ^ 20 * len z - r ^ 20 ≤
      z ⬝ᵥ shift g *ᵥ (M.f - v) := (sub_le_sub_left cost _).trans (peak.lower hp tp b)
  have dot := (abs_le.mp (dot_le z (shift g *ᵥ (M.f - v)))).2
  rw [moved_len] at dot
  have c := M.close rp j
  obtain ⟨sz, q⟩ := interior rp small (len_nn z)
    (le.trans (dot.trans (mul_le_mul_of_nonneg_left c (len_nn z))))
  have close : len (M.f - v) ≤ 1 / 20 := by
    linarith only [c, small, show r ^ 5 ≤ r by simpa using tiny_mono rp small (by decide : 1 ≤ 5)]
  exact M.low_energy rp small j sz le ((peak.at_most sz q close act base).trans
    ((M.envelope_change g z N.ne N.unit tp hp pp p1 bd hit tiny short).trans rate))

end System
end BGT.Root
