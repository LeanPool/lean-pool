/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Exclusion.ShortRuns.Centre
public import LeanPool.SmoothedOctagon.Exclusion.ShortRuns.Wind.Main

/-!
# Case M1: the projective winding of the centre angles

For the all-short word `(− − +)^m`, with the switch vectors of the costate cycle collapsed at the
turns, the `m` centre angles `φ_j ∈ (0, π)` (unsigned angles in the positive definite metric
`S = -J₀U`, with `cos φ_j = e_j / √(d_- d_+) = E_j / (2 √(u_j v_j))`) sum to `(m + 1) π / 3` over
one period.

The proof works with continuous real angle functions (`Exclusion/ShortRuns/Wind/`). The low-cost
winding theorem fixes the continuous polar angle of the competitive frame `g` at exactly `π/3`
(`wind_polar`); the canonical continuous angle `κ` from a base vector `ω` to its image `L g X ω`
(`windKap`) gives each centre angle as `π/3 + κ(b_out) - κ(b_in)` (`wind_centre`), is constant
  along
the pieces where the tracked base vector is an eigenvector of the tangent factor
(`wind_track_range`), and gains `π/3` at the seam (`wind_seam`); the sum telescopes
(`wind_winding_aux`). The window is moved to the seam by periodicity (`wind_sum_shift`).

## Main API

* `m1_winding`.
-/

@[expose] public section

namespace SmoothedOctagon

open Real

/-- **The all-short winding identity.** The `m` centre angles sum to `(m + 1)π/3`; proved with
continuous angle functions (see the module docstring). -/
theorem m1_winding (P : NormalPeriod) (hc : P.IsCompetitive) {k₀ : ℤ} {m : ℕ}
    (hpat : P.m1IsPattern k₀) (hN : P.N = 3 * m) (hpos : 0 < P.costateCycle.gam2 0) :
    ∑ j ∈ Finset.range m, Real.arccos (P.m1E (m1Centre k₀ j) /
      (2 * √(P.m1U (m1Centre k₀ j) * P.m1V (m1Centre k₀ j)))) = (m + 1) * π / 3 := by
  set C := P.costateCycle with hC
  set F : ℤ → ℝ := fun c ↦ Real.arccos (C.cre c / √(C.swd (c - 1) * C.swd c)) with hF
  have hterm : ∀ c : ℤ, Real.arccos (P.m1E c / (2 * √(P.m1U c * P.m1V c))) = F c := by
    intro c
    simp only [hF, NormalPeriod.m1E, NormalPeriod.m1U, NormalPeriod.m1V]
    congr 1
    rw [show 8 * C.swd (c - 1) * (8 * C.swd c) = 8 ^ 2 * (C.swd (c - 1) * C.swd c) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  simp only [hterm]
  -- periodicity in the centre index
  have hFN : ∀ c : ℤ, F (c + P.N) = F c := by
    intro c
    simp only [hF]
    rw [C.wind_cre_add, show c + (P.N : ℤ) - 1 = c - 1 + P.N by ring, C.wind_swd_add,
      C.wind_swd_add]
  have hper : ∀ j : ℤ, F (m1Centre k₀ (j + m)) = F (m1Centre k₀ j) := by
    intro j
    rw [show m1Centre k₀ (j + m) = m1Centre k₀ j + P.N by
      simp only [m1Centre]; rw [hN]; push_cast; ring, hFN]
  -- move the window to the seam
  set q := (k₀ + 1) / 3 with hq
  have hpat' : P.m1IsPattern (k₀ - 3 * q) := by
    intro j
    have := hpat (j - q)
    rw [show k₀ + 3 * (j - q) = k₀ - 3 * q + 3 * j by ring] at this
    exact this
  have hk := wind_winding_aux P hc hpat' hN hpos (by omega) (by omega)
  have hs := wind_sum_shift (f := fun j ↦ F (m1Centre k₀ j)) hper (-q)
  rw [← hs, ← hk]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change F _ = F _
  congr 1
  simp only [m1Centre]
  ring

end SmoothedOctagon
