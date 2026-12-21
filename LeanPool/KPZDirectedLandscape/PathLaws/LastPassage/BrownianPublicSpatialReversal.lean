/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicStartTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicTwoTimeTail

/-! # Brownian public spatial reversal -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws.DL

/-- The guarded grid readout is invariant under the signed reversal of
`lastPassage_signed_reversal`. -/
theorem brownian_public_grid_signed_reversal {Ω : Type*}
    (B : ℤ → Ω → C(ℝ, ℝ)) (b n x y t s : ℝ) (ℓ k : ℤ)
    (hb : 0 < b) (hn : 1 ≤ n) (hgap : 1 / b ≤ s - t)
    (hu : s - t ≤ 2 * b) (hx : |x| ≤ b) (hy : |y| ≤ b)
    (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b))
    (hℓ : (ℓ : ℝ) = -n * t) (hk : (k : ℝ) = -n * s) (ω : Ω) :
    brownianPublicGridReadout B b n x y t s ℓ k hb hn hgap hu hx hy hscale hℓ hk ω =
      brownianPublicGridReadout (fun i ω => reversedIncrementPath 0 (B (-i) ω))
        b n (-y) (-x) (-s) (-t) (-k) (-ℓ) hb hn
        (by linarith) (by linarith) (by simpa only [abs_neg] using hy)
        (by simpa only [abs_neg] using hx) hscale (by push_cast; linarith)
        (by push_cast; linarith) ω := by
  -- The grid labels are ordered, and their natural difference casts back exactly.
  have hts : t ≤ s := by have := one_div_pos.mpr hb; linarith
  have hkn : (k : ℝ) ≤ ℓ := by rw [hk, hℓ]; nlinarith
  have hkℓ : k ≤ ℓ := by exact_mod_cast hkn
  have hcast : (((ℓ - k).toNat : ℕ) : ℤ) = ℓ - k := Int.toNat_of_nonneg (sub_nonneg.mpr hkℓ)
  have hdiff : -k - -ℓ = ℓ - k := by ring
  -- Reverse the finite row block and identify the reflected interval certificates.
  have hrev := lastPassage_signed_reversal (k := (ℓ - k).toNat) (fun i => B i ω) ℓ
    (⟨(t + 2 * x * n ^ (-(1 : ℝ) / 3), s + 2 * y * n ^ (-(1 : ℝ) / 3)),
      grid_physical_endpoints_ordered b n x y t s hb hn hgap hu hx hy hscale⟩ : TimeInterval)
  have hlabel : -(ℓ - ((ℓ - k).toNat : ℤ)) = -k := by rw [hcast]; ring
  simp only [hlabel, reverseTimeInterval, zero_sub] at hrev
  -- Reflection preserves both the physical length and the macroscopic gap.
  simp only [brownianPublicGridReadout]
  convert congrArg (fun z : ℝ => n ^ ((1 : ℝ) / 6) *
    (z - Real.sqrt n * ((s - t) +
      ((s + 2 * y * n ^ (-(1 : ℝ) / 3)) - (t + 2 * x * n ^ (-(1 : ℝ) / 3)))))) hrev using 1
  all_goals congr 2 <;> ring_nf
  all_goals rw [hdiff]

/-- A start-coordinate increment becomes a terminal-coordinate increment by
`brownian_public_grid_signed_reversal`. -/
theorem brownian_public_grid_start_spatial_reversal {Ω : Type*}
    (B : ℤ → Ω → C(ℝ, ℝ)) (b n x x' y t s : ℝ) (ℓ k : ℤ)
    (hb : 0 < b) (hn : 1 ≤ n) (hgap : 1 / b ≤ s - t)
    (hu : s - t ≤ 2 * b) (hx : |x| ≤ b) (hx' : |x'| ≤ b) (hy : |y| ≤ b)
    (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b))
    (hℓ : (ℓ : ℝ) = -n * t) (hk : (k : ℝ) = -n * s) (ω : Ω) :
    brownianPublicGridReadout B b n x y t s ℓ k hb hn hgap hu hx hy hscale hℓ hk ω -
      brownianPublicGridReadout B b n x' y t s ℓ k hb hn hgap hu hx' hy hscale hℓ hk ω =
    brownianPublicGridReadout (fun i ω => reversedIncrementPath 0 (B (-i) ω))
      b n (-y) (-x) (-s) (-t) (-k) (-ℓ) hb hn
      (by linarith) (by linarith) (by simpa only [abs_neg] using hy)
      (by simpa only [abs_neg] using hx) hscale (by push_cast; linarith)
      (by push_cast; linarith) ω -
    brownianPublicGridReadout (fun i ω => reversedIncrementPath 0 (B (-i) ω))
      b n (-y) (-x') (-s) (-t) (-k) (-ℓ) hb hn
      (by linarith) (by linarith) (by simpa only [abs_neg] using hy)
      (by simpa only [abs_neg] using hx') hscale (by push_cast; linarith)
      (by push_cast; linarith) ω := by
  -- Apply the single-value identity at each starting position.
  rw [brownian_public_grid_signed_reversal B b n x y t s ℓ k hb hn hgap hu hx hy hscale hℓ hk ω,
      brownian_public_grid_signed_reversal B b n x' y t s ℓ k hb hn hgap hu hx' hy hscale hℓ hk ω]

end PathLaws.DL
