/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The side of a regular scalar zero

Source: the first-order expansion used in manuscript §2.4, lines 253–274.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Hilbert16

/-- A scalar function with a negative derivative at its zero is negative exactly
on the positive side, locally. Source: §2.4, local section orientation. Proof:
the punctured difference quotient tends to a negative number, so its sign is
negative near zero. Multiplication by the coordinate determines the sign. -/
theorem regularLevelSide_of_neg {f : ℝ → ℝ} {a : ℝ}
    (hf : HasDerivAt f a 0) (hf0 : f 0 = 0) (ha : a < 0) :
    ∀ᶠ x in 𝓝 (0 : ℝ), (f x < 0 ↔ 0 < x) := by
  have hsl := hf.tendsto_slope_zero.eventually (Iio_mem_nhds ha)
  rw [eventually_nhdsWithin_iff] at hsl
  filter_upwards [hsl] with x hx
  rcases lt_trichotomy x 0 with hneg | hzero | hpos
  · have hh := hx (show x ∈ ({0} : Set ℝ)ᶜ from hneg.ne)
    simp only [zero_add, hf0, sub_zero, smul_eq_mul] at hh
    constructor
    · intro hn
      have := mul_pos_of_neg_of_neg (inv_lt_zero.mpr hneg) hn
      linarith
    · exact fun h ↦ (not_lt_of_ge hneg.le h).elim
  · subst x
    simp [hf0]
  · have hh := hx (show x ∈ ({0} : Set ℝ)ᶜ from hpos.ne')
    simp only [zero_add, hf0, sub_zero, smul_eq_mul] at hh
    exact ⟨fun _ ↦ hpos, fun _ ↦ neg_of_mul_neg_right hh (inv_nonneg.mpr hpos.le)⟩

/-- A nonzero derivative and negative values on the positive side identify the
negative side completely near zero. Source: §2.4, inward section convention.
Proof: right difference quotients are nonpositive, so the derivative is nonpositive;
nonvanishing makes it negative, and the preceding two-sided lemma applies. -/
theorem regularLevelSide {f : ℝ → ℝ} {a : ℝ}
    (hf : HasDerivAt f a 0) (hf0 : f 0 = 0) (ha : a ≠ 0)
    (hin : ∀ᶠ x in 𝓝[>] (0 : ℝ), f x < 0) :
    ∀ᶠ x in 𝓝 (0 : ℝ), (f x < 0 ↔ 0 < x) := by
  have hnonpos : a ≤ 0 := by
    apply le_of_tendsto hf.tendsto_slope_zero_right
    filter_upwards [hin, self_mem_nhdsWithin] with x hx hpos
    simp only [zero_add, hf0, sub_zero, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hpos)) hx.le
  exact regularLevelSide_of_neg hf hf0 (lt_of_le_of_ne hnonpos ha)

end Hilbert16
