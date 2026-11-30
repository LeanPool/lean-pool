/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.Bounded

/-! # Uniform bounds on real powers near one -/

@[expose] public section

noncomputable section
open Set
namespace Hilbert16

/-- A uniform derivative and increment bound for real powers near one.

Source: the regular-coordinate estimate in source §2.4, lines 269–274,
expanded in `coord/PROOF_ROUTE.md`, Section 2 items 4–5.
DAG: `G09E_UniformRpowNearOne`.

The function `(w,v) ↦ v*w^(v-1)` is continuous on the compact rectangle
`[1/2,3/2] × [lo,hi]`, since its base is positive there. Enlarge its absolute
bound to a positive number. The mean value inequality on the convex interval
`[1/2,3/2]`, with endpoints `1` and `w`, proves the increment bound.
No sign restriction on the exponents or nonemptiness of their interval is needed.
-/
theorem uniform_rpow_near_one (lo hi : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ v ∈ Icc lo hi, ∀ w ∈ Icc (1 / 2 : ℝ) (3 / 2),
      |v * w ^ (v - 1)| ≤ D ∧ |w ^ v - 1| ≤ D * |w - 1| := by
  let S := Icc (1 / 2 : ℝ) (3 / 2) ×ˢ Icc lo hi
  have hc : ContinuousOn (fun z : ℝ × ℝ ↦ z.2 * z.1 ^ (z.2 - 1)) S :=
    continuousOn_snd.mul (continuousOn_fst.rpow (continuousOn_snd.sub continuousOn_const)
      (fun z hz ↦ Or.inl (ne_of_gt (lt_of_lt_of_le (by norm_num) hz.1.1))))
  obtain ⟨D₀, hD₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  let D := |D₀| + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hb : ∀ v ∈ Icc lo hi, ∀ w ∈ Icc (1 / 2 : ℝ) (3 / 2),
      |v * w ^ (v - 1)| ≤ D := by
    intro v hv w hw
    have hh := hD₀ (w, v) ⟨hw, hv⟩
    rw [Real.norm_eq_abs] at hh
    exact hh.trans (by dsimp [D]; linarith [le_abs_self D₀])
  refine ⟨D, hD, ?_⟩
  intro v hv w hw
  refine ⟨hb v hv w hw, ?_⟩
  have hd : ∀ x ∈ Icc (1 / 2 : ℝ) (3 / 2),
      HasDerivWithinAt (fun x : ℝ ↦ x ^ v) (v * x ^ (v - 1))
        (Icc (1 / 2 : ℝ) (3 / 2)) x := by
    intro x hx
    exact (Real.hasDerivAt_rpow_const
      (Or.inl (ne_of_gt (lt_of_lt_of_le (by norm_num) hx.1)))).hasDerivWithinAt
  have hmean := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hb v hv x hx)
    (convex_Icc (1 / 2 : ℝ) (3 / 2)) (by norm_num : (1 : ℝ) ∈ Icc (1 / 2) (3 / 2)) hw
  simpa only [Real.one_rpow, Real.norm_eq_abs] using hmean

end Hilbert16
