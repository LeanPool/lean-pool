/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Constructions

/-! # A uniform linear bound for a centered family with positive derivative

Source: §2.4, lines 269–280, the regular factors in the host transition.
This elementary expansion needs continuity of the derivative only at the base point.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Hilbert16

/-- A centered scalar family whose spatial derivative is continuous and positive at
the base point is positive and bounded above by a common multiple of the input on
a smaller parameter/input product.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–280;
the uniform estimate for the regular incoming factor. Proof: continuity puts the
derivative in `(0, g p₀ 0 + 1)` on a product neighborhood. Extract an open parameter
neighborhood and a symmetric real interval, intersecting with the original domains.
For each positive input apply the real mean value theorem on `[0,x]`. Centering at
zero makes the value equal to the derivative at an intermediate point times `x`.
The two derivative bounds give the conclusion. No compactness of the parameter
space or joint differentiability in parameters is needed. -/
theorem uniformPositiveLinearControl {Q : Type*} [TopologicalSpace Q]
    (U : Set Q) (p₀ : Q) (R : ℝ) (f g : Q → ℝ → ℝ)
    (hU : IsOpen U) (hp₀ : p₀ ∈ U) (hR : 0 < R)
    (hf : ∀ p ∈ U, ∀ x ∈ Ioo (-R) R, HasDerivAt (f p) (g p x) x)
    (hzero : ∀ p ∈ U, f p 0 = 0)
    (hg : ContinuousAt (fun z : Q × ℝ ↦ g z.1 z.2) (p₀, 0))
    (hpos : 0 < g p₀ 0) :
    ∃ (W : Set Q) (r M : ℝ), IsOpen W ∧ p₀ ∈ W ∧ W ⊆ U ∧
      0 < r ∧ r ≤ R ∧ 0 < M ∧
      ∀ p ∈ W, ∀ x ∈ Ioo (0 : ℝ) r, 0 < f p x ∧ f p x ≤ M * x := by
  have he : {z : Q × ℝ | g z.1 z.2 ∈ Ioo 0 (g p₀ 0 + 1)} ∈ 𝓝 (p₀, 0) :=
    hg (Ioo_mem_nhds hpos (lt_add_one _))
  rw [nhds_prod_eq] at he
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp he
  obtain ⟨W₀, hWA, hWopen, hpW⟩ := mem_nhds_iff.mp hA
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hB
  let r := min R (min (-a) b)
  have hr : 0 < r := lt_min hR (lt_min (neg_pos.mpr ha) hb)
  refine ⟨W₀ ∩ U, r, g p₀ 0 + 1, hWopen.inter hU, ⟨hpW, hp₀⟩,
    inter_subset_right, hr, min_le_left _ _, by linarith, ?_⟩
  intro p hp x hx
  have hxr : x < R := hx.2.trans_le (min_le_left _ _)
  have hinterval : Icc (0 : ℝ) x ⊆ Ioo (-R) R := by
    intro t ht
    exact ⟨lt_of_lt_of_le (neg_neg_of_pos hR) ht.1, ht.2.trans_lt hxr⟩
  obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope (f p) (g p) hx.1
    (fun t ht ↦ (hf p hp.2 t (hinterval ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hf p hp.2 t (hinterval ⟨ht.1.le, ht.2.le⟩))
  have hcB : c ∈ B := hab ⟨ha.trans hc.1,
    hc.2.trans_le (hx.2.le.trans ((min_le_right R _).trans (min_le_right (-a) b)))⟩
  have hbound : g p c ∈ Ioo 0 (g p₀ 0 + 1) := @hAB (p, c) ⟨hWA hp.1, hcB⟩
  have hvalue : f p x = g p c * x := by
    rw [hzero p hp.2, sub_zero, sub_zero] at heq
    exact (eq_div_iff hx.1.ne').mp heq |>.symm
  rw [hvalue]
  exact ⟨mul_pos hbound.1 hx.1, mul_le_mul_of_nonneg_right hbound.2.le hx.1.le⟩

end Hilbert16
