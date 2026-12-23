/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceGrad
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceValue
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace

/-!
# The global Poincaré inequality, from the zero-trace and mean-zero estimates (`eq:poincare`)

The conditional version `eq_poincare_of_inputs` of `eq:poincare`: for a bounded connected Lipschitz
domain `Ω ⊆ ℝⁿ` and `s ≥ 1` there is one constant `c ≥ 1`, chosen before `p`, such that for every
`p` with `2 < p < n` and `s ≤ p`, `‖w‖_{Lˢ(Ω)} ≤ c ‖Dw‖_{Lˢ(Ω)}` both on `W^{1,s}_0(Ω)` and on the
zero-mean part of `W^{1,s}(Ω)`.

If `2 ≤ n ∧ s < n` fails, no admissible `p` exists and `c = 1` works vacuously. Otherwise
`c = max 1 (max C₁ C₂)` with the two constants of the premises below.

Premises (library statements, their modules not imported here):
* `h_zero_poincare`: the statement of `PLaplace.norm_le_grad_of_memW10_boundedOpen`;
  it gives the constant `C₁` and the bound on `W^{1,s}_0(Ω)`.
* `h_mean_poincare`: `PLaplace.poincare_zero_mean_domain` it gives the constant `C₂` and the bound
on
  zero-mean elements of `W^{1,s}(Ω)`.

The unconditional theorem `PLaplace.Paper.eq_poincare` instantiates the premises with the two
library
theorems.
-/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- Conditional version of `eq:poincare`: using
`norm_le_grad_of_memW10_boundedOpen` and `poincare_zero_mean_domain`
taken as premises. -/
theorem eq_poincare_of_inputs
    (h_zero_poincare : ∀ {n : ℕ} (_hn : 1 ≤ n) (r : ℝ) [Fact (1 ≤ r)]
      (D : TopologicalSpace.Opens (Fin n → ℝ)) (_hD : Bornology.IsBounded (D : Set (Fin n → ℝ))),
      ∃ C : NNReal, ∀ w : zeroTraceSubspace D r,
        eLpNorm (⇑(w : SobolevSpace D r).value) (ENNReal.ofReal r)
            (volume.restrict (D : Set (Fin n → ℝ))) ≤
          (C : ENNReal) * eLpNorm (⇑(w : SobolevSpace D r).grad) (ENNReal.ofReal r)
            (volume.restrict (D : Set (Fin n → ℝ))))
    (h_mean_poincare : ∀ {n : ℕ} (_hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
      (_hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
      (_hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (s : ℝ) [Fact (1 ≤ s)]
      (_hsn : s < (n : ℝ)) (_hc : IsConnected (Ω : Set (Fin n → ℝ))),
      ∃ C : ℝ, 0 < C ∧ ∀ u : SobolevSpace Ω s, ∫ x in (Ω : Set (Fin n → ℝ)), u.value x = 0 →
        eLpNorm (⇑u.value) (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
          ENNReal.ofReal C * eLpNorm (⇑u.grad) (ENNReal.ofReal s)
            (volume.restrict (Ω : Set (Fin n → ℝ))))
    {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (s : ℝ) [Fact (1 ≤ s)] :
  ∃ c : ℝ, 1 ≤ c ∧
    ∀ (p : ℝ), 2 < p → p < (n : ℝ) → s ≤ p →
      (∀ w ∈ zeroTraceSubspace Ω s,
        eLpNorm (⇑w.value) (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
          ENNReal.ofReal c * eLpNorm (⇑w.grad) (ENNReal.ofReal s)
            (volume.restrict (Ω : Set (Fin n → ℝ)))) ∧
      ∀ w : SobolevSpace Ω s, ∫ x in (Ω : Set (Fin n → ℝ)), w.value x = 0 →
        eLpNorm (⇑w.value) (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
          ENNReal.ofReal c * eLpNorm (⇑w.grad) (ENNReal.ofReal s)
            (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  by_cases hcase : 2 ≤ n ∧ s < (n : ℝ)
  · obtain ⟨hn2, hsn⟩ := hcase
    obtain ⟨C₁, hC₁⟩ := h_zero_poincare (n := n) (by omega) s Ω hΩb
    obtain ⟨C₂, -, hC₂⟩ := h_mean_poincare hn2 Ω hΩb hΩL s hsn hΩc
    have hle₁ : (C₁ : ENNReal) ≤ ENNReal.ofReal (max 1 (max (C₁ : ℝ) C₂)) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (le_trans (le_max_left _ _) (le_max_right _ _))
    have hle₂ : ENNReal.ofReal C₂ ≤ ENNReal.ofReal (max 1 (max (C₁ : ℝ) C₂)) :=
      ENNReal.ofReal_le_ofReal (le_trans (le_max_right _ _) (le_max_right _ _))
    refine ⟨max 1 (max (C₁ : ℝ) C₂), le_max_left _ _, fun p _ _ _ => ⟨fun w hw => ?_, ?_⟩⟩
    · exact (hC₁ ⟨w, hw⟩).trans (by gcongr)
    · intro w hw
      exact (hC₂ w hw).trans (by gcongr)
  · refine ⟨1, le_rfl, fun p hp hpn hsp => ?_⟩
    exfalso
    apply hcase
    have h2n : (2 : ℝ) < n := hp.trans hpn
    refine ⟨?_, lt_of_le_of_lt hsp hpn⟩
    exact_mod_cast h2n.le

end PLaplace.Paper

end
