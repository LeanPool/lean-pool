/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.KernelTime

/-! # The first time derivative of an L² orbit represented by differentiated rows -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)

theorem jet_one_symm {t : ℝ} (ht : 0 < t) (u v : Lp ℝ 2 μ) :
    inner ℝ (h.jet 1 t u) v = inner ℝ u (h.jet 1 t v) := by
  have a := (h.jet_deriv 0 ht u).inner ℝ (hasDerivAt_const t v)
  have b := (hasDerivAt_const t u).inner ℝ (h.jet_deriv 0 ht v)
  simp only [jet_zero,inner_zero_left,inner_zero_right,zero_add,add_zero] at a b
  exact a.unique (b.congr_of_eventuallyEq ((lt_mem_nhds ht : ∀ᶠ s in 𝓝 t, 0 < s).mono
    fun _ hs => h.heat_symm hs.le u v))

namespace Kernel
variable [BorelSpace X] {p : ℝ → X → X → ℝ} (K : h.Kernel p)

theorem jet_one_version {t : ℝ} (ht : 0 < t) (u : Lp ℝ 2 μ) :
    ⇑(h.jet 1 t u) =ᵐ[μ] fun x => inner ℝ u (K.rowD 1 t x) := by
  have a := half_pos ht
  have z := K.heat_version a (h.jet 1 (t/2) u)
  rw [h.heat_jet 1 a.le a,add_halves] at z
  filter_upwards [z] with x hx
  rw [hx,h.jet_one_symm a,K.rowD_shift 1 a (half_lt_self ht),sub_half]

end Kernel
end
end LiYau.FormData.IsDirichlet
