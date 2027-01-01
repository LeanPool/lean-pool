/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.Shift
public import LeanPool.LiYau.Form.JumpSlope
public import LeanPool.LiYau.Form.SlopeHeat

/-! # The translated generator and weak heat increments -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [Group X]
  [IsTopologicalGroup X] [SecondCountableTopology X] [BorelSpace X]
  {μ : Measure X} [μ.IsMulLeftInvariant]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {p : ℝ → X → X → ℝ}
  {t r s c R M N : ℝ} {a b : F} {f g : X → ℝ}

omit [SecondCountableTopology X]

theorem leftL2_inverse (z : X) (v : Lp ℝ 2 μ) :
    leftL2 z (leftL2 z⁻¹ v) = v := by
  apply Lp.ext
  filter_upwards [leftL2_rep z (leftL2 z⁻¹ v),
    (measurePreserving_mul_left μ z).quasiMeasurePreserving.ae (leftL2_rep z⁻¹ v)]
    with x hx hy
  rw [hx,hy,inv_mul_cancel_left]

namespace Kernel
variable (K : h.Kernel p) (L : LeftKernel p)
include K L

theorem translate_operator (z : X) {v : Lp ℝ 2 μ} (l : D.HasOperator (D.j a) v) :
    D.HasOperator (D.j (K.translate L z a)) (leftL2 z v) := by
  obtain ⟨f,e,i⟩ := l
  have g := h.injective e
  subst f
  refine ⟨_,rfl,?_⟩
  intro b
  have y : b = K.translate L z (K.translate L z⁻¹ b) := by
    apply h.injective
    rw [K.j_translate,K.j_translate,leftL2_inverse]
  rw [y,K.translate_energy,i,K.j_translate L z,LinearIsometry.inner_map_map]

theorem translate_increment (z : X) {u v w q : Lp ℝ 2 μ} (ht : 0 < t) :
    (2 * inner ℝ (leftL2 z u - h.heat t (leftL2 z u)) (leftL2 z v) -
      inner ℝ (leftL2 z w - h.heat t (leftL2 z w)) (leftL2 z q)) =
    (2 * inner ℝ (u - h.heat t u) v - inner ℝ (w - h.heat t w) q) := by
  rw [K.left_heat L ht,K.left_heat L ht,← map_sub,← map_sub,
    LinearIsometry.inner_map_map,LinearIsometry.inner_map_map]

end Kernel
end
end LiYau.FormData.IsDirichlet
