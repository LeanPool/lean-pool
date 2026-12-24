/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicNativeEveryOrder
public import LeanPool.NoisyCubicShell.U1.CubicAllOrderRelations

/-! # Cubic Joint Weak Exact -/

@[expose] public section

namespace U1.Chi
open Filter
open scoped Topology

/-- The original cubic shell's joint Pearson χ² divergence tends to zero in the
stated weak-bias regime, uniformly in the sense of arbitrary varying valid finite
heat laws and arbitrary shell/centre marks. No fixed-order count, external S-unit
estimate or independence of marks is assumed. The heat law is the same on both
sides and the limit is along the original integer radii. -/
theorem cubeJoint_weak_bias_tendsto_exact {H : ℕ → Type*} [∀ r, Fintype (H r)]
    (μ : ∀ r, H r → ℝ) (hm : ∀ r, Valid (μ r)) (d : ℕ → ℝ) (hd : ∀ᶠ r in atTop, |d r| ≤ 1)
    (h : ∀ r, H r → CubeSites r → Bool) (z : ∀ r, H r → Bool) {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (ha₁ : a₀ < 1) (ha : ∀ᶠ r in atTop, biasScale r (d r ^ 2) ≤ a₀) :
    Tendsto
      (fun r => pearson (cubeJoint r (μ r) (d r) (h r) (z r)) (cubeJointReference r (μ r)))
      atTop (𝓝 0) :=
  cubeJoint_weak_bias_tendsto_native μ hm d hd h z ha₀ ha₁ ha
    (Descent.cubic_every_fixed_order d ha₁ ha)

end U1.Chi
