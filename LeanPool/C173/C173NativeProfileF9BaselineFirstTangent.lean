/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileF9NativeT5Join
public import LeanPool.C173.C173NativeProfileRootContact
import Mathlib.Tactic.Ring

/-! # The exact unshifted native F9 contrast gives the original first match -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace C173.Call47

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The F9 zero trial yields actual unshifted eighth squared contact.
Together with both genuine smooth roots this identifies their first
tangents without readjusting either law. -/
theorem nativeProfile_F9_baseline_first_tangent {α κ T : ℝ}
    {fR : ℝ → F} {fS : NativeGraphParams → F} {A U K q dR : F}
    (hF9 : nativeProfileF9Uniform α κ T fR fS A U K q)
    (h0 : fR 0 = fS (α, κ, 0))
    (hR : HasDerivAt fR dR 0) (hS : HasDerivAt (fun u ↦ fS (α, κ, u)) U 0) :
    HasDerivAt fR U 0 := by
  have hZ (g : ℝ) : nativeProfileGradedPath α κ T g 0 = (α,κ,g) := by
    change (α-3*nativeProfileDarkSpringSlope α κ T*g*(0*g ^ 2)+0*g ^ 4,
        κ+0*g ^ 2,g+0*g ^ 4) = _
    simp only [zero_mul,mul_zero,sub_zero,add_zero]
  have ht : Tendsto (fun g ↦ (g ^ 4)⁻¹ • (fR g-fS (α,κ,g))) (𝓝[Ioi (0:ℝ)] 0)
      (𝓝 ((1/2:ℝ) • q)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hF9 0 (ε/2) (half_pos hε)] with g h
    have he := h 0 (by rw [norm_zero])
    rw [hZ,map_zero,sub_zero] at he
    rw [dist_eq_norm]
    exact he.trans_lt (half_lt_self hε)
  have hs := ht.norm.pow 2
  have hnorm : Tendsto (fun g ↦ ‖fR g-fS (α,κ,g)‖^2/g^8) (𝓝[Ioi (0:ℝ)] 0)
      (𝓝 (‖(1/2:ℝ) • q‖^2)) := by
    apply hs.congr'
    filter_upwards [self_mem_nhdsWithin] with g hg
    change 0 < g at hg
    change ‖(g ^ 4)⁻¹ • (fR g-fS (α,κ,g))‖^2 = ‖fR g-fS (α,κ,g)‖^2/g^8
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos hg 4))]
    field_simp [hg.ne']
  exact hR.congr_deriv (native_root_tangent_eq_of_eighth_squared_contact h0
    hR.hasDerivWithinAt hS.hasDerivWithinAt hnorm)

end C173.Call47
