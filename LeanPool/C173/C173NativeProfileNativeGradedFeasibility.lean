/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileLiteralGradedTransfer
public import LeanPool.C173.C173NativeCoordinateRectangle
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact physical fourth-order recovery alternatives stay in the fixed box -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace C173.Call47

/-- The actual Appendix F graded alternative at a fixed coefficient
((A,B,C)), preserving the original spring, trap and quartic signs. -/
def nativeProfileGradedPath (α κ T g : ℝ) (z : ℝ × ℝ × ℝ) : NativeGraphParams :=
  (α-3*nativeProfileDarkSpringSlope α κ T*g*(z.2.2*g^2)+z.1*g^4,
    κ+z.2.2*g^2,g+z.2.1*g^4)

/-- No feasible-recovery premise is needed for any fixed finite graded
coefficient. The original alternative is strictly quartic-positive and
in the same fixed physical box for every sufficiently small positive g. -/
theorem nativeProfile_graded_path_eventually_physical {α κ T alo ahi klo khi U : ℝ}
    (hal : alo < α) (hah : α < ahi) (hkl : klo < κ) (hkh : κ < khi)
    (hU : 0 < U) (z : ℝ × ℝ × ℝ) :
    ∀ᶠ g in 𝓝[Ioi (0:ℝ)] 0,
      nativeProfileGradedPath α κ T g z ∈ nativeGraphRectangle (alo,klo,0) (ahi,khi,U) ∧
        0 < (nativeProfileGradedPath α κ T g z).2.2 := by
  let p (g : ℝ) := nativeProfileGradedPath α κ T g z
  have hC : Continuous p := by unfold p nativeProfileGradedPath; fun_prop
  have h0 : p 0 = (α,κ,0) := by simp [p,nativeProfileGradedPath]
  have hT : Tendsto p (𝓝[Ioi (0:ℝ)] 0) (𝓝 ((α,κ,0):NativeGraphParams)) := by
    rw [← h0]
    exact hC.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hA : ∀ᶠ g in 𝓝[Ioi (0:ℝ)] 0, (p g).1 ∈ Ioo alo ahi :=
    (continuous_fst.continuousAt.tendsto.comp hT).eventually (Ioo_mem_nhds hal hah)
  have hK : ∀ᶠ g in 𝓝[Ioi (0:ℝ)] 0, (p g).2.1 ∈ Ioo klo khi :=
    ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hT).eventually
      (Ioo_mem_nhds hkl hkh)
  have hP : ∀ᶠ g in 𝓝[Ioi (0:ℝ)] 0, (p g).2.2 ∈ Iio U :=
    ((continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hT).eventually
      (Iio_mem_nhds hU)
  have hD : 0 < |z.2.1|+1 := by positivity
  have hB : ∀ᶠ g in 𝓝[Ioi (0:ℝ)] 0, g < (|z.2.1|+1)⁻¹ :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (inv_pos.mpr hD))
  have hOne : ∀ᶠ g in 𝓝[Ioi (0:ℝ)] 0, g < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [hA,hK,hP,hB,hOne,self_mem_nhdsWithin] with g ha hk hp hb hone hg
  change 0 < g at hg
  have hSmall : g*(|z.2.1|+1) < 1 := by
    rw [inv_eq_one_div] at hb
    exact (lt_div_iff₀ hD).1 hb
  have hg3 : g^3 ≤ g := by
    have hSq : g^2 ≤ 1 := by simpa only [one_pow] using (sq_le_sq₀ hg.le zero_le_one).2 hone.le
    nlinarith [mul_le_mul_of_nonneg_left hSq hg.le]
  have hMul : |z.2.1| * g^3 < 1 :=
    (mul_le_mul_of_nonneg_left hg3 (abs_nonneg _)).trans_lt (by nlinarith)
  have hLower : -(|z.2.1| * g^3) ≤ z.2.1*g^3 := by
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_abs_le _) (by positivity)
  have hpos : 0 < (p g).2.2 := by
    change 0 < g+z.2.1*g^4
    rw [show g+z.2.1*g^4 = g*(1+z.2.1*g^3) by ring]
    exact mul_pos hg (by linarith)
  exact ⟨⟨⟨ha.1.le,ha.2.le⟩,⟨hk.1.le,hk.2.le⟩,⟨hpos.le,hp.le⟩⟩,hpos⟩

end C173.Call47
