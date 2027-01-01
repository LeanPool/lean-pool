/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Subelliptic.Integral

/-! # A compactly supported smoothing of the locally integrable solution -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Subelliptic
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)
local notation "B" => E × E
local notation "A" => ℝ → (E × E) → ℝ
variable {a b : ℝ → (E × E) → ℝ} {n : ℕ} {r : ℝ} {z : E × E}
namespace Localizer
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ν : Measure E} {w : E → ℝ} (i : IntegrableOn w K ν)
local notation "F" => ℝ → 𝓓_{K}(E, ℝ)

/-- Integrate the kernel against the weight in its second coordinate on the compact set. -/
def average (K : TopologicalSpace.Compacts E) (ν : Measure E) (w : E → ℝ)
    (g : (B) → ℝ) (x : E) := ∫ y in K, w y * g (x,y) ∂ν

/-- The weighted average of an admissible kernel, packaged as a test function. -/
def lift (i : IntegrableOn w K ν) (h : Admissible K a) (r : ℝ) : D :=
  ⟨average K ν w (a r),weighted_smooth i (h.smooth r),by
    intro x j
    have e (y : E) : a r (x,y) = 0 := by
      by_contra v
      exact j (h.2 r v).1
    simp [average,e]⟩

theorem lift_apply (h : Admissible K a) (r : ℝ) (x : E) :
    lift i h r x = average K ν w (a r) x := rfl

include i

theorem average_diff (V : VF E) {g : (B) → ℝ} (c : ContDiff ℝ ∞ g) (x : E) :
    fderiv ℝ (average K ν w g) x (V.val x) =
      average K ν w (fun z => fderiv ℝ g z (left V z)) x := by
  have t := weighted_deriv i c x
  have h : IntegrableOn (fun y => w y • partialX g (x,y)) K ν :=
    weighted_integrable i ((partial_smooth c).continuous.comp
      (continuous_const.prodMk continuous_id))
  change fderiv ℝ (fun z => ∫ y in K, w y • g (z,y) ∂ν) x (V.val x) = _
  rw [t.fderiv,ContinuousLinearMap.integral_apply h]
  rfl

theorem lift_diff (V : VF E) (h : Admissible K a) (r : ℝ) (x : E) :
    diff V (lift i h r) x = average K ν w (derivK (left V) a r) x :=
  average_diff i V (h.smooth _) x

theorem lift_scale (V : VF E) (h : Admissible K a) :
    lower (act V (lift i h)) = lift i (h.scale V) := by
  ext r x
  change r⁻¹ * diff V (lift i h r) x = average K ν w (scaled V a r) x
  rw [lift_diff]
  unfold average scaled
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  ring

theorem lift_lower (h : Admissible K a) :
    ∃ b, ∃ t : Admissible K b, lower (lift i h) = lift i t := by
  have m : Regular K (fun r _ => r⁻¹) :=
    fun _ => Jet.scalar fun r l => by
      rw [abs_of_pos (inv_pos.mpr (by linarith))]
      exact inv_le_one_of_one_le₀ l
  refine ⟨_,h.mul m,?_⟩
  ext r x
  change r⁻¹ * average K ν w (a r) x = average K ν w _ x
  unfold average
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp [mul_left_comm]

end Localizer
end
end LiYau.Subelliptic
