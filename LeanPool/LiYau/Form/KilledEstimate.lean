/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import LeanPool.LiYau.Form.KilledFlow
public import LeanPool.LiYau.HilbertEvaluation

/-! # Pointwise evaluation bounds for the killed flow -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {U V : Set X} {f g : X → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
    {a b : F}
namespace IsDirichlet
variable [CompleteSpace F] (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [μ.Regular]

variable (o : IsOpen U) {s t : ℝ} {u v : Lp ℝ 2 μ}

theorem killed_order (ht : 0 < t) (hv : 0 ≤ v) :
    0 ≤ h.killed o t v ∧ h.killed o t v ≤ h.heat t v := by
  have i := h.killed_bounds o ht ((Lp.coeFn_nonneg _).mpr hv)
  exact ⟨(Lp.coeFn_nonneg _).mp (i.mono fun _ hx => hx.1),
    (Lp.coeFn_le _ _).mp (i.mono fun _ hx => hx.2)⟩

theorem killed_mono (ht : 0 < t) (i : u ≤ v) : h.killed o t u ≤ h.killed o t v := by
  have j := (h.killed_order o ht (sub_nonneg.mpr i)).1
  rwa [map_sub,sub_nonneg] at j

theorem killed_modulus (ht : 0 < t) (v : Lp ℝ 2 μ) :
    |h.killed o t v| ≤ h.heat t |v| := by
  refine le_trans (sup_le (h.killed_mono o ht (le_abs_self v)) ?_)
    (h.killed_order o ht (abs_nonneg v)).2
  rw [← map_neg]
  exact h.killed_mono o ht (neg_le_abs _)

variable {p : ℝ → X → X → ℝ} (K : h.Kernel p)
namespace Kernel

theorem killed_eval (ht : 0 < t) (v : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, |h.killed o t v x| ≤ ‖K.row t x‖ * ‖v‖ := by
  filter_upwards [(Lp.coeFn_le _ _).mpr (h.killed_modulus o ht v),Lp.coeFn_abs (h.killed o t v),
    K.heat_version ht |v|] with x hx hy hz
  rw [hy,hz] at hx
  refine hx.trans ((le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_))
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_abs v] with y he
  rw [he,Real.norm_eq_abs,abs_abs,Real.norm_eq_abs]

variable [SigmaFinite μ]
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
include K in
theorem killed_rows (ht : 0 < t) :
    ∃ R : X → Lp ℝ 2 μ, StronglyMeasurable R ∧
      ∀ v, ⇑(h.killed o t v) =ᵐ[μ] fun x => inner ℝ v (R x) :=
  evaluation_rows _ (fun x => norm_nonneg (K.row t x)) (K.killed_eval h o ht)

end Kernel
end IsDirichlet
end
end LiYau.FormData
