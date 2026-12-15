/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187Eq11ProjectedDualSemigroup
public import LeanPool.C187.C187NativeProjectedModeIntegral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! On a finite positive-time window, the shifted form-dual state factors
through a fixed positive smoothing time and a continuous Hilbert-state family. -/

@[expose] public section

open InnerProductSpace MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace C187.PassB

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_graph_dual_shifted_window_factor
    (J : F →L[ℝ] H) (hJ : Function.Injective J)
    (R : H →L[ℝ] H) (hc : IsCompactOperator R) (hs : R.IsSymmetric)
    (s E : ℝ) (hE : 0 < E + s) (z : F) (hg : R (J z) = (E + s)⁻¹ • J z)
    (L : ℝ≥0 → H →L[ℝ] F) (D : ℝ≥0 → StrongDual ℝ F →L[ℝ] H)
    (hL : ∀ t : ℝ≥0, 0 < (t : ℝ) → J.comp (L t) = compactResolventHeat R hc hs s t)
    (hD : ∀ t : ℝ≥0, 0 < (t : ℝ) → ∀ f v, ⟪D t f, v⟫_ℝ = f (L t v))
    (f : StrongDual ℝ F) (a : ℝ≥0) (ha : 0 < (a : ℝ)) :
    ∃ V : ℝ → H, Continuous V ∧
      (∀ t : ℝ, 2 * (a : ℝ) < t →
        Real.exp (t * E) • D t.toNNReal f - f z • J z =
          compactResolventHeat R hc hs s a (V t)) ∧
      ∀ t : ℝ, V t = Real.exp ((t - (a : ℝ)) * E) •
        compactResolventHeat R hc hs s (t - 2 * (a : ℝ)).toNNReal
          (Real.exp ((a : ℝ) * E) • D a f - f z • J z) := by
  let S := compactResolventHeat R hc hs s
  let u := Real.exp ((a : ℝ) * E) • D a f - f z • J z
  let V (t : ℝ) := Real.exp ((t - (a : ℝ)) * E) • S (t - 2 * (a : ℝ)).toNNReal u
  have hV : Continuous V := (Real.continuous_exp.comp ((continuous_id.sub
      continuous_const).mul continuous_const)).smul
    ((continuous_compactResolventHeat_apply R hc hs s u).comp
      (continuous_real_toNNReal.comp (continuous_id.sub continuous_const)))
  refine ⟨V, hV, ?_, fun _ => rfl⟩
  intro t ht
  let b := (t - 2 * (a : ℝ)).toNNReal
  have hbC : (b : ℝ) = t - 2 * (a : ℝ) := Real.coe_toNNReal _ (sub_nonneg.mpr ht.le)
  have ht₀ : 0 < t := by linarith
  have htB : t.toNNReal = a + (a + b) := by
    apply NNReal.eq
    simp only [Real.coe_toNNReal _ ht₀.le, NNReal.coe_add, hbC]
    ring
  have hSumC : (a : ℝ) + ((a + b : ℝ≥0) : ℝ) = t := by
    rw [NNReal.coe_add, hbC]
    ring
  have hRemC : ((a + b : ℝ≥0) : ℝ) = t - (a : ℝ) := by linarith
  have hMode : S (a + b) (J z) = Real.exp (-(((a + b : ℝ≥0) : ℝ) * E)) • J z := by
    have h := compactResolventHeat_apply_positive_eigenvector R hc hs s (a + b)
      (inv_pos.mpr hE) hg
    simpa only [inv_inv, add_sub_cancel_right] using h
  have htAB : 0 < ((a + (a + b) : ℝ≥0) : ℝ) := by rw [NNReal.coe_add, hSumC]; exact ht₀
  have hSplit := graph_dual_heat_groundSubtracted_split J hJ (S a) (S (a + b))
    (S (a + (a + b))) (L a) (L (a + (a + b))) (D a) (D (a + (a + b))) (hL a ha) (hL _ htAB)
    (compactResolventHeat_add R hc hs s a (a + b))
    (compactResolventHeat_isSymmetric R hc hs s (a + b)) (hD a ha) (hD _ htAB)
    a (a + b : ℝ≥0) E z hMode f
  have hS : S (a + b) u = S a (S b u) :=
    congrArg (fun P : H →L[ℝ] H => P u) (compactResolventHeat_add R hc hs s a b)
  rw [hSumC, hRemC] at hSplit
  change _ = S a (Real.exp ((t - (a : ℝ)) * E) • S b u)
  rw [htB, hSplit, hS, map_smul]

end C187.PassB
