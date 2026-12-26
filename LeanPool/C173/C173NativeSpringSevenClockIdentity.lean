/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringClockTermReadback
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Seven Clock Identity -/

public section
noncomputable section
open Matrix Set MeasureTheory
open scoped NNReal BigOperators
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call38 C173.Call40 C173.Call43

/-- Literal equality of every proved 8T action row with its finite sum
of *actual* original clock words, including the combined dark-only
endpoint/force/trace row. It is a pointwise polynomial identity on
the existing trajectories, not a supplied abstract clock list. -/
theorem native_spring_seven_component_eq_row_clock_terms {H : ℝ≥0}
    (G : PairGraph) (α k T : ℝ) (y : Call34.BrightPath H)
    (u : Fin 7) (z : StatePath Site H) :
    nativeSpringSevenActionComponents G α k T y u z =
      ((nativeSpringRowClockTerms α T u).map (fun v => nativeSpringClockTermValue G α k y v
        z)).sum := by
  let R (t : ℝ) := projIcc 0 (H : ℝ) H.coe_nonneg t
  let m (t : ℝ) := nativeSpringExtendedBright y t
  let J (l : List (Fin 2)) (t : ℝ) :=
    ∑ i : Site, nativeSpringDarkFlagWord G α k i l (R t) z
  let B (p : ℕ) (l : List (Fin 2)) (t : ℝ) := m t ^ p * J l t
  let Q := nativeSpringExtendedDarkPower z
  let Hf := nativeSpringExtendedH G α k z
  let Rf := nativeSpringExtendedR G α k z
  let Uf := nativeSpringExtendedU G α k z
  let ez : Horizon (H : ℝ) := ⟨0, le_rfl, H.coe_nonneg⟩
  let eh : Horizon (H : ℝ) := ⟨H, H.coe_nonneg, le_rfl⟩
  have hR0 : R 0 = ez := projIcc_of_mem H.coe_nonneg ez.property
  have hRH : R (H : ℝ) = eh := projIcc_of_mem H.coe_nonneg eh.property
  have v0 (p : ℕ) (l : List (Fin 2)) (c : ℝ) :
      nativeSpringClockTermValue G α k y ⟨.endpointZero, p, l, c⟩ z = c * B p l 0 := by
    rw [native_spring_clock_term_value_site_sum]
    change c * (∫ t, (y t/16) ^ p * (∑ i : Site, nativeSpringDarkFlagWord G α k i l t z)
      ∂vertexTimeMeasure H .endpointZero) = _
    rw [native_spring_actual_vertex_clock_by_kind]
    simp only [B, m, J, nativeSpringExtendedBright, R, hR0]
    rfl
  have vH (p : ℕ) (l : List (Fin 2)) (c : ℝ) :
      nativeSpringClockTermValue G α k y ⟨.endpointHorizon, p, l, c⟩ z = c * B p l H := by
    rw [native_spring_clock_term_value_site_sum]
    change c * (∫ t, (y t/16) ^ p * (∑ i : Site, nativeSpringDarkFlagWord G α k i l t z)
      ∂vertexTimeMeasure H .endpointHorizon) = _
    rw [native_spring_actual_vertex_clock_by_kind]
    simp only [B, m, J, nativeSpringExtendedBright, R, hRH]
    rfl
  have vF (p : ℕ) (l : List (Fin 2)) (c : ℝ) :
      nativeSpringClockTermValue G α k y ⟨.force, p, l, c⟩ z =
        c * (∫ t in 0..(H : ℝ), B p l t) := by
    rw [native_spring_clock_term_value_site_sum]
    change c * (∫ t, (y t/16) ^ p * (∑ i : Site, nativeSpringDarkFlagWord G α k i l t z)
      ∂vertexTimeMeasure H .force) = _
    rw [native_spring_actual_vertex_clock_by_kind]
    rfl
  have vT (p : ℕ) (l : List (Fin 2)) (c : ℝ) :
      nativeSpringClockTermValue G α k y ⟨.trace, p, l, c⟩ z =
        c * (∫ t in 0..(H : ℝ), B p l t) := by
    rw [native_spring_clock_term_value_site_sum]
    change c * (∫ t, (y t/16) ^ p * (∑ i : Site, nativeSpringDarkFlagWord G α k i l t z)
      ∂vertexTimeMeasure H .trace) = _
    rw [native_spring_actual_vertex_clock_by_kind]
    rfl
  have hZ (t : ℝ) :
      extendPath H.coe_nonneg z ((R t) : ℝ) = extendPath H.coe_nonneg z t := by
    conv_lhs => unfold extendPath; rw [projIcc_of_mem H.coe_nonneg (R t).property]
    rfl
  have eqQ (n : ℕ) (t : ℝ) : Q n t = J (List.replicate n 0) t := by
    calc
      _ = nativeSpringExtendedDarkPower z n (R t) := by
        unfold Q nativeSpringExtendedDarkPower
        rw [hZ t]
      _ = _ := (native_spring_dark_action_shapes_as_actual_words G α k (R t) z).1 n
  have eqH (t : ℝ) : Hf t = J [0, 1] t + α * J [0, 0] t := by
    calc
      _ = nativeSpringExtendedH G α k z (R t) := by
        unfold Hf nativeSpringExtendedH
        rw [hZ t]
      _ = _ := by
        have e := (native_spring_dark_action_shapes_as_actual_words G α k (R t) z).2.1
        simpa only [J, Finset.sum_add_distrib, ← Finset.mul_sum] using e
  have eqR (t : ℝ) : Rf t = 3 * J [0, 0, 1] t + α * J [0, 0, 0] t := by
    calc
      _ = nativeSpringExtendedR G α k z (R t) := by
        unfold Rf nativeSpringExtendedR
        rw [hZ t]
      _ = _ := by
        have e := (native_spring_dark_action_shapes_as_actual_words G α k (R t) z).2.2.1
        simpa only [J, Finset.sum_add_distrib, ← Finset.mul_sum] using e
  have eqU (t : ℝ) : Uf t = J [0, 0, 0, 1] t := by
    calc
      _ = nativeSpringExtendedU G α k z (R t) := by
        unfold Uf nativeSpringExtendedU
        rw [hZ t]
      _ = _ := (native_spring_dark_action_shapes_as_actual_words G α k (R t) z).2.2.2.1
  have bc (p : ℕ) (l : List (Fin 2)) : Continuous (B p l) := by
    have yC : Continuous m := (y.continuous.comp continuous_projIcc).div_const 16
    have rC : Continuous R := continuous_projIcc
    have jC : Continuous (J l) := continuous_finsetSum _ fun i _ =>
      (native_spring_dark_clock_monomial_continuous G α k
        (id : Fin 2 → Fin 2) (fun _ => i) l).comp (continuous_const.prodMk rC)
    exact (yC.pow p).fun_mul jC
  have addI (p : ℕ) (l₁ l₂ : List (Fin 2)) (c₁ c₂ : ℝ) :
      (∫ t in 0..(H : ℝ), c₁ * B p l₁ t + c₂ * B p l₂ t) =
        c₁ * (∫ t in 0..(H : ℝ), B p l₁ t) + c₂ * (∫ t in 0..(H : ℝ), B p l₂ t) := by
    rw [intervalIntegral.integral_add
      (((bc p l₁).const_mul c₁).intervalIntegrable (μ := MeasureTheory.volume) 0 (H : ℝ))
      (((bc p l₂).const_mul c₂).intervalIntegrable (μ := MeasureTheory.volume) 0 (H : ℝ)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have fH :
      (∫ t in 0..(H : ℝ), m t ^ 2 * Hf t) =
        (∫ t in 0..(H : ℝ), B 2 [0, 1] t) + α * (∫ t in 0..(H : ℝ), B 2 [0, 0] t) := by
    have e := addI 2 [0, 1] [0, 0] 1 α
    simp only [one_mul] at e
    refine Eq.trans ?_ e
    apply intervalIntegral.integral_congr
    intro t _
    simp only [B, eqH]
    ring
  have fR :
      (∫ t in 0..(H : ℝ), m t * Rf t) =
        3 * (∫ t in 0..(H : ℝ), B 1 [0, 0, 1] t) + α * (∫ t in 0..(H : ℝ), B 1 [0, 0, 0] t) := by
    refine Eq.trans ?_ (addI 1 [0, 0, 1] [0, 0, 0] 3 α)
    apply intervalIntegral.integral_congr
    intro t _
    simp only [B, pow_one, eqR]
    ring
  have q₂ (t : ℝ) : Q 2 t = J [0, 0] t := eqQ 2 t
  have q₃ (t : ℝ) : Q 3 t = J [0, 0, 0] t := eqQ 3 t
  have q₄ (t : ℝ) : Q 4 t = J [0, 0, 0, 0] t := eqQ 4 t
  have fU : (∫ t in 0..(H : ℝ), Uf t) = ∫ t in 0..(H : ℝ), B 0 [0, 0, 0, 1] t := by
    simp only [B, pow_zero, one_mul, eqU]
  have fQ : (∫ t in 0..(H : ℝ), Q 2 t) = ∫ t in 0..(H : ℝ), B 0 [0, 0] t := by
    simp only [B, pow_zero, one_mul, q₂]
  fin_cases u <;>
    simp only [nativeSpringSevenActionComponents, nativeSpringRowClockTerms,
      Matrix.cons_val_zero', Matrix.cons_val_succ',
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, v0, vH, vF, vT]
  · change 6 * m 0 ^ 2 * Q 2 0 = 6 * B 2 [0, 0] 0
    simp only [q₂, B]
    ring
  · change 4 * m 0 * Q 3 0 = 4 * B 1 [0, 0, 0] 0
    simp only [q₃, B, pow_one, mul_assoc]
  · change 6 * m H ^ 2 * Q 2 H = 6 * B 2 [0, 0] H
    simp only [q₂, B]
    ring
  · change 4 * m H * Q 3 H = 4 * B 1 [0, 0, 0] H
    simp only [q₃, B, pow_one, mul_assoc]
  · change 12 * (∫ t in 0..(H : ℝ), m t ^ 2 * Hf t) = _
    rw [fH]
    ring
  · change 4 * (∫ t in 0..(H : ℝ), m t * Rf t) = _
    rw [fR]
    ring
  · change Q 4 0 + Q 4 H + 4 * (∫ t in 0..(H : ℝ), Uf t)-
      12 * T * (∫ t in 0..(H : ℝ), Q 2 t) = _
    rw [fU, fQ, q₄, q₄]
    simp only [B, pow_zero, one_mul]
    ring

end C173.SpringBridge
