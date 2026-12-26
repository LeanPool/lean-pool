/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringSevenActionComponents
public import LeanPool.C173.C173NativeSpringDarkMonomialVertexCovariance
public import LeanPool.C173.C173NativeSpringDarkForce
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Dark Action Word Table -/

@[expose] public section
noncomputable section
open Matrix Set MeasureTheory
open scoped NNReal BigOperators
namespace C173.SpringBridge

open C173.Pathwise C173.RootDensity C173.Call38 C173.Call40 C173.Call43

/-- A single site's exact identity/stiffness row word, with no
linear-combination replacement or normalized bright coordinates. -/
def nativeSpringDarkFlagWord {H : ℝ≥0}
    (G : PairGraph) (α κ : ℝ) (i : Site) (w : List (Fin 2))
    (s : Horizon (H : ℝ)) (z : StatePath Site H) : ℝ :=
  nativeSpringDarkClockMonomial G α κ id (fun _ => i) w s z

private theorem actual_dark_flag_value {H : ℝ≥0}
    (G : PairGraph) (α κ : ℝ) (i : Site) (s : Horizon (H : ℝ)) (z : StatePath Site H)
    (j : Fin 2) :
    pairLabels G α κ (id : Fin 2 → Fin 2) (fun _ => i) (fun _ => s) z j =
      if j = 0 then z s i else (pairStiffness G α κ *ᵥ z s) i := by
  fin_cases j
  · change ((pairStiffness G α κ) ^ ((0 : Fin 2).val) *ᵥ z s) i = _
    simp
  · change ((pairStiffness G α κ) ^ ((1 : Fin 2).val) *ᵥ z s) i = _
    simp

/-- At every physical interior or endpoint date, Q signs and all force
shapes H,R,U are literally finite sums of native dark row words. H is
also exactly the checked force carrier used by the variance theorem. -/
theorem native_spring_dark_action_shapes_as_actual_words {H : ℝ≥0}
    (G : PairGraph) (α κ : ℝ) (s : Horizon (H : ℝ)) (z : StatePath Site H) :
    let W (i : Site) (l : List (Fin 2)) := nativeSpringDarkFlagWord G α κ i l s z
    (∀ n, nativeSpringExtendedDarkPower z n s = ∑ i : Site, W i (List.replicate n 0)) ∧
    nativeSpringExtendedH G α κ z s = (∑ i : Site, (W i [0, 1] + α * W i [0, 0])) ∧
    nativeSpringExtendedR G α κ z s = (∑ i : Site, (3 * W i [0, 0, 1] + α * W i [0, 0, 0])) ∧
    nativeSpringExtendedU G α κ z s = (∑ i : Site, W i [0, 0, 0, 1]) ∧
    nativeSpringExtendedH G α κ z s = nativeSpringDarkForce G α κ s z := by
  let X := z s
  let K := pairStiffness G α κ
  let W (i : Site) (l : List (Fin 2)) := nativeSpringDarkFlagWord G α κ i l s z
  have hZ : extendPath H.coe_nonneg z s = X := by
    simp only [extendPath, projIcc_of_mem H.coe_nonneg s.property, X]
  have eval (i : Site) (j : Fin 2) (l : List (Fin 2)) :
      W i (j::l) = (if j=0 then X i else (K *ᵥ X) i) * W i l := by
    change pairLabels G α κ id (fun _ => i) (fun _ => s) z j * W i l = _
    rw [actual_dark_flag_value]
  have nil (i : Site) : W i [] = 1 := rfl
  have n (i : Site) (k : ℕ) : W i (List.replicate k 0) = (X i) ^ k := by
    induction k with
    | zero => exact nil i
    | succ k ih =>
      rw [List.replicate_succ, eval, ite_eq_left rfl, ih, pow_succ']
  -- The equality transport exposes exactly the native extended path, not the force weights.
  have hq (k : ℕ) : nativeSpringExtendedDarkPower z k s = ∑ i : Site, (X i) ^ k := by
    unfold nativeSpringExtendedDarkPower
    rw [hZ]
  have hh : nativeSpringExtendedH G α κ z s =
      ∑ i : Site, X i * ((K *ᵥ X) i + α * X i) := by
    unfold nativeSpringExtendedH
    rw [hZ]
  have hr : nativeSpringExtendedR G α κ z s =
      ∑ i : Site, (3 * (X i) ^ 2 * (K *ᵥ X) i + α * (X i) ^ 3) := by
    unfold nativeSpringExtendedR
    rw [hZ]
  have hu : nativeSpringExtendedU G α κ z s =
      ∑ i : Site, (X i) ^ 3 * (K *ᵥ X) i := by
    unfold nativeSpringExtendedU
    rw [hZ]
  change (∀ k, nativeSpringExtendedDarkPower z k s = ∑ i : Site, W i (List.replicate k 0)) ∧
    nativeSpringExtendedH G α κ z s = (∑ i : Site, (W i [0, 1] + α * W i [0, 0])) ∧
    nativeSpringExtendedR G α κ z s = (∑ i : Site, (3 * W i [0, 0, 1] + α * W i [0, 0, 0])) ∧
    nativeSpringExtendedU G α κ z s = (∑ i : Site, W i [0, 0, 0, 1]) ∧
    nativeSpringExtendedH G α κ z s = nativeSpringDarkForce G α κ s z
  have w0 (i : Site) (l : List (Fin 2)) : W i (0::l) = X i * W i l := by
    rw [eval, ite_eq_left rfl]
  have w1 (i : Site) (l : List (Fin 2)) : W i (1::l) = (K *ᵥ X) i * W i l := by
    rw [eval, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  refine ⟨fun k => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [n, hq]
  · rw [hh]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [w0, w1, nil, mul_one]
    ring
  · rw [hr]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [w0, w1, nil, mul_one]
    ring
  · rw [hu]
    apply Finset.sum_congr rfl
    intro i _
    simp only [w0, w1, nil, mul_one]
    ring
  · rw [hh]
    unfold nativeSpringDarkForce
    apply Finset.sum_congr rfl
    intro i _
    have ei₀ := actual_dark_flag_value G α κ i s z 0
    have ei₁ := actual_dark_flag_value G α κ i s z 1
    change Call27.linearMode (pairLegRow G α κ 0 i) (z s) = _ at ei₀
    change Call27.linearMode (pairLegRow G α κ 1 i) (z s) = _ at ei₁
    rw [ite_eq_left rfl] at ei₀
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] at ei₁
    rw [ei₀, ei₁]

end C173.SpringBridge
