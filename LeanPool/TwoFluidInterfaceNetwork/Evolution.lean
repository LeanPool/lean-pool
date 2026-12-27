/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.TwoFluidInterfaceNetwork.Basic

/-! # Exact width, position, and gap evolution closed forms.

Candidate model only. No added numbers.
-/

namespace LeanPool.TwoFluidInterfaceNetwork

public section

theorem width_step_deviation :
∀ {c s w : Rat} (_hc : c ≠ 0),
    widthStep c s (eqWidth c s) = eqWidth c s
      ∧ widthStep c s w - eqWidth c s
          = (1 - c) * (w - eqWidth c s)
      ∧ widthStep c s w - w = s - c * w
      ∧ (widthStep c s w = w ↔ w = eqWidth c s) := by
  intro c s w _hc
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [widthStep, eqWidth] <;> grind

theorem widthIter_deviation {c s w : Rat}
    (hc : c ≠ 0) (n : Nat) :
    widthIter c s w n - eqWidth c s
      = powR (1 - c) n * (w - eqWidth c s) := by
  induction n with
  | zero => grind [powR, widthIter]
  | succ k ih =>
    have hstep : widthIter c s w (k + 1)
        = widthStep c s (widthIter c s w k) := rfl
    rw [hstep]
    have hdev := (width_step_deviation (s := s)
      (w := widthIter c s w k) hc).2.1
    have h := hdev
    rw [powR_succ]
    grind

theorem posIter_closed (x v : Rat) (n : Nat) :
    posIter x v n = x + n * v := by
  induction n with
  | zero => grind [posIter]
  | succ k ih =>
    have hstep : posIter x v (k + 1)
        = posIter x v k + v := rfl
    rw [hstep, ih]
    grind

theorem widthIter_no_compression (s w : Rat)
    (n : Nat) :
    widthIter 0 s w n = w + n * s := by
  induction n with
  | zero => grind [widthIter]
  | succ k ih =>
    have hstep : widthIter 0 s w (k + 1)
        = widthStep 0 s (widthIter 0 s w k) := rfl
    rw [hstep, ih]
    unfold widthStep
    grind

theorem width_closed_form :
∀ {c s w : Rat} (_hc : c ≠ 0) (n : Nat),
    widthIter c s w n - eqWidth c s
        = powR (1 - c) n * (w - eqWidth c s)
      ∧ absR (widthIter c s w n - eqWidth c s)
          = powR (absR (1 - c)) n
            * absR (w - eqWidth c s) := by
  intro c s w _hc n
  constructor
  · exact widthIter_deviation _hc n
  · rw [widthIter_deviation _hc n, absR_mul, absR_powR]

theorem position_evolution_closed_form :
∀ {x v : Rat} (n : Nat),
    posIter x v n = x + n * v
      ∧ posIter x v (n + 1) - posIter x v n = v
      ∧ (v = 0 → posIter x v n = x) := by
  intro x v n
  refine ⟨posIter_closed x v n, ?_, ?_⟩
  · rw [posIter_closed, posIter_closed]; grind
  · intro hv; rw [posIter_closed, hv]; grind

theorem gap_evolution_closed_form :
∀ {x1 x2 v1 v2 : Rat} (n : Nat),
    gapIter x1 x2 v1 v2 n
        = (x2 - x1) + n * (v2 - v1)
      ∧ gapIter x1 x2 v1 v2 (n + 1)
          - gapIter x1 x2 v1 v2 n = v2 - v1 := by
  intro x1 x2 v1 v2 n
  constructor
  · unfold gapIter
    rw [posIter_closed, posIter_closed]; grind
  · unfold gapIter
    rw [posIter_closed, posIter_closed,
      posIter_closed, posIter_closed]; grind

end

end LeanPool.TwoFluidInterfaceNetwork
