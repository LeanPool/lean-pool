/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.TwoFluidInterfaceNetwork.Attainment

/-! # Compression regimes and gap collision regimes, boundaries exact.

Candidate model only. No added numbers.
-/

namespace LeanPool.TwoFluidInterfaceNetwork

public section

theorem compression_regimes :
∀ {c s w : Rat} (_hc : c ≠ 0) (_hw : w ≠ eqWidth c s),
    (c = 1 → widthStep c s w = eqWidth c s)
      ∧ (c = 2 → widthStep c s w - eqWidth c s
          = - (w - eqWidth c s)
        ∧ absR (widthStep c s w - eqWidth c s)
          = absR (w - eqWidth c s))
      ∧ (2 < c → absR (w - eqWidth c s)
          < absR (widthStep c s w - eqWidth c s))
      ∧ (c < 0 → absR (w - eqWidth c s)
          < absR (widthStep c s w - eqWidth c s))
      ∧ (0 < c → c < 2 → c ≠ 1 →
          absR (widthStep c s w - eqWidth c s)
            < absR (w - eqWidth c s))
      ∧ (1 < c → (widthStep c s w - eqWidth c s)
            * (w - eqWidth c s) < 0) := by
  intro c s w _hc _hw
  have hdev := (width_step_deviation (s := s) (w := w) _hc).2.1
  have hpos : 0 < absR (w - eqWidth c s) :=
    absR_pos (by grind)
  have hstep_abs : absR (widthStep c s w - eqWidth c s)
      = absR (1 - c) * absR (w - eqWidth c s) := by
    rw [hdev, absR_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hc1
    have := (width_finite_arrival_characterization
        (s := s) (w := w) _hc 1).mpr
      (Or.inr ⟨by grind, hc1⟩)
    have e : widthIter c s w 1 = widthStep c s w := rfl
    rw [e] at this; exact this
  · intro _hc2
    constructor
    · rw [hdev, _hc2]; grind
    · rw [hstep_abs, _hc2]
      rw [absR_of_nonpos (by grind)]; grind
  · intro _hc2
    rw [hstep_abs]
    have hfac : 1 < absR (1 - c) := by
      by_cases hsign : 0 ≤ 1 - c
      · rw [absR_of_nonneg hsign]; grind
      · rw [absR_of_nonpos (by grind)]; grind
    have h := (Rat.mul_lt_mul_right hpos).mpr hfac
    grind
  · intro _hc0
    rw [hstep_abs]
    have hfac : 1 < absR (1 - c) := by
      by_cases hsign : 0 ≤ 1 - c
      · rw [absR_of_nonneg hsign]; grind
      · rw [absR_of_nonpos (by grind)]; grind
    have h := (Rat.mul_lt_mul_right hpos).mpr hfac
    grind
  · intro _hc0 _hc2 _
    rw [hstep_abs]
    have hfac : absR (1 - c) < 1 := by
      by_cases hsign : 0 ≤ 1 - c
      · rw [absR_of_nonneg hsign]; grind
      · rw [absR_of_nonpos (by grind)]; grind
    have h := (Rat.mul_lt_mul_right hpos).mpr hfac
    grind
  · intro hc1
    rw [hdev]
    have hsq : 0 < (w - eqWidth c s) * (w - eqWidth c s) :=
      sq_pos (by grind)
    have h := (Rat.mul_lt_mul_right hsq).mpr
      (show (1 - c) < 0 by grind)
    grind

theorem gap_collision_regimes :
∀ {x1 x2 v1 v2 : Rat},
    ((∃ n : Nat, gapIter x1 x2 v1 v2 n ≤ 0)
      ↔ x2 - x1 ≤ 0 ∨ v2 < v1)
      ∧ (0 < x2 - x1 → v1 ≤ v2 → ∀ n : Nat,
          x2 - x1 ≤ gapIter x1 x2 v1 v2 n) := by
  intro x1 x2 v1 v2
  constructor
  · constructor
    · rintro ⟨n, hn⟩
      by_cases hv : v2 < v1
      · exact Or.inr hv
      · left
        have hgap := (gap_evolution_closed_form (x1 := x1)
          (x2 := x2) (v1 := v1) (v2 := v2) n).1
        rw [hgap] at hn
        have hnn : (0 : Rat) ≤ n := nat_cast_nonneg n
        have h := Rat.mul_nonneg hnn
          (by grind : (0 : Rat) ≤ v2 - v1)
        grind
    · rintro (h | hv)
      · exact ⟨0, by unfold gapIter posIter; grind⟩
      · obtain ⟨n, hn⟩ :=
          exists_nat_gt ((x2 - x1) / (v1 - v2))
        refine ⟨n, ?_⟩
        rw [(gap_evolution_closed_form (x1 := x1) (x2 := x2)
          (v1 := v1) (v2 := v2) n).1]
        have hpos : (0 : Rat) < v1 - v2 := by grind
        have h := (Rat.mul_lt_mul_right hpos).mpr hn
        have e : (x2 - x1) / (v1 - v2) * (v1 - v2)
            = x2 - x1 := by grind
        grind
  · intro hgap hv n
    rw [(gap_evolution_closed_form (x1 := x1) (x2 := x2)
          (v1 := v1) (v2 := v2) n).1]
    have hnn : (0 : Rat) ≤ n := nat_cast_nonneg n
    have h := Rat.mul_nonneg hnn
      (by grind : (0 : Rat) ≤ v2 - v1)
    grind

end

end LeanPool.TwoFluidInterfaceNetwork
