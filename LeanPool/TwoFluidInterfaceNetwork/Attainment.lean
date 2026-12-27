/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.TwoFluidInterfaceNetwork.Evolution

/-! # Equilibrium attainment, finite arrival, driven attainment, position targets.

Candidate model only. No added numbers.
-/

namespace LeanPool.TwoFluidInterfaceNetwork

public section

theorem width_equilibrium_attainment :
∀ {c s w eps : Rat} (_hc0 : 0 < c) (_hc2 : c < 2)
    (_heps : 0 < eps),
    ∃ n : Nat,
      absR (widthIter c s w n - eqWidth c s) < eps := by
  intro c s w eps _hc0 _hc2 _heps
  by_cases _hw : w = eqWidth c s
  · refine ⟨0, ?_⟩
    have : widthIter c s w 0 = w := rfl
    rw [this, _hw]
    have hz : absR (0 : Rat) = 0 := by
      unfold absR; grind
    rw [show eqWidth c s - eqWidth c s = 0 by grind, hz]
    exact _heps
  · have hdev : 0 < absR (w - eqWidth c s) :=
      absR_pos (by grind)
    have hfac : absR (1 - c) < 1 := by
      by_cases hsign : 0 ≤ 1 - c
      · rw [absR_of_nonneg hsign]; grind
      · rw [absR_of_nonpos (by grind)]; grind
    obtain ⟨n, hn⟩ := powR_tendsto_zero
      (absR_nonneg (1 - c)) hfac
      (show (0 : Rat) < eps / absR (w - eqWidth c s) from
        div_pos_of_pos_of_pos _heps hdev)
    refine ⟨n, ?_⟩
    have hclosed := (width_closed_form (c := c) (s := s)
      (w := w) (by grind) n).2
    rw [hclosed]
    have h := (Rat.mul_lt_mul_right hdev).mpr hn
    have hne : absR (w - eqWidth c s) ≠ 0 := by grind
    have e : eps / absR (w - eqWidth c s)
        * absR (w - eqWidth c s) = eps := by grind
    grind

theorem width_finite_arrival_characterization :
∀ {c s w : Rat} (_hc : c ≠ 0) (n : Nat),
    widthIter c s w n = eqWidth c s
      ↔ w = eqWidth c s ∨ (n ≠ 0 ∧ c = 1) := by
  intro c s w _hc n
  have hclosed := (width_closed_form (s := s) (w := w) _hc n).1
  constructor
  · intro h
    have hz : powR (1 - c) n * (w - eqWidth c s) = 0 := by
      rw [← hclosed, h]; grind
    rcases Rat.mul_eq_zero.mp hz with h1 | h2
    · by_cases hn : n = 0
      · left
        have : widthIter c s w 0 = w := rfl
        rw [hn] at h; rw [this] at h; exact h
      · right
        refine ⟨hn, ?_⟩
        have := (powR_eq_zero hn).mp h1
        grind
    · left; grind
  · rintro (h | ⟨hn, hc1⟩)
    · have hz : widthIter c s w n - eqWidth c s = 0 := by
        rw [hclosed, h]; grind
      grind
    · have hz : widthIter c s w n - eqWidth c s = 0 := by
        rw [hclosed, hc1]
        have : powR (1 - (1 : Rat)) n = 0 := by
          rw [show (1 : Rat) - 1 = 0 by grind]
          exact (powR_eq_zero hn).mpr rfl
        rw [this]; grind
      grind

theorem driven_attainment :
∀ {c w t p q g u : Rat} (_hp : 0 < p) (_hq : 0 < q),
    (∃ s : Rat, widthStep c s w = t
        ∧ ∀ s' : Rat, widthStep c s' w = t → s' = s)
      ∧ (∃ f : Rat, velocity p q f g = u
        ∧ ∀ f' : Rat, velocity p q f' g = u → f' = f) := by
  intro c w t p q g u _hp _hq
  constructor
  · refine ⟨t - (1 - c) * w, ?_, ?_⟩
    · unfold widthStep; grind
    · intro s hs
      unfold widthStep at hs; grind
  · refine ⟨g + u * (p + q), ?_, ?_⟩
    · unfold velocity; grind
    · intro f hf
      unfold velocity at hf
      have hsum : (0 : Rat) < p + q := by grind
      have h := congrArg (fun z => z * (p + q)) hf
      grind

theorem position_target_attainment :
∀ {x v t : Rat},
    ((∃ n : Nat, t ≤ posIter x v n) ↔ t ≤ x ∨ 0 < v)
      ∧ ((∃ n : Nat, posIter x v n ≤ t) ↔ x ≤ t ∨ v < 0) := by
  intro x v t
  constructor
  · constructor
    · rintro ⟨n, hn⟩
      by_cases hv : 0 < v
      · exact Or.inr hv
      · left
        rw [posIter_closed] at hn
        have hnn : (0 : Rat) ≤ n := nat_cast_nonneg n
        have h := Rat.mul_nonneg hnn
          (by grind : (0 : Rat) ≤ -v)
        grind
    · rintro (h | hv)
      · exact ⟨0, by grind [posIter]⟩
      · obtain ⟨n, hn⟩ := exists_nat_gt ((t - x) / v)
        refine ⟨n, ?_⟩
        rw [posIter_closed]
        have h := (Rat.mul_lt_mul_right hv).mpr hn
        have e : (t - x) / v * v = t - x := by grind
        grind
  · constructor
    · rintro ⟨n, hn⟩
      by_cases hv : v < 0
      · exact Or.inr hv
      · left
        rw [posIter_closed] at hn
        have hnn : (0 : Rat) ≤ n := nat_cast_nonneg n
        have h := Rat.mul_nonneg hnn (by grind : (0 : Rat) ≤ v)
        grind
    · rintro (h | hv)
      · exact ⟨0, by grind [posIter]⟩
      · obtain ⟨n, hn⟩ := exists_nat_gt ((x - t) / (-v))
        refine ⟨n, ?_⟩
        rw [posIter_closed]
        have hpos : (0 : Rat) < -v := by grind
        have h := (Rat.mul_lt_mul_right hpos).mpr hn
        have e : (x - t) / (-v) * (-v) = x - t := by grind
        grind

end

end LeanPool.TwoFluidInterfaceNetwork
