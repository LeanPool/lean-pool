/-
Copyright (c) 2026 Joseph Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.CapillaryRiseInterface.Basic
public import LeanPool.CapillaryRiseInterface.Evolution

/-! # Capillary rise: attainment and obstruction

Every height and margin tolerance is attained at
some positive width, exact arrival at equilibrium
is characterized exactly, and driven height and
margin targets are attained uniquely inside their
true feasible ranges. Candidate only, declared
inputs only, no added numbers.
-/

namespace LeanPool.CapillaryRiseInterface

public section

theorem height_above_bound {A B : Rat} (_hA : 0 < A) :
    ∃ sigma : Rat, 0 < sigma ∧ B < eqHeight A sigma := by
  obtain ⟨n, hn⟩ := exists_nat_gt B
  refine ⟨A / ((n : Rat) + 1), div_pos_of_pos _hA (by
    have := nat_cast_nonneg n; grind), ?_⟩
  unfold eqHeight
  have e : A / (A / ((n : Rat) + 1)) = (n : Rat) + 1 := by grind
  rw [e]; grind

theorem height_below_eps {A eps : Rat} (_hA : 0 < A)
    (_heps : 0 < eps) :
    ∃ sigma : Rat, 0 < sigma ∧ eqHeight A sigma < eps := by
  refine ⟨(A + 1) / eps, div_pos_of_pos (by grind) _heps, ?_⟩
  unfold eqHeight
  rw [Rat.div_lt_iff (div_pos_of_pos (by grind) _heps)]
  have e : eps * ((A + 1) / eps) = A + 1 := by grind
  rw [e]; grind

theorem margin_above_bound {A D B : Rat} (_hA : 0 < A) :
    ∃ sigma : Rat, 0 < sigma ∧ B < heightMargin A sigma D := by
  obtain ⟨sigma, hs, h⟩ := height_above_bound (A := A)
    (B := B + D) _hA
  exact ⟨sigma, hs, by unfold heightMargin; grind⟩

theorem column_tolerance {A sigma h : Rat} (_hs : sigma ≠ 0) :
    ∃ lam : Rat, columnStep A sigma lam h = eqHeight A sigma :=
  ⟨1, columnStep_one _hs⟩

theorem arrival_iff {A sigma lam h0 : Rat} (_hs : sigma ≠ 0)
    {n : Nat} (_hn : 1 ≤ n) :
    columnAt A sigma lam h0 n = eqHeight A sigma ↔
      lam = 1 ∨ h0 = eqHeight A sigma := by
  constructor
  · intro h
    by_cases hlam : lam = 1
    · exact Or.inl hlam
    · right
      have hdev := deviation_closed (A := A) (sigma := sigma) (lam := lam) (h0 := h0) _hs n
      rw [h] at hdev
      have hpow : (1 - lam) ^ n ≠ 0 :=
        pow_ne_zero_rat (by grind) n
      by_cases hc : h0 = eqHeight A sigma
      · exact hc
      · exfalso
        have hprod : (1 - lam) ^ n * (h0 - eqHeight A sigma)
          ≠ 0 := by
          intro hz
          have h2 : h0 - eqHeight A sigma
              = ((1 - lam) ^ n * (h0 - eqHeight A sigma)) *
                ((1 - lam) ^ n)⁻¹ := by grind
          rw [hz] at h2; grind
        grind
  · rintro (rfl | rfl)
    · exact columnAt_one_lam _hs _hn
    · exact columnAt_fixed _hs n

theorem driven_height_target {A t : Rat} (_hA : 0 < A)
    (_ht : 0 < t) :
    ∃ sigma : Rat, (0 < sigma ∧ eqHeight A sigma = t) ∧
      ∀ s : Rat, 0 < s → eqHeight A s = t → s = sigma := by
  refine ⟨A / t, ⟨div_pos_of_pos _hA _ht, ?_⟩, ?_⟩
  · unfold eqHeight; grind
  · intro s hs h
    unfold eqHeight at h; grind

theorem driven_margin_target {A D m : Rat} (_hA : 0 < A)
    (_hm : 0 < D + m) :
    ∃ sigma : Rat, (0 < sigma ∧ heightMargin A sigma D = m) ∧
      ∀ s : Rat, 0 < s → heightMargin A s D = m → s = sigma := by
  obtain ⟨sigma, ⟨hs, h⟩, huniq⟩ :=
    driven_height_target _hA _hm
  refine ⟨sigma, ⟨hs, by unfold heightMargin; grind⟩, ?_⟩
  intro s hs' h'
  apply huniq s hs'
  unfold heightMargin at h'; grind

theorem driven_drive_target {sigma t : Rat} (_hs : sigma ≠ 0) :
    ∃ A : Rat, eqHeight A sigma = t :=
  ⟨sigma * t, by unfold eqHeight; grind⟩


theorem height_between_bounds {A lo hi : Rat}
    (_hA : 0 < A) (_hlo : 0 < lo) (_hlt : lo < hi) :
    ∃ sigma : Rat, 0 < sigma ∧
      lo < eqHeight A sigma ∧ eqHeight A sigma < hi := by
  obtain ⟨sigma, ⟨hs, h⟩, _huniq⟩ :=
    driven_height_target _hA (show (0:Rat) < (lo + hi) / 2 by grind)
  exact ⟨sigma, hs, by rw [h]; grind, by rw [h]; grind⟩

theorem margin_below_eps {A D eps : Rat} (_hA : 0 < A)
    (_heps : 0 < eps) :
    ∃ sigma : Rat, 0 < sigma ∧
      heightMargin A sigma D < eps - D := by
  obtain ⟨sigma, hs, h⟩ := height_below_eps _hA _heps
  exact ⟨sigma, hs, by unfold heightMargin; grind⟩

theorem width_for_margin_zero {A D : Rat} (_hA : 0 < A)
    (_hD : 0 < D) :
    ∃ sigma : Rat, 0 < sigma ∧
      heightMargin A sigma D = 0 :=
  ⟨critWidth A D, critWidth_pos _hA _hD,
    margin_at_crit (ne_zero_of_pos _hA) (ne_zero_of_pos _hD)⟩

/-! ## Main declarations -/

theorem tolerance_attainment {A sigma h D B eps : Rat} (_hA : 0 < A)
(_hs : sigma ≠ 0) (_heps : 0 < eps) :
    (∃ s : Rat, 0 < s ∧ B < eqHeight A s) ∧ (∃ s : Rat, 0 < s ∧ eqHeight
    A s < eps) ∧ (∃ s : Rat, 0 < s ∧ B < heightMargin A s D) ∧ (∃ lam :
    Rat, columnStep A sigma lam h = eqHeight A sigma) := by
  exact ⟨height_above_bound _hA, height_below_eps _hA _heps, margin_above_bound _hA,
    column_tolerance _hs⟩

theorem finite_arrival_obstruction {A sigma lam h0 : Rat} (_hs : sigma ≠
0) :
    (∀ n : Nat, 1 ≤ n → (columnAt A sigma lam h0 n = eqHeight A sigma ↔
    lam = 1 ∨ h0 = eqHeight A sigma)) ∧ (lam ≠ 1 → h0 ≠ eqHeight A sigma
    → ∀ n : Nat, 1 ≤ n → columnAt A sigma lam h0 n ≠ eqHeight A sigma) ∧
    columnAt A sigma lam h0 0 = h0 := by
  exact ⟨fun n hn => arrival_iff _hs hn,
    fun hlam hh n hn harr => by have := (arrival_iff _hs hn).mp harr; grind,
    columnAt_zero A sigma lam h0⟩

theorem driven_attainment {A sigma D t m : Rat} (_hA : 0 < A) (_hs :
sigma ≠ 0) (_ht : 0 < t) (_hm : 0 < D + m) :
    (∃ s : Rat, (0 < s ∧ eqHeight A s = t) ∧ ∀ s' : Rat, 0 < s' →
    eqHeight A s' = t → s' = s) ∧ (∃ s : Rat, (0 < s ∧ heightMargin A s
    D = m) ∧ ∀ s' : Rat, 0 < s' → heightMargin A s' D = m → s' = s) ∧ (∃
    A' : Rat, eqHeight A' sigma = t) := by
  exact ⟨driven_height_target _hA _ht, driven_margin_target _hA _hm, driven_drive_target _hs⟩

end

end LeanPool.CapillaryRiseInterface
