/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.EquivalencePrincipleInterface.Evolution

/-! # Attainment for the pair fall

Candidate model only. Claims only what Lean proves.
No added numbers: targets, tolerances, and bounds are
declared inputs.

Attainment content: a unique differential
acceleration attains any declared signed displacement target
at any positive step count, a unique composition
coupling attains it through the interface, a unique
hesitance attains any declared Eötvös target, and a
unique initial relative velocity attains any
signed displacement target. Nonzero differential acceleration
eventually exceeds every declared bound in its own
direction. Exact universality from rest attains
nothing new: the signed displacement never moves.
-/

namespace LeanPool.EquivalencePrincipleInterface

public section

/-- Absolute value on `Rat`, by cases on sign. -/
@[expose] def absR (a : Rat) : Rat :=
  if 0 ≤ a then a else -a

theorem absR_of_nonneg {a : Rat} (h : 0 ≤ a) :
    absR a = a := by
  simp [absR, h]

theorem absR_of_nonpos {a : Rat} (h : a ≤ 0) :
    absR a = -a := by
  by_cases h1 : 0 ≤ a
  · have h2 : a = 0 := by grind
    rw [h2]
    simp [absR]
  · simp [absR, h1]

theorem absR_nonneg (a : Rat) : 0 ≤ absR a := by
  by_cases h : 0 ≤ a
  · rw [absR_of_nonneg h]; exact h
  · rw [absR_of_nonpos (by grind)]; grind

theorem le_absR (a : Rat) : a ≤ absR a := by
  by_cases h : 0 ≤ a
  · rw [absR_of_nonneg h]; grind
  · rw [absR_of_nonpos (by grind)]; grind

theorem neg_le_absR (a : Rat) : -a ≤ absR a := by
  by_cases h : 0 ≤ a
  · rw [absR_of_nonneg h]; grind
  · rw [absR_of_nonpos (by grind)]; grind

theorem absR_eq_zero_iff {a : Rat} :
    absR a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h1 := le_absR a
    have h2 := neg_le_absR a
    grind
  · intro h
    rw [h, absR_of_nonneg (by grind)]

theorem absR_pos_of_ne {a : Rat} (h : a ≠ 0) :
    0 < absR a := by
  have h1 := absR_nonneg a
  have h2 : absR a ≠ 0 := by
    intro hc
    exact h (absR_eq_zero_iff.mp hc)
  grind

/-! ## Driven differential acceleration -/

/-- Unique differential acceleration attaining a
declared signed displacement target at step `n`. -/
@[expose] def driveDelta (tau d0 u0 target : Rat)
    (n : Nat) : Rat :=
  2 * (target - d0 - n * tau * u0)
    / (tau * tau * (n * (n + 1)))

theorem driveDelta_attains
    {tau d0 u0 target : Rat} (htau : tau ≠ 0)
    {n : Nat} (hn : 0 < n) :
    sepAt tau (driveDelta tau d0 u0 target n) d0 u0 n
      = target := by
  rw [sepAt_closed]
  unfold driveDelta
  have hn' : (n : Rat) ≠ 0 := by
    have h := nat_cast_nonneg n
    by_cases hc : (n : Rat) = 0
    · exfalso
      have h2 : n = 0 := by
        by_cases h3 : n = 0
        · exact h3
        · exfalso
          have h4 : (0:Rat) < n := by
            cases n with
            | zero => exact absurd rfl h3
            | succ k => exact nat_cast_pos_succ k
          grind
      omega
    · exact hc
  have hn1 : ((n : Rat) + 1) ≠ 0 := by
    have h := nat_cast_nonneg n
    grind
  grind

theorem driveDelta_unique
    {tau d0 u0 target delta : Rat} (htau : tau ≠ 0)
    {n : Nat} (hn : 0 < n)
    (h : sepAt tau delta d0 u0 n = target) :
    delta = driveDelta tau d0 u0 target n := by
  rw [sepAt_closed] at h
  unfold driveDelta
  have hn' : (n : Rat) ≠ 0 := by
    by_cases hc : (n : Rat) = 0
    · exfalso
      have h2 : n = 0 := by
        by_cases h3 : n = 0
        · exact h3
        · exfalso
          have h4 : (0:Rat) < n := by
            cases n with
            | zero => exact absurd rfl h3
            | succ k => exact nat_cast_pos_succ k
          grind
      omega
    · exact hc
  have hn1 : ((n : Rat) + 1) ≠ 0 := by
    have h2 := nat_cast_nonneg n
    grind
  grind

theorem driveDelta_rest
    (tau d0 target : Rat) (n : Nat) :
    driveDelta tau d0 0 target n
      = 2 * (target - d0)
        / (tau * tau * (n * (n + 1))) := by
  unfold driveDelta
  grind

theorem driveDelta_null_target
    {tau d0 u0 : Rat} {n : Nat} :
    driveDelta tau d0 u0 (d0 + n * tau * u0) n = 0 := by
  unfold driveDelta
  grind

/-! ## Driven coupling and hesitance -/

theorem driven_coupling_attains
    {g h tau d0 u0 target c2 : Rat}
    (hg : g ≠ 0) (hh : h ≠ 0) (htau : tau ≠ 0)
    {n : Nat} (hn : 0 < n) :
    sepAt tau
        (diffAccel g h
          (c2 + driveDelta tau d0 u0 target n / (g * h))
          c2)
        d0 u0 n = target := by
  have hdiff : diffAccel g h
      (c2 + driveDelta tau d0 u0 target n / (g * h)) c2
      = driveDelta tau d0 u0 target n := by
    rw [diffAccel_eq]
    grind
  rw [hdiff]
  exact driveDelta_attains htau hn

theorem driven_coupling_unique
    {g h tau d0 u0 target c1 c2 : Rat}
    (hg : g ≠ 0) (hh : h ≠ 0) (htau : tau ≠ 0)
    {n : Nat} (hn : 0 < n)
    (hEq : sepAt tau (diffAccel g h c1 c2) d0 u0 n
      = target) :
    c1 = c2 + driveDelta tau d0 u0 target n / (g * h) := by
  have hdelta := driveDelta_unique htau hn hEq
  rw [diffAccel_eq] at hdelta
  grind

/-- Hesitance attaining a declared Eötvös target at
declared couplings. -/
@[expose] def driveHesitance (eta c1 c2 : Rat) : Rat :=
  2 * eta / (2 * (c1 - c2) - eta * (c1 + c2))

theorem driveHesitance_attains
    {g eta c1 c2 : Rat} (hg : g ≠ 0)
    (hden : 2 * (c1 - c2) - eta * (c1 + c2) ≠ 0)
    (hden2 : 2 + driveHesitance eta c1 c2 * (c1 + c2)
      ≠ 0) :
    eotvos g (driveHesitance eta c1 c2) c1 c2 = eta := by
  rw [eotvos_formula hg]
  unfold driveHesitance at hden2 ⊢
  grind

theorem driveHesitance_unique
    {g h eta c1 c2 : Rat} (hg : g ≠ 0)
    (hden : 2 * (c1 - c2) - eta * (c1 + c2) ≠ 0)
    (hden2 : 2 + h * (c1 + c2) ≠ 0)
    (hEq : eotvos g h c1 c2 = eta) :
    h = driveHesitance eta c1 c2 := by
  unfold driveHesitance
  have h2 := eotvos_invert_hesitance hg hden2 (by
    rw [hEq]
    exact hden)
  rw [hEq] at h2
  exact h2

/-! ## Driven initial velocity and target velocity -/

theorem driven_velocity_attains
    {tau delta d0 target : Rat} (htau : tau ≠ 0)
    {n : Nat} (hn : 0 < n) :
    sepAt tau delta d0
        ((target - d0
          - tau * tau * delta * (n * (n + 1) / 2))
          / (n * tau)) n = target := by
  rw [sepAt_closed]
  have hn' : (n : Rat) ≠ 0 := by
    by_cases hc : (n : Rat) = 0
    · exfalso
      have h2 : n = 0 := by
        by_cases h3 : n = 0
        · exact h3
        · exfalso
          have h4 : (0:Rat) < n := by
            cases n with
            | zero => exact absurd rfl h3
            | succ k => exact nat_cast_pos_succ k
          grind
      omega
    · exact hc
  grind

theorem driven_velocity_unique
    {tau delta d0 u0 target : Rat} (htau : tau ≠ 0)
    {n : Nat} (hn : 0 < n)
    (hEq : sepAt tau delta d0 u0 n = target) :
    u0 = (target - d0
      - tau * tau * delta * (n * (n + 1) / 2))
      / (n * tau) := by
  rw [sepAt_closed] at hEq
  have hn' : (n : Rat) ≠ 0 := by
    by_cases hc : (n : Rat) = 0
    · exfalso
      have h2 : n = 0 := by
        by_cases h3 : n = 0
        · exact h3
        · exfalso
          have h4 : (0:Rat) < n := by
            cases n with
            | zero => exact absurd rfl h3
            | succ k => exact nat_cast_pos_succ k
          grind
      omega
    · exact hc
  grind

theorem target_velocity_delta_unique
    {tau delta d0 u0 target : Rat} (htau : tau ≠ 0)
    {n : Nat} (hn : 0 < n)
    (hEq : velAt tau delta d0 u0 n = target) :
    delta = (target - u0) / (n * tau) := by
  rw [velAt_closed] at hEq
  have hn' : (n : Rat) ≠ 0 := by
    by_cases hc : (n : Rat) = 0
    · exfalso
      have h2 : n = 0 := by
        by_cases h3 : n = 0
        · exact h3
        · exfalso
          have h4 : (0:Rat) < n := by
            cases n with
            | zero => exact absurd rfl h3
            | succ k => exact nat_cast_pos_succ k
          grind
      omega
    · exact hc
  grind

/-! ## Eventual exceedance -/

theorem sepAt_eventually_gt
    {tau delta d0 u0 : Rat} (htau : 0 < tau)
    (hdelta : 0 < delta) (B : Rat) :
    ∃ n : Nat, B < sepAt tau delta d0 u0 n := by
  obtain ⟨n1, hn1⟩ := exists_nat_gt
    (2 * (absR (tau * u0) + 1) / (tau * tau * delta))
  obtain ⟨n2, hn2⟩ := exists_nat_gt (B - d0)
  refine ⟨n1 + n2 + 1, ?_⟩
  rw [sepAt_closed]
  have hcast : (((n1 + n2 + 1 : Nat)) : Rat)
      = (n1 : Rat) + (n2 : Rat) + 1 := by
    simp
  have hn1' : (n1 : Rat)
      ≤ ((n1 + n2 + 1 : Nat) : Rat) := by
    rw [hcast]
    have h2 := nat_cast_nonneg n2
    grind
  have hn2' : (n2 : Rat)
      ≤ ((n1 + n2 + 1 : Nat) : Rat) := by
    rw [hcast]
    have h2 := nat_cast_nonneg n1
    grind
  have hnn := nat_cast_nonneg (n1 + n2 + 1)
  have hprod_pos : (0:Rat) < tau * tau * delta :=
    Rat.mul_pos (Rat.mul_pos htau htau) hdelta
  have hquad : 2 * (absR (tau * u0) + 1)
      < tau * tau * delta
        * (((n1 + n2 + 1 : Nat) : Rat) + 1) := by
    have h3 : 2 * (absR (tau * u0) + 1)
        / (tau * tau * delta)
        < ((n1 + n2 + 1 : Nat) : Rat) + 1 := by
      grind
    rw [Rat.div_lt_iff hprod_pos] at h3
    grind
  have habs := neg_le_absR (tau * u0)
  have hbound : ((n1 + n2 + 1 : Nat) : Rat)
      ≤ tau * tau * delta
        * ((((n1 + n2 + 1 : Nat) : Rat))
          * (((n1 + n2 + 1 : Nat) : Rat) + 1) / 2)
        + ((n1 + n2 + 1 : Nat) : Rat) * tau * u0 := by
    have h4 : ((n1 + n2 + 1 : Nat) : Rat)
        * (2 * (absR (tau * u0) + 1))
        ≤ ((n1 + n2 + 1 : Nat) : Rat)
          * (tau * tau * delta
            * (((n1 + n2 + 1 : Nat) : Rat) + 1)) :=
      Rat.mul_le_mul_of_nonneg_left
        (by grind) hnn
    have h5 := Rat.mul_le_mul_of_nonneg_left habs hnn
    grind
  grind

theorem sepAt_eventually_lt
    {tau delta d0 u0 : Rat} (htau : 0 < tau)
    (hdelta : delta < 0) (B : Rat) :
    ∃ n : Nat, sepAt tau delta d0 u0 n < B := by
  obtain ⟨n, hn⟩ := sepAt_eventually_gt
    (d0 := -d0) (u0 := -u0) htau
    (show (0:Rat) < -delta by grind) (-B)
  refine ⟨n, ?_⟩
  have hscale : sepAt tau (-delta) (-d0) (-u0) n
      = -sepAt tau delta d0 u0 n := by
    have h2 := sepAt_scale tau delta d0 u0 (-1) n
    grind
  grind

theorem velAt_eventually_pos
    {tau delta d0 u0 : Rat} (htau : 0 < tau)
    (hdelta : 0 < delta) :
    ∃ n : Nat, 0 < velAt tau delta d0 u0 n := by
  obtain ⟨n, hn⟩ := exists_nat_gt
    (-u0 / (tau * delta))
  refine ⟨n, ?_⟩
  rw [velAt_closed]
  have hprod : (0:Rat) < tau * delta :=
    Rat.mul_pos htau hdelta
  rw [Rat.div_lt_iff hprod] at hn
  have h2 := (Rat.mul_lt_mul_right hprod).mpr hn
  grind

theorem sepAt_eventually_pos
    {tau delta d0 u0 : Rat} (htau : 0 < tau)
    (hdelta : 0 < delta) :
    ∃ n : Nat, 0 < sepAt tau delta d0 u0 n :=
  sepAt_eventually_gt htau hdelta 0

theorem sepAt_eventually_neg
    {tau delta d0 u0 : Rat} (htau : 0 < tau)
    (hdelta : delta < 0) :
    ∃ n : Nat, sepAt tau delta d0 u0 n < 0 :=
  sepAt_eventually_lt htau hdelta 0

/-! ## Null fall and finite meeting -/

theorem null_rest_never_moves
    (tau d0 : Rat) (n : Nat) :
    sepAt tau 0 d0 0 n = d0 ∧ velAt tau 0 d0 0 n = 0 := by
  refine ⟨sepAt_null_rest tau d0 n, ?_⟩
  rw [velAt_null_closed]

theorem null_rest_target_obstruction
    {tau d0 target : Rat} (h : target ≠ d0) (n : Nat) :
    sepAt tau 0 d0 0 n ≠ target := by
  rw [sepAt_null_rest]
  intro hc
  exact h hc.symm

theorem rest_meeting_only_at_start
    {tau delta d0 : Rat} (htau : tau ≠ 0)
    (hdelta : delta ≠ 0) {n : Nat}
    (h : sepAt tau delta d0 0 n = d0) :
    n = 0 := by
  rw [sepAt_rest_closed] at h
  have hprod : tau * tau * delta
      * (n * (n + 1) / 2) = 0 := by grind
  cases Rat.mul_eq_zero.mp hprod with
  | inl h2 =>
    exfalso
    cases Rat.mul_eq_zero.mp h2 with
    | inl h3 =>
      cases Rat.mul_eq_zero.mp h3 with
      | inl h4 => exact htau h4
      | inr h4 => exact htau h4
    | inr h3 => exact hdelta h3
  | inr h2 =>
    by_cases hn : n = 0
    · exact hn
    · exfalso
      have hn' : (0:Rat) < n := by
        cases n with
        | zero => exact absurd rfl hn
        | succ k => exact nat_cast_pos_succ k
      have h3 : (0:Rat) < n * (n + 1) / 2 :=
        div_pos_of_pos_of_pos
          (Rat.mul_pos hn' (by grind)) (by grind)
      grind

theorem null_drift_eventually_gt
    {tau d0 u0 : Rat} (htau : 0 < tau)
    (hu : 0 < u0) (B : Rat) :
    ∃ n : Nat, B < sepAt tau 0 d0 u0 n := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((B - d0) / (tau * u0))
  refine ⟨n, ?_⟩
  rw [sepAt_null_closed]
  have hprod : (0:Rat) < tau * u0 :=
    Rat.mul_pos htau hu
  rw [Rat.div_lt_iff hprod] at hn
  have h2 := (Rat.mul_lt_mul_right hprod).mpr hn
  grind

theorem sep_deviation_from_null
    (tau delta d0 u0 : Rat) (n : Nat) :
    sepAt tau delta d0 u0 n - sepAt tau 0 d0 u0 n
      = tau * tau * delta * (n * (n + 1) / 2) := by
  rw [sepAt_closed, sepAt_null_closed]
  grind

theorem sep_deviation_bound
    {tau delta d0 u0 eps : Rat} (htau : 0 ≤ tau)
    (hdelta : absR delta ≤ eps) (n : Nat) :
    absR (sepAt tau delta d0 u0 n
        - sepAt tau 0 d0 u0 n)
      ≤ eps * (tau * tau * (n * (n + 1) / 2)) := by
  rw [sep_deviation_from_null]
  by_cases hd : 0 ≤ delta
  · rw [absR_of_nonneg hd] at hdelta
    have hnn : (0:Rat)
        ≤ tau * tau * (n * (n + 1) / 2) := by
      apply Rat.mul_nonneg
      · exact Rat.mul_nonneg htau htau
      · apply div_nonneg_of_nonneg_of_pos _ (by grind)
        apply Rat.mul_nonneg (nat_cast_nonneg n)
        have h2 := nat_cast_nonneg n
        grind
    have hprod : (0:Rat)
        ≤ tau * tau * delta * (n * (n + 1) / 2) := by
      have h2 := Rat.mul_nonneg hnn hd
      grind
    rw [absR_of_nonneg hprod]
    have h3 := Rat.mul_le_mul_of_nonneg_left hdelta hnn
    grind
  · have hd' : delta ≤ 0 := by grind
    rw [absR_of_nonpos hd'] at hdelta
    have hnn : (0:Rat)
        ≤ tau * tau * (n * (n + 1) / 2) := by
      apply Rat.mul_nonneg
      · exact Rat.mul_nonneg htau htau
      · apply div_nonneg_of_nonneg_of_pos _ (by grind)
        apply Rat.mul_nonneg (nat_cast_nonneg n)
        have h2 := nat_cast_nonneg n
        grind
    have hprod : tau * tau * delta
        * (n * (n + 1) / 2) ≤ 0 := by
      have h2 := mul_nonpos_of_nonneg_of_nonpos hnn hd'
      grind
    rw [absR_of_nonpos hprod]
    have h3 := Rat.mul_le_mul_of_nonneg_left hdelta hnn
    grind

/-! ## Main declarations: attainment -/

/-- Main: driven signed displacement attainment. A unique
differential acceleration attains any declared
signed displacement target at any positive step count, and a
unique initial relative velocity does the same at
fixed differential acceleration. -/
theorem driven_separation_attainment
    {tau d0 u0 target : Rat} (htau : tau ≠ 0)
    {n : Nat} (hn : 0 < n) :
    sepAt tau (driveDelta tau d0 u0 target n) d0 u0 n
      = target
    ∧ (∀ delta : Rat,
        sepAt tau delta d0 u0 n = target
        → delta = driveDelta tau d0 u0 target n)
    ∧ (∀ delta : Rat,
        sepAt tau delta d0
            ((target - d0
              - tau * tau * delta * (n * (n + 1) / 2))
              / (n * tau)) n = target)
    ∧ (∀ delta u : Rat,
        sepAt tau delta d0 u n = target
        → u = (target - d0
            - tau * tau * delta * (n * (n + 1) / 2))
            / (n * tau)) := by
  refine ⟨driveDelta_attains htau hn, ?_, ?_, ?_⟩
  · intro delta hEq
    exact driveDelta_unique htau hn hEq
  · intro delta
    exact driven_velocity_attains htau hn
  · intro delta u hEq
    exact driven_velocity_unique htau hn hEq

/-- Main: driven coupling and hesitance attainment.
The algebraic drive determines a unique composition coupling for the
signed displacement target and a unique hesitance for the Eötvös
target under the stated nonzero conditions. -/
theorem driven_coupling_attainment
    {g h tau d0 u0 target c1 c2 eta : Rat}
    (hg : g ≠ 0) (hh : h ≠ 0) (htau : tau ≠ 0)
    {n : Nat} (hn : 0 < n)
    (hden : 2 * (c1 - c2) - eta * (c1 + c2) ≠ 0)
    (hden2 : 2 + driveHesitance eta c1 c2 * (c1 + c2)
      ≠ 0) :
    sepAt tau
        (diffAccel g h
          (c2 + driveDelta tau d0 u0 target n / (g * h))
          c2)
        d0 u0 n = target
    ∧ (∀ c : Rat,
        sepAt tau (diffAccel g h c c2) d0 u0 n = target
        → c = c2
            + driveDelta tau d0 u0 target n / (g * h))
    ∧ eotvos g (driveHesitance eta c1 c2) c1 c2 = eta
    ∧ (∀ h' : Rat, 2 + h' * (c1 + c2) ≠ 0
        → eotvos g h' c1 c2 = eta
        → h' = driveHesitance eta c1 c2) := by
  refine ⟨driven_coupling_attains hg hh htau hn, ?_,
    driveHesitance_attains hg hden hden2, ?_⟩
  · intro c hEq
    exact driven_coupling_unique hg hh htau hn hEq
  · intro h' hden' hEq
    exact driveHesitance_unique hg hden hden' hEq

/-- Main: eventual exceedance. Nonzero differential
acceleration eventually exceeds every declared bound
in its own direction; exact universality from rest
never moves and attains no other target. -/
theorem eventual_separation_exceedance
    {tau delta d0 u0 : Rat} (htau : 0 < tau) :
    (∀ B : Rat, 0 < delta
      → ∃ n : Nat, B < sepAt tau delta d0 u0 n)
    ∧ (∀ B : Rat, delta < 0
      → ∃ n : Nat, sepAt tau delta d0 u0 n < B)
    ∧ (∀ n : Nat, sepAt tau 0 d0 0 n = d0)
    ∧ (∀ target : Rat, target ≠ d0 → ∀ n : Nat,
        sepAt tau 0 d0 0 n ≠ target) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B hpos
    exact sepAt_eventually_gt htau hpos B
  · intro B hneg
    exact sepAt_eventually_lt htau hneg B
  · intro n
    exact sepAt_null_rest tau d0 n
  · intro target hne n
    exact null_rest_target_obstruction hne n

/-- Main: null-fall attainment and obstruction. At
zero differential acceleration signed displacement drifts
exactly linearly and exceeds every bound under
positive drift; from rest under nonzero differential
acceleration the pair meets its start only at step
zero. -/
theorem null_fall_attainment
    {tau delta d0 u0 : Rat} (htau : 0 < tau)
    (hdelta : delta ≠ 0) :
    (∀ n : Nat, sepAt tau 0 d0 u0 n
      = d0 + n * tau * u0)
    ∧ (∀ B : Rat, 0 < u0
      → ∃ n : Nat, B < sepAt tau 0 d0 u0 n)
    ∧ (∀ n : Nat, sepAt tau delta d0 0 n = d0
      → n = 0)
    ∧ (∀ n : Nat,
        sepAt tau delta d0 u0 n - sepAt tau 0 d0 u0 n
          = tau * tau * delta * (n * (n + 1) / 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    exact sepAt_null_closed tau d0 u0 n
  · intro B hu
    exact null_drift_eventually_gt htau hu B
  · intro n hEq
    exact rest_meeting_only_at_start
      (by grind) hdelta hEq
  · intro n
    exact sep_deviation_from_null tau delta d0 u0 n
