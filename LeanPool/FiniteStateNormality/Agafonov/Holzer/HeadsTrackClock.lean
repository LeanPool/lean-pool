/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.HeadsTrackRead
public import Mathlib.Tactic.Ring

/-!
# Heads to logspace: the step clock

Holzer, TCS 286 (2002), Theorem 6 (Hartmanis), forward half.  The clock
tracks count the simulated steps with a carry chain; their capacity exceeds
the number of configurations of the head machine.
-/

@[expose] public section



namespace Agafonov.Holzer.Logspace

noncomputable section

variable {k q : ℕ}

/-- Read one clock digit, extending the finite vector by zero. -/
def headsDigit (r : HeadsRegister k q → ℕ) (j : ℕ) : ℕ :=
  if h : j < k + q then r (.clk ⟨j, h⟩) else 0

/-- The low j digits of the clock, with radix equal to the binary
track capacity. No such numerical value is stored in finite control. -/
def headsClockPrefix (A : ℕ) (r : HeadsRegister k q → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => headsClockPrefix A r j + A ^ j * headsDigit r j

/-- Interpret the clock digits in radix `A`. -/
def headsClockValue (A : ℕ) (r : HeadsRegister k q → ℕ) : ℕ :=
  headsClockPrefix A r (k + q)

/-- Bound all clock digits by their common radix. -/
def HeadsDigitsBound (A : ℕ) (r : HeadsRegister k q → ℕ) : Prop :=
  ∀ i : Fin (k + q), r (.clk i) < A

theorem headsClockPrefix_bound (A : ℕ) (r : HeadsRegister k q → ℕ)
    (hA : 0 < A) (hr : HeadsDigitsBound A r) (j : ℕ) :
    headsClockPrefix A r j < A ^ j := by
  induction j with
  | zero => simp [headsClockPrefix]
  | succ j ih =>
      have hd : headsDigit r j < A := by
        unfold headsDigit
        split
        · exact hr _
        · exact hA
      have hpow : 0 < A ^ j := Nat.pow_pos hA
      have hm := Nat.mul_le_mul_left (A ^ j) (show headsDigit r j + 1 ≤ A by omega)
      rw [Nat.mul_add, Nat.mul_one] at hm
      change headsClockPrefix A r j + A ^ j * headsDigit r j < A ^ (j + 1)
      rw [Nat.pow_succ]
      omega

theorem headsClockValue_bound (A : ℕ) (r : HeadsRegister k q → ℕ)
    (hA : 0 < A) (hr : HeadsDigitsBound A r) :
    headsClockValue A r < A ^ (k + q) :=
  headsClockPrefix_bound A r hA hr _

theorem headsClockPrefix_zero (A : ℕ) (r : HeadsRegister k q → ℕ)
    (hr : ∀ i : Fin (k + q), r (.clk i) = 0) (j : ℕ) :
    headsClockPrefix A r j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
      have hd : headsDigit r j = 0 := by
        unfold headsDigit
        split
        · exact hr _
        · rfl
      change headsClockPrefix A r j + A ^ j * headsDigit r j = 0
      rw [ih, hd, Nat.mul_zero, Nat.add_zero]

private theorem headsDigit_update (r : HeadsRegister k q → ℕ)
    (i : Fin (k + q)) (u j : ℕ) :
    headsDigit (Function.update r (.clk i) u) j =
      if j = i.val then u else headsDigit r j := by
  by_cases he : j = i.val
  · subst j
    rw [ite_eq_left rfl]
    unfold headsDigit
    rw [dite_eq_left i.isLt]
    exact Function.update_self _ _ _
  · rw [ite_eq_right he]
    unfold headsDigit
    by_cases hj : j < k + q
    · rw [dite_eq_left hj, dite_eq_left hj]
      exact Function.update_of_ne (by
        intro h
        exact he (congrArg Fin.val (HeadsRegister.clk.inj h))) _ _
    · rw [dite_eq_right hj, dite_eq_right hj]

private theorem headsClockPrefix_update (A : ℕ) (r : HeadsRegister k q → ℕ)
    (i : Fin (k + q)) (u j : ℕ) :
    if i.val < j then
      headsClockPrefix A (Function.update r (.clk i) u) j + A ^ i.val * r (.clk i) =
        headsClockPrefix A r j + A ^ i.val * u
    else headsClockPrefix A (Function.update r (.clk i) u) j =
        headsClockPrefix A r j := by
  induction j with
  | zero => simp [headsClockPrefix]
  | succ j ih =>
      by_cases hi : i.val < j
      · have hne : j ≠ i.val := by omega
        have hs : i.val < j + 1 := by omega
        simp only [ite_eq_left hi] at ih
        simp only [ite_eq_left hs, headsClockPrefix, headsDigit_update, ite_eq_right hne]
        omega
      · simp only [ite_eq_right hi] at ih
        by_cases he : j = i.val
        · have hs : i.val < j + 1 := by omega
          have hd : headsDigit r j = r (.clk i) := by
            subst j
            simp [headsDigit, i.isLt]
          simp only [ite_eq_left hs, headsClockPrefix, headsDigit_update, ite_eq_left he, ih, hd]
          rw [he]
          omega
        · have hs : ¬ i.val < j + 1 := by omega
          simp only [ite_eq_right hs, headsClockPrefix, headsDigit_update, ite_eq_right he, ih]

theorem headsClockValue_update (A : ℕ) (r : HeadsRegister k q → ℕ)
    (i : Fin (k + q)) (u : ℕ) :
    headsClockValue A (Function.update r (.clk i) u) + A ^ i.val * r (.clk i) =
      headsClockValue A r + A ^ i.val * u := by
  have h := headsClockPrefix_update A r i u (k + q)
  rw [ite_eq_left i.isLt] at h
  exact h

/-- The frame condition excludes only the clock digits. -/
def HeadsClockFrame (r r' : HeadsRegister k q → ℕ) : Prop :=
  r' .temp = r .temp ∧ r' .count = r .count ∧ ∀ i, r' (.pos i) = r (.pos i)

theorem headsClockFrame_refl (r : HeadsRegister k q → ℕ) :
    HeadsClockFrame r r := ⟨rfl, rfl, fun _ => rfl⟩

theorem headsClockFrame_trans {r s t : HeadsRegister k q → ℕ}
    (h : HeadsClockFrame r s) (hh : HeadsClockFrame s t) :
    HeadsClockFrame r t :=
  ⟨hh.1.trans h.1, hh.2.1.trans h.2.1, fun i => (hh.2.2 i).trans (h.2.2 i)⟩

theorem headsClockFrame_update (r : HeadsRegister k q → ℕ)
    (i : Fin (k + q)) (u : ℕ) :
    HeadsClockFrame r (Function.update r (.clk i) u) := by
  constructor
  · exact Function.update_of_ne (by simp) _ _
  · constructor
    · exact Function.update_of_ne (by simp) _ _
    · intro j
      exact Function.update_of_ne (by simp) _ _

theorem headsDigits_update (A : ℕ) (r : HeadsRegister k q → ℕ)
    (i : Fin (k + q)) (u : ℕ) (hr : HeadsDigitsBound A r) (hu : u < A) :
    HeadsDigitsBound A (Function.update r (.clk i) u) := by
  intro j
  by_cases he : j = i
  · subst j
    rw [Function.update_self]
    exact hu
  · rw [Function.update_of_ne (by
      intro h
      exact he (HeadsRegister.clk.inj h))]
    exact hr j

/-- Carry propagation preserves the intended sum. If the cursor
reaches the end, the entire clock has overflowed. -/
theorem heads_clock_chain (M : HolzerMachine Bool k q) (w : List Bool)
    (s : Fin q) (v : HeadsView k) (W : ℕ)
    (N : ℕ) (hN : N ≤ (2 ^ W) ^ (k + q))
    (j : Fin (k + q + 1)) (r : HeadsRegister k q → ℕ)
    (hr : HeadsDigitsBound (2 ^ W) r)
    (hbal : headsClockValue (2 ^ W) r + (2 ^ W) ^ j.val = N) :
    ∃ t ≤ k + q - j.val + 1, ∃ r',
      HeadsClockFrame r r' ∧ HeadsDigitsBound (2 ^ W) r' ∧
      ((N < (2 ^ W) ^ (k + q) ∧ headsClockValue (2 ^ W) r' = N ∧
        HeadsChain M w t (headsAt (.clock s v j) W r 0)
          (headsAt (.select s v) W r' 0)) ∨
       (N = (2 ^ W) ^ (k + q) ∧ headsClockValue (2 ^ W) r' = 0 ∧
        HeadsChain M w t (headsAt (.clock s v j) W r 0)
          (headsAt (.stop false) W r' 0))) := by
  let A : ℕ := 2 ^ W
  have hA : 0 < A := Nat.two_pow_pos _
  change N ≤ A ^ (k + q) at hN
  change HeadsDigitsBound A r at hr
  change headsClockValue A r + A ^ j.val = N at hbal
  change ∃ t ≤ k + q - j.val + 1, ∃ r', HeadsClockFrame r r' ∧
    HeadsDigitsBound A r' ∧
    ((N < A ^ (k + q) ∧ headsClockValue A r' = N ∧
      HeadsChain M w t (headsAt (.clock s v j) W r 0) (headsAt (.select s v) W r' 0)) ∨
     (N = A ^ (k + q) ∧ headsClockValue A r' = 0 ∧
      HeadsChain M w t (headsAt (.clock s v j) W r 0) (headsAt (.stop false) W r' 0)))
  have hloop : ∀ m : ℕ, ∀ (j : Fin (k + q + 1)) (r : HeadsRegister k q → ℕ),
      k + q - j.val = m → HeadsDigitsBound A r →
      headsClockValue A r + A ^ j.val = N →
      ∃ t ≤ m + 1, ∃ r', HeadsClockFrame r r' ∧ HeadsDigitsBound A r' ∧
        ((N < A ^ (k + q) ∧ headsClockValue A r' = N ∧
          HeadsChain M w t (headsAt (.clock s v j) W r 0)
            (headsAt (.select s v) W r' 0)) ∨
         (N = A ^ (k + q) ∧ headsClockValue A r' = 0 ∧
          HeadsChain M w t (headsAt (.clock s v j) W r 0)
            (headsAt (.stop false) W r' 0))) := by
    intro m
    induction m with
    | zero =>
        intro j r hj hr hb
        have hjr : j.val = k + q := by have h := j.isLt; omega
        rw [hjr] at hb
        have hEq : N = A ^ (k + q) := by omega
        have hz : headsClockValue A r = 0 := by omega
        have hop : headsTrackOp M (.clock s v j) = headsJump (.stop false) := by
          simp [headsTrackOp, show ¬ j.val < k + q by omega]
        refine ⟨1, le_rfl, r, headsClockFrame_refl r, hr, Or.inr ⟨hEq, hz, ?_⟩⟩
        exact headsChain_one M w _ _
          (heads_jump_step M w _ _ _ _ _ (Nat.zero_le _) hop)
    | succ m ih =>
        intro j r hj hr hb
        have hjr : j.val < k + q := by omega
        let i : Fin (k + q) := ⟨j.val, hjr⟩
        let u := headsAdvance i
        let x := r (.clk i)
        have hx : x < A := hr i
        have hop : (headsTrackMachine M).op
            (headsAt (.clock s v j) W r 0).label =
              .inc (.clk i) (fun b => if b then .clock s v u else .select s v) := by
          change headsTrackOp M (.clock s v j) = _
          simp only [headsTrackOp, dite_eq_left hjr]
          rfl
        by_cases hc : x + 1 = A
        · let r' := Function.update r (.clk i) 0
          have hstep : ∀ z, (headsTrackMachine M).Step w
              (headsAt (.clock s v j) W r 0) z ↔
                z = headsAt (.clock s v u) W r' 0 := by
            intro z
            rw [TrackMachine.Step, hop]
            change (z = headsAt (if decide (x + 1 = A) then .clock s v u else .select s v)
              W (Function.update r (.clk i) ((x + 1) % A)) 0) ↔ _
            simp only [hc, decide_true, ite_true, Nat.mod_self, r']
          have hframe := headsClockFrame_update r i 0
          have hdigits := headsDigits_update A r i 0 hr hA
          have hval : headsClockValue A r' + A ^ i.val * x =
              headsClockValue A r := by
            have h := headsClockValue_update A r i 0
            rw [Nat.mul_zero, Nat.add_zero] at h
            exact h
          have hmul : A ^ i.val * x + A ^ i.val = A ^ (i.val + 1) := by
            rw [Nat.pow_succ, ← hc, Nat.mul_add, Nat.mul_one]
          have hnext : headsClockValue A r' + A ^ u.val = N := by
            change headsClockValue A r' + A ^ (i.val + 1) = N
            change headsClockValue A r + A ^ i.val = N at hb
            omega
          have hu : k + q - u.val = m := by
            change k + q - (j.val + 1) = m
            omega
          obtain ⟨t, ht, r'', hf, hd, hcases⟩ := ih u r' hu hdigits hnext
          refine ⟨t + 1, by omega, r'', headsClockFrame_trans hframe hf, hd, ?_⟩
          rcases hcases with ⟨hN, he, hp⟩ | ⟨hN, he, hp⟩
          · exact Or.inl ⟨hN, he, .more hstep hp⟩
          · exact Or.inr ⟨hN, he, .more hstep hp⟩
        · have hlt : x + 1 < A := by omega
          let r' := Function.update r (.clk i) (x + 1)
          have hstep : ∀ z, (headsTrackMachine M).Step w
              (headsAt (.clock s v j) W r 0) z ↔
                z = headsAt (.select s v) W r' 0 := by
            intro z
            rw [TrackMachine.Step, hop]
            change (z = headsAt (if decide (x + 1 = A) then .clock s v u else .select s v)
              W (Function.update r (.clk i) ((x + 1) % A)) 0) ↔ _
            simp only [hc, decide_false, Bool.false_eq_true, ite_false, Nat.mod_eq_of_lt hlt, r']
          have hd := headsDigits_update A r i (x + 1) hr hlt
          have hval : headsClockValue A r' + A ^ i.val * x =
              headsClockValue A r + A ^ i.val * (x + 1) :=
            headsClockValue_update A r i (x + 1)
          rw [Nat.mul_add, Nat.mul_one] at hval
          have hsum : headsClockValue A r' = N := by
            change headsClockValue A r + A ^ i.val = N at hb
            omega
          have hltN := headsClockValue_bound A r' hA hd
          rw [hsum] at hltN
          exact ⟨1, by omega, r', headsClockFrame_update r i (x + 1), hd,
            Or.inl ⟨hltN, hsum, headsChain_one M w _ _ hstep⟩⟩
  exact hloop _ j r rfl hr hbal


end

end Agafonov.Holzer.Logspace
