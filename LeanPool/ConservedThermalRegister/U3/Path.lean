/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.U3.Weights
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Abel

/-! # U3 Path -/

@[expose] public section
namespace U3
/-- Place amplitude `a` at physical index `j` in the active-site vector. Indices outside the
active sites contribute zero. -/
def pulse (d j : ℕ) (a : ℤ) (i : Fin d) : ℤ := if i.val + 2 = j then a else 0

theorem Q_pulse (d j : ℕ) (hj : j < d + 2) (a : ℤ) :
    Q (pulse d j a) = ((physicalW d j * a : ℤ) : G d) := by
  obtain _ | _ | j := j
  · simp [Q, raw_weighted, pulse, physicalW]
  · simp [Q, raw_weighted, pulse, physicalW]
  · let k : Fin d := ⟨j, by omega⟩
    have h : pulse d (j + 2) a = fun i => if i = k then a else 0 := by
      funext i; simp [pulse, k, Fin.ext_iff]
    rw [h, Q_unit]; rfl

/-- A signed move specified by an anchor, a fitting triple, or a single active-site contact. -/
inductive Move (d : ℕ) where
  | anchor (j : Fin 2) (a : ℤ)
  | triple (j : ℕ) (fits : j + 1 ≤ d) (a : ℤ)
  | contact (j : Fin d) (a : ℤ)

/-- The active-site update of a move, with relative amplitudes `2, -1, 2` along a triple. -/
def displacement {d : ℕ} : Move d → Fin d → ℤ
  | .anchor j a => pulse d j a
  | .triple j _ a => pulse d j (2 * a) + pulse d (j + 1) (-a) + pulse d (j + 2) (2 * a)
  | .contact j a => pulse d (j.val + 2) a

/-- The modular charge increment carried by a contact. Anchor and triple moves carry zero. -/
def mark {d : ℕ} : Move d → G d
  | .contact j a => ((W d j * a : ℤ) : G d)
  | _ => 0

theorem accepted_increment {d : ℕ} (x : Fin d → ℤ) (m : Move d) :
    Q (x + displacement m) = Q x + mark m := by
  rw [Q_add]; congr 1
  cases m with
  | anchor j a =>
    obtain ⟨j, hj⟩ := j
    interval_cases j <;> simp [displacement, mark, Q, raw_weighted, pulse]
  | triple j h a =>
    simp only [displacement, mark, Q_add, Q_pulse d j (by omega), Q_pulse d (j + 1) (by
      omega), Q_pulse d (j + 2) (by omega)]
    have t := triple_neutral d j h
    push_cast at t ⊢
    linear_combination (a : G d) * t
  | contact j a => exact Q_pulse _ _ (by omega) _

/-- Event labels used to keep hold, missed and observed contributions separate in the charge
balance. -/
inductive Phase where | hold | missed | seen deriving DecidableEq
/-- A move tagged with its charge-ledger phase. -/
abbrev Event (d : ℕ) := Move d × Phase
/-- The final active-site vector after applying the listed moves in order, including missed
events. -/
def endpoint {d : ℕ} (x : Fin d → ℤ) : List (Event d) → Fin d → ℤ
  | [] => x
  | e :: es => endpoint (x + displacement e.1) es

/-- The sum of the modular increments of events with the selected phase. -/
def total {d : ℕ} (p : Phase) (es : List (Event d)) : G d :=
  (es.map (fun e => if e.2 = p then mark e.1 else 0)).sum

theorem current_balance {d : ℕ} (x : Fin d → ℤ) (es : List (Event d)) :
    Q (endpoint x es) = Q x + total .hold es + total .missed es + total .seen es := by
  induction es generalizing x with
  | nil => simp [endpoint, total]
  | cons e es ih =>
    obtain ⟨m, p⟩ := e
    rw [endpoint, ih, accepted_increment]
    cases p <;> simp [total] <;> abel

theorem omitted_identity {d : ℕ} (x : Fin d → ℤ) (es : List (Event d)) :
    -total .seen es = Q x + total .hold es - Q (endpoint x es) + total .missed es := by
  rw [current_balance]; abel

theorem persistent_omission :
    let e : Event 2 := (.contact (Fin.last 1) 1, .missed)
    total .missed [e] ≠ 0 ∧ total .seen [e] = 0 := by decide

end U3
