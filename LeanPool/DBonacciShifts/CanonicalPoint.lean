/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.DBonacciShifts.MultiGrowth
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Machines on positive canonical inputs

Pointwise lower bounds with no constraints on outputs outside canonical numerals.
-/

@[expose] public section

namespace Multinacci
namespace CanonicalPoint

variable {d n s : ℕ}

theorem pad (d s t : ℕ) (w : List Bool) :
    shiftedBy d s (List.replicate t false ++ w) = shiftedBy d s w := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ, List.cons_append, ← ih]
    simp [shiftedBy, legal, value]

/-- Two access words have identical responses after sufficiently much padding.
The first starts with one. The second consists entirely of padding. -/
theorem reset (hd : 2 ≤ d) (hs : 0 < s) :
    ∃ p : List Bool, (∃ v, p = true :: v) ∧
      ∀ w, shiftedBy d s (p ++ w) = shiftedBy d s w ∧
        legal d 0 (p ++ w) = legal d 0 w := by
  obtain ⟨j, lo, hi⟩ := bracket d hs
  obtain ⟨u, _, _, hsame⟩ := last_split hd s j lo hi
  let z := List.replicate (u.length + 1) false
  refine ⟨access 1 ++ z, ⟨false :: z, rfl⟩, ?_⟩
  intro w
  have e := hsame (z ++ w) (by simp [z]; omega) ⟨1, by omega⟩ ⟨0, by omega⟩
  rw [List.append_assoc]
  constructor
  · refine e.trans ?_
    change shiftedBy d s (false :: (z ++ w)) = _
    simpa [shiftedBy, legal, value, z] using pad d s (u.length + 1) w
  · rw [access_legal 1 (by omega)]
    have h : ∀ t, legal d 0 (List.replicate t false ++ w) = legal d 0 w := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => rw [List.replicate_succ, List.cons_append]; exact ih
    exact h _

variable (m : Machine n)

/-- Encode a phase and a machine state as one state. -/
def enc (x : Fin d) (q : Fin n) : Fin (d * n) := finProdFinEquiv (x, q)

/-- Update the phase and reject a run of d ones. -/
def advance (hd : 2 ≤ d) (x : Fin d) : Bool → Option (Fin d)
  | false => some ⟨0, by omega⟩
  | true => if h : x.val + 1 < d then some ⟨x.val + 1, h⟩ else none

/-- Track the phase alongside the machine, starting from q at phase zero. -/
def lift (hd : 2 ≤ d) (q : Fin n) : Machine (d * n) where
  start := enc ⟨0, by omega⟩ q
  step i b :=
    let a : Fin d × Fin n := finProdFinEquiv.symm i
    (advance hd a.1 b).bind fun y => (m.step a.2 b).map (enc y)
  output i := m.output (finProdFinEquiv.symm i : Fin d × Fin n).2

theorem out_enc (hd : 2 ≤ d) (start : Fin n) (x : Fin d) (q : Fin n) :
    (lift m hd start).output (enc x q) = m.output q := by
  simp only [lift, enc, Equiv.symm_apply_apply]

theorem step_enc (hd : 2 ≤ d) (start : Fin n) (x : Fin d) (q : Fin n) (b : Bool) :
    (lift m hd start).step (enc x q) b =
      (advance hd x b).bind fun y => (m.step q b).map (enc y) := by
  simp only [lift, enc, Equiv.symm_apply_apply]

theorem dead (w : List Bool) : run m none w = none := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

/-- The phase component enforces the full input language even if the original
machine returned arbitrary values on forbidden words. -/
theorem simulate (hd : 2 ≤ d) (start : Fin n) (x : Fin d) (q : Option (Fin n))
    (w : List Bool) :
    response (lift m hd start) (q.map (enc x)) w =
      if legal d x.val w then response m q w else none := by
  induction w generalizing q x with
  | nil => cases q <;> simp [response, run, legal, out_enc]
  | cons b w ih =>
    cases q with
    | none => simp [response, dead]
    | some q =>
      cases b with
      | false =>
        simpa [response, run, step_enc, advance, legal] using! ih ⟨0, by omega⟩ (m.step q false)
      | true =>
        by_cases h : x.val + 1 < d
        · simpa [response, run, step_enc, advance, legal, h] using!
            ih ⟨x.val + 1, h⟩ (m.step q true)
        · simp [response, run, step_enc, advance, legal, h, dead]

/-- No hypothesis about the response to zero, padded words or invalid input. -/
theorem positive (d s k : ℕ) (hd : 2 ≤ d) (hs : cut d k < s) (n : ℕ) (m : Machine n)
    (ok : ∀ v, legal d 0 (true :: v) = true →
      observe m (true :: v) = shiftedBy d s (true :: v)) :
    d + (d - 1) * (k + 1) ≤ d * n := by
  obtain ⟨p, ⟨v, rfl⟩, hr⟩ := reset hd (s := s) (by omega)
  have h (w) (hw : legal d 0 w = true) :
      response m (reach m (true :: v)) w = shiftedBy d s w := by
    have e := ok (v ++ w) ((hr w).2.trans hw)
    change observe m ((true :: v) ++ w) = _ at e
    rw [observe, run_join] at e
    exact e.trans (hr w).1
  have a := h [] rfl
  cases eq : reach m (true :: v) with
  | none =>
    rw [eq] at a
    exact (defined hd (0 + s) a.symm).elim
  | some q =>
    apply lower d s k hd hs _ (lift m hd q)
    intro w
    have sim := simulate m hd q ⟨0, by omega⟩ (some q) w
    refine sim.trans ?_
    by_cases hw : legal d 0 w = true
    · rw [ite_eq_left hw, ← eq]
      exact h w hw
    · simp [hw, shiftedBy]

end CanonicalPoint
end Multinacci
