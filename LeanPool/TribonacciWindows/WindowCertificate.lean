/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.TribonacciSpec
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Fin

/-!
# Window certificates for machines with undefined outputs

A finite certificate links factor windows to substitution semantics, then
proves minimality with access words and a finite set of distinguishing tests.
Reachability and separation include the undefined state in both machines.
The resulting comparison of cardinalities cancels one state on each side.
-/

@[expose] public section
namespace Tribonacci
open Letter

/-- Track trailing ones after a bit, rejecting the third consecutive one. -/
def nextLabel : Letter → Bool → Option Letter
  | _, false => some a | a, true => some b | b, true => some c | c, true => none

private def expand (k : Nat) (s : List Letter) := s.flatMap (block k)

/-- Window data for checking a proposed quotient with `n` live states. -/
structure Windows (w n : Nat) where
  /-- The proposed quotient automaton. -/
  machine : Machine n
  /-- Initial state of the window automaton. -/
  start : Fin w
  /-- Partial transition between window states. -/
  step : Fin w → Bool → Option (Fin w)
  /-- Finite factor assigned to each window state. -/
  word : Fin w → List Letter
  /-- Letter label used to track the current run of ones. -/
  first : Fin w → Letter
  /-- Map window states to states of the proposed quotient. -/
  project : Fin w → Fin n
  /-- Iteration depth used to certify the initial window. -/
  depth : Nat

/-- Substitute the window and skip the first child when reading a one. -/
def Windows.children {w n : Nat} (d : Windows w n) (q : Fin w) (bit : Bool) :=
  ((d.word q).flatMap subst).drop (if bit then 1 else 0)

/-- Local conditions relating window transitions to the shift `k` and the quotient. -/
structure Consistent {w n : Nat} (d : Windows w n) (k : Nat) : Prop where
  start : d.project d.start = d.machine.start
  first : d.first d.start = a
  initial : d.word d.start = (block d.depth a).take (k+1)
  output : ∀ q, (d.word q)[k]? = some (d.machine.output (d.project q))
  labels : ∀ q bit, nextLabel (d.first q) bit = (d.step q bit).map d.first
  quotient : ∀ q bit, (d.step q bit).map d.project = d.machine.step (d.project q) bit
  windows : ∀ q bit, ((d.step q bit).map d.word) =
    (d.step q bit).map (fun _ => (d.children q bit).take (k+1))
  split : ∀ q bit, (d.word q).flatMap subst =
    (if bit then [a] else []) ++ d.children q bit

private theorem legal_cons (x : Letter) (bit : Bool) (w : List Bool) :
    legal x (bit :: w) = ((nextLabel x bit).map (fun y => legal y w)).getD false := by
  cases x <;> cases bit <;> rfl

private theorem expand_succ (k : Nat) (xs : List Letter) :
    expand (k+1) xs = expand k (xs.flatMap subst) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa [expand, block] using congrArg (fun ys => (subst x).flatMap (block k) ++ ys) ih

private theorem expand_depth (k j : Nat) (x : Letter) :
    expand k (block j x) = block (j+k) x := by
  induction j generalizing x with
  | zero => simp [expand, block]
  | succ j ih =>
    rw [Nat.succ_add]
    cases x <;> simp [block, subst, expand, List.flatMap_append] at ih ⊢ <;> simp [ih]

private theorem extend_lookup {xs ys : List Letter} {i : Nat} {t : Letter}
    (pref : xs <+: ys) (h : xs[i]? = some t) : ys[i]? = some t := by
  obtain ⟨tail, rfl⟩ := pref
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose]
  exact h

private theorem prefix_expand {xs ys : List Letter} (k : Nat) (h : xs <+: ys) :
    expand k xs <+: expand k ys := by
  obtain ⟨tail, rfl⟩ := h
  exact ⟨expand k tail, by simp [expand]⟩

private theorem transport {W N k : Nat} {d : Windows W N} (cert : Consistent d k)
    {q p : Fin W} {bit : Bool} {u : List Bool} {t : Letter}
    (hs : d.step q bit = some p)
    (h : (expand u.length (d.word p))[value u + k]? = some t) :
    (expand (bit::u).length (d.word q))[value (bit::u) + k]? = some t := by
  have hw := cert.windows q bit
  simp only [hs, Option.map_some, Option.some.injEq] at hw
  have pref : d.word p <+: d.children q bit := hw ▸ List.take_prefix _ _
  have hh := extend_lookup (prefix_expand u.length pref) h
  rw [List.length_cons, expand_succ, cert.split q bit]
  cases bit with
  | false => simpa [value, expand] using hh
  | true =>
    simp only [ite_true, List.cons_append, List.nil_append, expand, List.flatMap_cons, value]
    rw [List.getElem?_append_right (by unfold weight; omega)]
    simpa [expand, weight, Nat.add_assoc] using hh

private theorem run_none {n : Nat} (m : Machine n) (u : List Bool) : run m none u = none := by
  induction u <;> solve | rfl | assumption

private theorem invariant {W N k : Nat} {d : Windows W N} (cert : Consistent d k)
    (u : List Bool) (q : Fin W) :
    if legal (d.first q) u then
      ∃ t, (run d.machine (some (d.project q)) u).map d.machine.output = some t ∧
        (expand u.length (d.word q))[value u + k]? = some t
    else (run d.machine (some (d.project q)) u).map d.machine.output = none := by
  induction u generalizing q with
  | nil =>
    refine ⟨_, rfl, ?_⟩
    simpa [expand, block, value] using cert.output q
  | cons bit u ih =>
    rw [legal_cons, cert.labels]
    simp only [run, Option.bind_some, ← cert.quotient]
    cases hs : d.step q bit with
    | none => simp [run_none]
    | some p =>
      simp only [Option.map_some, Option.getD_some]
      specialize ih p
      cases hv : legal (d.first p) u
      · simp only [hv, Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff] at ih ⊢
        exact ih
      · simp only [hv, ↓reduceIte, Option.map_eq_some_iff, List.length_cons,
          exists_exists_and_eq_and] at ih ⊢
        obtain ⟨t, ht, hu⟩ := ih
        exact ⟨t, ht, transport cert hs hu⟩

private theorem block_pos (k : Nat) (x : Letter) : 0 < (block k x).length := by
  induction k generalizing x with
  | zero => simp [block]
  | succ k ih =>
    have ha := ih a
    cases x <;> simp [block, subst] <;> omega

private theorem grows (k : Nat) : k+1 ≤ (block k a).length := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hb := block_pos k b
    simp [block, subst]
    omega

private theorem prefix_depth {k l : Nat} (h : k ≤ l) : block k a <+: block l a := by
  induction h with
  | refl => exact ⟨[], List.append_nil _⟩
  | step h ih => apply ih.trans; simp [block, subst]

private theorem stable {i k : Nat} {t : Letter} (h : (block k a)[i]? = some t) :
    letterAt i = some t := by
  unfold letterAt
  rcases le_total k (i+1) with hkl | hlk
  · exact extend_lookup (prefix_depth hkl) h
  · have hi : i < (block (i+1) a).length := by have := grows (i+1); omega
    have here := List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩
    have there := extend_lookup (prefix_depth hlk) here
    rw [h] at there
    exact here.trans there.symm

theorem Windows.correct {W N k : Nat} (d : Windows W N) (cert : Consistent d k)
    (u : List Bool) : observe d.machine u = shiftedBy k u := by
  have h := invariant cert u d.start
  rw [cert.first, cert.start] at h
  unfold shiftedBy
  split
  next hv =>
    rw [ite_eq_left hv] at h
    obtain ⟨t, ht, hu⟩ := h
    have pf : d.word d.start <+: block d.depth a := cert.initial ▸ List.take_prefix _ _
    have pos := extend_lookup (prefix_expand u.length pf) hu
    rw [expand_depth] at pos
    exact ht.trans (stable pos).symm
  next hv => rw [ite_eq_right hv] at h; exact h

private theorem run_append {n : Nat} (m : Machine n) (q : Option (Fin n)) (u v : List Bool) :
    run m q (u++v) = run m (run m q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons b u ih => exact ih _

/-- Base-four representation of the observations on a fixed list of suffixes. -/
def signature {n : Nat} (m : Machine n) (q : Option (Fin n)) : List (List Bool) → Nat
  | [] => 0
  | u :: us =>
    let digit := match (run m q u).map m.output with
      | none => 0 | some a => 1 | some b => 2 | some c => 3
    digit + 4 * signature m q us

private theorem signature_eq {n : Nat} (m : Machine n) (q p : Option (Fin n))
    (h : ∀ u, (run m q u).map m.output = (run m p u).map m.output) (tests : List (List Bool)) :
    signature m q tests = signature m p tests := by
  induction tests with
  | nil => rfl
  | cons u us ih => simp only [signature, h u, ih]

/-- Every state of the completed machine has a reaching prefix and a unique
response to the tests. Any competing machine must distinguish these prefixes. -/
theorem optimal {n k : Nat} (m : Machine n) (correct : ∀ u, observe m u = shiftedBy k u)
    (access : Option (Fin n) → List Bool) (tests : List (List Bool))
    (reaches : ∀ q, run m (some m.start) (access q) = q)
    (distinguishes : Function.Injective (fun q => signature m q tests)) : Exact k n := by
  refine ⟨⟨m, correct⟩, ?_⟩
  intro n' m' hc
  let f (q : Option (Fin n)) := run m' (some m'.start) (access q)
  have heq (u : List Bool) : observe m u = observe m' u := (correct u).trans (hc u).symm
  have inj : Function.Injective f := by
    intro q p hp
    apply distinguishes
    apply signature_eq
    intro u
    have same (s : Option (Fin n)) : observe m (access s ++ u) = (run m s u).map m.output := by
      simp only [observe, run_append, reaches]
    rw [← same q, ← same p, heq, heq]
    simp only [observe, run_append]
    change (run m' (f q) u).map m'.output = (run m' (f p) u).map m'.output
    rw [hp]
  have hc' := Fintype.card_le_of_injective f inj
  simpa using hc'

end Tribonacci
