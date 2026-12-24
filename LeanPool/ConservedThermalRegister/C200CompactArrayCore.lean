/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module
public import Lean.Elab.Tactic.Omega
public import Init.Data.List.OfFn
public import Init.Data.Vector.OfFn

/-! # Self-contained, explicit word-memory backend for the C200 outer decoder -/
@[expose] public section
namespace C200.Protected.ArrayCore

/-- Each unary address mark advances one word on the contiguous tape. The
width is charged on each step, including the returned word and its guard. -/
def readScan {A : Type u} (w : Nat) : List A → List Unit → Option A × Nat
  | [], _ => (none, 1)
  | x :: _, [] => (some x, w + 2)
  | _ :: xs, _ :: i =>
    let r := readScan w xs i
    (r.1, r.2 + w + 2)

theorem readScan_eq {A : Type u} (w : Nat) (xs : List A) (i : Nat) :
    (readScan w xs (List.replicate i ())).1 = xs[i]? := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => simp [readScan, ih, List.replicate_succ]

theorem readScan_budget {A : Type u} (w : Nat) (xs : List A) (i : List Unit) :
    (readScan w xs i).2 ≤ (i.length + 1) * (w + 2) := by
  induction xs generalizing i with
  | nil =>
    have t := Nat.mul_le_mul_right (w + 2) (show 1 ≤ i.length + 1 by omega)
    simp only [readScan, Nat.one_mul] at t ⊢
    omega
  | cons x xs ih =>
    cases i with
    | nil => simp [readScan]
    | cons a i =>
      simp only [readScan, List.length_cons, Nat.add_mul, Nat.one_mul]
      have q := ih i
      rw [Nat.add_mul, Nat.one_mul] at q
      omega

/-- Read an address after paying for serialized input and unary index work. -/
def read {A : Type u} (w : Nat) (v : Vector A n) (i : Fin n) (default : A) : A × Nat :=
  let r := readScan w v.toList (List.replicate i.val ())
  (r.1.getD default, r.2 + n * (w + 2) + i.val + 1)

/-- One uniform address+data fee for each in-range read. -/
def readCap (w n : Nat) := (2 * n + 2) * (w + 3)

theorem read_ok {A : Type u} (w : Nat) (v : Vector A n) (i : Fin n) (z : A) :
    (read w v i z).1 = v[i] ∧ (read w v i z).2 ≤ readCap w n := by
  constructor
  · simp [read, readScan_eq]
  · have sb := readScan_budget w v.toList (List.replicate i.val ())
    simp only [List.length_replicate] at sb
    have q := Nat.mul_le_mul_right (w + 2) (show i.val + 1 ≤ n by omega)
    unfold read readCap
    dsimp only
    have il := i.isLt
    calc
      _ ≤ 2 * (n * (w + 3)) := by
        rw [show n * (w + 3) = n * (w + 2) + n from Nat.mul_succ n (w + 2)]; omega
      _ ≤ _ := by simp only [Nat.add_mul, Nat.mul_assoc]; omega

/-- Write every computed cell to the new contiguous bank and bill its computed
cost in addition to the width of the copied word. -/
def store {A : Type u} (w : Nat) : List (A × Nat) → List A × Nat
  | [] => ([], 1)
  | c :: cs =>
    let tail := store w cs
    (c.1 :: tail.1, c.2 + tail.2 + w + 2)

theorem store_data {A : Type u} (w : Nat) (xs : List (A × Nat)) :
    (store w xs).1 = xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons c cs ih => simp [store, ih]

theorem store_budget {A : Type u} (w b : Nat) (xs : List (A × Nat))
    (price : ∀ x ∈ xs, x.2 ≤ b) :
    (store w xs).2 ≤ xs.length * (b + w + 2) + 1 := by
  induction xs with
  | nil => simp [store]
  | cons x xs ih =>
    have st := price x (List.mem_cons_self ..)
    have re := ih (fun y hy => price y (List.mem_cons_of_mem _ hy))
    simp only [store, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Materialize every slot in order: build its unary address, evaluate its
paid calculation, write the selected word, and serialize the new tape once. -/
def assemble {A : Type u} (w n : Nat) (f : Fin n → A × Nat) : Vector A n × Nat :=
  let src := List.ofFn f
  let out := store w src
  (⟨out.1.toArray, by simp [out, src, store_data]⟩, out.2 + n * (w + 2) + n * (n + 1))

theorem assemble_data {A : Type u} (w n : Nat) (f : Fin n → A × Nat) :
    (assemble w n f).1 = Vector.ofFn (fun i => (f i).1) := by
  apply Vector.ext
  intro i hi
  simp [assemble, store_data]

theorem assemble_cost {A : Type u} (w n : Nat) (f : Fin n → A × Nat) (b : Nat)
    (price : ∀ i, (f i).2 ≤ b) :
    (assemble w n f).2 ≤ n * (b + w + 2) + 1 + n * (w + 2) + n * (n + 1) := by
  have h := store_budget w b (List.ofFn f)
    (fun x hx => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact price i)
  simp only [List.length_ofFn] at h
  exact Nat.add_le_add_right (Nat.add_le_add_right h _) _

end C200.Protected.ArrayCore
end
