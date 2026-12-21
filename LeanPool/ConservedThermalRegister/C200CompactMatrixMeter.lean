/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module
public import LeanPool.ConservedThermalRegister.C200CompactQuotMeter

/-! # Metered assembly of the native Welch–Berlekamp matrix on the same received words -/
@[expose] public section
namespace C200.Protected.ArrayCore

/-- Reference powers in native sequential order, including the affine-terminal power. -/
def powerReference (op : Ops A) (x : A) : (n : Nat) → Vector A n × A
  | 0 => (#v[], op.one)
  | n + 1 =>
    let old := powerReference op x n
    (old.1.push old.2, op.mul old.2 x)

/-- Pay each intermediate power bank write, with no independent exponent
computation to fill an indexed cell. -/
def powerWords (w : Nat) (op : Ops A) (x : A) : (n : Nat) → Vector A n × A × Nat
  | 0 => (#v[], op.one, 0)
  | n + 1 =>
    let old := powerWords w op x n
    let out := appendWords w op old.1 old.2.1
    (out.1, op.mul old.2.1 x, old.2.2 + out.2 + 3 * (w + 2))

/-- The appended-vector specification used by the tape is identical to
ordinary native vector.push. -/
private theorem native_push {A : Type u} {n : Nat} (v : Vector A n) (a : A) :
    (Vector.ofFn (fun i : Fin (n + 1) => if h : i.val < n then v[i.val] else a)) = v.push a := by
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn, Vector.getElem_push]

/-- Cost of all native power bank access and storage. -/
def powerStage (w n : Nat) := copyCap w (n + 1) n + 3 * (w + 2)

private theorem powerStage_mono (w : Nat) {n m : Nat} (h : n ≤ m) :
    powerStage w n ≤ powerStage w m :=
  Nat.add_le_add_right (copy_mono w (Nat.add_le_add_right h 1) h) _

theorem powerWords_ok (w : Nat) (op : Ops A) (x : A) (n : Nat) :
    (powerWords w op x n).1 = (powerReference op x n).1 ∧
    (powerWords w op x n).2.1 = (powerReference op x n).2 ∧
    (powerWords w op x n).2.2 ≤ n * powerStage w n := by
  induction n with
  | zero => simp [powerWords, powerReference]
  | succ n ih =>
    let old := powerWords w op x n
    have h := appendWords_ok w op old.1 old.2.1
    have mono := powerStage_mono w (Nat.le_succ n)
    have step := Nat.mul_le_mul_left n mono
    simp only [Nat.succ_eq_add_one] at mono step
    have c1 : old.1 = (powerReference op x n).1 := ih.1
    have c2 : old.2.1 = (powerReference op x n).2 := ih.2.1
    have c3 : old.2.2 ≤ n * powerStage w n := ih.2.2
    refine ⟨?_, ?_, ?_⟩
    · change (appendWords w op old.1 old.2.1).1 = _
      rw [h.1, native_push, c1, c2]
      rfl
    · change op.mul old.2.1 x = _
      rw [c2]
      rfl
    · change old.2.2 + (appendWords w op old.1 old.2.1).2 + 3 * (w + 2) ≤ _
      have le : (appendWords w op old.1 old.2.1).2 + 3 * (w + 2) ≤ powerStage w n :=
        Nat.add_le_add_right h.2 _
      simp only [Nat.add_mul, Nat.one_mul]
      omega

/-- The native affine equation from the same two power banks, with minus
represented by subtraction from field zero. -/
def makeReference (op : Ops A) (b t : Nat) (x y : A) : Equation A (b + t) :=
  let a := powerReference op x b
  let e := powerReference op x t
  ⟨Vector.ofFn (Fin.addCases (fun i => a.1[i])
    (fun j => op.sub op.zero (op.mul y e.1[j]))), op.mul y e.2⟩

/-- Read each source power through the tape and write each affine coefficient
while respecting the native two-bank concatenation layout. -/
def makeWords (w : Nat) (op : Ops A) (b t : Nat) (x y : A) : Equation A (b + t) × Nat :=
  let a := powerWords w op x b
  let e := powerWords w op x t
  let coeff := assemble w (b + t) (Fin.addCases
    (fun i => read w a.1 i op.zero)
    (fun j =>
      let c := read w e.1 j op.zero
      (op.sub op.zero (op.mul y c.1), c.2 + 3 * (w + 2))))
  (⟨coeff.1, op.mul y e.2.1⟩, a.2.2 + e.2.2 + coeff.2 + 3 * (w + 2))

/-- Total extra memory work for constructing one row of the native matrix. -/
def makeCap (w b t : Nat) : Nat :=
  b * powerStage w b + t * powerStage w t +
  (b + t) * (readCap w b + readCap w t + 3 * (w + 2) + w + 2) + 1 +
  (b + t) * (w + 2) + (b + t) * (b + t + 1) + 3 * (w + 2)

theorem makeWords_ok (w : Nat) (op : Ops A) (b t : Nat) (x y : A) :
    (makeWords w op b t x y).1 = makeReference op b t x y ∧
    (makeWords w op b t x y).2 ≤ makeCap w b t := by
  let a := powerWords w op x b
  let e := powerWords w op x t
  let f : Fin (b + t) → A × Nat := Fin.addCases
    (fun i => read w a.1 i op.zero)
    (fun j => let c := read w e.1 j op.zero; (op.sub op.zero (op.mul y c.1), c.2 + 3 * (w + 2)))
  have ha := powerWords_ok w op x b
  have he := powerWords_ok w op x t
  have aeq : a.1 = (powerReference op x b).1 := ha.1
  have eeq : e.1 = (powerReference op x t).1 := he.1
  have eterm : e.2.1 = (powerReference op x t).2 := he.2.1
  constructor
  · change (Equation.mk (assemble w (b + t) f).1 (op.mul y e.2.1)) = _
    rw [assemble_data, eterm]
    unfold makeReference
    congr 1
    congr 1
    funext i
    revert i
    apply Fin.addCases
    · intro i
      have z := (read_ok w a.1 i op.zero).1
      simp only [f, Fin.addCases_left]; rw [z, aeq]
    · intro j
      have z := (read_ok w e.1 j op.zero).1
      simp only [f, Fin.addCases_right]; rw [z, eeq]
  · have every (i : Fin (b + t)) : (f i).2 ≤ readCap w b + readCap w t + 3 * (w + 2) := by
      revert i
      apply Fin.addCases
      · intro i
        have z := (read_ok w a.1 i op.zero).2
        simp only [f, Fin.addCases_left]
        omega
      · intro j
        have z := (read_ok w e.1 j op.zero).2
        simp only [f, Fin.addCases_right]
        omega
    have total := assemble_cost w (b + t) f _ every
    have qtyA : a.2.2 ≤ b * powerStage w b := ha.2.2
    have qtyB : e.2.2 ≤ t * powerStage w t := he.2.2
    change a.2.2 + e.2.2 + (assemble w (b + t) f).2 + 3 * (w + 2) ≤ _
    unfold makeCap
    omega

/-- The full matrix uses the real two input arrays and pays for every
sampled node/received word and newly stored dense row. -/
def makeAllWords (w k t : Nat) {n : Nat} (op : Ops A) (nodes samples : Vector A n) :
    List (Equation A ((k + t) + t)) × Nat :=
  let src := List.ofFn fun i : Fin n =>
    let a := read w nodes i op.zero
    let y := read w samples i op.zero
    let r := makeWords w op (k + t) t a.1 y.1
    (r.1, r.2 + a.2 + y.2)
  let z := store (rowWidth w ((k + t) + t)) src
  (z.1, z.2 + n * (n + 1))

/-- Explicit polynomial for the whole matrix construction including input
array reads and destination address/record storage. -/
def matrixCap (w k t n : Nat) : Nat :=
  n * (makeCap w (k + t) t + readCap w n + readCap w n + rowWidth w ((k + t) + t) + 2) + 1 + n *
    (n + 1)

theorem makeAllWords_ok (w k t : Nat) {n : Nat} (op : Ops A) (nodes samples : Vector A n) :
    (makeAllWords w k t op nodes samples).1 =
      List.ofFn (fun i : Fin n => makeReference op (k + t) t nodes[i] samples[i]) ∧
    (makeAllWords w k t op nodes samples).2 ≤ matrixCap w k t n := by
  let f (i : Fin n) :=
    let a := read w nodes i op.zero
    let y := read w samples i op.zero
    let r := makeWords w op (k + t) t a.1 y.1
    (r.1, r.2 + a.2 + y.2)
  have a (i : Fin n) := read_ok w nodes i op.zero
  have y (i : Fin n) := read_ok w samples i op.zero
  constructor
  · simp only [makeAllWords, store_data, List.map_ofFn,
      (makeWords_ok ..).1, (a _).1, (y _).1]; rfl
  · have costs (i : Fin n) : (f i).2 ≤ makeCap w (k + t) t + readCap w n + readCap w n := by
      dsimp [f]
      have c := (makeWords_ok w op (k + t) t (read w nodes i op.zero).1 (read w samples i
        op.zero).1).2
      have p := (a i).2
      have q := (y i).2
      omega
    have total := store_budget (rowWidth w ((k + t) + t)) _ (List.ofFn f)
      (fun x h => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h; exact costs i)
    simp only [List.length_ofFn] at total
    exact Nat.add_le_add_right total _

end C200.Protected.ArrayCore
end
