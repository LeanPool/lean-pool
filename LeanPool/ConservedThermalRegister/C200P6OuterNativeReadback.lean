/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200FusedBinaryPrice
public import LeanPool.ConservedThermalRegister.C200P6CompactPrimitiveReadback

/-! Exact transport between the independent, stock-only definitions and the
original fused binary receiver. No correctness or error-radius premise enters
the word and fee readbacks. -/

@[expose] public section

namespace C200.P6.Implementation

/-- Use the native finite-field operations in the registry's outer code. -/
def ops (a : C200.Protected.ArrayCore.Ops A) : C200.P6.Public.Ops A :=
  ⟨a.zero, a.one, a.add, a.sub, a.mul, a.div, a.nonzero⟩

private def equation (r : C200.Protected.ArrayCore.Equation A n) :
    C200.P6.Public.Equation A n :=
  ⟨r.coeff, r.rhs⟩

private def paid (f : A → X) (x : C200.Protected.ArrayCore.Paid A) : C200.P6.Public.Paid X :=
  ⟨f x.data, x.memory, x.scalar⟩

private theorem read_eq (w : ℕ) (v : Vector A n) (i : Fin n) (z : A) :
    C200.Protected.ArrayCore.read w v i z = C200.P6.Public.read w v i z :=
  (Denotation.variant_read_exact w v i z).symm

private theorem assemble_eq (w n : ℕ) (f : Fin n → A × ℕ) :
    C200.Protected.ArrayCore.assemble w n f = C200.P6.Public.assemble w n f :=
  (Denotation.variant_assemble_exact w n f).symm

private theorem store_map (f : A → X) (w : ℕ) (xs : List (A × ℕ)) :
    ((C200.Protected.ArrayCore.store w xs).1.map f, (C200.Protected.ArrayCore.store w xs).2) =
      C200.P6.Public.store w (xs.map fun r => (f r.1, r.2)) :=
  by
  rw [← Denotation.variant_store_exact]
  simp only [C200.P6.Public.store, List.map_map, Function.comp_def, List.length_map]

private theorem reduce_eq (w : ℕ) (a : C200.Protected.ArrayCore.Ops A)
    (p r : C200.Protected.ArrayCore.Equation A (n + 1)) :
    let out := C200.Protected.ArrayCore.reduceWords w a p r
    (equation out.1, out.2) =
      C200.P6.Public.reduceWords w (ops a) (equation p) (equation r) :=
  by
  simp only [C200.Protected.ArrayCore.reduceWords, C200.P6.Public.reduceWords, read_eq,
    assemble_eq, ops, equation]

private theorem drop_eq (w : ℕ) (a : C200.Protected.ArrayCore.Ops A)
    (r : C200.Protected.ArrayCore.Equation A (n + 1)) :
    let out := C200.Protected.ArrayCore.dropWords w a r
    (equation out.1, out.2) = C200.P6.Public.dropWords w (ops a) (equation r) :=
  by
  simp only [C200.Protected.ArrayCore.dropWords, C200.P6.Public.dropWords, read_eq,
    assemble_eq, ops, equation]

private theorem pivot_eq (w : ℕ) (a : C200.Protected.ArrayCore.Ops A)
    (rows : List (C200.Protected.ArrayCore.Equation A (n + 1))) :
    paid (Option.map equation) (C200.Protected.ArrayCore.pivotBoth w a rows) =
      C200.P6.Public.pivotBoth w (ops a) (rows.map equation) :=
  by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    have data := congrArg C200.P6.Public.Paid.data ih
    have mem := congrArg C200.P6.Public.Paid.memory ih
    have scalar := congrArg C200.P6.Public.Paid.scalar ih
    simp only [paid] at data mem scalar
    cases h : a.nonzero (C200.P6.Public.read w r.coeff 0 a.zero).1 <;>
      simp only [C200.Protected.ArrayCore.pivotBoth, C200.P6.Public.pivotBoth, List.map_cons,
        read_eq, ops, equation, C200.Protected.ArrayCore.rowWidth, C200.P6.Public.rowWidth, h,
        Bool.false_eq_true, ite_false, ite_true, paid, Option.map_some, data, mem, scalar]

private theorem next_eq (w : ℕ) (a : C200.Protected.ArrayCore.Ops A)
    (p : Option (C200.Protected.ArrayCore.Equation A (n + 1)))
    (rows : List (C200.Protected.ArrayCore.Equation A (n + 1))) :
    let out := C200.Protected.ArrayCore.nextRows w a p rows
    (out.1.map equation, out.2) =
      C200.P6.Public.nextRows w (ops a) (p.map equation) (rows.map equation) :=
  by
  simp only [C200.Protected.ArrayCore.nextRows, C200.P6.Public.nextRows,
    C200.Protected.ArrayCore.rowWidth, C200.P6.Public.rowWidth, store_map, List.map_map]
  apply congrArg (C200.P6.Public.store ((n + 1) * (w + 2)))
  apply List.map_congr_left
  intro row _
  cases p with
  | none => exact drop_eq w a row
  | some q => exact reduce_eq w a q row

private theorem back_eq (w : ℕ) (a : C200.Protected.ArrayCore.Ops A)
    (p : C200.Protected.ArrayCore.Equation A (n + 1)) (x : Vector A n) :
    C200.Protected.ArrayCore.backWords w a p x =
      C200.P6.Public.backWords w (ops a) (equation p) x :=
  by
  simp only [C200.Protected.ArrayCore.backWords, C200.P6.Public.backWords,
    C200.Protected.ArrayCore.tailWords, C200.P6.Public.tailWords,
    C200.Protected.ArrayCore.dotWords, C200.P6.Public.dotWords,
    C200.Protected.ArrayCore.rowWidth, C200.P6.Public.rowWidth, read_eq, assemble_eq,
    equation, ops]

private theorem affine_eq (p : Option (C200.Protected.ArrayCore.Equation A (n + 1))) (r : ℕ) :
    C200.Protected.ArrayCore.affineScalars n r p =
      C200.P6.Public.affineScalars n r (p.map equation) :=
  by cases p <;> rfl

private theorem prepend_eq (w : ℕ) (a : C200.Protected.ArrayCore.Ops A) (head : A)
    (v : Vector A n) :
    C200.Protected.ArrayCore.prependWords w a head v =
      C200.P6.Public.prependWords w (ops a) head v :=
  by
  simp only [C200.Protected.ArrayCore.prependWords, C200.P6.Public.prependWords, read_eq,
    assemble_eq, ops]

private theorem solve_eq (w : ℕ) (a : C200.Protected.ArrayCore.Ops A) {n : ℕ}
    (rows : List (C200.Protected.ArrayCore.Equation A n)) :
    paid id (C200.Protected.ArrayCore.solveBoth w a rows) =
      C200.P6.Public.solveBoth w (ops a) (rows.map equation) :=
  by
  induction n with
  | zero => rfl
  | succ n ih =>
    let p := C200.Protected.ArrayCore.pivotBoth w a rows
    let down := C200.Protected.ArrayCore.nextRows w a p.data rows
    have p_eq := pivot_eq w a rows
    have down_eq := next_eq w a p.data rows
    have x_eq := ih down.1
    have down_data := congrArg Prod.fst down_eq
    have down_fee := congrArg Prod.snd down_eq
    dsimp only at down_data down_fee
    rw [C200.Protected.ArrayCore.solveBoth, C200.P6.Public.solveBoth]
    rw [← p_eq]
    simp only [paid]
    rw [← down_data, ← down_fee, ← x_eq]
    simp only [paid, id_eq, prepend_eq, ← affine_eq, List.length_map]
    dsimp only [p, down]
    generalize (C200.Protected.ArrayCore.pivotBoth w a rows).data = choice
    cases choice with
    | none => rfl
    | some q => simp only [Option.map_some, back_eq]

private theorem lower_eq (w : ℕ) (a : C200.Protected.ArrayCore.Ops A) (lead : A)
    (e : Vector A t) (v : Vector A ((k + 1) + t)) :
    C200.Protected.ArrayCore.lowerWords w a lead e v =
      C200.P6.Public.lowerWords w (ops a) lead e v :=
  by
  simp only [C200.Protected.ArrayCore.lowerWords, C200.P6.Public.lowerWords, read_eq,
    assemble_eq, ops]

private theorem append_eq (w : ℕ) (a : C200.Protected.ArrayCore.Ops A) (v : Vector A n)
    (x : A) :
    C200.Protected.ArrayCore.appendWords w a v x = C200.P6.Public.appendWords w (ops a) v x :=
  by
  simp only [C200.Protected.ArrayCore.appendWords, C200.P6.Public.appendWords, read_eq,
    assemble_eq, ops]

private theorem quotient_eq (w : ℕ) (a : C200.Protected.ArrayCore.Ops A) (e : Vector A t)
    (k : ℕ) (v : Vector A (k + t)) :
    C200.Protected.ArrayCore.quotientWords w a e k v =
      C200.P6.Public.quotientWords w (ops a) e k v :=
  by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [C200.Protected.ArrayCore.quotientWords, C200.P6.Public.quotientWords, read_eq,
      lower_eq, append_eq, ih, ops]

private theorem power_eq (w : ℕ) (a : C200.Protected.ArrayCore.Ops A) (x : A) (n : ℕ) :
    C200.Protected.ArrayCore.powerWords w a x n = C200.P6.Public.powerWords w (ops a) x n :=
  by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [C200.Protected.ArrayCore.powerWords, C200.P6.Public.powerWords, ih, append_eq,
      ops]

private theorem make_eq (w : ℕ) (a : C200.Protected.ArrayCore.Ops A) (b t : ℕ) (x y : A) :
    let out := C200.Protected.ArrayCore.makeWords w a b t x y
    (equation out.1, out.2) = C200.P6.Public.makeWords w (ops a) b t x y :=
  by
  simp only [C200.Protected.ArrayCore.makeWords, C200.P6.Public.makeWords, power_eq, read_eq,
    assemble_eq, ops, equation]

private theorem matrix_eq (w : ℕ) (a : C200.Protected.ArrayCore.Ops A) (k t : ℕ)
    (nodes samples : Vector A n) :
    let out := C200.Protected.ArrayCore.makeAllWords w k t a nodes samples
    (out.1.map equation, out.2) = C200.P6.Public.makeAllWords w k t (ops a) nodes samples :=
  by
  let src :=
    List.ofFn fun i : Fin n =>
      let x := C200.P6.Public.read w nodes i a.zero
      let y := C200.P6.Public.read w samples i a.zero
      let r := C200.Protected.ArrayCore.makeWords w a (k + t) t x.1 y.1
      (r.1, r.2 + x.2 + y.2)
  let pub :=
    List.ofFn fun i : Fin n =>
      let x := C200.P6.Public.read w nodes i a.zero
      let y := C200.P6.Public.read w samples i a.zero
      let r := C200.P6.Public.makeWords w (ops a) (k + t) t x.1 y.1
      (r.1, r.2 + x.2 + y.2)
  have list_eq : (src.map fun r => (equation r.1, r.2)) = pub :=
    by
    simp only [src, pub, List.map_ofFn, Function.comp_def]
    congr 1
    funext i
    have eq :=
      make_eq w a (k + t) t (C200.P6.Public.read w nodes i a.zero).1
        (C200.P6.Public.read w samples i a.zero).1
    have words := congrArg Prod.fst eq
    have work := congrArg Prod.snd eq
    dsimp only at words work
    rw [words, work]
  let width := ((k + t) + t + 1) * (w + 2)
  have stores := store_map equation width src
  rw [list_eq] at stores
  have words := congrArg Prod.fst stores
  have work := congrArg Prod.snd stores
  dsimp only at words work
  unfold C200.Protected.ArrayCore.makeAllWords C200.P6.Public.makeAllWords
  simp only [read_eq]
  change
    ((C200.Protected.ArrayCore.store width src).1.map equation,
        (C200.Protected.ArrayCore.store width src).2 + n * (n + 1)) =
      ((C200.P6.Public.store width pub).1, (C200.P6.Public.store width pub).2 + n * (n + 1))
  rw [words, work]

/-- Data, charged memory, and the number of field operations from the actual
fused native execution agree, on all inputs including outside the decoding radius. -/
theorem outer_execution_exact (w : ℕ) (a : C200.Protected.ArrayCore.Ops A) (k t : ℕ)
    (nodes samples : Vector A n) :
    let old := C200.Protected.ArrayCore.outerBoth w a k t nodes samples
    let new := C200.P6.Public.outerBoth w (ops a) k t nodes samples
    (old.data, old.memory, old.scalar) = (new.data, new.memory, new.scalar) :=
  by
  have rows := matrix_eq w a k t nodes samples
  have rows_data := congrArg Prod.fst rows
  have rows_fee := congrArg Prod.snd rows
  dsimp only at rows_data rows_fee
  have solve := solve_eq w a (C200.Protected.ArrayCore.makeAllWords w k t a nodes samples).1
  unfold C200.Protected.ArrayCore.outerBoth C200.P6.Public.outerBoth
  dsimp only
  rw [← rows_data, ← rows_fee, ← solve]
  simp only [paid, id_eq, read_eq, assemble_eq, quotient_eq,
    C200.Protected.ArrayCore.rowWidth, C200.P6.Public.rowWidth,
    C200.Protected.ArrayCore.matrixScalars, C200.P6.Public.matrixScalars,
    C200.Protected.ArrayCore.monicScalars, C200.P6.Public.monicScalars]
  rfl

end C200.P6.Implementation
