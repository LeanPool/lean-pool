/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200OuterBlockSchedule
public import LeanPool.ConservedThermalRegister.C200WordDecoder

/-! Local adapter draft for the pinned v33 build. Not part of the independently
checked core: requires the full compatible Mathlib/v33 .olean cache. -/

@[expose] public section

namespace C200.Protected.ArrayCore

open C200.Coding.Resource C200.Coding.Resource.Binary Finset

/-- The one original finite-field implementation used by the actual receiver. -/
def fieldOps (F : Type u) [Field F] [DecidableEq F] : Ops F :=
  ⟨0, 1, (· + ·), (· - ·), (· * ·), (· / ·), fun x => decide (x ≠ 0)⟩

section Native
variable {F : Type u} [Field F] [DecidableEq F]

/-- Transport just the filled equation record. -/
def nativeEq {n : Nat} (r : Row F n) : Equation F n :=
  ⟨r.coef, r.rhs⟩

omit [DecidableEq F] in
private theorem listFold_sum (l : List F) : l.foldr (· + ·) 0 = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

private theorem dot_ref {n : Nat} (a b : Vector F n) :
    dotReference (fieldOps F) a b = dot a b :=
  by
  unfold dotReference dot
  change (List.ofFn (fun i : Fin n => a[i] * b[i])).foldr (· + ·) 0 = _
  rw [listFold_sum, Fin.sum_ofFn]

private theorem reduce_ref {n : Nat} (a b : Row F (n + 1)) :
    reduceReference (fieldOps F) (nativeEq a) (nativeEq b) = nativeEq (reduce a b) :=
  rfl

private theorem next_ref_none {n : Nat} (r : List (Row F (n + 1))) :
    nextReference (fieldOps F) none (r.map nativeEq) = (r.map drop).map nativeEq := by
  simp [nextReference, List.map_map, nativeEq, drop, tail, Function.comp_def]

private theorem next_ref_some {n : Nat} (r : List (Row F (n + 1))) (p : Row F (n + 1)) :
    nextReference (fieldOps F) (some (nativeEq p)) (r.map nativeEq) =
      (r.map (reduce p)).map nativeEq :=
  by simp [nextReference, List.map_map, Function.comp_def, reduce_ref]

private theorem solve_ref {n : Nat} (rows : List (Row F n)) :
    solveReference (fieldOps F) (rows.map nativeEq) = solve rows := by
  induction n with
  | zero => rfl
  | succ n
    ih =>
    have pick :
      List.find? (fun r => (fieldOps F).nonzero r.coeff[0]) (rows.map nativeEq) =
        (rows.find? (fun p => decide (p.coef[0] ≠ 0))).map nativeEq :=
      by rw [List.find?_map]; rfl
    cases hp : rows.find? (fun p => decide (p.coef[0] ≠ 0)) with
    | none =>
      simp only [solveReference, solve, pick, hp, Option.map_none, next_ref_none, ih,
        prepend];
      rfl
    | some
      q =>
      simp only [solveReference, solve, pick, hp, Option.map_some, next_ref_some, ih, prepend]
      change
        Vector.ofFn
            (Fin.cases
              ((q.rhs -
                  dotReference (fieldOps F) (tail q.coef) (solve (rows.map (reduce q)))) /
                q.coef[0])
              (fun i => (solve (rows.map (reduce q)))[i])) =
          _
      rw [dot_ref]

private theorem pivotRef_native {n : Nat} (rows : List (Row F (n + 1))) :
    pivotReference (fieldOps F) (rows.map nativeEq) =
      ((findMeter (fun p => decide (p.coef[0] ≠ 0)) rows).1.map nativeEq,
        (findMeter (fun p => decide (p.coef[0] ≠ 0)) rows).2) :=
  by
  induction rows with
  | nil => rfl
  | cons r rs
    ih =>
    have hbit : (fieldOps F).nonzero (nativeEq r).coeff[0] = decide (r.coef[0] ≠ 0) := rfl
    by_cases hz : r.coef[0] = 0
    · simp [List.map_cons, pivotReference, findMeter, hbit, hz, ih]
    · simp [List.map_cons, pivotReference, findMeter, hbit, hz]

private theorem solveScalars_native {n : Nat} (rows : List (Row F n)) :
    scalarReference (fieldOps F) (rows.map nativeEq) = (solveMeter rows).2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [scalarReference, solveMeter, pivotRef_native]
    cases pick : (findMeter (fun p => decide (p.coef[0] ≠ 0)) rows).1 with
    | none => simp only [Option.map_none, next_ref_none, ih, affineScalars, Nat.add_zero]
    | some
      r =>
      simp only [Option.map_some, next_ref_some, ih, affineScalars, List.length_map]
      omega

private theorem powers_ref (x : F) (n : Nat) :
    (∀ i : Fin n, (powerReference (fieldOps F) x n).1[i] = x ^ i.val) ∧
      (powerReference (fieldOps F) x n).2 = x ^ n :=
  by
  induction n with
  | zero => simp [powerReference, fieldOps]
  | succ n ih =>
    obtain ⟨coords, last⟩ := ih
    constructor
    · intro i
      change
        ((powerReference (fieldOps F) x n).1.push
              (powerReference (fieldOps F) x n).2)[i.val] =
          x ^ i.val
      by_cases h : i.val < n
      · rw [Vector.getElem_push_lt h]
        exact coords ⟨i.val, h⟩
      · rw [Vector.getElem_push i.isLt, dite_eq_right h]
        have j : i.val = n := by omega
        exact last.trans (congrArg (fun e : Nat => x ^ e) j.symm)
    · change (powerReference (fieldOps F) x n).2 * x = x ^ (n + 1)
      rw [last, pow_succ]

private theorem make_ref (b t : Nat) (a y : F) :
    makeReference (fieldOps F) b t a y = nativeEq (wbRow b t a y) :=
  by
  obtain ⟨v, _⟩ := powers_ref a b
  obtain ⟨e, top⟩ := powers_ref a t
  have h₁ : (fun i : Fin b => (powerReference (fieldOps F) a b).1[i]) = fun i => a ^ i.val :=
    funext v
  have h₂ :
    (fun j : Fin t => 0 - y * (powerReference (fieldOps F) a t).1[j]) = fun j =>
      -(y * a ^ j.val) :=
    by
    funext j
    rw [e j, zero_sub]
  change
    (⟨Vector.ofFn
            (Fin.addCases (fun i : Fin b => (powerReference (fieldOps F) a b).1[i])
              (fun j : Fin t => 0 - y * (powerReference (fieldOps F) a t).1[j])),
          y * (powerReference (fieldOps F) a t).2⟩ :
        Equation F (b + t)) =
      ⟨pack (fun i : Fin b => a ^ i.val) (fun j : Fin t => -(y * a ^ j.val)), y * a ^ t⟩
  rw [h₁, h₂, top]; rfl

private theorem lower_ref {k t : Nat} (e : Vector F t) (a : Vector F ((k + 1) + t)) :
    lowerReference (fieldOps F) e a = lowerRow e a :=
  rfl

private theorem quot_ref {t : Nat} (e : Vector F t) (k : Nat) (a : Vector F (k + t)) :
    quotientReference (fieldOps F) e k a = (denseQuot e k a).1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [quotientReference, denseQuot, lower_ref, ih, appendLead]

private theorem powerList_meter (x : F) (n : Nat) :
    (powerList x n).1 = (powerReference (fieldOps F) x n).1 ∧
      (powerList x n).2.1 = (powerReference (fieldOps F) x n).2 ∧ (powerList x n).2.2 = n :=
  by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n
    ih =>
    change
      (powerList x n).1.push (powerList x n).2.1 =
          (powerReference (fieldOps F) x n).1.push (powerReference (fieldOps F) x n).2 ∧
        (powerList x n).2.1 * x = (powerReference (fieldOps F) x n).2 * x ∧
          (powerList x n).2.2 + 1 = n + 1
    rw [ih.1, ih.2.1, ih.2.2]; exact ⟨rfl, rfl, rfl⟩

omit [DecidableEq F] in
private theorem makeRow_meter (b t : Nat) (x y : F) :
    (makeRow b t x y).1 = wbRow b t x y ∧ (makeRow b t x y).2 = b + 3 * t + 1 :=
  by
  classical
  have a := powerList_meter x b
  have e := powerList_meter x t
  obtain ⟨ptop, _⟩ := powers_ref x b
  obtain ⟨elim, last⟩ := powers_ref x t
  simp only [makeRow, wbRow, a.1, a.2.2, e.1, e.2.1, e.2.2, ptop, elim, last, true_and]
  omega

omit [DecidableEq F] in
private theorem makeRows_meter {n : Nat} (k t : Nat) (a y : Fin n → F) :
    (makeRows k t a y).1 = wbRows k t a y ∧ (makeRows k t a y).2 = matrixScalars k t n :=
  by
  classical
  simp only [makeRows, wbRows, List.map_ofFn, Function.comp_def]
  simp_rw [(makeRow_meter _ _ _ _).1, (makeRow_meter _ _ _ _).2]
  have eq : k + t + 3 * t + 1 = k + 4 * t + 1 := by omega
  simp [matrixScalars, eq, List.ofFn_const]

private theorem referenceRows_native {n : Nat} (k t : Nat) (a y : Fin n → F) :
    (List.ofFn (fun i : Fin n => makeReference (fieldOps F) (k + t) t (a i) (y i))) =
      (wbRows k t a y).map nativeEq :=
  by simp [wbRows, List.map_ofFn, Function.comp_def, make_ref]

private theorem referenceRows_ofFn {n : Nat} (k t : Nat) (a y : Fin n → F) :
    (List.ofFn
        (fun i : Fin n =>
          makeReference (fieldOps F) (k + t) t (Vector.ofFn a)[i] (Vector.ofFn y)[i])) =
      (wbRows k t a y).map nativeEq :=
  by
  have ha : (fun i : Fin n => (Vector.ofFn a)[i]) = a := by funext i; simp
  have hy : (fun i : Fin n => (Vector.ofFn y)[i]) = y := by funext i; simp
  calc
    _ = List.ofFn (fun i : Fin n => makeReference (fieldOps F) (k + t) t (a i) (y i)) :=
      by
      apply congrArg (List.ofFn (n := n))
      funext i
      rw [congrFun ha i, congrFun hy i]
    _ = _ := referenceRows_native k t a y

/-- Compare independent memory model data with the original delivered outer
decoder, before any choice of valid, corrupted or off-radius word. -/
theorem outer_native {n : Nat} (k t : Nat) (a y : Fin n → F) :
    outerReference (fieldOps F) k t (Vector.ofFn a) (Vector.ofFn y) =
      (outerDecode k t a y).1 :=
  by
  rw [(outerDecode_spec k t a y).1]
  unfold outerReference wbMessage wbSolve
  simp only [referenceRows_ofFn, solve_ref, quot_ref]; rfl

/-- Scalar counter equality to the actual original matrix-and-quotient
decoder, not just an inequality against its published upper budget. -/
theorem outer_native_scalars {n : Nat} (k t : Nat) (a y : Fin n → F) :
    outerScalarReference (fieldOps F) k t (Vector.ofFn a) (Vector.ofFn y) =
      (outerDecode k t a y).2 :=
  by
  have mat := makeRows_meter k t a y
  dsimp only [outerScalarReference, outerDecode, monicScalars]
  rw [referenceRows_ofFn, solveScalars_native, mat.1, mat.2, denseQuot_count]

end Native

/-- The compact prices are literal raw readbacks of the native arithmetic
block's independently proved explicit constants. -/
theorem setup_formula (w : Nat) : binarySetupPrice w = 2 ^ w * (checkBudget w + 1) :=
  rfl

theorem primitive_formula (w : Nat) : binaryPrimitivePrice w = fieldOpBudget w :=
  rfl

/-- Select the same finite field once, then execute the single fused outer
decode. Its fee uses the actual setup counter rather than rerunning lookup
to obtain the old scalar cost. -/
def nativeFusedRun {w n : Nat} (hw : 0 < w) (k t : Nat) (a y : Fin n → Word w) :
    Paid (Vector (Word w) k) × Nat :=
  let setup := setupMeter w
  let g := setup.1.getD (zeroWord w)
  letI := fieldOfWords hw g (selected_accepted hw)
  (outerBoth w (fieldOps (Word w)) k t (Vector.ofFn a) (Vector.ofFn y), setup.2)

/-- The actual stored vector plus the separately funded container accesses. -/
def binaryWithMemory {w n : Nat} (hw : 0 < w) (k t : Nat) (a y : Fin n → Word w) :
    Vector (Word w) k × Nat :=
  let r := nativeFusedRun hw k t a y
  (r.1.data, paidRuntime r.2 (binaryPrimitivePrice w) r.1)

/-- An adapter result gives the same decision vector and exactly its old
arithmetic bill plus the new run's memory work, without recharging setup. -/
theorem binaryWithMemory_exact {w n : Nat} (hw : 0 < w) (k t : Nat) (a y : Fin n → Word w) :
    (binaryWithMemory hw k t a y).1 = (binaryDecode hw k t a y).1 ∧
      (binaryWithMemory hw k t a y).2 =
        (binaryDecode hw k t a y).2 + (nativeFusedRun hw k t a y).1.memory :=
  by
  let := wordField hw
  have run :=
    fusedRuntime_ok w k t (setupMeter w).2 (binaryPrimitivePrice w) (fieldOps (Word w))
      (Vector.ofFn a) (Vector.ofFn y)
  constructor
  · change (outerBoth w (fieldOps (Word w)) k t (Vector.ofFn a) (Vector.ofFn y)).data = _
    rw [run.1, outer_native]
    rfl
  · change
      paidRuntime (setupMeter w).2 (binaryPrimitivePrice w)
          (outerBoth w (fieldOps (Word w)) k t (Vector.ofFn a) (Vector.ofFn y)) =
        _
    rw [exact_runtime_split, outer_native_scalars, primitive_formula]
    rfl

/-- Exact old receiver words plus the charged run have one genuine
original-depth polynomial cap under the actual v33 block bound. -/
theorem binaryWithMemory_depth {w n M D : Nat} (hw : 0 < w) (k t : Nat) (a y : Fin n → Word w)
    (geom : w ≤ publicBlockWidth M D) (hn : n ≤ D) (hk : k ≤ n) (ht : t ≤ n) :
    (binaryWithMemory hw k t a y).2 ≤ originalDepthOuterCap M D :=
  by
  let := wordField hw
  have raw :=
    C200.CloudOriginalWidth.packed_address_count_le 1 1 M D w
      (by simpa [publicBlockWidth] using geom)
  have q : 2 ^ w ≤ (2 * (D + 1)) ^ M := by simpa only [Nat.one_mul] using raw
  have fee := (setupMeter_spec w).2
  rw [← setup_formula] at fee
  exact
    exact_runtime_original_depth M D w k t (setupMeter w).2 (fieldOps (Word w))
      (Vector.ofFn a) (Vector.ofFn y) fee q (hk.trans hn) (ht.trans hn) hn

end C200.Protected.ArrayCore
