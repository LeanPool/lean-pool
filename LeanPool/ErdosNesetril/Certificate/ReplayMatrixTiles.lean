/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayPackedMatrix

/-! Exact matrix checks on consecutive batches of rows. Each check uses
the same weighted outer products and an integer whose width depends only
on the number of rows in the batch. -/

@[expose] public section

namespace EN.Certificate

/-- Restrict a sparse vector to a contiguous coordinate range and reindex that range from
zero. -/
def sliceSparseVector (start width : ℕ) (v : Array (ℕ × ℤ)) : Array (ℕ × ℤ) :=
  (v.toList.filterMap fun (i, x) =>
    if start ≤ i ∧ i < start + width then some (i - start, x) else none).toArray

theorem coefficient_sliceSparseVector (start width : ℕ) (v : Array (ℕ × ℤ)) (i : Fin width) :
    sparseCoefficient i.val (sliceSparseVector start width v).toList =
      sparseCoefficient (start + i.val) v.toList := by
  simp only [sliceSparseVector, List.toList_toArray]
  induction v.toList with
  | nil => rfl
  | cons term tail ih =>
    obtain ⟨k, x⟩ := term
    by_cases h : start ≤ k ∧ k < start + width
    · simp only [List.filterMap_cons, ite_eq_left h, List.map_cons, List.sum_cons,
      sparseCoefficient] at ih ⊢
      have hk : k - start = i.val ↔ k = start + i.val := by have := h.1; omega
      simp only [hk, ih]
    · simp only [List.filterMap_cons, ite_eq_right h, List.map_cons, List.sum_cons,
      sparseCoefficient] at ih ⊢
      have hk : k ≠ start + i.val := by have := i.isLt; omega
      simp only [ite_eq_right hk, zero_add, ih]

/-- Transcribe the part of each square vector needed for a batch of rows. -/
def packSparseMatrixTile (block : CertificateBlock) (base : ℤ) (n start width den : ℕ) : ℤ :=
  (block.squares.toList.map fun sq => (sq.vectors.toList.map fun v =>
    scaledWeight den sq * packSparseVector (base ^ n) width (sliceSparseVector start width v) *
      packSparseVector base n v).sum).sum

/-- Reuse the checked column encodings in every batch. -/
def packedTile (codes : List (ℤ × List (Array (ℕ × ℤ) × ℤ)))
    (base : ℤ) (n start width : ℕ) : ℤ :=
  (codes.map fun (weight, vs) => (vs.map fun (v, column) =>
    weight * packSparseVector (base ^ n) width (sliceSparseVector start width v) * column).sum).sum

theorem packSparseMatrixTile_eq_packedTile (block : CertificateBlock) (base : ℤ)
    (n start width den : ℕ) :
    packSparseMatrixTile block base n start width den =
      packedTile (packSparseSquares block base n den) base n start width := by
  simp only [packSparseMatrixTile, packedTile, packSparseSquares, List.map_map, Function.comp_def]

theorem packSparseMatrixTile_eq (block : CertificateBlock) (base : ℤ) (n start width den : ℕ) :
    packSparseMatrixTile block base n start width den = packLine (base ^ n)
      (fun i : Fin width => packedSparseRow (packSparseSquares block base n den) (start +
        i.val)) := by
  unfold packSparseMatrixTile packedSparseRow
  rw [packLine_listSum]
  simp only [packSparseSquares, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro sq _
  rw [packLine_listSum]
  congr 1
  apply List.map_congr_left
  intro v _
  have hf (i : Fin width) :
      (if sparseCoefficient (start + i.val) v.toList = 0 then 0 else
        scaledWeight den sq * sparseCoefficient (start + i.val) v.toList * packSparseVector base
          n v) =
      (scaledWeight den sq * packSparseVector base n v) *
        sparseCoefficient i.val (sliceSparseVector start width v).toList := by
    rw [coefficient_sliceSparseVector]
    split <;> rename_i h
    · rw [h, mul_zero]
    · ring
  rw [funext hf, packLine_mul, ← packSparseVector_eq]
  ring

private theorem packRow_injective_bounded (b n : ℕ) (rows exactRows : List (List ℤ))
    (hlen : rows.length = exactRows.length)
    (hrows : ∀ row ∈ rows, row.length = n ∧ ∀ d ∈ row, d.natAbs ≤ b)
    (hexact : ∀ row ∈ exactRows, row.length = n ∧ ∀ d ∈ row, d.natAbs ≤ b)
    (h : let base := 2 * (b : ℤ) + 1
         packRow (base ^ n) (rows.map (packRow base)) =
           packRow (base ^ n) (exactRows.map (packRow base))) :
    rows = exactRows := by
  let base : ℤ := 2 * (b : ℤ) + 1
  let step : ℕ := (2 * b + 1) ^ n
  have hstep : (step : ℤ) = base ^ n := by simp [step, base]
  have hbase : 0 < base := by positivity
  have hb (row : List ℤ) (hr : row.length = n) (hd : ∀ d ∈ row, d.natAbs ≤ b) :
      -((step : ℤ) / 2) ≤ packRow base row ∧ packRow base row < -((step : ℤ) / 2) + base ^ n := by
    have hn : 2 * (packRow base row).natAbs < step := by
      simpa only [base, step, hr] using packRow_twice_bound b row hd
    have hcast : 2 * ((packRow base row).natAbs : ℤ) < (step : ℤ) := by exact_mod_cast hn
    have hu : packRow base row ≤ ((packRow base row).natAbs : ℤ) := Int.le_natAbs
    have hl : -packRow base row ≤ ((packRow base row).natAbs : ℤ) := by
      simpa using (Int.le_natAbs (a := -packRow base row))
    rw [← hstep]
    omega
  have hp := packRow_injective_interval (base ^ n) (-((step : ℤ) / 2)) (pow_pos hbase _)
    (rows.map (packRow base)) (exactRows.map (packRow base)) (by simpa only [List.length_map])
    (fun _ hx => by
      obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hx
      exact hb row (hrows row hr).1 (hrows row hr).2)
    (fun _ hx => by
      obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hx
      exact hb row (hexact row hr).1 (hexact row hr).2) h
  have hspan (z : ℤ) (hz : z.natAbs ≤ b) : -(b : ℤ) ≤ z ∧ z < -(b : ℤ) + base := by
    have hu : z ≤ (z.natAbs : ℤ) := Int.le_natAbs
    have hl : -z ≤ (z.natAbs : ℤ) := by simpa using (Int.le_natAbs (a := -z))
    dsimp only [base]
    omega
  clear h hlen hb
  induction rows generalizing exactRows with
  | nil => simpa using hp
  | cons row rows ih =>
    cases exactRows with
    | nil => simp at hp
    | cons e es =>
      obtain ⟨ht, hp⟩ := List.cons.inj hp
      obtain ⟨hr, hrb⟩ := hrows row (List.mem_cons_self ..)
      obtain ⟨he, heb⟩ := hexact e (List.mem_cons_self ..)
      have hrow := packRow_injective_interval base (- (b : ℤ)) hbase row e (hr.trans he.symm)
        (fun z hz => hspan z (hrb z hz)) (fun z hz => hspan z (heb z hz)) ht
      exact congrArg₂ List.cons hrow (ih es
        (fun a ha => hrows a (List.mem_cons_of_mem _ ha))
        (fun a ha => hexact a (List.mem_cons_of_mem _ ha)) hp)

theorem packedSparseMatrixTile_sound (block : CertificateBlock) (n start width den : ℕ)
    (rows : List (List ℤ)) (hlen : rows.length = width)
    (hrows : ∀ row ∈ rows, row.length = n ∧ ∀ d ∈ row, d.natAbs ≤ sparseSquareBound block den)
    (hpack : packRow (sparseSquareBase block den ^ n)
      (rows.map (packRow (sparseSquareBase block den))) =
      packSparseMatrixTile block (sparseSquareBase block den) n start width den) :
    rows = List.ofFn (fun i : Fin width => List.ofFn fun j : Fin n =>
      replaySquareNumerator block den (start + i.val) j.val) := by
  apply packRow_injective_bounded (sparseSquareBound block den) n _ _
    (hlen.trans List.length_ofFn.symm) hrows
  · intro row hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    refine ⟨List.length_ofFn, fun d hd => ?_⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
    exact sparseSquareBound_sound block den (start + i.val) j.val
  · dsimp only [sparseSquareBase] at hpack ⊢
    rw [hpack, packSparseMatrixTile_eq]
    simp only [packLine, packedSparseRow_eq, List.map_ofFn, Function.comp_def]

/-- The selected consecutive rows of the exact square-decomposition numerator matrix. -/
def squareRowsFrom (block : CertificateBlock) (n den start width : ℕ) : List (List ℤ) :=
  List.ofFn fun i : Fin width => List.ofFn fun j : Fin n =>
    replaySquareNumerator block den (start + i.val) j.val

theorem squareRowsFrom_append (block : CertificateBlock) (n den start a b : ℕ) :
    squareRowsFrom block n den start (a + b) =
      squareRowsFrom block n den start a ++ squareRowsFrom block n den (start + a) b := by
  unfold squareRowsFrom
  rw [List.ofFn_add]
  simp only [Fin.val_castLE, Fin.val_natAdd, Nat.add_assoc]

end EN.Certificate

namespace EN.Certificate

/-- A row group of a verified tile has exactly the required local offset. -/
theorem squareRowsFrom_slice (block : CertificateBlock) (n den start width skip count : ℕ)
    (h : skip + count ≤ width) :
    ((squareRowsFrom block n den start width).drop skip).take count =
      squareRowsFrom block n den (start + skip) count := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, squareRowsFrom, List.length_ofFn]
    omega
  · intro i hi hi'
    simp only [squareRowsFrom, List.getElem_take, List.getElem_drop, List.getElem_ofFn,
      Nat.add_assoc]

theorem squareRowsFrom_subtile (block : CertificateBlock) (n den start width skip count : ℕ)
    (xs ys : List (List ℤ)) (h : skip + count ≤ width)
    (hall : xs = squareRowsFrom block n den start width)
    (hpart : (xs.drop skip).take count = ys) :
    ys = squareRowsFrom block n den (start + skip) count := by
  rw [← hpart, hall]
  exact squareRowsFrom_slice _ _ _ _ _ _ _ h

theorem matrixAppendBound (b n : ℕ) {xs ys : List (List ℤ)}
    (hx : ∀ row ∈ xs, row.length = n ∧ ∀ d ∈ row, d.natAbs ≤ b)
    (hy : ∀ row ∈ ys, row.length = n ∧ ∀ d ∈ row, d.natAbs ≤ b) :
    ∀ row ∈ xs ++ ys, row.length = n ∧ ∀ d ∈ row, d.natAbs ≤ b := by
  intro row hr
  exact (List.mem_append.mp hr).elim (hx row) (hy row)

end EN.Certificate
