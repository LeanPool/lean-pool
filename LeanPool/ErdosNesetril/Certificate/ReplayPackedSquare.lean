/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayDenseSquare

/-! Check a whole matrix row by an exact integer identity. The digits may
be signed, but an interval of width equal to the base makes the encoding
injective on rows of the same length. -/

@[expose] public section

namespace EN.Certificate

/-- Horner encoding, starting at the units digit. -/
def packRow (base : ℤ) (row : List ℤ) : ℤ :=
  row.foldr (fun digit tail => digit + base * tail) 0

theorem packRow_injective_interval (base lower : ℤ) (hb : 0 < base) (a b : List ℤ)
    (hlen : a.length = b.length)
    (ha : ∀ x ∈ a, lower ≤ x ∧ x < lower + base)
    (hb' : ∀ x ∈ b, lower ≤ x ∧ x < lower + base)
    (h : packRow base a = packRow base b) : a = b := by
  induction a generalizing b with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      have hShift (d u : ℤ) : (d + base * u - lower) % base = (d - lower) % base := by
        rw [show d + base * u - lower = (d - lower) + base * u by ring, Int.add_mul_emod_self_left]
      change x + base * packRow base xs = y + base * packRow base ys at h
      have he := congrArg (fun z => (z - lower) % base) h
      rw [hShift, hShift] at he
      obtain ⟨hx₁, hx₂⟩ := ha x (by simp)
      obtain ⟨hy₁, hy₂⟩ := hb' y (by simp)
      rw [Int.emod_eq_of_lt (by omega : 0 ≤ x - lower) (by omega),
        Int.emod_eq_of_lt (by omega : 0 ≤ y - lower) (by omega)] at he
      have hxy : x = y := by omega
      subst y
      refine congrArg (List.cons x) (ih ys (by simpa using hlen) ?_ ?_ ?_)
      · exact fun d hd => ha d (List.mem_cons_of_mem _ hd)
      · exact fun d hd => hb' d (List.mem_cons_of_mem _ hd)
      · exact mul_left_cancel₀ hb.ne' (add_left_cancel h)

/-- Horner encode a finite indexed row in order of increasing index. -/
def packLine (base : ℤ) {n : ℕ} (f : Fin n → ℤ) : ℤ := packRow base (List.ofFn f)

theorem packLine_add {n : ℕ} (base : ℤ) (f g : Fin n → ℤ) :
    packLine base (fun i => f i + g i) = packLine base f + packLine base g := by
  induction n with
  | zero => simp [packLine, packRow]
  | succ n ih =>
    simp only [packLine, List.ofFn_succ, packRow, List.foldr_cons] at ih ⊢
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    ring

theorem packLine_mul {n : ℕ} (base q : ℤ) (f : Fin n → ℤ) :
    packLine base (fun i => q * f i) = q * packLine base f := by
  induction n with
  | zero => simp [packLine, packRow]
  | succ n ih =>
    simp only [packLine, List.ofFn_succ, packRow, List.foldr_cons] at ih ⊢
    rw [ih (fun i => f i.succ)]
    ring

theorem packLine_listSum {A : Type*} {n : ℕ} (base : ℤ) (xs : List A) (f : A → Fin n → ℤ) :
    packLine base (fun i => (xs.map (fun x => f x i)).sum) =
      (xs.map fun x => packLine base (f x)).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    simpa using packLine_mul base 0 (fun _ : Fin n => 0)
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [packLine_add, ih]

/-- Store each vector's encoding once for use in every matrix row. -/
def packDenseSquares (base : ℤ) (n : ℕ) (groups : List (ℤ × List (Array ℤ))) :
    List (ℤ × List (Array ℤ × ℤ)) :=
  groups.map fun (q, vs) => (q, vs.map fun v => (v, packLine base (fun j : Fin n => v[j.val
    ]?.getD 0)))

/-- Use the packed dense vectors to evaluate the encoded numerator of one matrix row. -/
def packedSquareRow (groups : List (ℤ × List (Array ℤ × ℤ))) (i : ℕ) : ℤ :=
  (groups.map fun (q, vs) => (vs.map fun (v, packed) => q * (v[i]?.getD 0) * packed).sum).sum

theorem packedSquareRow_eq (base : ℤ) (n : ℕ) (groups : List (ℤ × List (Array ℤ))) (i : ℕ) :
    packedSquareRow (packDenseSquares base n groups) i =
      packLine base (fun j : Fin n => replayDenseNumerator groups i j.val) := by
  unfold replayDenseNumerator
  rw [packLine_listSum]
  simp only [packedSquareRow, packDenseSquares, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro sq _
  obtain ⟨q, vs⟩ := sq
  rw [packLine_listSum]
  congr 1
  apply List.map_congr_left
  intro v _
  exact (packLine_mul base (q * v[i]?.getD 0) (fun j : Fin n => v[j.val]?.getD 0)).symm

theorem packedSquareRow_sound (base lower : ℤ) (hb : 0 < base) (n : ℕ)
    (groups : List (ℤ × List (Array ℤ))) (i : ℕ) (proposed : List ℤ)
    (hlen : proposed.length = n) (hproposed : ∀ d ∈ proposed, lower ≤ d ∧ d < lower + base)
    (hexact : ∀ j : Fin n, lower ≤ replayDenseNumerator groups i j.val ∧
      replayDenseNumerator groups i j.val < lower + base)
    (hcheck : packRow base proposed = packedSquareRow (packDenseSquares base n groups) i) :
    proposed = List.ofFn (fun j : Fin n => replayDenseNumerator groups i j.val) := by
  rw [packedSquareRow_eq, packLine] at hcheck
  apply packRow_injective_interval base lower hb _ _ (by simpa using hlen) hproposed _ hcheck
  intro d hd
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
  exact hexact j

private theorem natAbs_listSum (xs : List ℤ) : xs.sum.natAbs ≤ (xs.map Int.natAbs).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem sum_map_le_of_mem {A : Type*} (xs : List A) (f g : A → ℕ)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem
      _ hx))

private theorem bound_at_index (v : Array ℤ) (i bound : ℕ)
    (h : ∀ d ∈ v.toList, d.natAbs ≤ bound) : (v[i]?.getD 0).natAbs ≤ bound := by
  cases he : v[i]? with
  | none => simp
  | some x =>
    obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp he
    rw [Option.getD_some]
    exact h _ (by simp)

/-- A common bound on the absolute values of all entries of a block matrix. -/
def denseSquareBound (groups : List (ℤ × List (Array ℤ))) (coordinateBound : ℕ) : ℕ :=
  (groups.map fun (q, vs) => vs.length * (q.natAbs * coordinateBound * coordinateBound)).sum

theorem denseSquareBound_sound (groups : List (ℤ × List (Array ℤ))) (M i j : ℕ)
    (hM : ∀ g ∈ groups, ∀ v ∈ g.2, ∀ d ∈ v.toList, d.natAbs ≤ M) :
    (replayDenseNumerator groups i j).natAbs ≤ denseSquareBound groups M := by
  unfold replayDenseNumerator denseSquareBound
  apply (natAbs_listSum _).trans
  rw [List.map_map]
  apply sum_map_le_of_mem
  intro g hg
  obtain ⟨q, vs⟩ := g
  simp only [Function.comp_apply]
  apply (natAbs_listSum _).trans
  rw [List.map_map, ← List.sum_replicate_nat, ← List.map_const]
  apply sum_map_le_of_mem
  intro v hv
  simp only [Function.comp_apply, Int.natAbs_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (bound_at_index v i M (hM _ hg v hv)))
    (bound_at_index v j M (hM _ hg v hv))

theorem packedSquareRow_sound_bounded (n : ℕ) (groups : List (ℤ × List (Array ℤ)))
    (M i : ℕ) (proposed : List ℤ) (hlen : proposed.length = n)
    (hM : ∀ g ∈ groups, ∀ v ∈ g.2, ∀ d ∈ v.toList, d.natAbs ≤ M)
    (hproposed : ∀ d ∈ proposed, d.natAbs ≤ denseSquareBound groups M)
    (hcheck : packRow (2 * (denseSquareBound groups M : ℤ) + 1) proposed =
      packedSquareRow (packDenseSquares (2 * (denseSquareBound groups M : ℤ) + 1) n groups) i) :
    proposed = List.ofFn (fun j : Fin n => replayDenseNumerator groups i j.val) := by
  let bound : ℤ := denseSquareBound groups M
  have hb : 0 ≤ bound := Int.natCast_nonneg _
  have hi (x : ℤ) (hx : x.natAbs ≤ denseSquareBound groups M) :
      -bound ≤ x ∧ x < -bound + (2 * bound + 1) := by
    have hu : x ≤ (x.natAbs : ℤ) := Int.le_natAbs
    have hl : -x ≤ (x.natAbs : ℤ) := by simpa using (Int.le_natAbs (a := -x))
    have hcast : (x.natAbs : ℤ) ≤ bound := Int.ofNat_le.mpr hx
    omega
  exact packedSquareRow_sound _ (-bound) (by omega) n groups i proposed hlen
    (fun x hx => hi x (hproposed x hx))
    (fun j => hi _ (denseSquareBound_sound groups M i j.val hM)) hcheck

theorem packLine_basis (base : ℤ) (n k : ℕ) (x : ℤ) :
    packLine base (fun i : Fin n => if k = i.val then x else 0) =
      if k < n then x * base^k else 0 := by
  induction n generalizing k with
  | zero => simp [packLine, packRow]
  | succ n ih =>
    have hf (f : Fin (n + 1) → ℤ) : packLine base f = f 0 + base * packLine base (fun i => f
      i.succ) := by
      simp [packLine, List.ofFn_succ, packRow]
    rw [hf]
    cases k with
    | zero =>
      have hz : packLine base (fun _ : Fin n => (0 : ℤ)) = 0 := by
        simpa using packLine_mul base 0 (fun _ : Fin n => 0)
      simp [Fin.val_succ, hz]
    | succ k =>
      simp only [Fin.val_zero, Nat.succ_ne_zero, ↓reduceIte, Fin.val_succ, Nat.succ.injEq,
        zero_add, ih, Nat.succ_lt_succ_iff]
      by_cases hk : k < n <;> simp [hk, pow_succ]
      ring

/-- Encode a sparse integer vector, skipping coordinates outside the matrix. -/
def packSparseVector (base : ℤ) (n : ℕ) (v : Array (ℕ × ℤ)) : ℤ :=
  (v.toList.map fun (i, x) => if i < n then x * base^i else 0).sum

theorem packSparseVector_eq (base : ℤ) (n : ℕ) (v : Array (ℕ × ℤ)) :
    packSparseVector base n v = packLine base (fun j : Fin n => sparseCoefficient j.val
      v.toList) := by
  unfold packSparseVector sparseCoefficient
  rw [packLine_listSum]
  congr 1
  apply List.map_congr_left
  rintro ⟨i, x⟩ _
  exact (packLine_basis base n i x).symm

/-- Store the scaled weights and encodings of all sparse vectors in this block. -/
def packSparseSquares (block : CertificateBlock) (base : ℤ) (n den : ℕ) :
    List (ℤ × List (Array (ℕ × ℤ) × ℤ)) :=
  block.squares.toList.map fun sq =>
    (scaledWeight den sq, sq.vectors.toList.map fun v => (v, packSparseVector base n v))

/-- Use the nonzero entries of the sparse vectors to evaluate one encoded matrix row. -/
def packedSparseRow (groups : List (ℤ × List (Array (ℕ × ℤ) × ℤ))) (i : ℕ) : ℤ :=
  (groups.map fun (q, vs) => (vs.map fun (v, packed) =>
    let coefficient := sparseCoefficient i v.toList
    if coefficient = 0 then 0 else q * coefficient * packed).sum).sum

theorem packedSparseRow_eq (block : CertificateBlock) (base : ℤ) (n den i : ℕ) :
    packedSparseRow (packSparseSquares block base n den) i =
      packLine base (fun j : Fin n => replaySquareNumerator block den i j.val) := by
  unfold replaySquareNumerator
  rw [packLine_listSum]
  simp only [packedSparseRow, packSparseSquares, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro sq _
  rw [packLine_listSum]
  congr 1
  apply List.map_congr_left
  intro v _
  have he := (packLine_mul base (scaledWeight den sq * sparseCoefficient i v.toList)
    (fun j : Fin n => sparseCoefficient j.val v.toList)).symm
  rw [← packSparseVector_eq] at he
  by_cases h : sparseCoefficient i v.toList = 0 <;> simpa [h] using he

/-- A bound independent of the coordinate, using the sum of magnitudes in
each supplied sparse vector. -/
def sparseVectorBound (v : Array (ℕ × ℤ)) : ℕ :=
  (v.toList.map fun p => p.2.natAbs).sum

private theorem sparseVectorBound_sound (v : Array (ℕ × ℤ)) (i : ℕ) :
    (sparseCoefficient i v.toList : ℤ).natAbs ≤ sparseVectorBound v := by
  unfold sparseCoefficient sparseVectorBound
  apply (natAbs_listSum _).trans
  rw [List.map_map]
  apply sum_map_le_of_mem
  intro x _
  dsimp
  split <;> simp

/-- A uniform bound on the magnitude of any scaled matrix entry from the sparse squares. -/
def sparseSquareBound (block : CertificateBlock) (den : ℕ) : ℕ :=
  (block.squares.toList.map fun sq => (sq.vectors.toList.map fun v =>
    (scaledWeight den sq).natAbs * sparseVectorBound v * sparseVectorBound v).sum).sum

theorem sparseSquareBound_sound (block : CertificateBlock) (den i j : ℕ) :
    (replaySquareNumerator block den i j).natAbs ≤ sparseSquareBound block den := by
  unfold replaySquareNumerator sparseSquareBound
  apply (natAbs_listSum _).trans
  rw [List.map_map]
  apply sum_map_le_of_mem
  intro sq _
  dsimp
  apply (natAbs_listSum _).trans
  rw [List.map_map]
  apply sum_map_le_of_mem
  intro v _
  simp only [Function.comp_apply, Int.natAbs_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (sparseVectorBound_sound v i))
    (sparseVectorBound_sound v j)

/-- An encoding base whose signed digit interval contains all allowed matrix numerators. -/
def sparseSquareBase (block : CertificateBlock) (den : ℕ) : ℤ := 2 * (sparseSquareBound block
    den : ℤ) + 1

theorem packedSparseRow_sound (block : CertificateBlock) (n den i : ℕ) (proposed : List ℤ)
    (hlen : proposed.length = n) (hproposed : ∀ d ∈ proposed, d.natAbs ≤ sparseSquareBound block
      den)
    (hcheck : packRow (sparseSquareBase block den) proposed =
      packedSparseRow (packSparseSquares block (sparseSquareBase block den) n den) i) :
    proposed = List.ofFn (fun j : Fin n => replaySquareNumerator block den i j.val) := by
  let bound : ℤ := sparseSquareBound block den
  have hbase : sparseSquareBase block den = 2 * bound + 1 := rfl
  have hb : 0 ≤ bound := Int.natCast_nonneg _
  rw [packedSparseRow_eq, packLine] at hcheck
  have hi (x : ℤ) (hx : x.natAbs ≤ sparseSquareBound block den) :
      -bound ≤ x ∧ x < -bound + sparseSquareBase block den := by
    have hu : x ≤ (x.natAbs : ℤ) := Int.le_natAbs
    have hl : -x ≤ (x.natAbs : ℤ) := by simpa using (Int.le_natAbs (a := -x))
    have hcast : (x.natAbs : ℤ) ≤ bound := Int.ofNat_le.mpr hx
    rw [hbase]
    omega
  apply packRow_injective_interval _ (-bound) (by rw [hbase]; omega) _ _
    (by simpa using hlen) (fun x hx => hi x (hproposed x hx)) _ hcheck
  intro d hd
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
  exact hi _ (sparseSquareBound_sound block den i j.val)

/-- The encodings can be checked once and reused by all rows of the block. -/
def proposedPackedVectors (block : CertificateBlock) (den : ℕ) (encodings : List (List ℤ)) :
    List (ℤ × List (Array (ℕ × ℤ) × ℤ)) :=
  List.zipWith (fun sq codes => (scaledWeight den sq, sq.vectors.toList.zip codes))
    block.squares.toList encodings

theorem proposedPackedVectors_eq (block : CertificateBlock) (base : ℤ) (n den : ℕ)
    (encodings : List (List ℤ))
    (h : (block.squares.toList.map fun sq => sq.vectors.toList.map (packSparseVector base n)) =
      encodings) :
    proposedPackedVectors block den encodings = packSparseSquares block base n den := by
  subst encodings
  unfold proposedPackedVectors packSparseSquares
  generalize block.squares.toList = squares
  induction squares with
  | nil => rfl
  | cons sq squares ih =>
    simp only [List.map_cons, List.zipWith_cons_cons, ih]
    congr 2
    generalize sq.vectors.toList = vs
    induction vs with
    | nil => rfl
    | cons v vs ih => simp [ih]

/-- An exact row certificate supplies every rational coefficient after rescaling. -/
theorem replaySquareCoefficient_of_row (block : CertificateBlock) (n den i : ℕ)
    (row : List ℤ) (hrow : row = List.ofFn (fun j : Fin n =>
      replaySquareNumerator block den i j.val))
    (hden : ∀ sq ∈ block.squares.toList, sq.weight.den ∣ den)
    (hpos : 0 < den) (j : Fin n) :
    (row[j.val]?.getD 0 : ℚ) / den = replaySquareCoefficient block i j.val := by
  have hlt : j.val < (List.ofFn (fun k : Fin n =>
      replaySquareNumerator block den i k.val)).length := by simp
  rw [hrow, List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_ofFn,
    replaySquareNumerator_eq _ _ _ _ hden]
  exact mul_div_cancel_right₀ _ (by exact_mod_cast hpos.ne')

end EN.Certificate
