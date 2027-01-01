/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayPackedSquare

/-! Pack the rows of a square matrix in a second base. For an outer product,
the packed matrix is the product of two differently spaced encodings of the
same vector. -/

@[expose] public section

namespace EN.Certificate

/-- Exact integer encoding of the weighted sum of the outer products. -/
def packSparseMatrix (block : CertificateBlock) (base : ℤ) (n den : ℕ) : ℤ :=
  (block.squares.toList.map fun sq => (sq.vectors.toList.map fun v =>
    scaledWeight den sq * packSparseVector (base ^ n) n v * packSparseVector base n v).sum).sum

theorem packSparseMatrix_eq (block : CertificateBlock) (base : ℤ) (n den : ℕ) :
    packSparseMatrix block base n den = packLine (base ^ n)
      (fun i : Fin n => packedSparseRow (packSparseSquares block base n den) i.val) := by
  unfold packSparseMatrix packedSparseRow
  rw [packLine_listSum]
  simp only [packSparseSquares, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro sq _
  rw [packLine_listSum]
  congr 1
  apply List.map_congr_left
  intro v _
  have h (i : Fin n) :
      (if sparseCoefficient i.val v.toList = 0 then 0
        else scaledWeight den sq * sparseCoefficient i.val v.toList * packSparseVector base n v) =
      (scaledWeight den sq * packSparseVector base n v) * sparseCoefficient i.val v.toList := by
    by_cases hz : sparseCoefficient i.val v.toList = 0
    · simp [hz]
    · rw [ite_eq_right hz]
      ring
  have hf : (fun i : Fin n =>
      if sparseCoefficient i.val v.toList = 0 then 0 else
        scaledWeight den sq * sparseCoefficient i.val v.toList * packSparseVector base n v) =
      (fun i => (scaledWeight den sq * packSparseVector base n v) *
        sparseCoefficient i.val v.toList) := funext h
  rw [hf, packLine_mul, ← packSparseVector_eq]
  ring

theorem packRow_twice_bound (bound : ℕ) (digits : List ℤ)
    (h : ∀ d ∈ digits, d.natAbs ≤ bound) :
    2 * (packRow (2 * (bound : ℤ) + 1) digits).natAbs < (2 * bound + 1)^digits.length := by
  induction digits with
  | nil => simp [packRow]
  | cons x xs ih =>
    let base : ℕ := 2 * bound + 1
    have hx := h x (List.mem_cons_self ..)
    have hi := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    have hn : 2 * (packRow (base : ℤ) xs).natAbs < base^xs.length := by
      simpa only [base, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hi
    have hr : (packRow (base : ℤ) (x :: xs)).natAbs ≤
        bound + base * (packRow (base : ℤ) xs).natAbs := by
      change (x + (base : ℤ) * packRow (base : ℤ) xs).natAbs ≤ _
      apply (Int.natAbs_add_le ..).trans
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.add_le_add_right hx _
    have hcast : (base : ℤ) = 2 * (bound : ℤ) + 1 := by simp [base]
    have he : 2 * (packRow (base : ℤ) (x :: xs)).natAbs < base^((x :: xs).length) := by
      rw [List.length_cons, pow_succ']
      have hmul (k : ℕ) : 2 * (bound + base * k) = (base - 1) + base * (2 * k) := by
        have hb : base - 1 = 2 * bound := by simp [base]
        rw [hb]
        ring
      have hle := Nat.mul_le_mul_left 2 hr
      rw [hmul] at hle
      have hn' : base * (2 * (packRow (base : ℤ) xs).natAbs + 1) ≤ base * base^xs.length :=
        Nat.mul_le_mul_left base hn
      rw [Nat.mul_add, Nat.mul_one] at hn'
      omega
    simpa only [hcast, base] using he

private theorem rowInInterval (M : ℕ) (z : ℤ) (h : 2 * z.natAbs < M) :
    -(M / 2 : ℤ) ≤ z ∧ z < -(M / 2 : ℤ) + (M : ℤ) := by
  have hcast : 2 * (z.natAbs : ℤ) < (M : ℤ) := by exact_mod_cast h
  have hpos : 0 ≤ (z.natAbs : ℤ) := by positivity
  have htop : z ≤ (z.natAbs : ℤ) := Int.le_natAbs
  have hbot : -z ≤ (z.natAbs : ℤ) := by simpa using (Int.le_natAbs (a := -z))
  omega

private theorem eq_of_map_eq_of_mem {A B : Type*} (f : A → B) (xs ys : List A)
    (h : xs.map f = ys.map f)
    (hinj : ∀ x ∈ xs, ∀ y ∈ ys, f x = f y → x = y) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      refine congrArg₂ List.cons (hinj x (List.mem_cons_self ..) y (List.mem_cons_self ..) h.1)
        (ih ys h.2 ?_)
      exact fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)

/-- Equality of the packed integers proves every entry in every proposed row. -/
theorem packedSparseMatrix_sound (block : CertificateBlock) (n den : ℕ)
    (rows : List (List ℤ)) (hlen : rows.length = n)
    (hrows : ∀ row ∈ rows, row.length = n ∧
      ∀ d ∈ row, d.natAbs ≤ sparseSquareBound block den)
    (hpack : packRow (sparseSquareBase block den ^ n)
      (rows.map (packRow (sparseSquareBase block den))) =
      packSparseMatrix block (sparseSquareBase block den) n den) :
    rows = List.ofFn (fun i : Fin n => List.ofFn fun j : Fin n =>
      replaySquareNumerator block den i.val j.val) := by
  let M := sparseSquareBound block den
  let base : ℤ := sparseSquareBase block den
  have hb : base = 2 * (M : ℤ) + 1 := rfl
  have hbPos : 0 < base := by rw [hb]; positivity
  let exactRows := List.ofFn (fun i : Fin n => List.ofFn fun j : Fin n =>
    replaySquareNumerator block den i.val j.val)
  have hn : exactRows.length = n := List.length_ofFn
  have hExact : ∀ row ∈ exactRows, row.length = n ∧ ∀ d ∈ row, d.natAbs ≤ M := by
    intro row hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    refine ⟨List.length_ofFn, ?_⟩
    intro d hd
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
    exact sparseSquareBound_sound block den i.val j.val
  let step : ℕ := (2 * M + 1)^n
  have hstep : (step : ℤ) = base ^ n := by simp [step, hb]
  have hdigit (row : List ℤ) (hr : row.length = n)
      (hrow : ∀ d ∈ row, d.natAbs ≤ M) :
      -((step : ℤ) / 2) ≤ packRow base row ∧ packRow base row < -((step : ℤ) / 2) + base^n := by
    rw [← hstep]
    apply rowInInterval
    simpa only [hb, step, hr] using packRow_twice_bound M row hrow
  have hexactPack : packSparseMatrix block base n den =
      packRow (base^n) (exactRows.map (packRow base)) := by
    rw [packSparseMatrix_eq]
    simp only [packedSparseRow_eq, packLine, exactRows, List.map_ofFn, Function.comp_def]
  rw [hexactPack] at hpack
  have henc : rows.map (packRow base) = exactRows.map (packRow base) := by
    apply packRow_injective_interval (base^n) (-((step : ℤ) / 2)) (pow_pos hbPos _) _ _
      (by simp [hlen, hn]) _ _ hpack
    · intro x hx
      obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hx
      exact hdigit row (hrows row hr).1 (hrows row hr).2
    · intro x hx
      obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hx
      exact hdigit row (hExact row hr).1 (hExact row hr).2
  apply eq_of_map_eq_of_mem (packRow base) rows exactRows henc
  intro a har b hbr ha
  have hi (x : ℤ) (hx : x.natAbs ≤ M) : -(M : ℤ) ≤ x ∧ x < -(M : ℤ) + base := by
    have ht : x ≤ (x.natAbs : ℤ) := Int.le_natAbs
    have ht' : -x ≤ (x.natAbs : ℤ) := by simpa using (Int.le_natAbs (a := -x))
    have hh : (x.natAbs : ℤ) ≤ M := Int.ofNat_le.mpr hx
    rw [hb]
    omega
  exact packRow_injective_interval base (-(M : ℤ)) hbPos a b
    ((hrows a har).1.trans (hExact b hbr).1.symm)
    (fun x hx => hi x ((hrows a har).2 x hx))
    (fun x hx => hi x ((hExact b hbr).2 x hx)) ha

end EN.Certificate
