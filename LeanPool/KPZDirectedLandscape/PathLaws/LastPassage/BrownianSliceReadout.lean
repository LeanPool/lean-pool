/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianSliceBlockLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianShortExitGeometry
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtrema

/-! # Brownian slice readout -/

@[expose] public section

open scoped BigOperators NNReal

namespace PathLaws.DL

private def shiftTuple {k : ℕ} (A U : ℝ) (h : A ≤ U)
    (t : jumpSimplex k ⟨(A, U), h⟩) :
    jumpSimplex k ⟨(0, U - A), sub_nonneg.mpr h⟩ :=
  ⟨fun i => t.val i - A, ⟨⟨fun i => sub_nonneg.mpr (t.property.1.1 i),
    fun i => sub_le_sub_right (t.property.1.2 i) A⟩,
    fun _ _ hij => sub_le_sub_right (t.property.2 hij) A⟩⟩

private def unshiftTuple {k : ℕ} (A U : ℝ) (h : A ≤ U)
    (t : jumpSimplex k ⟨(0, U - A), sub_nonneg.mpr h⟩) :
    jumpSimplex k ⟨(A, U), h⟩ :=
  ⟨fun i => A + t.val i, ⟨⟨fun i => by have := t.property.1.1 i; linarith,
    fun i => by have := t.property.1.2 i; linarith⟩,
    fun _ _ hij => add_le_add_right (t.property.2 hij) A⟩⟩

private theorem endpoints_shift {k : ℕ} (A U : ℝ) (h : A ≤ U)
    (t : jumpSimplex k ⟨(A, U), h⟩) (i : Fin (k + 2)) :
    A + PathLaws.Simplex.withEndpoints k 0 (U - A) (shiftTuple A U h t).val i =
      PathLaws.Simplex.withEndpoints k A U t.val i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [PathLaws.Simplex.withEndpoints, Fin.cons_zero, add_zero]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [PathLaws.Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_last]
      ring
    · simp only [PathLaws.Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc,
        shiftTuple, add_sub_cancel]

/-- Translation of weak jump tuples and cancellation of row constants preserve
last passage; see `runs/DL-PUBLIC-SLICE-447/spec.md`, and `pathLength`. -/
theorem lastPassage_translate_rows {k : ℕ} (f g : RowProfiles k) (A U : ℝ) (h : A ≤ U)
    (c : Fin (k + 1) → ℝ)
    (hg : ∀ i x, 0 ≤ x → g i x = f i (A + x) - c i) :
    lastPassage f ⟨(A, U), h⟩ =
      lastPassage g ⟨(0, U - A), sub_nonneg.mpr h⟩ := by
  -- Translate every weak tuple; all endpoints translate with it.
  have hlength (t : jumpSimplex k ⟨(A, U), h⟩) :
      pathLength g ⟨(0, U - A), sub_nonneg.mpr h⟩ (shiftTuple A U h t) =
        pathLength f ⟨(A, U), h⟩ t := by
    unfold pathLength
    apply Finset.sum_congr rfl
    intro i _
    have hnonneg (j : Fin (k + 2)) :
        0 ≤ PathLaws.Simplex.withEndpoints k 0 (U - A) (shiftTuple A U h t).val j := by
      refine Fin.cases ?_ (fun x => ?_) j
      · simp only [PathLaws.Simplex.withEndpoints, Fin.cons_zero, le_refl]
      · refine Fin.lastCases ?_ (fun x => ?_) x
        · simpa only [PathLaws.Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_last] using
            (sub_nonneg.mpr h)
        · simpa only [PathLaws.Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc] using
            ((shiftTuple A U h t).property.1.1 x)
    rw [hg _ _ (hnonneg i.succ), hg _ _ (hnonneg i.castSucc),
      endpoints_shift, endpoints_shift]
    ring
  -- The inverse shift gives equality of the two length ranges.
  have hrange : Set.range (pathLength f ⟨(A, U), h⟩) =
      Set.range (pathLength g ⟨(0, U - A), sub_nonneg.mpr h⟩) := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨shiftTuple A U h t, hlength t⟩
    · rintro ⟨t, rfl⟩
      refine ⟨unshiftTuple A U h t, ?_⟩
      have heq : shiftTuple A U h (unshiftTuple A U h t) = t := by
        apply Subtype.ext
        funext i
        simp only [shiftTuple, unshiftTuple, add_sub_cancel_left]
      rw [← hlength, heq]
  unfold lastPassage
  rw [hrange]

/-- The forward prefix readout uses the physical rows in traversal order.
See `runs/DL-PUBLIC-SLICE-447/spec.md`, `brownian_prefix_block_laws`,
`shortExitBulkProfiles_apply`, and `lastPassage_translate_rows`. -/
theorem lastPassage_prefix_readout (k : ℕ+) (B : ℤ → C(ℝ, ℝ))
    (ℓ extra : ℤ) (A U : ℝ) (h : A ≤ U) :
    lastPassage (fun i : Fin (k.val - 1 + 1) => B (ℓ - (i.val : ℤ)))
        ⟨(A, U), h⟩ =
      shortExitBulkValue k 0 ⟨U - A, sub_nonneg.mpr h⟩ zero_le
        (fun i : Fin (k.val + 1) => forwardIncrementHalfPath A
          (B ((@Fin.cons k.val (fun _ => ℤ) extra (fun i : Fin k.val => ℓ - (i.val : ℤ))) i))) := by
  -- The bulk discards the extra coordinate and reanchors each physical row.
  apply lastPassage_translate_rows _ _ A U h (fun i => B (ℓ - (i.val : ℤ)) A)
  intro i x hx
  rw [← NNReal.coe_mk x hx, shortExitBulkProfiles_apply]
  have hi : (⟨i.val + 1, by have := k.pos; omega⟩ : Fin (k.val + 1)) =
      (⟨i.val, by have := k.pos; omega⟩ : Fin k.val).succ := rfl
  rw [hi]
  simp only [Fin.cons_succ, forwardIncrementHalfPath_apply, NNReal.coe_mk]

/-- The reversed suffix readout uses increasing physical row labels after reflection.
See `runs/DL-PUBLIC-SLICE-447/spec.md`, `brownian_suffix_block_laws`,
`lastPassage_reverse`, and `shortExitBulkProfiles_apply`. -/
theorem lastPassage_suffix_readout (k : ℕ+) (B : ℤ → C(ℝ, ℝ))
    (j extra : ℤ) (C U : ℝ) (h : U ≤ C) :
    lastPassage (fun i : Fin (k.val - 1 + 1) =>
        B (j + ((k.val - 1 - i.val : ℕ) : ℤ))) ⟨(U, C), h⟩ =
      shortExitBulkValue k 0 ⟨C - U, sub_nonneg.mpr h⟩ zero_le
        (fun i : Fin (k.val + 1) => reversedIncrementHalfPath C
          (B ((@Fin.cons k.val (fun _ => ℤ) extra
            (fun i : Fin k.val => j + (i.val : ℤ))) i))) := by
  let f : RowProfiles (k.val - 1) := fun i =>
    B (j + ((k.val - 1 - i.val : ℕ) : ℤ))
  let g : RowProfiles (k.val - 1) := shortExitBulkProfiles k
    (fun i : Fin (k.val + 1) => reversedIncrementHalfPath C
      (B ((@Fin.cons k.val (fun _ => ℤ) extra
        (fun i : Fin k.val => j + (i.val : ℤ))) i)))
  -- Reflect the interval and reverse its row order.
  have hrev := lastPassage_reverse C f ⟨(U, C), h⟩
  have hinterval : reverseTimeInterval C ⟨(U, C), h⟩ =
      ⟨(0, C - U), sub_nonneg.mpr h⟩ := by
    apply Subtype.ext
    simp only [reverseTimeInterval, sub_self]
  rw [hinterval] at hrev
  -- The reflected rows differ from the reversed increments by row constants.
  have hg (i : Fin (k.val - 1 + 1)) (x : ℝ) (hx : 0 ≤ x) :
      g i x = R_z C f i x - (- B (j + (i.val : ℤ)) C) := by
    rw [← NNReal.coe_mk x hx]
    dsimp only [g]
    rw [shortExitBulkProfiles_apply]
    have hi : (⟨i.val + 1, by have := k.pos; omega⟩ : Fin (k.val + 1)) =
        (⟨i.val, by have := k.pos; omega⟩ : Fin k.val).succ := rfl
    rw [hi]
    simp only [Fin.cons_succ, reversedIncrementHalfPath_apply, NNReal.coe_mk, R_z_apply, f]
    have hv : k.val - 1 - i.rev.val = i.val := by
      simp only [Fin.val_rev]
      have := i.isLt
      omega
    rw [hv]
    ring
  have ht := lastPassage_translate_rows (R_z C f) g 0 (C - U) (sub_nonneg.mpr h)
    (fun i => - B (j + (i.val : ℤ)) C) (by simpa only [zero_add] using hg)
  change lastPassage f ⟨(U, C), h⟩ =
    lastPassage g ⟨(0, C - U), sub_nonneg.mpr h⟩
  simpa only [sub_zero] using hrev.symm.trans ht

end PathLaws.DL
end
