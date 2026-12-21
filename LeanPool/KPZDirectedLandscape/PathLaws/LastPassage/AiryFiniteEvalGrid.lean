/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryLinePathLimitAssembly
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetBrownianJointReadout

/-! # Airy finite eval grid -/

@[expose] public section

namespace PathLaws.DL

/-- A finite family of row-time pairs fits in an initial rank block and a strictly
ordered clock grid, as used in DOV T:airy-line and Corwin–Hammond Proposition 3.12 (H2). -/
theorem exists_ordered_grid_for_lineFiniteEval (A : Finset (ℕ × ℝ)) :
    ∃ (k r : ℕ) (y : Fin k → ℝ) (i : A → Fin k) (j : A → Fin r),
      StrictMono y ∧
      (∀ a : A, y (i a) = a.val.2 ∧ (j a).val = a.val.1) := by
  classical
  -- Enumerate the distinct clocks in increasing order, including the empty case.
  let C : Finset ℝ := A.image Prod.snd
  let e : Fin C.card ≃o C := C.orderIsoOfFin rfl
  -- One more than the maximum rank contains every rank in the family.
  let r : ℕ := (A.image Prod.fst).sup id + 1
  let i : A → Fin C.card := fun a =>
    e.symm ⟨a.val.2, Finset.mem_image.mpr ⟨a.val, a.property, rfl⟩⟩
  let j : A → Fin r := fun a =>
    ⟨a.val.1, by
      dsimp [r]
      apply Nat.lt_succ_of_le
      apply Finset.le_sup (f := id)
      exact Finset.mem_image.mpr ⟨a.val, a.property, rfl⟩⟩
  refine ⟨C.card, r, fun t => (e t : ℝ), i, j, e.strictMono, ?_⟩
  intro a
  constructor
  · change ((e (i a) : C) : ℝ) = a.val.2
    simp [i]
  · rfl

/-- Coordinate selection from the rectangular grid is continuous, as in the
finite-dimensional reindexing in DOV T:airy-line. -/
theorem continuous_lineFiniteEval_grid_projection {A : Finset (ℕ × ℝ)}
    {k r : ℕ} (i : A → Fin k) (j : A → Fin r) :
    Continuous (fun (v : Fin r → Fin k → ℝ) (a : A) => v (j a) (i a)) := by
  exact continuous_pi fun a => (continuous_apply (i a)).comp (continuous_apply (j a))

/-- The actual finite evaluations are selected from the valid melon-row grid,
by `sheetBrownianEnsemble_valid` (DOV T:airy-line). -/
theorem lineFiniteEval_sheetBrownianEnsemble_grid
    (A : Finset (ℕ × ℝ)) {k r : ℕ} (y : Fin k → ℝ)
    (i : A → Fin k) (j : A → Fin r)
    (h : ∀ a : A, y (i a) = a.val.2 ∧ (j a).val = a.val.1)
    (n : ℕ) (hn : r ≤ n + 1) (B : SheetBrownianEnvironment) :
    lineFiniteEval A (sheetBrownianEnsemble n B) =
      fun a => rescaledBrownianMelonRow ⟨n + 1, Nat.succ_pos n⟩
        (sheetBrownianMelon n B ⟨(j a).val, Nat.lt_of_lt_of_le (j a).isLt hn⟩) (y (i a)) := by
  funext a
  -- The selected time and rank agree with the original pair; proof fields are irrelevant.
  change sheetBrownianEnsemble n B a.val.1 a.val.2 = _
  rw [(h a).1, ← (h a).2]
  exact congrArg (fun f : C(ℝ, ℝ) => f a.val.2) (sheetBrownianEnsemble_valid n B
    ⟨(j a).val, Nat.lt_of_lt_of_le (j a).isLt hn⟩)

end PathLaws.DL
