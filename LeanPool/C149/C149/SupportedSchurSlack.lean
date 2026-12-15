/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.SchurLeakage

/-! Range, slack positivity and saturation for positive block matrices. -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
namespace C149.SchurGraph
variable {m n : Type*} [Fintype m] [DecidableEq m]

/-- A positive block matrix annihilates every upper kernel direction. -/
theorem positive_block_range [Finite n] {F : Matrix m m ℂ} {T : Matrix m n ℂ}
    {D : Matrix n n ℂ} (hF : F.IsHermitian)
    (hB : (fromBlocks F T Tᴴ D).PosSemidef) : K hF * T = 0 := by
  let := Fintype.ofFinite n
  let P : Matrix (m ⊕ n) m ℂ := fromRows (K hF) 0
  have hzero : C (fromBlocks F T Tᴴ D) P = 0 := by
    rw [C, Matrix.mul_assoc]
    simp [P, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromBlocks_mul_fromRows, fromCols_mul_fromRows, F_mul_K]
  have hz := (C_eq_zero_iff_signal_eq_zero hB P).mp hzero
  change fromBlocks F T Tᴴ D * fromRows (K hF) 0 = 0 at hz
  rw [fromBlocks_mul_fromRows] at hz
  have hl : Tᴴ * K hF = 0 := by
    ext i j
    have he := congrArg (fun X : Matrix (m ⊕ n) m ℂ => X (Sum.inr i) j) hz
    simpa using he
  have he := congrArg Matrix.conjTranspose hl
  simpa only [conjTranspose_mul, K_hermitian, conjTranspose_conjTranspose,
    conjTranspose_zero] using he

/-- The supported Schur complement is positive, without invertibility of F. -/
theorem positive_block_schur_slack [Finite n] {F : Matrix m m ℂ} {T : Matrix m n ℂ}
    {D : Matrix n n ℂ} (hF : F.IsHermitian)
    (hB : (fromBlocks F T Tᴴ D).PosSemidef) :
    (D - Tᴴ * pinv hF * T).PosSemidef := by
  classical
  let := Fintype.ofFinite n
  have hT := positive_block_range hF hB
  let A := pinv hF * T
  have hFA : F * A = T := pinv_slope_recovers hF T hT
  let P : Matrix (m ⊕ n) n ℂ := fromRows (-A) 1
  have hp := hB.conjTranspose_mul_mul_same P
  have he : Pᴴ * fromBlocks F T Tᴴ D * P = D - Tᴴ * pinv hF * T := by
    rw [Matrix.mul_assoc]
    simp [P, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromBlocks_mul_fromRows, fromCols_mul_fromRows, hFA, A, Matrix.mul_assoc,
      sub_eq_add_neg, add_comm]
  rwa [he] at hp

/-- Zero PSD slack trace is exact supported Schur saturation. -/
theorem positive_block_saturation_iff_trace [Fintype n] {F : Matrix m m ℂ} {T : Matrix m n ℂ}
    {D : Matrix n n ℂ} (hF : F.IsHermitian)
    (hB : (fromBlocks F T Tᴴ D).PosSemidef) :
    D = Tᴴ * pinv hF * T ↔ trace D = trace (Tᴴ * pinv hF * T) := by
  have hs := positive_block_schur_slack hF hB
  rw [← sub_eq_zero, ← hs.trace_eq_zero_iff, trace_sub, sub_eq_zero]

end C149.SchurGraph
