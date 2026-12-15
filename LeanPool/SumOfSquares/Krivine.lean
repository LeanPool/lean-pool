/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Krivine's matrix

For a matrix `M` indexed by `ι ⊕ κ` and `c ≥ 0`, Krivine's matrix (`Matrix.krivine c M`) has the
entries `sinh(c Mₐ_b)` within the blocks `ι × ι` and `κ × κ` and `sin(c Mₐ_b)` between them.

* **Krivine's matrix is positive semidefinite** (`Matrix.PosSemidef.krivine`) when `M` is: with
  `ε = (1_ι, -1_κ)` and `P = εεᵀ ⊙ M ⊙ M`, it is `∑ₖ c^{2k+1}/(2k+1)! P^{∘k} ⊙ M` by the series
  of `sinh` and `sin`, a convergent sum of positive semidefinite matrices by the Schur product
  theorem (`Matrix.PosSemidef.hadamard`), and the positive semidefinite cone is closed.

For `c = log(1 + √2)`, `sinh c = 1`, so a correlation matrix `M` gives a correlation matrix; this is
Krivine's step in the proof of Grothendieck's inequality.
-/

@[expose] public section

namespace Matrix

variable {ι κ : Type*}

open scoped MatrixOrder

/-- The Hadamard product `P^{∘k} ⊙ M` of the `k`-th Hadamard power of `P` with `M` is positive
semidefinite when `P` and `M` are. -/
private lemma PosSemidef.hadamard_pow_mul {n : Type*} {P M : Matrix n n ℝ} (hP : P.PosSemidef)
    (hM : M.PosSemidef) (k : ℕ) : (of fun a b ↦ P a b ^ k * M a b).PosSemidef := by
  induction k with
  | zero => convert hM using 1; ext; simp
  | succ k ih => convert ih.hadamard hP using 1; ext; simp [pow_succ]; ring

/-- Krivine's matrix: `sinh(c Mₐ_b)` within the blocks `ι × ι` and `κ × κ`, `sin(c Mₐ_b)` between
them. -/
noncomputable def krivine (c : ℝ) (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  of fun a b ↦ if a.isLeft = b.isLeft then Real.sinh (c * M a b) else Real.sin (c * M a b)

/-- **Krivine's matrix is positive semidefinite** when `M` is and `c ≥ 0`. -/
theorem PosSemidef.krivine {M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : (Matrix.krivine c M).PosSemidef := by
  obtain ⟨ε, hε⟩ : ∃ ε : ι ⊕ κ → ℝ, ∀ a b, ε a * ε b = if a.isLeft = b.isLeft then 1 else -1 :=
    ⟨fun a ↦ if a.isLeft then 1 else -1, by rintro (a | a) (b | b) <;> simp⟩
  have hP : (of fun a b ↦ (if a.isLeft = b.isLeft then 1 else -1) * M a b ^ 2).PosSemidef := by
    convert (posSemidef_vecMulVec_self_star ε).hadamard (hM.hadamard hM) using 1
    ext a b
    simp [vecMulVec_apply, hε, sq]
  rw [← nonneg_iff_posSemidef]
  refine HasSum.nonneg (fun k ↦ ((hP.hadamard_pow_mul hM k).smul
    (by positivity : (0 : ℝ) ≤ c ^ (2 * k + 1) / (2 * k + 1).factorial)).nonneg) (?_ : HasSum _ _)
  refine Pi.hasSum.2 fun a ↦ Pi.hasSum.2 fun b ↦ ?_
  by_cases h : a.isLeft = b.isLeft
  · convert Real.hasSum_sinh (c * M a b) using 2 with k
    · simp [h]
      ring
    · simp [Matrix.krivine, h]
  · convert Real.hasSum_sin (c * M a b) using 2 with k
    · simp [h]
      ring
    · simp [Matrix.krivine, h]

end Matrix
