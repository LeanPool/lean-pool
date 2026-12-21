/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Fredholm.Core.Defs
import Mathlib.Analysis.Complex.Exponential

/-!
# Diagonal conjugation of the Fredholm series

For each tuple, the product of the row factors cancels the product of the
column factors in the sampled principal minor. The admissibility certificate
and the Fredholm series therefore transfer for arbitrary unit-valued weights,
including the polynomial weight in equation (4.6) of the Acta edition of MQR
and the exponential weight of `landscape.tex`, line 705.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace KPZDirectedLandscape.Fredholm

section Conjugation

variable {X 𝕜 : Type*} [RCLike 𝕜]

/-- Pointwise diagonal conjugation by a nowhere-zero multiplier. -/
@[expose] def conjugate (d : X → 𝕜ˣ) (K : X → X → 𝕜) (x y : X) : 𝕜 :=
  (d x : 𝕜) * K x y * ((d y)⁻¹ : 𝕜)

theorem minor_conjugate (d : X → 𝕜ˣ) (K : X → X → 𝕜) {k : ℕ}
    (z : Fin k → X) : minor (conjugate d K) z = minor K z := by
  let a : Fin k → 𝕜 := fun i => d (z i)
  let b : Fin k → 𝕜 := fun i => ((d (z i))⁻¹ : 𝕜)
  let M : Matrix (Fin k) (Fin k) 𝕜 := Matrix.of fun i j => K (z i) (z j)
  have hmatrix :
      Matrix.of (fun i j => conjugate d K (z i) (z j)) =
        Matrix.diagonal a * M * Matrix.diagonal b := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rfl
  have hprod : (∏ i, a i) * (∏ i, b i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    have hunit (i : Fin k) : a i * b i = 1 := by
      exact Units.mul_inv' (d (z i))
    simp only [hunit, Finset.prod_const_one]
  calc
    minor (conjugate d K) z = (Matrix.diagonal a * M * Matrix.diagonal b).det :=
      congrArg Matrix.det hmatrix
    _ = ((∏ i, a i) * (∏ i, b i)) * M.det := by
      simp only [Matrix.det_mul, Matrix.det_diagonal, mul_right_comm]
    _ = minor K z := by rw [hprod, one_mul]; rfl

variable [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

theorem isAdmissible_conjugate_iff (d : X → 𝕜ˣ) (K : X → X → 𝕜) :
    IsAdmissible μ (conjugate d K) ↔ IsAdmissible μ K := by
  have hminor (k : ℕ) : minor (k := k) (conjugate d K) = minor K :=
    funext (minor_conjugate d K)
  constructor <;> intro h <;> constructor
  · intro k
    simpa only [hminor] using h.integrable_minor k
  · simpa only [hminor] using h.summable_abs_integrals
  · intro k
    simpa only [hminor] using h.integrable_minor k
  · simpa only [hminor] using h.summable_abs_integrals

theorem detOneSub_conjugate (d : X → 𝕜ˣ) (K : Kernel 𝕜 μ) :
    detOneSub (⟨conjugate d K.val, (isAdmissible_conjugate_iff d K.val).2 K.property⟩ :
      Kernel 𝕜 μ) = detOneSub K := by
  unfold detOneSub
  apply tsum_congr
  intro k
  simp only [term, minor_conjugate]

end Conjugation

section Applications

variable {m : ℕ} {μ : Measure (Fin m × ℝ)} [SigmaFinite μ]

-- Equation (4.6) of the Acta edition uses one-based labels. The exponent is `2 * (i.val + 1)`.
example (K : Kernel ℝ μ) :
    let weight := fun x : Fin m × ℝ => (1 + x.2 ^ 2) ^ (2 * (x.1.val + 1))
    let K' := fun x y => weight x * K.val x y * (weight y)⁻¹
    ∃ h : IsAdmissible μ K', detOneSub (⟨K', h⟩ : Kernel ℝ μ) = detOneSub K := by
  let weight := fun x : Fin m × ℝ => (1 + x.2 ^ 2) ^ (2 * (x.1.val + 1))
  have hweight (x : Fin m × ℝ) : weight x ≠ 0 := by
    exact (pow_pos (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg x.2)) _).ne'
  let d : Fin m × ℝ → ℝˣ := fun x => Units.mk0 (weight x) (hweight x)
  exact ⟨(isAdmissible_conjugate_iff d K.val).2 K.property, detOneSub_conjugate d K⟩

-- The exponential weight in `landscape.tex`, line 705, transfers admissibility.
example (α : Fin m → ℝ) (K : (Fin m × ℝ) → (Fin m × ℝ) → ℝ) :
    IsAdmissible μ (fun x y => Real.exp (α x.1 * x.2) * K x y *
      (Real.exp (α y.1 * y.2))⁻¹) ↔ IsAdmissible μ K := by
  let d : Fin m × ℝ → ℝˣ := fun x => Units.mk0 (Real.exp (α x.1 * x.2)) (Real.exp_ne_zero _)
  exact isAdmissible_conjugate_iff d K

end Applications

end KPZDirectedLandscape.Fredholm
