/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteRingFermionSupport.C174Fourier

/-!
# Fourier mixing of matrix jump families

The proof uses the cyclic Fourier transform on the actual finite matrices.
It identifies the Schrödinger and Heisenberg dissipators for each translated
loss row and for the corresponding conjugated gain row.
-/

open scoped BigOperators Matrix

@[expose] public section

noncomputable section

namespace C174Fourier

variable {N r : ℕ} [NeZero N]
variable {d : Type*} [Fintype d]

local notation "Op" => Matrix d d ℂ

omit [NeZero N] in
private theorem sandwich_sums (u v : Fin N → ℂ) (A B : Fin N → Op) (X : Op) :
    (∑ m, u m • A m) * X * (∑ n, v n • B n) =
      ∑ m, ∑ n, (u m * v n) • (A m * X * B n) := by
  rw [Matrix.sum_mul, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

omit [NeZero N] in
private theorem sandwich_sum_mix (u v : Fin N → Fin N → ℂ)
    (h : ∀ m n, ∑ x, u x m * v x n = if m = n then 1 else 0)
    (A B : Fin N → Op) (X : Op) :
    (∑ x, (∑ m, u x m • A m) * X * (∑ n, v x n • B n)) =
      ∑ m, A m * X * B m := by
  simp only [sandwich_sums]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, h, ite_smul, one_smul, zero_smul]
  simp

omit [Fintype d] in
theorem siteAnn_conjTranspose (a : Fin N → Op) (x : Fin N) :
    (siteAnn a x)ᴴ = ∑ m, star (kernel x m) • (a m)ᴴ := by
  simp only [siteAnn, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]

private theorem kernel_conj_orthogonal (m n : Fin N) :
    ∑ x : Fin N, star (kernel x m) * kernel x n = if m = n then 1 else 0 := by
  simpa only [mul_comm, eq_comm] using (kernel_orthogonal n m)

theorem sum_siteAnn_sandwich (a : Fin N → Op) (X : Op) :
    ∑ x, siteAnn a x * X * (siteAnn a x)ᴴ = ∑ m, a m * X * (a m)ᴴ := by
  simp only [siteAnn_conjTranspose]
  simp only [siteAnn]
  exact sandwich_sum_mix kernel (fun x m => star (kernel x m)) kernel_orthogonal a
    (fun m => (a m)ᴴ) X

theorem sum_siteAnn_adjoint_sandwich (a : Fin N → Op) (X : Op) :
    ∑ x, (siteAnn a x)ᴴ * X * siteAnn a x = ∑ m, (a m)ᴴ * X * a m := by
  simp only [siteAnn_conjTranspose]
  simp only [siteAnn]
  exact sandwich_sum_mix (fun x m => star (kernel x m)) kernel kernel_conj_orthogonal
    (fun m => (a m)ᴴ) a X

omit [NeZero N] in
private theorem anticommutator_sums (u v : Fin N → ℂ) (A B : Fin N → Op) :
    (∑ m, u m • A m) * (∑ n, v n • B n) +
      (∑ n, v n • B n) * (∑ m, u m • A m) =
        ∑ m, ∑ n, (u m * v n) • (A m * B n + B n * A m) := by
  classical
  have hAB := sandwich_sums u v A B (1 : Op)
  have hBA := sandwich_sums v u B A (1 : Op)
  simp only [mul_one] at hAB hBA
  rw [hAB, hBA, Finset.sum_comm (f := fun n m => (v n * u m) • (B n * A m))]
  simp only [← Finset.sum_add_distrib, mul_comm (v _) (u _), ← smul_add]

/-- The modal annihilator anticommutator is transported to the site basis. -/
theorem siteAnn_anticommute (a : Fin N → Op)
    (ha : ∀ m n, a m * a n + a n * a m = 0) (x y : Fin N) :
    siteAnn a x * siteAnn a y + siteAnn a y * siteAnn a x = 0 := by
  simp [siteAnn, anticommutator_sums, ha]

/-- The mixed modal CAR gives the mixed site CAR with the Kronecker delta. -/
theorem siteAnn_mixed_anticommute [DecidableEq d] (a : Fin N → Op)
    (ha : ∀ m n, a m * (a n)ᴴ + (a n)ᴴ * a m = if m = n then 1 else 0)
    (x y : Fin N) :
    siteAnn a x * (siteAnn a y)ᴴ + (siteAnn a y)ᴴ * siteAnn a x =
      if x = y then 1 else 0 := by
  simp only [siteAnn_conjTranspose]
  simp only [siteAnn, anticommutator_sums, ha, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.sum_smul]
  have h : ∑ m, kernel x m * star (kernel y m) = if x = y then 1 else 0 := by
    simpa only [kernel_comm x, kernel_comm y] using kernel_orthogonal x y
  rw [h]
  simp only [ite_smul, one_smul, zero_smul]

/-- The Schrödinger-picture dissipator of an individual matrix jump. -/
def schD (V X : Op) : Op := V * X * Vᴴ -
  (2 : ℝ)⁻¹ • ((Vᴴ * V) * X + X * (Vᴴ * V))

/-- The Heisenberg-picture dissipator of an individual matrix jump. -/
def heisD (V X : Op) : Op := Vᴴ * X * V -
  (2 : ℝ)⁻¹ • ((Vᴴ * V) * X + X * (Vᴴ * V))

theorem sum_schD_siteAnn (v : Fin N → Op) (X : Op) :
    ∑ j, schD (siteAnn v j) X = ∑ m, schD (v m) X := by
  classical
  have hGram := sum_siteAnn_adjoint_sandwich v (1 : Op)
  simp only [mul_one] at hGram
  simp only [schD, Finset.sum_sub_distrib, ← Finset.smul_sum,
    Finset.sum_add_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum,
    sum_siteAnn_sandwich, hGram]

theorem sum_heisD_siteAnn (v : Fin N → Op) (X : Op) :
    ∑ j, heisD (siteAnn v j) X = ∑ m, heisD (v m) X := by
  classical
  have hGram := sum_siteAnn_adjoint_sandwich v (1 : Op)
  simp only [mul_one] at hGram
  simp only [heisD, Finset.sum_sub_distrib, ← Finset.smul_sum,
    Finset.sum_add_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum,
    sum_siteAnn_adjoint_sandwich, hGram]

theorem sum_schD_siteAnn_adjoint (v : Fin N → Op) (X : Op) :
    ∑ j, schD (siteAnn v j)ᴴ X = ∑ m, schD (v m)ᴴ X := by
  classical
  have hGram := sum_siteAnn_sandwich v (1 : Op)
  simp only [mul_one] at hGram
  simp only [schD, Matrix.conjTranspose_conjTranspose, Finset.sum_sub_distrib,
    ← Finset.smul_sum, Finset.sum_add_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum,
    sum_siteAnn_adjoint_sandwich, hGram]

theorem sum_heisD_siteAnn_adjoint (v : Fin N → Op) (X : Op) :
    ∑ j, heisD (siteAnn v j)ᴴ X = ∑ m, heisD (v m)ᴴ X := by
  classical
  have hGram := sum_siteAnn_sandwich v (1 : Op)
  simp only [mul_one] at hGram
  simp only [heisD, Matrix.conjTranspose_conjTranspose, Finset.sum_sub_distrib,
    ← Finset.smul_sum, Finset.sum_add_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum,
    sum_siteAnn_sandwich, hGram]

omit [Fintype d] in
private theorem matrix_real_smul_eq (r : ℝ) (A : Op) :
    r • A = (r : ℂ) • A := by
  apply Matrix.ext
  intro i j
  exact RCLike.real_smul_eq_coe_smul (K := ℂ) r (A i j)

theorem schD_smul (c : ℂ) (V X : Op) : schD (c • V) X = ‖c‖ ^ 2 • schD V X := by
  have hc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_pow, starRingEnd_apply] using Complex.mul_conj' c
  simp only [schD, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mul_comm (star c) c, ← smul_add, hc]
  simp only [← matrix_real_smul_eq]
  rw [smul_comm (2 : ℝ)⁻¹ (‖c‖ ^ 2), smul_sub]

theorem heisD_smul (c : ℂ) (V X : Op) : heisD (c • V) X = ‖c‖ ^ 2 • heisD V X := by
  have hc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_pow, starRingEnd_apply] using Complex.mul_conj' c
  simp only [heisD, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← smul_add, hc]
  simp only [← matrix_real_smul_eq]
  rw [smul_comm (2 : ℝ)⁻¹ (‖c‖ ^ 2), smul_sub]

/-- The length-`r` linear filter evaluated at a physical node. -/
def amplitude (w : Fin r → ℂ) (m : Fin N) : ℂ := ∑ s, w s * node m ^ s.val

omit [Fintype d] in
theorem lossRow_eq_siteAnn (a : Fin N → Op) (w : Fin r → ℂ) (j : Fin N) :
    (∑ s, w s • siteAnn a (siteAt j s)) =
      siteAnn (fun m => amplitude w m • a m) j := by
  simp only [siteAnn, Finset.smul_sum, smul_smul, kernel, posPhase_siteAt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [amplitude, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  ring

omit [Fintype d] in
theorem gainRow_eq_siteAnn (a : Fin N → Op) (w : Fin r → ℂ) (j : Fin N) :
    (∑ s, star (w s) • (siteAnn a (siteAt j s))ᴴ) =
      (siteAnn (fun m => amplitude w m • a m) j)ᴴ := by
  rw [← lossRow_eq_siteAnn]
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]

/-- The translated loss row gives the sum of the modal loss dissipators. -/
theorem sum_schD_lossRow (a : Fin N → Op) (w : Fin r → ℂ) (X : Op) :
    (∑ j, schD (∑ s, w s • siteAnn a (siteAt j s)) X) =
      ∑ m, ‖amplitude w m‖ ^ 2 • schD (a m) X := by
  simp only [lossRow_eq_siteAnn, sum_schD_siteAnn, schD_smul]

/-- Conjugating the filter coefficients preserves the given positive-node gain rates. -/
theorem sum_schD_gainRow (a : Fin N → Op) (w : Fin r → ℂ) (X : Op) :
    (∑ j, schD (∑ s, star (w s) • (siteAnn a (siteAt j s))ᴴ) X) =
      ∑ m, ‖amplitude w m‖ ^ 2 • schD (a m)ᴴ X := by
  simp only [gainRow_eq_siteAnn, sum_schD_siteAnn_adjoint, Matrix.conjTranspose_smul,
    schD_smul, norm_star]

theorem sum_heisD_lossRow (a : Fin N → Op) (w : Fin r → ℂ) (X : Op) :
    (∑ j, heisD (∑ s, w s • siteAnn a (siteAt j s)) X) =
      ∑ m, ‖amplitude w m‖ ^ 2 • heisD (a m) X := by
  simp only [lossRow_eq_siteAnn, sum_heisD_siteAnn, heisD_smul]

theorem sum_heisD_gainRow (a : Fin N → Op) (w : Fin r → ℂ) (X : Op) :
    (∑ j, heisD (∑ s, star (w s) • (siteAnn a (siteAt j s))ᴴ) X) =
      ∑ m, ‖amplitude w m‖ ^ 2 • heisD (a m)ᴴ X := by
  simp only [gainRow_eq_siteAnn, sum_heisD_siteAnn_adjoint, Matrix.conjTranspose_smul,
    heisD_smul, norm_star]

end C174Fourier

end

end
