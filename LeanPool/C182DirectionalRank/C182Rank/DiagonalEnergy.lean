/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Parseval spectral weights for the actual quadratic form, not postulated energies. -/

@[expose] public section

noncomputable section
namespace C182Rank
open scoped InnerProductSpace ComplexConjugate
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem spectral_energy_hasSum (b : HilbertBasis ι ℂ H) (B : H →L[ℂ] H)
    (hB : B.IsSymmetric) (x : ι → ℝ)
    (he : ∀ i, B (b i) = (x i : ℂ) • b i) (v : H) :
    HasSum (fun i => x i * ‖b.repr v i‖ ^ 2) (inner ℂ v (B v)).re := by
  have h := (b.hasSum_inner_mul_inner v (B v)).mapL Complex.reCLM
  convert! h using 1
  ext i
  have hbi : inner ℂ (b i) (B v) = inner ℂ (B (b i)) v := (hB (b i) v).symm
  rw [b.repr_apply_apply, hbi, he, inner_smul_left, ← inner_conj_symm v (b i)]
  simp only [Complex.conj_ofReal, Complex.reCLM_apply]
  rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]

theorem spectral_mass_hasSum (b : HilbertBasis ι ℂ H) (v : H) :
    HasSum (fun i => ‖b.repr v i‖ ^ 2) (‖v‖ ^ 2) := by
  have h := (b.hasSum_inner_mul_inner v v).mapL Complex.reCLM
  convert! h using 1
  · ext i
    rw [b.repr_apply_apply, ← inner_conj_symm v (b i)]
    change _ = (conj (inner ℂ (b i) v) * inner ℂ (b i) v).re
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  · simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

end C182Rank
