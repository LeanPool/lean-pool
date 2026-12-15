/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.NormalizedCompactness
public import Mathlib.Analysis.Analytic.Constructions

/-! Analytic Composition for the selected C153 scope. -/

@[expose] public section

noncomputable section

open Finset
open scoped Topology

namespace C153.AnalyticComposition
open C153.NormalizedCompactness

/-- The ordinary-complex evaluation of the exact finite Laurent coordinate
polynomial. Negative powers are only used away from the origin. -/
def finiteEvalComplex {q R : ℕ} (a : Coord q R → ℂ) (z u : ℂ) : ℂ :=
  ∑ s : Fin (q + 1),
    ∑ r : {r : ℤ // r ∈ Finset.Icc (-(((q - s.val) * R : ℕ) : ℤ)) (((q - s.val) * R : ℕ) : ℤ)},
      a ⟨s, r⟩ * z ^ r.val * u ^ s.val

/-- The complex evaluation agrees with the previously verified unit-valued
physical Laurent evaluation. -/
theorem finiteEvalComplex_units {q R : ℕ} (a : Coord q R → ℂ)
    (z : ℂˣ) (u : ℂ) : finiteEvalComplex a z u = finiteEval a z u := rfl

/-- At every nonzero Fourier point, this is exactly evaluation of the formal
Laurent polynomial already produced by normalized physical compactness. -/
theorem polyOfCoords_eval_finiteEvalComplex_units {q R : ℕ}
    (a : Coord q R → ℂ) (z : ℂˣ) (u : ℂ) :
    Polynomial.eval₂ (LaurentPolynomial.eval₂ (RingHom.id ℂ) z) u
      (polyOfCoords a) = finiteEvalComplex a z u := by
  rw [polyOfCoords_eval, finiteEvalComplex_units]

/-- The actual finite Laurent-coordinate expression composed with any local
analytic spectral branch is analytic wherever the Fourier variable is nonzero.
The theorem does not assert that the branch exists or is a physical root. -/
theorem analyticOnNhd_finiteEvalComplex_comp {q R : ℕ}
    (a : Coord q R → ℂ) {U : Set ℂ} {ell : ℂ → ℂ}
    (hU : ∀ z ∈ U, z ≠ 0) (hell : AnalyticOnNhd ℂ ell U) :
    AnalyticOnNhd ℂ (fun z => finiteEvalComplex a z (ell z)) U := by
  intro z hz
  have hsum : AnalyticAt ℂ
      (∑ s : Fin (q + 1), fun w : ℂ =>
        ∑ r : {r : ℤ // r ∈ Finset.Icc (-(((q - s.val) * R : ℕ) : ℤ)) (((q - s.val) * R : ℕ) : ℤ)},
          a ⟨s, r⟩ * w ^ r.val * (ell w) ^ s.val) z := by
    apply Finset.analyticAt_sum
    intro s hs
    have hinner : AnalyticAt ℂ
        (∑ r : {r : ℤ // r ∈ Finset.Icc (-(((q - s.val) * R : ℕ) : ℤ)) (((q - s.val) * R : ℕ) : ℤ)},
          fun w : ℂ => a ⟨s, r⟩ * w ^ r.val * (ell w) ^ s.val) z := by
      apply Finset.analyticAt_sum
      intro r hr
      have hzpow : AnalyticAt ℂ (fun w : ℂ => w ^ r.val) z :=
        ((analyticOnNhd_id : AnalyticOnNhd ℂ (fun w : ℂ => w) U) z hz).zpow (hU z hz)
      exact ((analyticAt_const.mul hzpow).mul ((hell z hz).pow s.val))
    have heq :
        (fun w : ℂ =>
          ∑ r : {r : ℤ // r ∈ Finset.Icc (-(((q - s.val) * R : ℕ) : ℤ))
              (((q - s.val) * R : ℕ) : ℤ)},
            a ⟨s, r⟩ * w ^ r.val * (ell w) ^ s.val) =
          (∑ r : {r : ℤ // r ∈ Finset.Icc (-(((q - s.val) * R : ℕ) : ℤ))
              (((q - s.val) * R : ℕ) : ℤ)},
            fun w : ℂ => a ⟨s, r⟩ * w ^ r.val * (ell w) ^ s.val) := by
      funext w
      simp
    rw [heq]
    exact hinner
  have heq :
      (fun w : ℂ => finiteEvalComplex a w (ell w)) =
        (∑ s : Fin (q + 1), fun w : ℂ =>
          ∑ r : {r : ℤ // r ∈ Finset.Icc (-(((q - s.val) * R : ℕ) : ℤ))
              (((q - s.val) * R : ℕ) : ℤ)},
            a ⟨s, r⟩ * w ^ r.val * (ell w) ^ s.val) := by
    funext w
    simp [finiteEvalComplex]
  rw [heq]
  exact hsum


end C153.AnalyticComposition
