/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.FiniteSampleCH
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Tactic

/-! Physical Spectral Bound for the selected C153 scope. -/

@[expose] public section

noncomputable section
open Matrix Finset Polynomial

namespace C153.PhysicalSpectralBound
open C153.FiniteSampleCH

/-- The displacement-weighted rates from phase `b` to phase `a`, before diagonal subtraction. -/
def raw {q R : ℕ} (m : Model q R) (z : ℂ) (a b : Fin q) : ℂ :=
  ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), (m.rates a b r : ℂ) * z ^ r

theorem norm_raw_le {q R : ℕ} (m : Model q R) (z : ℂ) (hz : ‖z‖ = 1)
    (a b : Fin q) :
    ‖raw m z a b‖ ≤
      ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), m.rates a b r := by
  unfold raw
  calc
    ‖∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), (m.rates a b r : ℂ) * z ^ r‖ ≤
      ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
        ‖(m.rates a b r : ℂ) * z ^ r‖ := norm_sum_le _ _
    _ = ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), m.rates a b r := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [norm_mul, norm_zpow, hz, _root_.one_zpow, mul_one]
      simpa using (abs_of_nonneg (m.rates_nonneg a b r))

theorem exit_split {q R : ℕ} (m : Model q R) (b : Fin q) :
    m.exitRate b =
      (∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), m.rates b b r) +
      ∑ a ∈ (Finset.univ : Finset (Fin q)).erase b,
        ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), m.rates a b r := by
  unfold Model.exitRate
  rw [← Finset.sum_erase_add (Finset.univ : Finset (Fin q)) _ (Finset.mem_univ b)]
  ring

/-- The sum of rates from phase `b` to all other hidden phases. -/
def offRate {q R : ℕ} (m : Model q R) (b : Fin q) : ℝ :=
  ∑ a ∈ (Finset.univ : Finset (Fin q)).erase b,
    ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), m.rates a b r

theorem diagonal_re_le {q R : ℕ} (m : Model q R)
    (z : ℂ) (hz : ‖z‖ = 1) (b : Fin q) :
    (m.tilted z b b).re ≤ -(offRate m b) := by
  have hn := norm_raw_le m z hz b b
  have hr := Complex.re_le_norm (raw m z b b)
  have hdiag : m.tilted z b b = raw m z b b - (m.exitRate b : ℂ) := by
    simp [Model.tilted, raw]
  rw [hdiag, Complex.sub_re, Complex.ofReal_re]
  rw [exit_split]
  dsimp [offRate]
  linarith

theorem offdiag_norm_le {q R : ℕ} (m : Model q R)
    (z : ℂ) (hz : ‖z‖ = 1) (a b : Fin q) (hab : a ≠ b) :
    ‖m.tilted z a b‖ ≤
      ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), m.rates a b r := by
  have h : m.tilted z a b = raw m z a b := by
    simp [Model.tilted, raw, hab]
  rw [h]
  exact norm_raw_le m z hz a b

/-- For unit-circle Fourier parameter, the actual finite marked generator has
no characteristic root in the open right half-plane, independent of rates. -/
theorem shifted_generator_det_ne_zero {q R : ℕ} (m : Model q R)
    (z w : ℂ) (hz : ‖z‖ = 1) (hw : 0 < w.re) :
    (Matrix.scalar (Fin q) w - m.tilted z).det ≠ 0 := by
  apply det_ne_zero_of_sum_col_lt_diag
  intro b
  have hoff :
      (∑ a ∈ (Finset.univ : Finset (Fin q)).erase b,
        ‖(Matrix.scalar (Fin q) w - m.tilted z) a b‖) ≤ offRate m b := by
    dsimp [offRate]
    apply Finset.sum_le_sum
    intro a ha
    have hab : a ≠ b := Finset.ne_of_mem_erase ha
    simpa [Matrix.scalar, Matrix.sub_apply, hab] using
      (offdiag_norm_le m z hz a b hab)
  have hdiag : w.re + offRate m b ≤
      ‖(Matrix.scalar (Fin q) w - m.tilted z) b b‖ := by
    have hreal := diagonal_re_le m z hz b
    have hn := Complex.re_le_norm (w - m.tilted z b b)
    rw [Complex.sub_re] at hn
    simpa [Matrix.scalar, Matrix.sub_apply] using
      (show w.re + offRate m b ≤ ‖w - m.tilted z b b‖ by linarith)
  exact lt_of_le_of_lt hoff (lt_of_lt_of_le (by linarith [hw]) hdiag)

/-- Every root of the actual generator characteristic polynomial is in the
closed left half-plane, with no common bound on the physical rates. -/
theorem generator_charpoly_root_re_nonpos {q R : ℕ} (m : Model q R)
    (z w : ℂ) (hz : ‖z‖ = 1)
    (hroot : (m.tilted z).charpoly.IsRoot w) : w.re ≤ 0 := by
  by_contra h
  have hw : 0 < w.re := lt_of_not_ge h
  have hdet := shifted_generator_det_ne_zero m z w hz hw
  rw [← Matrix.eval_charpoly] at hdet
  exact hdet hroot

/-- Once the physical semigroup spectrum is shown to lie in the unit disk,
the precise binomial coefficient estimate follows with no separate determinant
or minor hypothesis. The remaining premise is only the semigroup root bound. -/
theorem binomial_coeff_of_semigroup_roots {q R : ℕ} (m : Model q R)
    (z : ℂ)
    (hroot : ∀ w ∈ (NormedSpace.exp (m.tilted z)).charpoly.roots, ‖w‖ ≤ 1)
    (n : ℕ) :
    ‖(NormedSpace.exp (m.tilted z)).charpoly.coeff n‖ ≤
      (q.choose n : ℝ) := by
  let M := NormedSpace.exp (m.tilted z)
  have h := coeff_le_of_roots_le (f := RingHom.id ℂ) n M.charpoly_monic
    (by simpa using (IsAlgClosed.splits M.charpoly)) (by simpa using hroot)
  simpa [M] using h

end C153.PhysicalSpectralBound
