/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.PhysicalRootConvergence
public import LeanPool.FixedTargetFourierLimits.PhysicalRootLimit
public import LeanPool.FixedTargetFourierLimits.NoisyMargin
public import LeanPool.FixedTargetFourierLimits.AnalyticComposition
public import Mathlib.Tactic

/-! Common Physical Zeros for the selected C153 scope. -/

@[expose] public section

noncomputable section
open Finset Polynomial Filter
open scoped LaurentPolynomial Topology

namespace C153.CommonPhysicalZeros
open C153.NormalizedCompactness C153.LaurentSupport C153.FiniteSampleCH

/-- The DRE1 root of unity of order `n+3`. -/
def rootZ (n : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi / ((n : ℝ) + 3) : ℝ) : ℂ) * Complex.I)

/-- The selected root of unity represented as a complex unit. -/
def rootUnit (n : ℕ) : ℂˣ := Units.mk0 (rootZ n) (Complex.exp_ne_zero _)

/-- The noisy-shift logarithmic branch evaluated at the selected root of unity. -/
def rootEll (D : ℝ) (n : ℕ) : ℂ :=
  C153.LocalTargetLog.noisyShiftBranch D (rootZ n)

theorem rootZ_norm (n : ℕ) : ‖rootZ n‖ = 1 := by
  simp [rootZ, Complex.norm_exp, Complex.mul_re, Complex.div_im]

/-- Pass genuine characteristic roots through an already selected coefficient
subsequence. No compactness extraction or root choice occurs here. -/
theorem given_subsequence_root_zero {q R : ℕ}
    (m : ℕ → Model q R) (a : Coord q R → ℂ) (φ : ℕ → ℕ)
    (hcoeff : Tendsto (fun j => (‖coeffVector (m (φ j))‖⁻¹ : ℝ) •
      coeffVector (m (φ j))) atTop (𝓝 a))
    (z : ℂˣ) (lam : ℕ → ℂ) (L : ℂ)
    (hroot : ∀ j, ((m (φ j)).tilted (z : ℂ)).charpoly.IsRoot (lam j))
    (hlam : Tendsto lam atTop (𝓝 L)) :
    Polynomial.eval₂ (LaurentPolynomial.eval₂ (RingHom.id ℂ) z) L
      (polyOfCoords a) = 0 := by
  let ev : LaurentPolynomial ℂ →+* ℂ := LaurentPolynomial.eval₂ (RingHom.id ℂ) z
  have hphysical (j : ℕ) : finiteEval (coeffVector (m (φ j))) z (lam j) = 0 := by
    let mj := m (φ j)
    have hM : (laurentTilted mj).map ev = mj.tilted (z : ℂ) := by
      ext b c
      exact laurentTilted_eval mj z b c
    have hp : Polynomial.eval₂ ev (lam j) ((laurentTilted mj).charpoly) =
        (mj.tilted (z : ℂ)).charpoly.eval (lam j) := by
      rw [Polynomial.eval₂_eq_eval_map, ← Matrix.charpoly_map, hM]
    rw [← polyOfCoords_eval]
    rw [polyOfPhysicalCoords]
    exact hp.trans (hroot j)
  rw [polyOfCoords_eval]
  apply continuous_joint_limit_zero
    (fun p : (Coord q R → ℂ) × ℂ => finiteEval p.1 z p.2)
    (continuous_finiteEval z)
    (fun j => (‖coeffVector (m (φ j))‖⁻¹ : ℝ) • coeffVector (m (φ j)))
    lam a L hcoeff hlam
  intro j
  have hscale : ∀ (v : Coord q R → ℂ) (c : ℝ) (u : ℂ),
      finiteEval (c • v) z u = (c : ℂ) * finiteEval v z u := by
    intro v c u
    simp only [finiteEval, Pi.smul_apply]
    simp [Finset.mul_sum, mul_left_comm, mul_comm]
  rw [hscale, hphysical]
  simp

/-- One sequence of physical models produces one nonzero finite-support
Laurent polynomial, zero at the DRE1 noisy-shift branch for every sufficiently
large root order. The leading spectral coefficient may vanish in the limit. -/
theorem noisyShift_common_physical_zeros {q R : ℕ} (hq : 0 < q)
    (D : ℝ) (_hD : 0 < D) (m : ℕ → Model q R)
    (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j)
    (he0 : Tendsto e atTop (𝓝 0))
    (happrox : ∀ j, ∀ k ∈ Finset.range (q + 1), k ≠ 0 →
      ∀ z : ℂ, ‖z‖ = 1 →
        ‖(C153.LocalTargetLog.noisyShiftTarget D z)^k -
          (m j).endpoint z k‖ ≤ e j) :
    ∃ a : Coord q R → ℂ, ∃ F : (LaurentPolynomial ℂ)[X],
      ∃ φ : ℕ → ℕ,
        ‖a‖ = 1 ∧ F = polyOfCoords a ∧ F ≠ 0 ∧ StrictMono φ ∧
        Tendsto (fun j => (‖coeffVector (m (φ j))‖⁻¹ : ℝ) •
          coeffVector (m (φ j))) atTop (𝓝 a) ∧
        ∀ᶠ n : ℕ in atTop,
          Polynomial.eval₂ (LaurentPolynomial.eval₂ (RingHom.id ℂ) (rootUnit n))
            (rootEll D n) F = 0 := by
  obtain ⟨a, F, ha, hF, hFne, φ, hφ, hcoeff⟩ :=
    physical_nonzero_limit_polynomial m
  refine ⟨a, F, φ, ha, hF, hFne, hφ, hcoeff, ?_⟩
  filter_upwards [C153.NoisyMargin.eventual_noisy_shift_margin D q] with n hmargin
  let z := rootZ n
  let ell := rootEll D n
  let : NeZero (n + 3) := ⟨by omega⟩
  have hz : ‖z‖ = 1 := rootZ_norm n
  have hzn : z ^ (n + 3) = 1 := C153.NoisyMargin.root_order n
  have hT : Complex.exp ell = C153.LocalTargetLog.noisyShiftTarget D z :=
    C153.NoisyMargin.exp_branch_eq_noisy_shift_at_root D n
  have he0' : Tendsto (e ∘ φ) atTop (𝓝 0) := he0.comp hφ.tendsto_atTop
  have happrox' : ∀ j, ∀ k ∈ Finset.range (q + 1), k ≠ 0 →
      ‖(C153.LocalTargetLog.noisyShiftTarget D z)^k -
        (m (φ j)).endpoint z k‖ ≤ (e ∘ φ) j := by
    intro j k hk hk0
    exact happrox (φ j) k hk hk0 z hz
  obtain ⟨μ, lam, hμroot, hμdist, hlamroot, hexp, hμt, hlam⟩ :=
    C153.PhysicalRootConvergence.physical_fixed_root_convergence hq
      (m ∘ φ) z (C153.LocalTargetLog.noisyShiftTarget D z) ell
      hz hzn hT (e ∘ φ) (fun j => he (φ j)) he0'
      happrox' (by simpa only [z, ell, rootZ, rootEll, Nat.cast_add, Nat.cast_one]
        using hmargin)
  rw [hF]
  have hco : ((rootUnit n : ℂˣ) : ℂ) = z := by
    rfl
  exact given_subsequence_root_zero m a φ hcoeff (rootUnit n) lam ell
    (by simpa only [hco, Function.comp_apply] using hlamroot) hlam

end C153.CommonPhysicalZeros
