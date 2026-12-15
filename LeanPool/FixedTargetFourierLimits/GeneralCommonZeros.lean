/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.RootSequence
public import LeanPool.FixedTargetFourierLimits.PhysicalRootLimit
public import LeanPool.FixedTargetFourierLimits.PhysicalRootConvergence

/-! General Common Zeros for the selected C153 scope. -/

@[expose] public section

noncomputable section
open Finset Polynomial Filter
open scoped LaurentPolynomial Topology

namespace C153.GeneralCommonZeros
open C153.CommonPhysicalZeros C153.NormalizedCompactness
open C153.LaurentSupport C153.FiniteSampleCH

/-- This is the target-independent physical compactness and fixed-root join.
`hmargin` and `hexp` are intermediate interfaces; a general target theorem must
derive them from analytic probability-target assumptions before using this. -/
theorem common_physical_zeros_of_margin {q R : ℕ} (hq : 0 < q)
    (m : ℕ → Model q R) (T ell : ℂ → ℂ)
    (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j)
    (he0 : Tendsto e atTop (𝓝 0))
    (happrox : ∀ j, ∀ k ∈ Finset.range (q + 1), k ≠ 0 →
      ∀ z : ℂ, ‖z‖ = 1 →
        ‖(T z)^k - (m j).endpoint z k‖ ≤ e j)
    (hmargin : ∀ᶠ n : ℕ in atTop,
      (Fintype.card (ZMod (n + 3) × Fin q) + 1 : ℝ) *
        (-(ell (rootZ n)).re) + |(ell (rootZ n)).im| < 2 * Real.pi)
    (hexp : ∀ᶠ n : ℕ in atTop, Complex.exp (ell (rootZ n)) = T (rootZ n)) :
    ∃ a : Coord q R → ℂ, ∃ F : (LaurentPolynomial ℂ)[X],
      ∃ φ : ℕ → ℕ,
        ‖a‖ = 1 ∧ F = polyOfCoords a ∧ F ≠ 0 ∧ StrictMono φ ∧
        Tendsto (fun j => (‖coeffVector (m (φ j))‖⁻¹ : ℝ) •
          coeffVector (m (φ j))) atTop (𝓝 a) ∧
        ∀ᶠ n : ℕ in atTop,
          Polynomial.eval₂ (LaurentPolynomial.eval₂ (RingHom.id ℂ) (rootUnit n))
            (ell (rootZ n)) F = 0 := by
  obtain ⟨a, F, ha, hF, hFne, φ, hφ, hcoeff⟩ :=
    physical_nonzero_limit_polynomial m
  refine ⟨a, F, φ, ha, hF, hFne, hφ, hcoeff, ?_⟩
  filter_upwards [hmargin, hexp] with n hmarg hexpn
  let z := rootZ n
  let : NeZero (n + 3) := ⟨by omega⟩
  have hz : ‖z‖ = 1 := rootZ_norm n
  have hzn : z ^ (n + 3) = 1 := rootZ_order n
  have he0' : Tendsto (e ∘ φ) atTop (𝓝 0) := he0.comp hφ.tendsto_atTop
  have happrox' : ∀ j, ∀ k ∈ Finset.range (q + 1), k ≠ 0 →
      ‖(T z)^k - (m (φ j)).endpoint z k‖ ≤ (e ∘ φ) j := by
    intro j k hk hk0
    exact happrox (φ j) k hk hk0 z hz
  obtain ⟨μ, lam, hμroot, hμdist, hlamroot, hexpμ, hμt, hlam⟩ :=
    C153.PhysicalRootConvergence.physical_fixed_root_convergence hq
      (m ∘ φ) z (T z) (ell z) hz hzn hexpn
      (e ∘ φ) (fun j => he (φ j)) he0' happrox'
      (by simpa only [z] using hmarg)
  rw [hF]
  have hco : ((rootUnit n : ℂˣ) : ℂ) = z := by rfl
  exact given_subsequence_root_zero m a φ hcoeff (rootUnit n) lam (ell z)
    (by simpa only [hco, Function.comp_apply] using hlamroot) hlam


end C153.GeneralCommonZeros
