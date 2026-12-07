/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.GeneralCommonZeros
public import LeanPool.FixedTargetFourierLimits.IdentityAccumulation
public import LeanPool.FixedTargetFourierLimits.AnalyticComposition
public import LeanPool.FixedTargetFourierLimits.LocalAnalyticIdentity

/-! General Local Identity for the selected C153 scope. -/

@[expose] public section

noncomputable section
open Filter Set Polynomial
open scoped Topology LaurentPolynomial

namespace C153.GeneralLocalIdentity
open C153.CommonPhysicalZeros C153.NormalizedCompactness
open C153.LaurentSupport C153.FiniteSampleCH

/-- Once the target-specific margin and local logarithm are obtained, the same
physical coefficient subsequence gives a local analytic identity. The domain
is a connected neighborhood of 1 and no global annular continuation is assumed. -/
theorem local_identity_of_margin {q R : ℕ} (hq : 0 < q)
    (m : ℕ → Model q R) (T ell : ℂ → ℂ)
    (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j)
    (he0 : Tendsto e atTop (𝓝 0))
    (happrox : ∀ j, ∀ k ∈ Finset.range (q + 1), k ≠ 0 →
      ∀ z : ℂ, ‖z‖ = 1 →
        ‖(T z)^k - (m j).endpoint z k‖ ≤ e j)
    (hmargin : ∀ᶠ n : ℕ in atTop,
      (Fintype.card (ZMod (n + 3) × Fin q) + 1 : ℝ) *
        (-(ell (rootZ n)).re) + |(ell (rootZ n)).im| < 2 * Real.pi)
    (hexp : ∀ᶠ n : ℕ in atTop, Complex.exp (ell (rootZ n)) = T (rootZ n))
    (U : Set ℂ) (_hopen : IsOpen U) (hpre : IsPreconnected U)
    (h1 : (1 : ℂ) ∈ U) (hUnz : ∀ z ∈ U, z ≠ 0)
    (hell : AnalyticOnNhd ℂ ell U) :
    ∃ a : Coord q R → ℂ, ∃ F : (LaurentPolynomial ℂ)[X],
      ∃ φ : ℕ → ℕ,
        ‖a‖ = 1 ∧ F = polyOfCoords a ∧ F ≠ 0 ∧ StrictMono φ ∧
        Tendsto (fun j => (‖coeffVector (m (φ j))‖⁻¹ : ℝ) •
          coeffVector (m (φ j))) atTop (𝓝 a) ∧
        EqOn (fun z : ℂ => C153.AnalyticComposition.finiteEvalComplex a z (ell z))
          0 U := by
  obtain ⟨a, F, φ, ha, hF, hFne, hφ, hcoeff, hzero⟩ :=
    C153.GeneralCommonZeros.common_physical_zeros_of_margin hq m T ell
      e he he0 happrox hmargin hexp
  refine ⟨a, F, φ, ha, hF, hFne, hφ, hcoeff, ?_⟩
  let f : ℂ → ℂ := fun z =>
    C153.AnalyticComposition.finiteEvalComplex a z (ell z)
  have hf : AnalyticOnNhd ℂ f U :=
    C153.AnalyticComposition.analyticOnNhd_finiteEvalComplex_comp a hUnz hell
  obtain ⟨N, hN⟩ := eventually_atTop.mp hzero
  have hzseq : ∀ n, f (rootZ (n + N)) = 0 := by
    intro n
    have hz := hN (n + N) (Nat.le_add_left N n)
    rw [hF] at hz
    have hEval := C153.AnalyticComposition.polyOfCoords_eval_finiteEvalComplex_units
      a (rootUnit (n + N)) (ell (rootZ (n + N)))
    rw [hEval] at hz
    exact hz
  have ht : Tendsto (fun n => rootZ (n + N)) atTop (𝓝 (1 : ℂ)) :=
    C153.LocalAnalyticIdentity.rootZ_tendsto_one.comp (tendsto_add_atTop_nat N)
  have hn : ∀ n, rootZ (n + N) ≠ 1 := fun n =>
    C153.LocalAnalyticIdentity.rootZ_ne_one (n + N)
  exact C153.IdentityAccumulation.analytic_eq_zero_of_sequence hf hpre h1
    (fun n => rootZ (n + N)) ht hn hzseq


end C153.GeneralLocalIdentity
