/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import LeanPool.Hilbert16.Target

/-!
# The normal eigenvalue of an invariant-curve cofactor

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 209–212,
and §2.3, line 249; DAG node `G06B_CofactorNormalEigenvalue`.

At a regular zero of an invariant curve that is also an equilibrium, differentiating
the cofactor equation identifies its differential as a left eigenvector. In the
existing two-dimensional `Hilbert16Target.Plane`, the cofactor is then the eigenvalue
transverse to the tangent eigenline. This uses the original vector field and time.
-/

@[expose] public section

open Set
open Hilbert16Target (Plane)

namespace Hilbert16.Melnikov

/-- Identify the normal eigenvalue from a local invariant-curve cofactor equation.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 209–212,
and §2.3, line 249. This is DAG node `G06B_CofactorNormalEigenvalue`.

All regularity and the cofactor equation are required only on the same open set `U`.
The differentials in both the assumptions and conclusions are the actual Fréchet
derivatives. The ambient plane is the existing `Fin 2 → ℝ`, with no change of norm.
No sign, nonresonance or global-flow assumption is imposed on the eigenvalues.

In `G06B_ArcCofactorReduction`, the outgoing endpoint uses `α = λ₋`, `β = -μ₋`,
and the incoming endpoint uses `α = -μ₊`, `β = λ₊`. The endpoint tangent vector
is the derivative of the supplied regular arc. Thus this theorem yields the two
normal cofactors used by the source Melnikov estimate in the original `X0` time.

Proof (to be formalized, following the eight steps of the DAG node):

1. Put `ℓ = fderiv ℝ F p`, `A = fderiv ℝ V p`, `B = fderiv ℝ (fderiv ℝ F) p`
   and `k = fderiv ℝ K p`. By `ContDiffOn.fderiv_of_isOpen`, the derivative map
   of the C² function `F` is C¹ on `U`. Lower the regularity of `F` itself to C¹.
   Since `U` is a neighborhood of `p`, `ContDiffOn.contDiffAt` and
   `ContDiffAt.differentiableAt_one` give ordinary differentiability of `F`, `V`,
   `K` and the derivative map of `F`. Their `HasFDerivAt` witnesses therefore
   have the actual derivatives `ℓ`, `A`, `k` and `B` just specified.

2. For `H(z) = (fderiv ℝ F z)(V(z))`, `HasFDerivAt.clm_apply` gives derivative
   `ℓ.comp A + B.flip (V(p))`. On a direction `h`, this is
   `ℓ(A(h)) + B(h)(V(p))`. The second summand vanishes because `V(p) = 0`.
   Hence `H` has derivative `ℓ.comp A`; no symmetry of a Hessian is used.

3. For `G(z) = K(z) * F(z)`, `HasFDerivAt.mul` gives derivative
   `K(p) • ℓ + F(p) • k`. Since `F(p) = 0`, this is `K(p) • ℓ`.
   There is no division by `K(p)`, which is allowed to be zero.

4. The assumed cofactor equation gives `H = G` throughout the neighborhood `U`.
   Transfer the derivative of `H` to `G` with `HasFDerivAt.congr_of_eventuallyEq`.
   By `HasFDerivAt.fderiv`, this derivative and the derivative obtained in step 3
   both equal `fderiv ℝ G p`. Thus `ℓ.comp A = K(p) • ℓ`, the first conclusion.

5. `Module.End.HasEigenvalue.exists_hasEigenvector` supplies a nonzero `w` with
   `A(w) = β • w`. The eigenvalue hypothesis is applied to `A.toLinearMap`,
   whose evaluation agrees with `A`. No existence of other eigenvalues is used.

6. Write `e₀ = (1,0)`, `e₁ = (0,1)`, `l₀ = ℓ(e₀)` and `l₁ = ℓ(e₁)` in
   `Fin 2 → ℝ`. Coordinate expansion and linearity give
   `ℓ(x) = l₀ * x(0) + l₁ * x(1)`; the coefficients cannot both be zero.
   If `l₁ ≠ 0`, every vector in the kernel has
   `x(1) = -(l₀/l₁) * x(0)`. Since `v ≠ 0` lies in the kernel, `v(0) ≠ 0`,
   and every such `x` is `(x(0)/v(0)) • v`. If `l₁ = 0`, then `l₀ ≠ 0` and
   the kernel is given by `x(0) = 0`; now `v(1) ≠ 0` and every kernel vector
   is `(x(1)/v(1)) • v`. Conversely every multiple of `v` is killed by `ℓ`.
   Thus the kernel is precisely the line through `v`, with all divisions justified.

7. If `ℓ(w) = 0`, step 6 gives `w = c • v`. Linearity and the tangent eigenvector
   equation imply `A(w) = α • w`. Comparing with step 5 in a nonzero coordinate
   of `w` gives `β = α`, a contradiction. Therefore `ℓ(w) ≠ 0`.

8. Evaluate the covector identity of step 4 on `w` and use `A(w) = β • w`.
   This gives `β * ℓ(w) = K(p) * ℓ(w)`. Cancel the nonzero scalar from step 7
   to obtain `K(p) = β`, the second conclusion.
-/
theorem cofactorNormalEigenvalue
    (F : Plane → ℝ) (V : Plane → Plane) (K : Plane → ℝ)
    {U : Set Plane} {p : Plane} (hU : IsOpen U) (hp : p ∈ U)
    (hF : ContDiffOn ℝ 2 F U) (hV : ContDiffOn ℝ 1 V U)
    (hK : ContDiffOn ℝ 1 K U)
    (hVp : V p = 0) (hFp : F p = 0) (hdF : fderiv ℝ F p ≠ 0)
    (hcofactor : ∀ z ∈ U, fderiv ℝ F z (V z) = K z * F z)
    {v : Plane} {α β : ℝ} (hv : v ≠ 0) (htangent : fderiv ℝ F p v = 0)
    (hα : fderiv ℝ V p v = α • v) (hne : β ≠ α)
    (hβ : Module.End.HasEigenvalue (fderiv ℝ V p).toLinearMap β) :
    (fderiv ℝ F p).comp (fderiv ℝ V p) = K p • fderiv ℝ F p ∧ K p = β := by
  have hF1 : ContDiffOn ℝ 1 F U := hF.of_le (by norm_num)
  have hDF : ContDiffOn ℝ 1 (fderiv ℝ F) U := hF.fderiv_of_isOpen hU (by norm_num)
  have hFd := (hF1.contDiffAt (hU.mem_nhds hp)).differentiableAt_one.hasFDerivAt
  have hVd := (hV.contDiffAt (hU.mem_nhds hp)).differentiableAt_one.hasFDerivAt
  have hKd := (hK.contDiffAt (hU.mem_nhds hp)).differentiableAt_one.hasFDerivAt
  have hDFd := (hDF.contDiffAt (hU.mem_nhds hp)).differentiableAt_one.hasFDerivAt
  have hleft := hDFd.clm_apply hVd
  have hright := hKd.mul hFd
  have hsame := hleft.congr_of_eventuallyEq (show
      (fun z ↦ K z * F z) =ᶠ[nhds p] (fun z ↦ fderiv ℝ F z (V z)) from by
    filter_upwards [hU.mem_nhds hp] with z hz
    exact (hcofactor z hz).symm)
  have hcov : (fderiv ℝ F p).comp (fderiv ℝ V p) = K p • fderiv ℝ F p := by
    simpa [hVp, hFp] using hsame.fderiv.symm.trans hright.fderiv
  refine ⟨hcov, ?_⟩
  obtain ⟨w, hw⟩ := hβ.exists_hasEigenvector
  have hwEq : fderiv ℝ V p w = β • w := hw.apply_eq_smul
  let l0 : ℝ := fderiv ℝ F p ![1, 0]
  let l1 : ℝ := fderiv ℝ F p ![0, 1]
  have hcoords (x : Plane) : fderiv ℝ F p x = l0 * x 0 + l1 * x 1 := by
    have hx : x = x 0 • ![(1 : ℝ), 0] + x 1 • ![(0 : ℝ), 1] := by
      ext i
      fin_cases i <;> simp
    calc
      fderiv ℝ F p x = fderiv ℝ F p (x 0 • ![1, 0] + x 1 • ![0, 1]) :=
        congrArg (fderiv ℝ F p) hx
      _ = l0 * x 0 + l1 * x 1 := by
        simp only [map_add, map_smul, smul_eq_mul]
        change x 0 * l0 + x 1 * l1 = l0 * x 0 + l1 * x 1
        ring
  have hvt : l0 * v 0 + l1 * v 1 = 0 := (hcoords v).symm.trans htangent
  have hker (x : Plane) (hx : fderiv ℝ F p x = 0) : ∃ c : ℝ, x = c • v := by
    have hxt : l0 * x 0 + l1 * x 1 = 0 := (hcoords x).symm.trans hx
    by_cases hl1 : l1 = 0
    · have hl0 : l0 ≠ 0 := by
        intro h0
        apply hdF
        ext y
        simp [hcoords, h0, hl1]
      have hv0 : v 0 = 0 := by
        apply (mul_eq_zero.mp (by simpa [hl1] using hvt)).resolve_left hl0
      have hx0 : x 0 = 0 := by
        apply (mul_eq_zero.mp (by simpa [hl1] using hxt)).resolve_left hl0
      have hv1 : v 1 ≠ 0 := by
        intro h1
        apply hv
        ext i
        fin_cases i <;> simp [hv0, h1]
      refine ⟨x 1 / v 1, ?_⟩
      ext i
      fin_cases i <;> simp [hv0, hx0, hv1]
    · have hv0 : v 0 ≠ 0 := by
        intro h0
        have hv1 : v 1 = 0 :=
          (mul_eq_zero.mp (by simpa [h0] using hvt)).resolve_left hl1
        apply hv
        ext i
        fin_cases i <;> simp [h0, hv1]
      have hdet : x 1 * v 0 = x 0 * v 1 := by
        apply mul_left_cancel₀ hl1
        nlinarith [congrArg (fun r : ℝ ↦ r * x 0) hvt,
          congrArg (fun r : ℝ ↦ r * v 0) hxt]
      refine ⟨x 0 / v 0, ?_⟩
      ext i
      fin_cases i
      · simp [hv0]
      · simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
        exact hdet
  have hnonzero : fderiv ℝ F p w ≠ 0 := by
    intro hzero
    obtain ⟨c, hc⟩ := hker w hzero
    have hAw : fderiv ℝ V p w = α • w := by
      rw [hc]
      simp [hα, smul_smul, mul_comm]
    obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
      by_contra h
      push Not at h
      exact hw.2 (funext h)
    apply hne
    apply mul_right_cancel₀ hj
    simpa using congrArg (fun x : Plane ↦ x j) (hwEq.symm.trans hAw)
  have hscalar : β * fderiv ℝ F p w = K p * fderiv ℝ F p w := by
    simpa [hwEq] using congrArg (fun L : Plane →L[ℝ] ℝ ↦ L w) hcov
  exact (mul_right_cancel₀ hnonzero hscalar).symm

end Hilbert16.Melnikov
