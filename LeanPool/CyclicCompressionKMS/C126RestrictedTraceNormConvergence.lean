/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126RestrictedTraceNormInverse
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Order.Filter.Finite

/-! Historical development note before the 2026-11-26 pinned build.

Finite-dimensional pointwise-to-uniform convergence in the accepted actual
singular-value trace norm. This is an alternative to DRE2's compact family of
invariant density seeds: a finite real basis suffices for qualitative smallness
of the restricted mean operator. No seed-uniform estimate or inverse bound is
assumed. The physical identification and pointwise convergence of that mean
remain separate interfaces.

The trace-norm structures are local proof tools. Every scientific hypothesis
and conclusion explicitly uses C126TraceNormCore.traceNorm. The zero submodule
and empty matrix index are included without extra nontriviality assumptions.
-/

@[expose] public section

noncomputable section

namespace C126RestrictedTraceNormConvergence

open Matrix C126TraceNormCore C126QuantumJordanMixture
open C126RestrictedTraceNormInverse
open scoped Topology

variable {ι : Type} [Fintype ι]

/-- Signed real homogeneity of precisely the accepted singular-value sum. -/
theorem traceNorm_real_smul_abs (r : ℝ) (X : C126TypedCyclicDraft.Mat ι) :
    traceNorm (r • X) = |r| * traceNorm X := by
  by_cases hr : 0 ≤ r
  · have hs : r • X = (r : ℂ) • X := by
      ext i j
      exact Complex.real_smul
    calc
      traceNorm (r • X) = traceNorm ((r : ℂ) • X) := congrArg traceNorm hs
      _ = r * traceNorm X := traceNorm_real_smul r hr X
      _ = |r| * traceNorm X := by rw [abs_of_nonneg hr]
  · have hrneg : r < 0 := lt_of_not_ge hr
    have h := traceNorm_real_smul (-r) (neg_nonneg.mpr hrneg.le) X
    rw [Complex.ofReal_neg, neg_smul, traceNorm_neg] at h
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), abs_of_neg hrneg]
    exact h

/-- Actual trace norm restricted to a Hermitian real submodule. Its
nondegeneracy is the accepted Hermitian theorem, not a new axiom. -/
def hermitianTraceNorm (V : Submodule ℝ (Matrix ι ι ℂ))
    (hV : ∀ X : V, (X : Matrix ι ι ℂ).IsHermitian) : AddGroupNorm V where
  toFun X := traceNorm (X : Matrix ι ι ℂ)
  map_zero' := traceNorm_zero
  add_le' X Y := traceNorm_add_le (X : Matrix ι ι ℂ) (Y : Matrix ι ι ℂ)
  neg' X := traceNorm_neg (X : Matrix ι ι ℂ)
  eq_zero_of_map_eq_zero' X hX := by
    apply Subtype.ext
    exact (traceNorm_eq_zero_iff_of_isHermitian (hV X)).mp hX

/-- Convergence on only finitely many basis vectors gives the actual uniform
trace-norm near-identity estimate. The basis bound is derived by finite
dimensionality. Its positive auxiliary constant also handles an empty basis. -/
theorem eventually_nearIdentity_of_basis
    (V : Submodule ℝ (Matrix ι ι ℂ))
    (hV : ∀ X : V, (X : Matrix ι ι ℂ).IsHermitian)
    {β : Type} [Finite β] (b : Module.Basis β ℝ V)
    (A : ℕ → V →ₗ[ℝ] V)
    (hA : ∀ i, Filter.Tendsto
      (fun N => traceNorm (((A N - (LinearMap.id : V →ₗ[ℝ] V)) (b i) : V) :
        Matrix ι ι ℂ)) Filter.atTop (𝓝 0))
    (κ : ℝ) (hκ : 0 < κ) :
    ∀ᶠ N in Filter.atTop, NearIdentity V (A N) κ := by
  let traceGroup : NormedAddCommGroup V := (hermitianTraceNorm V hV).toNormedAddCommGroup
  let : TopologicalSpace V := traceGroup.toMetricSpace.toUniformSpace.toTopologicalSpace
  let : NormedSpace ℝ V :=
    { norm_smul_le r X := by
        change traceNorm (r • (X : Matrix ι ι ℂ)) ≤
          |r| * traceNorm (X : Matrix ι ι ℂ)
        exact (traceNorm_real_smul_abs r (X : Matrix ι ι ℂ)).le }
  let E (N : ℕ) : V →L[ℝ] V :=
    (A N - (LinearMap.id : V →ₗ[ℝ] V)).toContinuousLinearMap
  obtain ⟨C, hC, hbound⟩ := b.exists_opNorm_le (F := V)
  have hδ : 0 < κ / C := div_pos hκ hC
  have hsmall : ∀ᶠ N in Filter.atTop, ∀ i, ‖E N (b i)‖ ≤ κ / C := by
    apply Filter.eventually_all.mpr
    intro i
    have hi := (hA i).eventually (gt_mem_nhds hδ)
    filter_upwards [hi] with N hN
    exact hN.le
  filter_upwards [hsmall] with N hN
  have hEN : ‖E N‖ ≤ κ := by
    calc
      ‖E N‖ ≤ C * (κ / C) := hbound hδ.le hN
      _ = κ := by field_simp [ne_of_gt hC]
  intro X
  change ‖E N X‖ ≤ κ * ‖X‖
  exact (E N).le_opNorm X |>.trans
    (mul_le_mul_of_nonneg_right hEN (norm_nonneg X))

/-- Pointwise actual trace-norm convergence on every Hermitian direction
implies eventual uniform smallness on the full restricted space. -/
theorem eventually_nearIdentity_of_pointwise
    (V : Submodule ℝ (Matrix ι ι ℂ))
    (hV : ∀ X : V, (X : Matrix ι ι ℂ).IsHermitian)
    (A : ℕ → V →ₗ[ℝ] V)
    (hA : ∀ X : V, Filter.Tendsto
      (fun N => traceNorm (((A N - (LinearMap.id : V →ₗ[ℝ] V)) X : V) :
        Matrix ι ι ℂ)) Filter.atTop (𝓝 0))
    (κ : ℝ) (hκ : 0 < κ) :
    ∀ᶠ N in Filter.atTop, NearIdentity V (A N) κ := by
  exact eventually_nearIdentity_of_basis V hV (Module.finBasis ℝ V) A
    (fun i => hA (Module.finBasis ℝ V i)) κ hκ

/-- The restricted inverse and its quantitative correction bound now follow
from pointwise convergence, without assuming the induced near-identity bound.
The same eventual N works for every residual R in the restricted space. -/
theorem eventually_existsUnique_correction_of_pointwise
    (V : Submodule ℝ (Matrix ι ι ℂ))
    (hV : ∀ X : V, (X : Matrix ι ι ℂ).IsHermitian)
    (A : ℕ → V →ₗ[ℝ] V)
    (hA : ∀ X : V, Filter.Tendsto
      (fun N => traceNorm (((A N - (LinearMap.id : V →ₗ[ℝ] V)) X : V) :
        Matrix ι ι ℂ)) Filter.atTop (𝓝 0))
    (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    ∀ᶠ N in Filter.atTop, ∀ R : V, ∃! Y : V, A N Y = -R ∧
      traceNorm (Y : Matrix ι ι ℂ) ≤ traceNorm (R : Matrix ι ι ℂ) / (1 - κ) := by
  filter_upwards [eventually_nearIdentity_of_pointwise V hV A hA κ hκ0] with N hN
  intro R
  exact existsUnique_correction V hV (A N) κ hκ0.le hκ1 hN R

end C126RestrictedTraceNormConvergence
