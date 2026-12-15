/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143WeightedCoreCommutators
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The literal completed unrestricted occupation Hilbert space and its dense finite core. -/

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace AbPhLean.C143OccupationHilbert
open C143UncappedLadderCore
universe u
variable {V : Type u}
/-- Classical equality of occupation indices for the finite-core inclusion. -/
local instance : DecidableEq (Occupation V) := Classical.decEq _

/-- The complex square-summable space indexed by unrestricted occupations. -/
abbrev Hilbert (V : Type u) := lp (fun _ : Occupation V => ℂ) 2

theorem core_memℓp (ψ : Core V) : Memℓp (fun n => ψ n) 2 := by
  apply memℓp_gen
  apply summable_of_ne_finset_zero (s := ψ.support)
  intro n hn
  simp [Finsupp.notMem_support_iff.mp hn]

/-- Coordinate-preserving linear inclusion of the actual finite occupation core. -/
def embedCore : Core V →ₗ[ℂ] Hilbert V where
  toFun ψ := ⟨fun n => ψ n, core_memℓp ψ⟩
  map_add' ψ φ := by ext n; rfl
  map_smul' c ψ := by ext n; rfl

@[simp] theorem embedCore_apply (ψ : Core V) (n : Occupation V) :
    embedCore ψ n = ψ n := rfl

theorem embedCore_injective : Function.Injective (embedCore (V := V)) := by
  intro ψ φ h
  ext n
  exact congrArg (fun f : Hilbert V => f n) h

theorem norm_embedCore_sq (ψ : Core V) : ‖embedCore ψ‖ ^ 2 = sqNorm ψ := by
  have hn := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) (embedCore ψ)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hn
  rw [hn, tsum_eq_sum (s := ψ.support)]
  · simp [sqNorm, qform, Finsupp.sum, Complex.sq_norm]
  · intro n hn
    simp [Finsupp.notMem_support_iff.mp hn]

theorem norm_embedCore (ψ : Core V) : ‖embedCore ψ‖ = coreNorm ψ := by
  rw [coreNorm, ← norm_embedCore_sq, Real.sqrt_sq (norm_nonneg _)]

@[simp] theorem embedCore_single (n : Occupation V) (z : ℂ) :
    embedCore (Finsupp.single n z) = lp.single 2 n z := by
  ext m
  simp [lp.single_apply, Finsupp.single_apply, Pi.single_apply, eq_comm]

theorem denseRange_embedCore : DenseRange (embedCore (V := V)) := by
  intro x
  apply isClosed_closure.mem_of_tendsto (lp.hasSum_single (by norm_num) x)
  apply Filter.Eventually.of_forall
  intro s
  apply subset_closure
  refine ⟨∑ n ∈ s, Finsupp.single n (x n), ?_⟩
  simp only [map_sum, embedCore_single]

/-- A type synonym for the existing algebraic core, carrying its occupation l2 norm.
The original `Core` algebra and all its operators are unchanged. -/
def NormedCore (V : Type u) := Core V

instance : AddCommGroup (NormedCore V) := inferInstanceAs (AddCommGroup (Core V))
instance : Module ℂ (NormedCore V) := inferInstanceAs (Module ℂ (Core V))

/-- The normed-core synonym has exactly the accepted finite-support coefficients. -/
def toCore : NormedCore V ≃ₗ[ℂ] Core V := LinearEquiv.refl ℂ _

/-- Literal inclusion, before equipping the domain with its induced norm. -/
def normedCoreMap : NormedCore V →ₗ[ℂ] Hilbert V := embedCore

instance : NormedAddCommGroup (NormedCore V) :=
  NormedAddCommGroup.induced (NormedCore V) (Hilbert V) normedCoreMap embedCore_injective

instance : NormedSpace ℂ (NormedCore V) :=
  NormedSpace.induced ℂ (NormedCore V) (Hilbert V) normedCoreMap

instance : InnerProductSpace ℂ (NormedCore V) :=
  InnerProductSpace.induced normedCoreMap

/-- The finite occupation core is literally a linear isometric dense subspace. -/
def coreIsometry : NormedCore V →ₗᵢ[ℂ] Hilbert V where
  toLinearMap := normedCoreMap
  norm_map' _ := rfl

@[simp] theorem coreIsometry_apply (ψ : NormedCore V) (n : Occupation V) :
    coreIsometry ψ n = (toCore ψ) n := rfl

theorem norm_normedCore (ψ : NormedCore V) : ‖ψ‖ = coreNorm (toCore ψ) :=
  norm_embedCore ψ

theorem denseRange_coreIsometry : DenseRange (coreIsometry (V := V)) :=
  denseRange_embedCore

/-- The ambient occupation space is complete and has its standard complex inner product. -/
theorem hilbert_complete : CompleteSpace (Hilbert V) := inferInstance

end AbPhLean.C143OccupationHilbert
