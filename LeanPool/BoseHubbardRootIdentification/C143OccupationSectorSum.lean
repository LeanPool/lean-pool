/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143OccupationHilbert
public import LeanPool.BoseHubbardRootIdentification.C143SectorCoreEmbedding
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The external number-sector direct sum is the literal occupation completion. -/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace ENNReal
namespace AbPhLean.C143OccupationSectorSum
open C143UncappedLadderCore C143OccupationHilbert C143LiteralNumberSectors
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Each exact number sector includes by the same occupation coefficients. -/
def sectorEmbed (m : ℕ) : SectorHilbert V m →ₗᵢ[ℂ] Hilbert V where
  toLinearMap := embedCore.comp (sectorCore m)
  norm_map' x := by
    change ‖embedCore (sectorCore m x)‖ = ‖x‖
    rw [norm_embedCore, sectorCore_coreNorm]

@[simp] theorem sectorEmbed_same {m : ℕ} (x : SectorHilbert V m) (n : Sector V m) :
    sectorEmbed m x n.val = x n := sectorCore_same x n

@[simp] theorem sectorEmbed_other {m : ℕ} (x : SectorHilbert V m)
    (n : Occupation V) (hn : total n ≠ m) : sectorEmbed m x n = 0 :=
  sectorCore_other x n hn

/-- Distinct particle numbers are orthogonal in the actual occupation space. -/
theorem sectorEmbed_orthogonal :
    OrthogonalFamily ℂ (SectorHilbert V) (sectorEmbed (V := V)) := by
  intro m k hmk x y
  rw [lp.inner_eq_tsum]
  have hzero : ∀ n : Occupation V, ⟪sectorEmbed m x n, sectorEmbed k y n⟫_ℂ = 0 := by
   intro n
   by_cases hn : total n = m
   · rw [sectorEmbed_other y n (by omega), inner_zero_right]
   · rw [sectorEmbed_other x n hn, inner_zero_left]
  simp only [hzero, tsum_zero]

/-- Every occupation singleton belongs to its actual exact number sector. -/
theorem single_mem_sectorRange (n : Occupation V) (z : ℂ) :
    lp.single 2 n z ∈ LinearMap.range (sectorEmbed (V := V) (total n)).toLinearMap := by
  let ns : Sector V (total n) := ⟨n, rfl⟩
  refine ⟨EuclideanSpace.single ns z, ?_⟩
  ext k
  change sectorEmbed (total n) (EuclideanSpace.single ns z) k = (lp.single 2 n z : Hilbert V) k
  by_cases hkn : total k = total n
  · let ks : Sector V (total n) := ⟨k, hkn⟩
    change sectorEmbed (total n) (EuclideanSpace.single ns z) ks.val = _
    rw [sectorEmbed_same]
    erw [PiLp.single_apply, lp.single_apply]
    have heq : ks = ns ↔ k = n := ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    simp only [Pi.single_apply, heq]
  · rw [sectorEmbed_other _ k hkn]
    erw [lp.single_apply]
    simp only [Pi.single_apply, ite_eq_right (by intro h; exact hkn (congrArg total h))]


/-- Completeness of the literal sectors gives the completed Hilbert direct sum. -/
theorem isHilbertSum : IsHilbertSum ℂ (SectorHilbert V) (sectorEmbed (V := V)) := by
  apply IsHilbertSum.mk sectorEmbed_orthogonal
  intro ψ hψ
  apply isClosed_closure.mem_of_tendsto (lp.hasSum_single (by norm_num) ψ)
  apply Filter.Eventually.of_forall
  intro s
  apply subset_closure
  exact Submodule.sum_mem _ fun n hn => Submodule.mem_iSup_of_mem (total n)
    (single_mem_sectorRange n (ψ n))

/-- The unitary occupation-to-number-sector representation, with no representation premise. -/
def sectorRepr : Hilbert V ≃ₗᵢ[ℂ] lp (SectorHilbert V) 2 :=
  isHilbertSum.linearIsometryEquiv

@[simp] theorem sectorRepr_symm_single (m : ℕ) (x : SectorHilbert V m) :
    sectorRepr.symm (lp.single 2 m x) = sectorEmbed m x :=
  isHilbertSum.linearIsometryEquiv_symm_apply_single x

/-- Literal sector reconstruction converges in occupation Hilbert norm. -/
theorem hasSum_sectorRepr (ψ : Hilbert V) :
    HasSum (fun m => sectorEmbed m (sectorRepr ψ m)) ψ := by
  simpa only [sectorRepr, LinearIsometryEquiv.symm_apply_apply] using
    isHilbertSum.hasSum_linearIsometryEquiv_symm (isHilbertSum.linearIsometryEquiv ψ)

/-- Sector decomposition preserves every individual occupation amplitude. -/
theorem sectorRepr_apply (ψ : Hilbert V) (m : ℕ) (n : Sector V m) :
    sectorRepr ψ m n = ψ n.val := by
  have h := ((hasSum_sectorRepr ψ).mapL (lp.evalCLM ℂ (fun _ : Occupation V => ℂ) 2 n.val))
  have hsingle : HasSum (fun k => sectorEmbed k (sectorRepr ψ k) n.val)
      (sectorRepr ψ m n) := by
    convert hasSum_single (f := fun k => sectorEmbed k (sectorRepr ψ k) n.val) m
      (fun k hk => sectorEmbed_other _ n.val (by rw [n.property]; exact hk.symm)) using 1
    simp
  exact hsingle.unique h

end AbPhLean.C143OccupationSectorSum
