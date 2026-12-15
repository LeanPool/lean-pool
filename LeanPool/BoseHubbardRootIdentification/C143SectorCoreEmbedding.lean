/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143NumberSectorFidelity
public import LeanPool.BoseHubbardRootIdentification.C143WeightedCoreCommutators

/-! Canonical inclusion of an exact finite number sector into the accepted
uncapped finite-support occupation core, with the same normalized l2 norm. -/

@[expose] public section

noncomputable section
open scoped BigOperators
namespace AbPhLean.C143LiteralNumberSectors
open C143UncappedLadderCore
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Include a sector vector by its unchanged occupation coefficients. -/
def sectorCore (m : ℕ) : SectorHilbert V m →ₗ[ℂ] Core V where
  toFun x := ∑ n : Sector V m, Finsupp.single n.val (x n)
  map_add' x y := by
    simp only [PiLp.add_apply, Finsupp.single_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [PiLp.smul_apply, Finsupp.smul_single, Finset.smul_sum, RingHom.id_apply]

@[simp] theorem sectorCore_same {m : ℕ} (x : SectorHilbert V m) (n : Sector V m) :
    sectorCore m x n.val = x n := by
  change (∑ k : Sector V m, Finsupp.single k.val (x k)) n.val = x n
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single n]
  · simp
  · intro k hk hkn
    have hval : k.val ≠ n.val := fun h => hkn (Subtype.ext h)
    simp [hval]
  · simp

@[simp] theorem sectorCore_other {m : ℕ} (x : SectorHilbert V m)
    (n : Occupation V) (hn : total n ≠ m) : sectorCore m x n = 0 := by
  have hnot (k : Sector V m) : k.val ≠ n := by
    intro h
    exact hn (h ▸ k.property)
  simp [sectorCore, Finsupp.finsetSum_apply, hnot]

/-- The inclusion is exactly extension along the injective occupation labels. -/
theorem sectorCore_eq_embDomain {m : ℕ} (x : SectorHilbert V m) :
    sectorCore m x =
      (Finsupp.equivFunOnFinite.symm x.ofLp).embDomain
        (⟨Subtype.val, Subtype.val_injective⟩ : Sector V m ↪ Occupation V) := by
  ext n
  by_cases hn : total n = m
  · let ns : Sector V m := ⟨n, hn⟩
    have h := Finsupp.embDomain_apply_self
      (f := (⟨Subtype.val, Subtype.val_injective⟩ : Sector V m ↪ Occupation V))
      (Finsupp.equivFunOnFinite.symm x.ofLp) ns
    change sectorCore m x ns.val = _
    rw [sectorCore_same]
    exact h.symm
  · rw [sectorCore_other x n hn]
    symm
    apply Finsupp.embDomain_of_notMem_range
    rintro ⟨k, rfl⟩
    exact hn k.property

/-- No finite-dimensional norm convention has changed: both sides are the
sum of squared normalized occupation amplitudes. -/
theorem sectorCore_sqNorm {m : ℕ} (x : SectorHilbert V m) :
    sqNorm (sectorCore m x) = ‖x‖^2 := by
  rw [sectorCore_eq_embDomain]
  unfold sqNorm qform
  rw [Finsupp.sum_embDomain]
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp only [one_mul, Finsupp.coe_equivFunOnFinite_symm]
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro n hn
  exact Complex.normSq_eq_norm_sq (x n)

theorem sectorCore_coreNorm {m : ℕ} (x : SectorHilbert V m) :
    coreNorm (sectorCore m x) = ‖x‖ := by
  rw [coreNorm, sectorCore_sqNorm, Real.sqrt_sq (norm_nonneg x)]

theorem sectorCore_injective (m : ℕ) : Function.Injective (sectorCore (V := V) m) := by
  intro x y h
  apply WithLp.ofLp_injective
  funext n
  exact (sectorCore_same x n).symm.trans
    ((congrArg (fun ψ : Core V => ψ n.val) h).trans (sectorCore_same y n))

end AbPhLean.C143LiteralNumberSectors
