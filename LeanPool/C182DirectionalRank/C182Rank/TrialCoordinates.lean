/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! A finite-dimensional trial space cannot be separated by fewer coordinates. -/

@[expose] public section
noncomputable section
namespace C182Rank
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem exists_nonzero_vanishing_coordinates (b : HilbertBasis ι ℂ H)
    (V : Submodule ℂ H) (s : Finset ι) (hlt : s.card < Module.finrank ℂ V) :
    ∃ v ∈ V, v ≠ (0 : H) ∧ ∀ i ∈ s, b.repr v i = 0 := by
  classical
  let L : V →ₗ[ℂ] (s → ℂ) :=
    LinearMap.pi fun i => ((innerSL ℂ (b i)).toLinearMap.comp V.subtype)
  have hnot : ¬ Function.Injective L := by
    intro h
    have hdim := LinearMap.finrank_le_finrank_of_injective h
    have hle : Module.finrank ℂ V ≤ s.card := by simpa using hdim
    exact (not_le_of_gt hlt) hle
  have hx : ∃ v : V, v ≠ 0 ∧ L v = 0 := by
    by_contra! hn
    apply hnot
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro z hz
    by_contra hz'
    exact hn z hz' (LinearMap.mem_ker.mp hz)
  obtain ⟨v, hv, hvL⟩ := hx
  refine ⟨v, v.property, ?_, ?_⟩
  · intro h
    exact hv (Subtype.ext h)
  · intro i hi
    rw [b.repr_apply_apply]
    exact congrFun hvL ⟨i, hi⟩

end C182Rank
