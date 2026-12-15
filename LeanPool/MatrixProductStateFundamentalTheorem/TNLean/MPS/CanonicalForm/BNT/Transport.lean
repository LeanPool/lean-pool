/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.CanonicalForm.Definitions
public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.CanonicalForm.PhysicalReindex

/-!
# Transport of bases of normal tensors

This module records two invariances of the CPSV16 basis-of-normal-tensors predicate:
the represented tensor may be replaced by one with the same positive-length matrix product
vectors, and the finite family of normal tensors may be relabelled.

## Main results

* `MPSTensor.IsBasisOfNormalTensors.of_sameMPV₂Pos`: transport along equality of all
  positive-length matrix product vectors.
* `MPSTensor.IsBasisOfNormalTensors.reindex`: relabel a basis along an equivalence of finite
  label types.

These invariances concern the definition in arXiv:1606.00608, lines 271--274.
-/

@[expose] public section

open MPTensor

open scoped BigOperators

namespace MPSTensor

variable {α β₁ β₂ : Type*} [Fintype α] [Fintype β₁] [DecidableEq β₁]
  [Fintype β₂] [DecidableEq β₂] {g g₁ g₂ : ℕ}

/-- A basis of normal tensors remains such after replacing the represented tensor by one with
the same matrix product vectors at every positive length.

This transports the spanning clause in arXiv:1606.00608, lines 271--274; normality and eventual
linear independence concern only the basis family and are unchanged. -/
theorem IsBasisOfNormalTensors.of_sameMPV₂Pos
    {A : MPTensor α β₁} {B : MPTensor α β₂}
    {basis : (j : Fin g) → Σ Dj : ℕ, MPTensor α (Fin Dj)}
    (hBNT : IsBasisOfNormalTensors A basis) (hAB : SameMPV₂Pos A B) :
    IsBasisOfNormalTensors B basis := by
  refine ⟨hBNT.blocks_normal, ?_, hBNT.eventually_li⟩
  intro N hN
  obtain ⟨c, hc⟩ := hBNT.spans_mpv N hN
  exact ⟨c, fun σ ↦ (hAB N hN σ).symm.trans (hc σ)⟩

/-- Relabelling a finite basis of normal tensors preserves its defining spanning and eventual
linear-independence properties.

This is the label-invariance of the definition in arXiv:1606.00608, lines 271--274. -/
theorem IsBasisOfNormalTensors.reindex
    {A : MPTensor α β₁} {basis : (j : Fin g₂) → Σ Dj : ℕ, MPTensor α (Fin Dj)}
    (hBNT : IsBasisOfNormalTensors A basis) (e : Fin g₁ ≃ Fin g₂) :
    IsBasisOfNormalTensors A (fun j ↦ basis (e j)) := by
  refine ⟨fun j ↦ hBNT.blocks_normal (e j), ?_, ?_⟩
  · intro N hN
    obtain ⟨c, hc⟩ := hBNT.spans_mpv N hN
    refine ⟨c ∘ e, fun σ ↦ ?_⟩
    rw [hc σ]
    exact (Equiv.sum_comp e (fun j ↦ c j * mpv (basis j).2 σ)).symm
  · obtain ⟨N₀, hLI⟩ := hBNT.eventually_li
    refine ⟨N₀, fun N hN ↦ ?_⟩
    change LinearIndependent ℂ
      ((fun j : Fin g₂ ↦ mpvState (α := α) (basis j).2 N) ∘ e)
    exact (linearIndependent_equiv e).mpr (hLI N hN)

/-- A bijective relabelling of the physical alphabet preserves a basis of normal tensors.

The three clauses of arXiv:1606.00608, lines 271--274, are invariant: normality, the spanning
identities read at relabelled configurations, and linear independence of the relabelled states. -/
theorem IsBasisOfNormalTensors.reindexPhysical {α' : Type*} [Fintype α']
    {A : MPTensor α β₁} {basis : (j : Fin g) → Σ Dj : ℕ, MPTensor α (Fin Dj)}
    (hBNT : IsBasisOfNormalTensors A basis) (e : α' ≃ α) :
    IsBasisOfNormalTensors (Kraus.reindexPhysical e A)
      (fun j ↦ ⟨(basis j).1, Kraus.reindexPhysical e (basis j).2⟩) := by
  refine ⟨fun j ↦ (hBNT.blocks_normal j).reindexPhysical e, ?_, ?_⟩
  · intro N hN
    obtain ⟨c, hc⟩ := hBNT.spans_mpv N hN
    exact ⟨c, fun σ ↦ by simpa only [mpv_reindexPhysical] using hc fun n ↦ e (σ n)⟩
  · obtain ⟨N₀, hLI⟩ := hBNT.eventually_li
    exact ⟨N₀, fun N hN ↦
      linearIndependent_mpvState_reindexPhysical_equiv e (fun j ↦ (basis j).2) (hLI N hN)⟩

end MPSTensor
