/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.RestrictedSubsequences
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SelectorCounts

/-!
# Limit profiles along selector images

This file transports empirical convergence between the selected clock and the
physical cutoffs in the selector image.  It is the image-subsequence step in
Kamae (1973), statement (4.9), pp. 142–147.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology

noncomputable section

/-- A strictly increasing selector maps every infinite set of selected indices
to an infinite set of physical cutoffs.  This is the image-infinitude step in
Kamae (1973), statement (4.9), pp. 142–147. -/
theorem image_infinite_of_strictMono (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {S : Set ℕ} (hS : S.Infinite) :
    (τ '' S).Infinite := by
  exact (Set.infinite_image_iff hτ.injective.injOn).2 hS

/-- A limit profile along physical cutoffs in `τ '' S` gives coordinatewise
convergence when the same empirical laws are read on the selected clock `S`.
This is the clock-change step in Kamae (1973), statement (4.9), pp. 142–147. -/
theorem isLimitProfile_comp_image
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {S : Set ℕ} {μ : BlockFamily C}
    (hμ : IsLimitProfile x (τ '' S) μ) :
    ∀ (n : ℕ) (w : Fin n → C),
      Filter.Tendsto (fun N => empiricalLaw x (τ N) n w)
        (Filter.atTop ⊓ Filter.principal S) (𝓝 (μ.law n w)) := by
  intro n w
  rw [Filter.tendsto_def]
  intro U hU
  have hrestricted :
      ∀ᶠ N : ℕ in Filter.atTop,
        N ∈ τ '' S → empiricalLaw x N n w ∈ U :=
    eventually_inf_principal.1 ((hμ.2 n w).eventually hU)
  have hcomposed :
      ∀ᶠ N : ℕ in Filter.atTop,
        τ N ∈ τ '' S → empiricalLaw x (τ N) n w ∈ U :=
    hτ.tendsto_atTop.eventually hrestricted
  exact eventually_inf_principal.2 <|
    hcomposed.mono fun N hN hNS => hN ⟨N, hNS, rfl⟩

/-- Every infinite set of selected indices has an infinite subset whose image
supports an ordinary physical-cutoff limit profile.  This is the synchronized
profile extraction in Kamae (1973), statement (4.9), pp. 142–147. -/
theorem exists_image_limitProfile_subset
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {S : Set ℕ} (hS : S.Infinite) :
    ∃ S' : Set ℕ, S' ⊆ S ∧ S'.Infinite ∧
      ∃ μ : BlockFamily C, IsLimitProfile x (τ '' S') μ := by
  have himage : (τ '' S).Infinite :=
    image_infinite_of_strictMono τ hτ hS
  obtain ⟨T, hTsub, μ, hμ⟩ :=
    Agafonov.exists_isLimitProfile_subset x (τ '' S) himage
  let S' : Set ℕ := {j | j ∈ S ∧ τ j ∈ T}
  have hS'sub : S' ⊆ S := by
    intro j hj
    change j ∈ S ∧ τ j ∈ T at hj
    exact hj.1
  have himage_eq : τ '' S' = T := by
    ext N
    constructor
    · rintro ⟨j, hj, rfl⟩
      change j ∈ S ∧ τ j ∈ T at hj
      exact hj.2
    · intro hN
      rcases hTsub hN with ⟨j, hjS, rfl⟩
      refine ⟨j, ?_, rfl⟩
      change j ∈ S ∧ τ j ∈ T
      exact ⟨hjS, hN⟩
  have hS'inf : S'.Infinite := by
    intro hfinite
    exact hμ.1 (by
      rw [← himage_eq]
      exact hfinite.image τ)
  refine ⟨S', hS'sub, hS'inf, μ, ?_⟩
  rw [himage_eq]
  exact hμ

end

end Agafonov.Kamae1973
