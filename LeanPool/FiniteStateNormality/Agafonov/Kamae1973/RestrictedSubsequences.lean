/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.LimitProfiles
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Restricted subsequences

Compactness of a real interval supplies a common convergent subsequence after
restricting the natural-number clock to an infinite set.  The resulting
sequence limit is then expressed on `atTop` intersected with the principal
filter of the selected range.  This is the subsequence step used in the proof
of Kamae (1973), statement (4.9), pp. 142–147.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology

noncomputable section

/-- Convergence along a strictly increasing enumeration gives convergence on
`atTop` restricted to its range.  This is the filter form of the common
subsequence step in Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem tendsto_on_range_of_strictMono
    {α : Type*} [TopologicalSpace α] {f : ℕ → α} {a : α}
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hlim : Tendsto (fun k => f (ψ k)) atTop (𝓝 a)) :
    Tendsto f (atTop ⊓ principal (Set.range ψ)) (𝓝 a) := by
  rw [Filter.tendsto_def]
  intro U hU
  have hcomp := hlim.eventually hU
  rcases eventually_atTop.1 hcomp with ⟨K, hK⟩
  have htail : Set.Ici (ψ K) ∈ atTop := Ici_mem_atTop (ψ K)
  have htail' : Set.Ici (ψ K) ∈ atTop ⊓ principal (Set.range ψ) :=
    mem_inf_of_left htail
  have hrange : Set.range ψ ∈ atTop ⊓ principal (Set.range ψ) :=
    mem_inf_of_right (mem_principal_self (Set.range ψ))
  refine mem_of_superset (inter_mem htail' hrange) ?_
  rintro N ⟨hN, hNr⟩
  rcases hNr with ⟨k, rfl⟩
  exact hK k ((hψ.le_iff_le).mp hN)

/-- An eventually interval-valued real sequence on an infinite set has an
infinite subset along which it converges to a point of that interval.  This is
the common bounded-density/profile subsequence step in Kamae (1973), statement
(4.9), pp. 142–147. -/
theorem exists_tendsto_on_infinite_subset
    {f : ℕ → ℝ} {S : Set ℕ} (hS : S.Infinite)
    {a b : ℝ} (_hab : a ≤ b)
    (hf : ∀ᶠ n : ℕ in Filter.atTop ⊓ Filter.principal S,
      f n ∈ Set.Icc a b) :
    ∃ S' : Set ℕ, S' ⊆ S ∧ S'.Infinite ∧
      ∃ r : ℝ, r ∈ Set.Icc a b ∧
        Filter.Tendsto f (Filter.atTop ⊓ Filter.principal S') (𝓝 r) := by
  classical
  have hset : {n : ℕ | n ∈ S}.Infinite := by
    simpa using hS
  let enum : ℕ → ℕ := Nat.nth (fun n => n ∈ S)
  have henum_mono : StrictMono enum := Nat.nth_strictMono hset
  have henum_mem (k : ℕ) : enum k ∈ S := by
    dsimp [enum]
    exact Nat.nth_mem_of_infinite hset k
  have hbounded :
      ∀ᶠ k : ℕ in atTop, f (enum k) ∈ Set.Icc a b := by
    have hrestricted :
        ∀ᶠ n : ℕ in atTop, n ∈ S → f n ∈ Set.Icc a b :=
      eventually_inf_principal.1 hf
    have hcomposed :
        ∀ᶠ k : ℕ in atTop,
          enum k ∈ S → f (enum k) ∈ Set.Icc a b :=
      henum_mono.tendsto_atTop.eventually hrestricted
    exact hcomposed.mono fun k hk => hk (henum_mem k)
  obtain ⟨r, hr, φ, hφ, hlim⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc a b)).tendsto_subseq'
      hbounded.frequently
  let ψ : ℕ → ℕ := enum ∘ φ
  have hψ_mono : StrictMono ψ := henum_mono.comp hφ
  have hψ_mem (k : ℕ) : ψ k ∈ S := by
    simpa only [ψ, Function.comp_apply] using henum_mem (φ k)
  have hψ_limit : Tendsto (fun k => f (ψ k)) atTop (𝓝 r) := hlim
  refine ⟨Set.range ψ, ?_, Set.infinite_range_of_injective hψ_mono.injective,
    r, hr, ?_⟩
  · rintro n ⟨k, rfl⟩
    exact hψ_mem k
  · exact tendsto_on_range_of_strictMono hψ_mono hψ_limit

/-- Restricting the cutoff set preserves convergence on its principal-filter
restriction.  This is the subset-stability used when synchronizing the common
subsequences in Kamae (1973), statement (4.9), pp. 142–147. -/
theorem tendsto_on_smaller_infinite_subset
    {α : Type*} [TopologicalSpace α] {f : ℕ → α} {a : α}
    {S S' : Set ℕ}
    (h : Filter.Tendsto f (Filter.atTop ⊓ Filter.principal S) (𝓝 a))
    (hsub : S' ⊆ S) :
    Filter.Tendsto f (Filter.atTop ⊓ Filter.principal S') (𝓝 a) := by
  exact h.mono_left
    (inf_le_inf_left Filter.atTop (principal_mono.mpr hsub))

end

end Agafonov.Kamae1973
