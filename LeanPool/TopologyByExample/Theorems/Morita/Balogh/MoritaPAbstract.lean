/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.Morita.Balogh.Omega1Top

/-!
# A criterion for Morita P-spaces on `C × ω₁` (Balogh's Lemma 2.3)

Let `C` be a set and let `t` be a topology on `C × ω₁`; it need not be the product topology (no
topology on `C` is assumed). Suppose that

* (orderly) for every `t`-open set `U` and every `c : C`, the column trace
  `{μ | (c, μ) ∈ U}` is open in the order topology of `ω₁`, and
* (Gδ) for every `Y ⊆ C`, the set `Y × ω₁` is the intersection of countably many `t`-open sets.

Then `(C × ω₁, t)` is a Morita P-space (`isMoritaPSpace_of_orderly_of_isGδ`).

The proof follows Z. Balogh's proof of Lemma 2.3. Given an increasing family `U σ` of open sets
indexed by finite sequences, put `Y σ := {c | {c} × ω₁ ⊆ U σ}`. Applying (Gδ) to the complement
of `Y σ` writes `Y σ × ω₁` as a countable union of closed sets `K σ j`. Then
`F σ := ⋃ {K τ j | τ a prefix of σ, j ≤ |σ|}` is a finite union of closed sets, hence closed,
and lies in `U σ` by monotonicity. If the sets `U (ψ ↾ n)` cover the space, then on each column
`{c} × ω₁` they trace an increasing sequence of open sets covering `ω₁`; by countable compactness
of `ω₁` (`exists_eq_univ_of_monotone` in `Balogh.Omega1Top`) one of them is the whole column,
and the sets `F (ψ ↾ n)` then cover the column too. This is a routine abstraction of the
published argument, not a new result.

## References

* Z. Balogh, Nonshrinking open covers and K. Morita's duality conjectures, Topology Appl. 115
  (2001) 333–341, Definition 2.2 and Lemma 2.3.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set Topology

namespace TopologyByExample.Morita.Balogh

/-- The initial segments of an infinite sequence increase in the prefix order. -/
theorem ofFn_isPrefix_ofFn {I : Type} (ψ : ℕ → I) {n m : ℕ} (h : n ≤ m) :
    (List.ofFn fun i : Fin n => ψ i) <+: List.ofFn fun i : Fin m => ψ i := by
  induction m, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ m _ ih =>
    refine ih.trans ?_
    rw [List.ofFn_succ', List.concat_eq_append]
    exact List.prefix_append _ _

/-- **Balogh's Lemma 2.3, abstract form.** Let `t` be a topology on `C × ω₁` (not necessarily the
product topology) such that every `t`-open set traces on each column `{c} × ω₁` to a set open in
the order topology of `ω₁`, and such that `Y × ω₁` is a countable intersection of `t`-open sets
for every `Y ⊆ C`. Then `(C × ω₁, t)` is a Morita P-space. -/
theorem isMoritaPSpace_of_orderly_of_isGδ {C : Type} (t : TopologicalSpace (C × Omega1))
    (horderly : ∀ U : Set (C × Omega1), IsOpen[t] U → ∀ c : C, IsOpen {μ | (c, μ) ∈ U})
    (hGδ : ∀ Y : Set C, ∃ G : ℕ → Set (C × Omega1),
      (∀ n, IsOpen[t] (G n)) ∧ ⋂ n, G n = Y ×ˢ univ) :
    @IsMoritaPSpace (C × Omega1) t := by
  intro I U hU hmono
  -- `Y σ`: the columns contained in `U σ`.
  set Y : List I → Set C := fun σ ↦ {c | ∀ μ, (c, μ) ∈ U σ} with hY
  -- Each `Y σ × ω₁` is a countable union of closed sets.
  have hK : ∀ σ, ∃ K : ℕ → Set (C × Omega1),
      (∀ j, IsClosed[t] (K j)) ∧ ⋃ j, K j = Y σ ×ˢ univ := by
    intro σ
    obtain ⟨G, hGo, hG⟩ := hGδ (Y σ)ᶜ
    refine ⟨fun j ↦ (G j)ᶜ, fun j ↦ @IsOpen.isClosed_compl _ t _ (hGo j), ?_⟩
    rw [← compl_iInter, hG]
    ext ⟨c, μ⟩
    simp
  choose K hKc hKU using hK
  have hKsub : ∀ σ j, K σ j ⊆ U σ := by
    intro σ j x hx
    have hx' : x ∈ Y σ ×ˢ univ := hKU σ ▸ mem_iUnion.2 ⟨j, hx⟩
    exact hx'.1 x.2
  refine ⟨fun σ ↦ ⋃ τ ∈ {τ | τ <+: σ}, ⋃ j ∈ Iic σ.length, K τ j, fun σ ↦ ⟨?_, ?_⟩, ?_⟩
  · -- `F σ` is a finite union of closed sets.
    have hfin : {τ | τ <+: σ}.Finite :=
      σ.inits.finite_toSet.subset fun τ h ↦ (List.mem_inits τ σ).2 h
    exact @Set.Finite.isClosed_biUnion _ _ t _ _ hfin fun τ _ ↦
      @Set.Finite.isClosed_biUnion _ _ t _ _ (finite_Iic _) fun j _ ↦ hKc τ j
  · -- `F σ ⊆ U σ` by monotonicity.
    simp only [iUnion_subset_iff]
    intro τ hτ j _
    exact (hKsub τ j).trans (hmono τ σ hτ)
  · -- The covering property, via countable compactness of each column.
    intro ψ hcov
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨c, μ⟩ := x
    set V : ℕ → Set Omega1 := fun n ↦ {ν | (c, ν) ∈ U (List.ofFn fun i : Fin n => ψ i)}
    have hVo : ∀ n, IsOpen (V n) := fun n ↦ horderly _ (hU _) c
    have hVm : Monotone V := fun n m h ν hν ↦ hmono _ _ (ofFn_isPrefix_ofFn ψ h) hν
    have hVc : ⋃ n, V n = univ := by
      refine eq_univ_of_forall fun ν ↦ ?_
      have : (c, ν) ∈ ⋃ n, U (List.ofFn fun i : Fin n => ψ i) := hcov ▸ mem_univ _
      simpa [V] using this
    obtain ⟨m, hm⟩ := exists_eq_univ_of_monotone hVo hVm hVc
    have hcY : c ∈ Y (List.ofFn fun i : Fin m => ψ i) := fun ν ↦ by
      have : ν ∈ V m := hm ▸ mem_univ ν
      exact this
    have hxK : (c, μ) ∈ ⋃ j, K (List.ofFn fun i : Fin m => ψ i) j := by
      rw [hKU]
      exact ⟨hcY, mem_univ _⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hxK
    refine mem_iUnion.2 ⟨max j m, ?_⟩
    simp only [mem_iUnion, mem_ofPred_eq, mem_Iic, List.length_ofFn]
    exact ⟨_, ofFn_isPrefix_ofFn ψ (le_max_right j m), j, le_max_left j m, hj⟩

end TopologyByExample.Morita.Balogh
