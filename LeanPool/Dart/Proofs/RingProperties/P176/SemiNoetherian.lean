/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P176.Def
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD

/-! # Semi Noetherian -/

@[expose] public section

universe u

namespace DartLean

/-- **A semiprimitive ring is semi-Noetherian** — `J(R) = 0 ⟹ P176 R`, with no chain, finiteness
or commutativity hypothesis.

Given `0 ≠ N`, pick `0 ≠ x ∈ N`; since `J(R) = ⊥` is the infimum of the maximal *left* ideals
(`Ring.jacobson_eq_sInf_isMaximal`), some maximal left ideal `𝔪` misses `x`.  Then `N ⊓ 𝔪` is a
maximal submodule of `N`: it is proper (`x ∈ N ∖ 𝔪`), and if `N ⊓ 𝔪 ≤ M' ≤ N` with `M' ⊄ 𝔪` then
`𝔪 ⊔ M' = ⊤` by maximality, so every `w ∈ N` splits as `w = b + a` with `b ∈ 𝔪`, `a ∈ M'`, whence
`b = w - a ∈ N ⊓ 𝔪 ≤ M'` and `w ∈ M'`.  (This is the second isomorphism theorem
`N ⧸ (N ⊓ 𝔪) ≅ R ⧸ 𝔪` run by hand; note that no *right* multiplication is used, so it is genuinely
a statement about the left ideal `N`, not about two-sided ideals.)

This is the noncommutative form of the free positive lemma used in the `MP9` analysis in
`Meta.lean`, and it is what makes the `MP10` refutation there free: all the work moves to
*finding a bad centre*, since "the only ideals that can fail `P176` are the ones inside `J(R)`". -/
theorem P176_of_jacobson_eq_bot {R : Type u} [Ring R] (h : Ring.jacobson R = ⊥) :
    P176.left R := by
  dsimp [P176, RingProperty.left]
  intro N hN
  obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  have hxJ : x ∉ Ring.jacobson R := by
    rw [h]
    simpa using hx0
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf] at hxJ
  push Not at hxJ
  obtain ⟨m, hm, hxm⟩ := hxJ
  refine ⟨N ⊓ m, inf_le_left, ?_, ?_⟩
  · intro hEq
    exact hxm (hEq.ge hxN).2
  · intro M' h1 h2
    by_cases hle : M' ≤ m
    · exact Or.inl (le_antisymm (le_inf h2 hle) h1)
    · refine Or.inr (le_antisymm h2 fun w hw ↦ ?_)
      obtain ⟨q, hqM', hqm⟩ := IsConcreteLE.not_le_iff_exists.mp hle
      have hlt : m < m ⊔ M' :=
        lt_of_le_of_ne le_sup_left fun hc ↦ hqm (by rw [hc]; exact Submodule.mem_sup_right hqM')
      have hwmem : w ∈ m ⊔ M' := (hm.out.out.2 _ hlt) ▸ Submodule.mem_top
      obtain ⟨b, hb, a, ha, hba⟩ := Submodule.mem_sup.mp hwmem
      have hbN : b ∈ N := (eq_sub_of_add_eq hba) ▸ N.sub_mem hw (h2 ha)
      exact hba ▸ M'.add_mem (h1 ⟨hbN, hb⟩) ha

/-! ## Semi-Noetherianity descends from a separating family of quotients

The lemma below is the engine behind `MP6_P176`: unlike every other property in the
chain-condition family, semi-Noetherianity survives **arbitrary** products, because the covering
relation it asks for only ever has to be produced in *one* coordinate — all the other coordinates
are carried along unchanged, and it does not matter how many of them there are.
-/

/-- **A ring with a separating family of semi-Noetherian quotients is semi-Noetherian.**

Let `f i : R →+* S i` be surjective with `⋂ ker (f i) = 0` and each `S i` semi-Noetherian.  Given
`0 ≠ N ≤ R`, pick `0 ≠ x ∈ N` and an `i` with `f i x ≠ 0`, so `T := f i '' N` is a nonzero left
ideal of `S i`.  Take a maximal proper subideal `M < T` and pull it back:

    M₀ := N ⊓ (f i)⁻¹ M.

Then `f i '' M₀ = M` (surjectivity of `f i` onto `T` provides the preimages), so `M₀ ≠ N`, and for
`M₀ ≤ M' ≤ N` the image `f i '' M'` lies between `M` and `T`, hence is `M` — giving `M' ≤ M₀` — or
is `T`, in which case every `w ∈ N` differs from some `a ∈ M'` by an element of `ker (f i) ⊓ N ≤
M₀ ≤ M'`, giving `M' = N`.

This is a strict generalisation of `P176_of_jacobson_eq_bot`: there the family is
`R ↠ R ⧸ 𝔪` over the maximal left ideals, whose kernels meet in `J(R) = ⊥` and whose quotients are
simple, hence trivially semi-Noetherian.  (Nothing here is commutative or finite.) -/
theorem P176_of_surjective_family {R : Type u} [Ring R] {ι : Type*} {S : ι → Type u}
    [∀ i, Ring (S i)] (f : ∀ i, R →+* S i) (hsurj : ∀ i, Function.Surjective (f i))
    (hsep : ∀ x : R, x ≠ 0 → ∃ i, f i x ≠ 0) (hS : ∀ i, P176.left (S i)) :
    P176.left R := by
  dsimp [P176, RingProperty.left]
  intro N hN
  obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  obtain ⟨i, hi⟩ := hsep x hx0
  set T : Ideal (S i) := Ideal.map (f i) N with hT
  have hxT : f i x ∈ T := Ideal.mem_map_of_mem _ hxN
  have hTne : T ≠ ⊥ := fun hc => hi (by simpa [hc] using hxT)
  obtain ⟨M, hMT, hMne, hmax⟩ := hS i T hTne
  set M₀ : Ideal R := N ⊓ Ideal.comap (f i) M with hM₀
  -- The image of `M₀` is exactly `M`.
  have himg : Ideal.map (f i) M₀ = M := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun y hy => (Submodule.mem_inf.mp hy).2) ?_
    intro m hm
    obtain ⟨n, hnN, hn⟩ := (Ideal.mem_map_iff_of_surjective _ (hsurj i)).mp (hMT hm)
    have hnM₀ : n ∈ M₀ := Submodule.mem_inf.mpr ⟨hnN, by rw [Ideal.mem_comap, hn]; exact hm⟩
    exact hn ▸ Ideal.mem_map_of_mem _ hnM₀
  refine ⟨M₀, inf_le_left, ?_, ?_⟩
  · intro hc
    exact hMne (by rw [← himg, hc])
  · intro M' h1 h2
    have hle1 : M ≤ Ideal.map (f i) M' := himg ▸ Ideal.map_mono h1
    have hle2 : Ideal.map (f i) M' ≤ T := Ideal.map_mono h2
    rcases hmax (Ideal.map (f i) M') hle1 hle2 with hcase | hcase
    · refine Or.inl (le_antisymm (fun y hy => Submodule.mem_inf.mpr ⟨h2 hy, ?_⟩) h1)
      rw [Ideal.mem_comap, ← hcase]
      exact Ideal.mem_map_of_mem _ hy
    · refine Or.inr (le_antisymm h2 fun w hw => ?_)
      have hwT : f i w ∈ Ideal.map (f i) M' := by rw [hcase]; exact Ideal.mem_map_of_mem _ hw
      obtain ⟨a, haM', ha⟩ := (Ideal.mem_map_iff_of_surjective _ (hsurj i)).mp hwT
      have hsub : w - a ∈ M₀ := by
        refine Submodule.mem_inf.mpr ⟨N.sub_mem hw (h2 haM'), ?_⟩
        rw [Ideal.mem_comap, map_sub, ha, sub_self]
        exact M.zero_mem
      have hw' : w = (w - a) + a := by abel
      rw [hw']
      exact M'.add_mem (h1 hsub) haM'


end DartLean
