/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P68.Def
public import LeanPool.Dart.RingProperties.P69.Def
public import LeanPool.Dart.Proofs.RingProperties.P15.Def
public import LeanPool.Dart.Proofs.Regular.OreIBN

/-! # Database of Ring Theory logic entry 000186 -/

@[expose] public section

namespace DartLean

namespace T186

variable {R : Type*} [Ring R]

/-- **Left Ore domain + free ideal ⟹ principal ideal.** A basis of a left ideal `I ⊆ R` can
have at most one element: two distinct basis vectors `B i`, `B j` are nonzero elements of `R`,
so the left Ore condition provides `u ≠ 0` and `v` with `u * B i = v * B j`, i.e. a nontrivial
vanishing linear combination `u • B i + (-v) • B j = 0`, contradicting independence. A basis
with at most one element makes `I` either `⊥` or the span of that single element. -/
theorem principal_of_free_of_ore [IsDomain R]
    (hore : ∀ r s : R, s ≠ 0 → ∃ u v : R, u ≠ 0 ∧ u * r = v * s)
    (I : Ideal R) [Module.Free R I] : I.IsPrincipal := by
  classical
  set ι := Module.Free.ChooseBasisIndex R I with hι
  set B : Module.Basis ι R I := Module.Free.chooseBasis R I with hB
  -- Step 1: the index type is a subsingleton.
  have hsub : Subsingleton ι := by
    refine ⟨fun i j => ?_⟩
    by_contra hij
    have hBj : ((B j : I) : R) ≠ 0 := by
      simpa using (Submodule.coe_eq_zero (p := I)).not.mpr (B.ne_zero j)
    obtain ⟨u, v, hu, huv⟩ := hore ((B i : I) : R) ((B j : I) : R) hBj
    have hrel : u • B i + (-v) • B j = 0 := by
      apply Subtype.ext
      push_cast [Submodule.coe_smul, smul_eq_mul]
      rw [huv, neg_mul, add_neg_cancel]
    have hli := B.linearIndependent
    rw [linearIndependent_iff'] at hli
    have hsum : ∑ k ∈ ({i, j} : Finset ι), (if k = i then u else -v) • B k = 0 := by
      rw [Finset.sum_pair hij]
      simpa [hij, Ne.symm hij] using hrel
    have := hli {i, j} _ hsum i (by simp)
    exact hu (by simpa using this)
  -- Step 2: a basis with at most one element makes `I` principal.
  rcases isEmpty_or_nonempty ι with hemp | hne
  · have : Subsingleton I := Equiv.subsingleton B.repr.toEquiv
    exact ⟨⟨0, by rw [Submodule.eq_bot_of_subsingleton (p := I)]; simp⟩⟩
  · obtain ⟨i⟩ := hne
    refine ⟨⟨((B i : I) : R), ?_⟩⟩
    have hrange : Set.range B = {B i} :=
      Set.eq_singleton_iff_unique_mem.mpr
        ⟨⟨i, rfl⟩, by rintro x ⟨k, rfl⟩; rw [Subsingleton.elim k i]⟩
    have h1 : Submodule.span R (Set.range B) = (⊤ : Submodule R I) := B.span_eq
    have h2 := congrArg (Submodule.map I.subtype) h1
    rw [Submodule.map_span, hrange, Submodule.map_subtype_top] at h2
    simpa using h2.symm

end T186

variable {R : Type*} [Ring R]

/-- DART `LOG_000186`: *Bezout domain ↔ Ore domain and semifir*. -/
@[dart_ring_theorem]
theorem T186 : P68.left R ↔ P69.left R ∧ P15 R := by
  dsimp [P68, P69, P15, P44]
  constructor
  · rintro ⟨hdom, hbez⟩
    refine ⟨⟨hdom, ⟨?_⟩⟩, ⟨?_, ?_⟩⟩
    · -- The Ore set structure, chosen from the existence statement above.
      have hex : ∀ (r : R) (s : nonZeroDivisors R),
          ∃ p : R × nonZeroDivisors R, (p.2 : R) * r = p.1 * s := by
        intro r s
        obtain ⟨u, v, hu, huv⟩ :=
          exists_common_left_multiple_of_isBezout r (s : R) (nonZeroDivisors.ne_zero s.property)
        exact ⟨⟨v, ⟨u, mem_nonZeroDivisors_of_ne_zero hu⟩⟩, huv⟩
      exact
        { ore_right_cancel := fun r₁ r₂ s h => ⟨1, by
            simpa using mul_right_cancel₀ (nonZeroDivisors.ne_zero s.property) h⟩
          oreNum := fun r s => (hex r s).choose.1
          oreDenom := fun r s => (hex r s).choose.2
          ore_eq := fun r s => (hex r s).choose_spec }
    · -- Every f.g. (indeed every principal) ideal of a domain is free.
      intro I hI
      obtain ⟨d, hd⟩ := IsBezout.isPrincipal_of_FG I hI
      subst hd
      rcases eq_or_ne d 0 with rfl | hd0
      · rw [Submodule.span_zero_singleton]; infer_instance
      · exact Module.Free.of_equiv (LinearEquiv.toSpanNonzeroSingleton R R d hd0)
    · -- Invariant basis number: a left Bezout domain is left Ore, hence embeds in its
      -- division ring of left fractions `R[R⁰⁻¹]`, and IBN pulls back along that ring
      -- hom.  No flatness or base change is needed: IBN is a statement about matrices.
      exact @invariantBasisNumber_of_isBezout_isDomain R _ hdom hbez
  · rintro ⟨⟨hdom, ⟨hore⟩⟩, hfree, hibn⟩
    refine ⟨hdom, ⟨fun I hI => ?_⟩⟩
    have := hdom
    have := hore
    have : Module.Free R I := hfree I hI
    -- Unpack Mathlib's `OreSet` (which is the *left* Ore condition, matching this repo's
    -- left-handed convention) into the plain existence statement the helper lemma wants.
    have hore' : ∀ r s : R, s ≠ 0 → ∃ u v : R, u ≠ 0 ∧ u * r = v * s := by
      intro r s hs
      refine ⟨OreLocalization.oreDenom r ⟨s, mem_nonZeroDivisors_of_ne_zero hs⟩,
        OreLocalization.oreNum r ⟨s, mem_nonZeroDivisors_of_ne_zero hs⟩,
        nonZeroDivisors.ne_zero
          (OreLocalization.oreDenom r ⟨s, mem_nonZeroDivisors_of_ne_zero hs⟩).property,
        OreLocalization.ore_eq r ⟨s, mem_nonZeroDivisors_of_ne_zero hs⟩⟩
    exact T186.principal_of_free_of_ore hore' I

end DartLean
