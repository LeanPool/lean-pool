/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Socle.Brauer

public import LeanPool.Dart.Proofs.RingProperties.P177.Def
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.Positivity.Finset

/-! # The Loewy (socle) filtration of a semi-Artinian ring

An *ordinal-indexed* socle series
is awkward to build and to use in Lean.  This file replaces it by the Zorn-style induction
principle that every transfinite Loewy induction is really using:

> a predicate on two-sided ideals which holds at `⊥`, passes to sups of chains, and can always be
> pushed strictly upwards out of a proper two-sided ideal, holds at `⊤`.

(`semiArtinian_induction`.)  The semi-Artinian hypothesis enters only in the *step*, through the
two ways of moving up one layer out of a proper two-sided ideal `I` — after passing to `R ⧸ I`,
either the Jacobson radical is nonzero (and it is nil, `T555`), or it is zero and then the socle
is a nonzero two-sided ideal all of whose elements are von Neumann regular (Brauer's lemma).
Those are `socle_ne_bot_of_semiArtinian`, `isTwoSided_socle`,
`DartLean.Goldie.semiprime_of_jacobson_eq_bot` and `exists_mul_mul_self_of_mem_socle` below.

The same machinery is what `T563` runs on, and it is the gap recorded for `T557`/`T553`.
-/

@[expose] public section

universe u

namespace DartLean



section Socle

variable {R : Type u} [Ring R]

/-- **The socle is a two-sided ideal.**  Right multiplication by `b` is an endomorphism of `R` as
a left module, and it maps atoms to atoms or to `⊥` (`IsAtom.map_of_ne_bot`). -/
instance isTwoSided_socle : (Ring.socle R).IsTwoSided := by
  refine ⟨fun b hx => ?_⟩
  have key : Ring.socle R ≤ Submodule.comap (LinearMap.toSpanSingleton R R b) (Ring.socle R) := by
    conv_lhs => rw [socle_eq_sSup_atoms]
    refine sSup_le fun p hp => ?_
    rw [← Submodule.map_le_iff_le_comap]
    by_cases hb : Submodule.map (LinearMap.toSpanSingleton R R b) p = ⊥
    · rw [hb]; exact bot_le
    · rw [socle_eq_sSup_atoms]
      exact le_sSup (IsAtom.map_of_ne_bot hp _ hb)
  simpa [toSpanSingleton_apply_mul] using key hx

/-- **A nontrivial semi-Artinian ring has nonzero socle**: `P177` applied to `N = ⊥` produces an
atom of the ideal lattice. -/
theorem socle_ne_bot_of_semiArtinian [Nontrivial R] (hsa : P177.left R) : Ring.socle R ≠ ⊥ := by
  obtain ⟨M, -, hMne, hmin⟩ := hsa ⊥ bot_ne_top
  have hatom : IsAtom M := ⟨hMne, fun b hb => (hmin b bot_le hb.le).resolve_right hb.ne⟩
  intro h
  have hle : M ≤ Ring.socle R := by rw [socle_eq_sSup_atoms]; exact le_sSup hatom
  exact hMne (le_bot_iff.mp (h ▸ hle))

/-- **Every element of the socle of a semiprime ring is von Neumann regular.**

`R ∙ x` is a semisimple submodule (it sits inside the socle), so it is a *finite* supremum of
minimal left ideals, which by Brauer's lemma (`exists_isIdempotentElem_biSup`) is `R ∙ e` for an
idempotent `e`.  Then `x = x * e` and `e = c * x` give `x * c * x = x`. -/
theorem exists_mul_mul_self_of_mem_socle
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0) {x : R} (hx : x ∈ Ring.socle R) :
    ∃ c : R, x * c * x = x := by
  classical
  set N : Ideal R := Ideal.span {x} with hN
  have hxN : x ∈ N := Ideal.mem_span_singleton_self x
  have hNle : N ≤ Ring.socle R := by rw [hN, Ideal.span_le]; simpa using hx
  -- `N` is semisimple, being a submodule of the semisimple module `socle R`
  have hNss : IsSemisimpleModule R N :=
    IsSemisimpleModule.of_injective (Submodule.inclusion hNle)
      (Submodule.inclusion_injective hNle)
  -- hence a supremum of simple left ideals of `R`, all contained in `N`
  set T : Set (Ideal R) := {p : Ideal R | IsAtom p ∧ p ≤ N} with hT
  have hNsup : N ≤ sSup T := by
    have h : Submodule.map N.subtype (sSup {m : Submodule R ↥N | IsSimpleModule R m}) = N := by
      rw [IsSemisimpleModule.sSup_simples_eq_top, Submodule.map_top, Submodule.range_subtype]
    conv_lhs => rw [← h]
    rw [sSup_eq_iSup', Submodule.map_iSup]
    refine iSup_le fun p => le_sSup ⟨?_, ?_⟩
    · have : IsSimpleModule R p.val := p.property
      rw [← isSimpleModule_iff_isAtom]
      exact IsSimpleModule.congr
        (Submodule.equivMapOfInjective N.subtype N.injective_subtype p.val).symm
    · exact Submodule.map_subtype_le _ _
  obtain ⟨s, hs1, hs2⟩ := Submodule.mem_sSup_iff_exists_finset.mp (hNsup hxN)
  obtain ⟨e, he, hspan⟩ := exists_isIdempotentElem_biSup hsemi s fun p hp => (hs1 hp).1
  have hsN : (⨆ p ∈ s, p) ≤ N := iSup₂_le fun p hp => (hs1 hp).2
  have hNe : N = Ideal.span {e} := by
    refine le_antisymm ?_ (hspan ▸ hsN)
    rw [hN, Ideal.span_le]
    simpa using hspan ▸ hs2
  obtain ⟨u, hu⟩ := mem_span_singleton_iff.mp (hNe ▸ hxN : x ∈ Ideal.span {e})
  obtain ⟨c, hc⟩ := mem_span_singleton_iff.mp (hNe ▸ Ideal.mem_span_singleton_self e : e ∈ N)
  refine ⟨c, ?_⟩
  have hxe : x * e = x := by rw [← hu, mul_assoc, he.eq]
  rw [mul_assoc, hc, hxe]

end Socle

section Quotient

variable {R : Type u} [Ring R]

/-- **Semi-Artinianness passes to quotients**, by the order isomorphism between the ideals of
`R ⧸ I` and the ideals of `R` above `I`. -/
theorem p177_quotient (I : Ideal R) [I.IsTwoSided] (hsa : P177.left R) :
    P177.left (R ⧸ I) := by
  have hsurj := Ideal.Quotient.mk_surjective (I := I)
  intro N hN
  set f := Ideal.Quotient.mk I
  have hmapcomap : ∀ K : Ideal (R ⧸ I), Ideal.map f (Ideal.comap f K) = K := fun K =>
    Ideal.map_comap_of_surjective f hsurj K
  have hker : Ideal.comap f (⊥ : Ideal (R ⧸ I)) = I := by
    rw [← RingHom.ker_eq_comap_bot]; exact Ideal.mk_ker
  have hcomapmap : ∀ J : Ideal R, I ≤ J → Ideal.comap f (Ideal.map f J) = J := by
    intro J hJ
    rw [Ideal.comap_map_of_surjective f hsurj, hker, sup_eq_left.mpr hJ]
  have hIle : I ≤ Ideal.comap f N := fun z hz => by
    simp only [Ideal.mem_comap]
    rw [show f z = 0 from (Ideal.Quotient.eq_zero_iff_mem).mpr hz]
    exact N.zero_mem
  have hNtop : Ideal.comap f N ≠ ⊤ := by
    intro h
    exact hN (by rw [← hmapcomap N, h, Ideal.map_top])
  obtain ⟨M, hle, hne, hmin⟩ := hsa _ hNtop
  refine ⟨Ideal.map f M, ?_, ?_, ?_⟩
  · rw [← hmapcomap N]; exact Ideal.map_mono hle
  · intro hcon
    exact hne (by rw [← hcomapmap M (hIle.trans hle), hcon])
  · intro M' hNM' hM'M
    have h1 : Ideal.comap f N ≤ Ideal.comap f M' := Ideal.comap_mono hNM'
    have h2 : Ideal.comap f M' ≤ M := by
      rw [← hcomapmap M (hIle.trans hle)]
      exact Ideal.comap_mono hM'M
    rcases hmin _ h1 h2 with h | h
    · exact Or.inl (by rw [← hmapcomap M', h, hmapcomap])
    · exact Or.inr (by rw [← hmapcomap M', h])

end Quotient

section Induction

variable {R : Type u} [Ring R]

/-- **Loewy induction.**  A predicate on the ideals of `R` which holds at `⊥`, passes to suprema
of nonempty chains of two-sided ideals, and can always be pushed strictly upwards out of a proper
two-sided ideal, holds at `⊤`.

This is the Zorn-flavoured replacement for transfinite induction along the socle series: the
maximal element supplied by Zorn's lemma cannot be proper, because `hstep` would push it up.
Semi-Artinianness of `R` is what makes `hstep` provable in practice (see `T563`). -/
theorem semiArtinian_induction (C : Ideal R → Prop) (hbot : C ⊥)
    (hchain : ∀ c : Set (Ideal R), c.Nonempty → DirectedOn (· ≤ ·) c →
      (∀ I ∈ c, I.IsTwoSided ∧ C I) → C (sSup c))
    (hstep : ∀ I : Ideal R, I.IsTwoSided → C I → I ≠ ⊤ →
      ∃ K : Ideal R, I < K ∧ K.IsTwoSided ∧ C K) :
    C ⊤ := by
  set S : Set (Ideal R) := {I : Ideal R | I.IsTwoSided ∧ C I} with hS
  have hbotS : (⊥ : Ideal R) ∈ S := ⟨inferInstance, hbot⟩
  obtain ⟨N, hNS, hNmax⟩ := zorn_le₀ S (by
    intro c hcS hchain'
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨⊥, hbotS, by simp⟩
    · refine ⟨sSup c, ⟨⟨fun b hx => ?_⟩, hchain c hne hchain'.directedOn hcS⟩,
        fun z hz => le_sSup hz⟩
      obtain ⟨J, hJc, hxJ⟩ := (Submodule.mem_sSup_of_directed hne hchain'.directedOn).mp hx
      have : Ideal.IsTwoSided J := (hcS hJc).1
      exact le_sSup hJc (Ideal.mul_mem_right b J hxJ))
  by_cases hNtop : N = ⊤
  · exact hNtop ▸ hNS.2
  · obtain ⟨K, hlt, hK2, hKC⟩ := hstep N hNS.1 hNS.2 hNtop
    exact absurd (hNmax ⟨hK2, hKC⟩ hlt.le) (not_le_of_gt hlt)

end Induction

end DartLean
