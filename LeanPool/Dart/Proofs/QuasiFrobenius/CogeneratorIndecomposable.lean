/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.QuasiFrobenius.CogeneratorRing
public import LeanPool.Dart.Proofs.RingProperties.P7.Def

/-! # Cogenerator rings with no nontrivial idempotents

This file proves the two halves of DART `LOG_000247` (`T247`), Lam, *Lectures on Modules and
Rings*, GTM 189, Exercise 19.16A(1), p. 538:

> if `R_R` is a cogenerator and `R` has no nontrivial idempotents, then `R` is a right
> self-injective **local** ring.

(Read on the left, per this repo's convention.)  The route is Osofsky, *A generalization of
quasi-Frobenius rings*, J. Algebra **4** (1966) 373–387, Lemmas 1 and 2, but with the
`R/J`-regularity + idempotent-lifting step of his Lemma 4 replaced by a direct argument that
needs no lifting at all.

* `isIndecomposableModule_self_of_trivial_idempotents` — "no nontrivial idempotents" is exactly
  indecomposability of `R` as a left module over itself (`P7.isCompl_iff_eq_span`).
* `injective_of_p102_of_trivial_idempotents` — **the self-injective half.**  `R` is nontrivial,
  so it has a maximal left ideal `m` and hence a simple module `U = R ⧸ m`.  Let `ι : U → E` be
  an injective hull (`exists_isInjectiveHull`).  Cogeneration gives `f : E →ₗ[R] R` nonzero at
  `ι u`; since `U` is simple, `ker f ⊓ range ι = ⊥`, and `range ι` is essential, so `f` is
  injective.  Then `range f ≅ E` is an injective submodule of `R`, hence a direct summand
  (`exists_isCompl_of_injective`), hence — by indecomposability — all of `R`.  So `R ≅ E` is
  injective.  This is Osofsky's Lemma 1 (the cogenerator criterion) plus Lemma 2, done inline.
* `isLocalRing_of_injective_of_trivial_idempotents` — **the local half**, and a lemma worth
  having on its own: *a left self-injective ring with no nontrivial idempotents is local.*
  Indecomposable + injective gives **uniform** (`isUniformModule_of_isIndecomposableModule`), so
  the left annihilators `l(a)` and `l(b)` of two elements with `l(a) ≠ 0 ≠ l(b)` meet, and
  `l(a) ⊓ l(b) ≤ l(a + b)`; while `l(a) = 0` makes `r ↦ ra` an injective endomorphism of `R`,
  whose range is again a summand, hence `⊤`, hence `a` is left invertible — and the resulting
  `ab` is a nonzero idempotent, so `ab = 1` and `a` is a unit.  Since `l(1) = 0`, the set
  `{a | l(a) ≠ 0}` is therefore exactly the set of non-units and is closed under addition,
  which is `IsLocalRing`.

Note this route never needs "idempotents lift modulo `J`" (Utumi), which is what Osofsky's own
proof of the local half goes through.

## References

* B. L. Osofsky, *A generalization of quasi-Frobenius rings*, J. Algebra **4** (1966) 373–387,
  Lemmas 1, 2, 4.
* T. Y. Lam, *Lectures on Modules and Rings*, GTM 189, Exercise 19.16A, p. 538.
-/

@[expose] public section

namespace DartLean

universe u



variable {R : Type u} [Ring R]

/-- **"Only trivial idempotents" is indecomposability of `_R R`.**  A direct summand of `R` as a
left module over itself is `R e` for an idempotent `e` (`P7.isCompl_iff_eq_span`), and `e = 0`
resp. `e = 1` makes that summand `⊥` resp. `⊤`. -/
theorem isIndecomposableModule_self_of_trivial_idempotents [Nontrivial R]
    (h : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) :
    TauCeti.IsIndecomposableModule R R := by
  refine TauCeti.isIndecomposableModule_of_forall_isCompl fun N P hNP => ?_
  obtain ⟨e, he, hN⟩ := (P7.isCompl_iff_eq_span N).mp ⟨P, hNP⟩
  rcases h e he with rfl | rfl
  · exact Or.inl (by simpa using hN)
  · refine Or.inr ?_
    have hNtop : N = ⊤ := by rw [hN, Ideal.span_singleton_one]
    simpa [hNtop] using hNP.disjoint

/-- **The self-injective half of `LOG_000247`.**  A left cogenerator ring with no nontrivial
idempotents is left self-injective. -/
theorem injective_of_p102_of_trivial_idempotents [Nontrivial R] (hcog : P102.{u}.left R)
    (htriv : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) : Module.Injective R R := by
  have hind := isIndecomposableModule_self_of_trivial_idempotents htriv
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  have hsimple : IsSimpleModule R (R ⧸ m) := isSimpleModule_iff_isCoatom.mpr hm.out
  obtain ⟨E, _, _, ι, hhull⟩ := exists_isInjectiveHull (R := R) (R ⧸ m)
  set u : R ⧸ m := Submodule.Quotient.mk 1 with hu_def
  have hu : u ≠ 0 := by
    rw [hu_def, Ne, Submodule.Quotient.mk_eq_zero]
    exact fun hc => hm.ne_top ((Ideal.eq_top_iff_one m).mpr hc)
  have hιu : ι u ≠ 0 := fun hc => hu (hhull.injective_map (by simpa using hc))
  obtain ⟨f, hf⟩ := cogenerates_of_p102 hcog E (ι u) hιu
  -- `f` is injective: its kernel misses the simple, essential `range ι`.
  have hker : LinearMap.ker f = ⊥ := by
    by_contra hne
    obtain ⟨x, ⟨⟨a, rfl⟩, hxk⟩, hx0⟩ :=
      (Submodule.ne_bot_iff _).mp (hhull.essential_range _ hne)
    have ha0 : a ≠ 0 := fun hc => hx0 (by rw [hc, map_zero])
    obtain ⟨r, hr⟩ := IsSimpleModule.toSpanSingleton_surjective R ha0 u
    refine hf ?_
    have hru : ι u = r • ι a := by
      rw [← hr]; simp
    rw [hru, map_smul, LinearMap.mem_ker.mp hxk, smul_zero]
  have hfinj : Function.Injective f := LinearMap.ker_eq_bot.mp hker
  have hrange_ne : LinearMap.range f ≠ ⊥ := by
    intro hc
    refine hf ?_
    have hmem : f (ι u) ∈ LinearMap.range f := ⟨_, rfl⟩
    rw [hc, Submodule.mem_bot] at hmem
    exact hmem
  have hrinj : Module.Injective R (LinearMap.range f) :=
    injective_of_linearEquiv (LinearEquiv.ofInjective f hfinj) hhull.injective_module
  obtain ⟨P, hP⟩ := exists_isCompl_of_injective hrinj
  have hPbot : P = ⊥ := (hind.eq_bot_or_eq_bot hP).resolve_left hrange_ne
  have htop : LinearMap.range f = ⊤ := by
    have := hP.sup_eq_top; rwa [hPbot, sup_bot_eq] at this
  exact injective_of_linearEquiv
    (LinearEquiv.ofBijective f ⟨hfinj, LinearMap.range_eq_top.mp htop⟩) hhull.injective_module

/-- **A left self-injective ring with no nontrivial idempotents is local.**

This is the local half of `LOG_000247`, but it is stated as a standalone lemma because it is the
useful shape: it needs only injectivity and the idempotent hypothesis, not cogeneration. -/
theorem isLocalRing_of_injective_of_trivial_idempotents [Nontrivial R]
    (inj : Module.Injective R R) (htriv : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) :
    IsLocalRing R := by
  have hind := isIndecomposableModule_self_of_trivial_idempotents htriv
  have huni : IsUniformModule R R := isUniformModule_of_isIndecomposableModule inj hind
  -- If `l(a) = 0` then `a` is a unit.
  have key : ∀ a : R, LinearMap.ker (LinearMap.toSpanSingleton R R a) = ⊥ → IsUnit a := by
    intro a hker
    have hfinj : Function.Injective (LinearMap.toSpanSingleton R R a) :=
      LinearMap.ker_eq_bot.mp hker
    have ha0 : a ≠ 0 := by
      rintro rfl
      have h1 : (1 : R) ∈ LinearMap.ker (LinearMap.toSpanSingleton R R (0 : R)) := by simp
      rw [hker, Submodule.mem_bot] at h1
      exact one_ne_zero h1
    have hne : LinearMap.range (LinearMap.toSpanSingleton R R a) ≠ ⊥ := by
      intro hc
      have hmem : a ∈ LinearMap.range (LinearMap.toSpanSingleton R R a) := ⟨1, by simp⟩
      rw [hc, Submodule.mem_bot] at hmem
      exact ha0 hmem
    have hrinj : Module.Injective R (LinearMap.range (LinearMap.toSpanSingleton R R a)) :=
      injective_of_linearEquiv (LinearEquiv.ofInjective _ hfinj) inj
    obtain ⟨P, hP⟩ := exists_isCompl_of_injective hrinj
    have hPbot : P = ⊥ := (hind.eq_bot_or_eq_bot hP).resolve_left hne
    have htop : LinearMap.range (LinearMap.toSpanSingleton R R a) = ⊤ := by
      have := hP.sup_eq_top; rwa [hPbot, sup_bot_eq] at this
    obtain ⟨b, hb⟩ : ∃ b : R, b * a = 1 := by
      have h1 : (1 : R) ∈ LinearMap.range (LinearMap.toSpanSingleton R R a) :=
        htop ▸ Submodule.mem_top
      obtain ⟨b, hb⟩ := h1
      exact ⟨b, by simpa using hb⟩
    have hid : IsIdempotentElem (a * b) := by
      change a * b * (a * b) = a * b
      calc a * b * (a * b) = a * (b * a) * b := by noncomm_ring
        _ = a * b := by rw [hb, mul_one]
    have hab0 : a * b ≠ 0 := by
      intro hc
      refine ha0 ?_
      calc a = a * (b * a) := by rw [hb, mul_one]
        _ = a * b * a := by noncomm_ring
        _ = 0 := by rw [hc, zero_mul]
    exact ⟨⟨a, b, (htriv _ hid).resolve_left hab0, hb⟩, rfl⟩
  refine { __ := ‹Nontrivial R›, isUnit_or_isUnit_of_add_one := fun {a b} hab => ?_ }
  by_cases ha : LinearMap.ker (LinearMap.toSpanSingleton R R a) = ⊥
  · exact Or.inl (key a ha)
  by_cases hb : LinearMap.ker (LinearMap.toSpanSingleton R R b) = ⊥
  · exact Or.inr (key b hb)
  refine absurd (le_bot_iff.mp ?_) (huni.2 _ ha _ hb)
  intro x hx
  have hxa : x * a = 0 := by simpa using hx.1
  have hxb : x * b = 0 := by simpa using hx.2
  have hx0 : x = 0 := by
    have hsum : x * (a + b) = 0 := by rw [mul_add, hxa, hxb, add_zero]
    rwa [hab, mul_one] at hsum
  simp [hx0]

end DartLean
