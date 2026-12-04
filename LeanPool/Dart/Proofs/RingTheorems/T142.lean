/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P15.Def
public import LeanPool.Dart.RingProperties.P8.Def

/-! # Database of Ring Theory logic entry 000142 -/

@[expose] public section

universe u v

namespace DartLean

variable {R : Type*} [Ring R]

/-- A nonzero finite free module over a nontrivial ring is linearly equivalent to `Fin n → R`
for some `n > 0`. -/
private theorem exists_linearEquiv_fin {R : Type u} [Ring R] (M : Type v)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Free R M] [Nontrivial M] :
    ∃ n : ℕ, 0 < n ∧ Nonempty (M ≃ₗ[R] (Fin n → R)) := by
  have _ := Module.Free.ChooseBasisIndex.fintype R M
  have hne : Nonempty (Module.Free.ChooseBasisIndex R M) :=
    (Module.Free.chooseBasis R M).index_nonempty
  refine ⟨Fintype.card (Module.Free.ChooseBasisIndex R M), Fintype.card_pos, ⟨?_⟩⟩
  exact (Module.Free.chooseBasis R M).equivFun ≪≫ₗ
    (LinearEquiv.funCongrLeft R R (Fintype.equivFin _)).symm

/-- DART `LOG_000142`: "ring is semi free ideal ring ===> ring is domain".

`P15` (semifir) gives two things: every finitely generated ideal of `R` is free, and `R` has
invariant basis number. IBN already forces `R` to be nontrivial
(`nontrivial_of_invariantBasisNumber`), so all that remains is to rule out zero divisors.

Suppose `a * b = 0` with `a ≠ 0` and `b ≠ 0`. The principal left ideal `R ∙ b` is finitely
generated, hence free, hence projective, so the surjection `π : R → R ∙ b`, `x ↦ x • b`, splits:
there is `σ : (R ∙ b) →ₗ[R] R` with `π ∘ σ = id`. Put `c := σ ⟨b, _⟩`. Then

* `c * b = b` (apply `π ∘ σ = id` at `b`);
* `x * b = 0 → x * c = 0` (apply `σ` to `π x = x • ⟨b, _⟩ = 0`), so in particular `a * c = 0`;
* `c` is idempotent, since `(1 - c) * b = 0` gives `(1 - c) * c = 0`.

Both `c ≠ 0` (else `b = c * b = 0`) and `1 - c ≠ 0` (else `a = a * c = 0`). The idempotent `c`
splits `R` as a left module: `R ≅ (R ∙ c) × (R ∙ (1 - c))`. Both factors are principal, hence
finitely generated, hence free by hypothesis, and both are nonzero, so they are `Rⁿ` and `Rᵐ`
with `n, m ≥ 1`. That makes `R ≅ R^(n+m)` with `n + m ≥ 2`, contradicting IBN.

This is the standard argument that a semifir is an integral domain (Cohn, *Free Ideal Rings and
Localization in General Rings*, §1.4); note it genuinely uses the "unique rank"/IBN half of
`P15`, not just freeness of finitely generated ideals. -/
@[dart_ring_theorem]
theorem T142 : P15 R → P8 R := by
  dsimp [P15, P8]
  rintro ⟨hfree, hIBN⟩
  have _ : InvariantBasisNumber R := hIBN
  have _ : Nontrivial R := inferInstance
  have hnzd : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0 := by
    intro a b hab
    by_contra hcon
    push Not at hcon
    obtain ⟨ha, hb⟩ := hcon
    -- `R ∙ b` is free, hence projective.
    have hbmem : b ∈ (R ∙ b) := Submodule.mem_span_singleton_self b
    have _ : Module.Free R (R ∙ b) := hfree _ (Submodule.fg_span_singleton b)
    -- The surjection `π : R → R ∙ b`.
    let π : R →ₗ[R] (R ∙ b) :=
      LinearMap.codRestrict _ (LinearMap.toSpanSingleton R R b)
        (fun r ↦ Submodule.mem_span_singleton.mpr ⟨r, rfl⟩)
    have hπapp : ∀ x : R, (π x : R) = x * b := fun x ↦ rfl
    have hπsurj : Function.Surjective π := by
      rintro ⟨y, hy⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
      exact ⟨r, rfl⟩
    -- Projectivity splits it.
    obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id hπsurj
    have hπσ : ∀ y, π (σ y) = y := fun y ↦ by
      rw [← LinearMap.comp_apply, hσ]; rfl
    set c : R := σ ⟨b, hbmem⟩ with hcdef
    have hcb : c * b = b := by
      have h1 := congrArg Subtype.val (hπσ ⟨b, hbmem⟩)
      rw [hπapp] at h1
      exact h1
    -- Left annihilator of `b` is contained in the left annihilator of `c`.
    have hann : ∀ x : R, x * b = 0 → x * c = 0 := by
      intro x hx
      have h0 : π x = 0 := by
        apply Subtype.ext
        rw [hπapp]
        simpa using hx
      have h1 : π x = x • (⟨b, hbmem⟩ : (R ∙ b)) := by
        apply Subtype.ext
        rw [hπapp]
        simp [smul_eq_mul]
      have h2 : σ (π x) = x * c := by
        rw [h1, map_smul, hcdef, smul_eq_mul]
      rw [h0, map_zero] at h2
      exact h2.symm
    have hac : a * c = 0 := hann a hab
    have hidem : c * c = c := by
      have h1 : (1 - c) * b = 0 := by rw [sub_mul, one_mul, hcb, sub_self]
      have h2 := hann (1 - c) h1
      rw [sub_mul, one_mul] at h2
      exact (sub_eq_zero.mp h2).symm
    have hc0 : c ≠ 0 := fun h0 ↦ hb (by rw [← hcb, h0, zero_mul])
    have hc1 : (1 : R) - c ≠ 0 := by
      intro h0
      exact ha (by rw [← mul_one a, sub_eq_zero.mp h0, hac])
    have hc1c : (1 - c) * c = 0 := by rw [sub_mul, one_mul, hidem, sub_self]
    -- The idempotent `c` splits `R` as `(R ∙ c) ⊕ (R ∙ (1 - c))`.
    have hcompl : IsCompl (R ∙ c) (R ∙ (1 - c)) := by
      constructor
      · rw [Submodule.disjoint_def]
        intro x hx1 hx2
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hx1
        obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hx2
        have e1 : x * c = x := by
          rw [← hr]; simp only [smul_eq_mul, mul_assoc, hidem]
        have e2 : x * c = 0 := by
          rw [← hs]; simp only [smul_eq_mul, mul_assoc, hc1c, mul_zero]
        rw [← e1, e2]
      · rw [codisjoint_iff, eq_top_iff]
        intro x _
        have h1 : (1 : R) ∈ (R ∙ c) ⊔ (R ∙ (1 - c)) := by
          have := Submodule.add_mem_sup (Submodule.mem_span_singleton_self (R := R) c)
            (Submodule.mem_span_singleton_self (R := R) (1 - c))
          simpa using this
        have := Submodule.smul_mem ((R ∙ c) ⊔ (R ∙ (1 - c))) x h1
        simpa using this
    -- Both summands are nonzero, finitely generated and free.
    have _ : Module.Free R (R ∙ c) := hfree _ (Submodule.fg_span_singleton c)
    have _ : Module.Finite R (R ∙ c) := Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton c)
    have _ : Module.Free R (R ∙ (1 - c)) := hfree _ (Submodule.fg_span_singleton (1 - c))
    have _ : Module.Finite R (R ∙ (1 - c)) :=
      Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton (1 - c))
    have _ : Nontrivial (R ∙ c) :=
      ⟨⟨⟨c, Submodule.mem_span_singleton_self c⟩, 0, by simpa [Subtype.ext_iff] using hc0⟩⟩
    have _ : Nontrivial (R ∙ (1 - c)) :=
      ⟨⟨⟨1 - c, Submodule.mem_span_singleton_self (1 - c)⟩, 0,
        by simpa [Subtype.ext_iff] using hc1⟩⟩
    obtain ⟨n, hn, ⟨e₁⟩⟩ := exists_linearEquiv_fin (R := R) (M := ↥(R ∙ c))
    obtain ⟨m, hm, ⟨e₂⟩⟩ := exists_linearEquiv_fin (R := R) (M := ↥(R ∙ (1 - c)))
    -- Hence `R ≅ R^(n+m)` with `n + m ≥ 2`, contradicting IBN.
    have key : ((Fin 1 → R) ≃ₗ[R] (Fin n ⊕ Fin m → R)) :=
      LinearEquiv.funUnique (Fin 1) R R ≪≫ₗ
        (Submodule.prodEquivOfIsCompl _ _ hcompl).symm ≪≫ₗ
          (e₁.prodCongr e₂) ≪≫ₗ (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) R R).symm
    have hcard := card_eq_of_linearEquiv R key
    simp only [Fintype.card_fin, Fintype.card_sum] at hcard
    omega
  have _ : NoZeroDivisors R := ⟨fun {a b} h ↦ hnzd a b h⟩
  exact NoZeroDivisors.to_isDomain R

end DartLean
