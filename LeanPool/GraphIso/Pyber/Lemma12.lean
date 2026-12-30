/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/

module

public import LeanPool.GraphIso.Pyber.Theorem7
public import LeanPool.GraphIso.Pyber.Primes
public import LeanPool.GraphIso.AltQuot.Interfaces

/- Relocated from the upstream GraphIso module tree for Lean Pool. -/

/-!
# A CFSG-free alternating quotient criterion adapted from Pyber's Lemma 12

Stage 15d. Pyber assumes `k > (log₂ n)⁵` for sufficiently large alternating degree `k`.
Troy Lee's formalization uses the explicit sufficient bound `Kpy n ≤ k`, where
`Kpy n = 192 (λ(n) + 1)⁵` and `λ = Nat.log 2`.
[Pyber, Lemma 12](https://arxiv.org/pdf/1605.08266v2#page=7).

* **Alternating quotient criterion** (`injective_of_surjective_alt`): let `G` be finite, acting
  faithfully and primitively on a finite `Ω` of size `n`. If `φ : G →* Alt(Λ)` is onto with
  `|Λ| ≥ Kpy n`, then `φ` is injective. Suppose `N = ker φ ≠ ⊥`. With `ℓ = λ(n)`, take
  `R = 2 ℓ² + ℓ + 2` odd primes of at most `64 (ℓ + 1)³` each (`exists_odd_primes`). Their sum
  is at most `Kpy n`, so some `σ ∈ Alt(Λ)` has order divisible by each of them
  (`exists_mem_alternatingGroup`). Then `H = φ⁻¹(⟨σ⟩)` contains the transitive subgroup `N`.
  Thus `H` acts transitively and faithfully and maps onto `⟨σ⟩`, so `compA H` contains the `R`
  primes. The transitive-group corollary of the Lean adaptation of Theorem 7 bounds
  `|compA H|` by `2 ℓ² + ℓ + 1`, a contradiction.
* **The interface** (`altQuotientIso_pyber`): `AltQuotientIso Kpy`, with `Kpy` monotone
  (`Kpy_mono`).
-/

@[expose] public section

namespace GraphIso.Pyber

open Subgroup MulAction Finset

/-- The explicit sufficient threshold `192 (λ(n) + 1)⁵` in Troy Lee's formalization
of the argument of Pyber's Lemma 12. Here `λ = Nat.log 2`. -/
def Kpy (n : ℕ) : ℕ := 192 * (Nat.log 2 n + 1) ^ 5

theorem Kpy_mono : Monotone Kpy := fun _ _ h =>
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right h) 1) 5)

/-- The explicit threshold bounds the prime sum via `R (64 (ℓ + 1)³) ≤ 192 (ℓ + 1)⁵`
for `R = 2 ℓ² + ℓ + 2`. -/
theorem lemma12_arith (l : ℕ) :
    (2 * l ^ 2 + l + 2) * (64 * (l + 1) ^ 3) ≤ 192 * (l + 1) ^ 5 := by
  have h : 2 * l ^ 2 + l + 2 ≤ 3 * (l + 1) ^ 2 := by nlinarith
  calc (2 * l ^ 2 + l + 2) * (64 * (l + 1) ^ 3) ≤ 3 * (l + 1) ^ 2 * (64 * (l + 1) ^ 3) :=
        Nat.mul_le_mul_right _ h
    _ = 192 * (l + 1) ^ 5 := by ring

/-- **Adaptation of Pyber's Lemma 12 with an explicit threshold.** A surjection `φ` from a
finite group acting faithfully and primitively on a finite `Ω` onto `Alt(Λ)` is injective
when `|Λ| ≥ Kpy |Ω|`. -/
theorem injective_of_surjective_alt {G Ω Λ : Type} [Group G] [Finite G] [MulAction G Ω]
    [IsPreprimitive G Ω] (hf : Faithful G Ω) [Fintype Λ] [DecidableEq Λ]
    (φ : G →* alternatingGroup Λ) (hφ : Function.Surjective φ)
    (hk : Kpy (Nat.card Ω) ≤ Fintype.card Λ) : Function.Injective φ := by
  rw [← MonoidHom.ker_eq_bot_iff]
  by_contra hN
  set l := Nat.log 2 (Nat.card Ω)
  -- the primes and the permutation
  obtain ⟨s, hs, hp⟩ := exists_odd_primes (L := l + 1) (R := 2 * l ^ 2 + l + 2) (by omega)
    (by nlinarith)
  have hsum : ∑ p ∈ s, p ≤ Fintype.card Λ := by
    have h1 := Finset.sum_le_card_nsmul s id (64 * (l + 1) ^ 3) fun p h => (hp p h).2.2
    rw [smul_eq_mul, hs] at h1
    exact h1.trans ((lemma12_arith l).trans hk)
  obtain ⟨σ, hσ, hdvd⟩ := exists_mem_alternatingGroup s (fun p h => ⟨(hp p h).1, (hp p h).2.1⟩)
    hsum
  set z : alternatingGroup Λ := ⟨σ, hσ⟩
  set H := (zpowers z).comap φ
  -- `H` is transitive and faithful
  have hNH : φ.ker ≤ H := fun g hg => by
    rw [mem_comap, MonoidHom.mem_ker.mp hg]
    exact one_mem _
  have := isPretransitive_of_normal hf hN
  have : IsPretransitive H Ω := ⟨fun a b => by
    obtain ⟨⟨k, hk⟩, hk'⟩ := exists_smul_eq φ.ker a b
    exact ⟨⟨k, hNH hk⟩, hk'⟩⟩
  have hHf : Faithful H Ω := fun h hh => Subtype.ext (hf h hh)
  have : Nonempty Ω := by
    by_contra hΩ
    rw [not_nonempty_iff] at hΩ
    apply hN
    rw [eq_bot_iff]
    intro g _
    exact hf g fun a => isEmptyElim a
  have h1 : (compA H).ncard ≤ 2 * l ^ 2 + l + 1 := ncard_compA_le_of_transitive hHf
  -- `compA H` contains the primes
  set f : H →* zpowers z := (φ.comp H.subtype).codRestrict _ fun h => h.property
  have hsurj : Function.Surjective f := by
    rintro ⟨q, hq⟩
    obtain ⟨g, rfl⟩ := hφ q
    exact ⟨⟨g, hq⟩, rfl⟩
  have hsub : (s : Set ℕ) ⊆ compA H := by
    intro p hps
    apply compA_subset_of_surjective f hsurj
    apply mem_compA_of_comm
      (fun a b => Subtype.ext (setLike_mul_comm a.property b.property)) (hp p hps).1
    rw [Nat.card_zpowers]
    rw [← Subgroup.orderOf_coe z]
    exact hdvd p hps
  have h2 : #s ≤ (compA H).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub compA_finite
  omega

/-- The `AltQuotientIso` interface is supplied by the adaptation of Pyber's Lemma 12
at the explicit sufficient threshold `Kpy`. -/
theorem altQuotientIso_pyber : AltQuot.AltQuotientIso Kpy := by
  intro Ω _ _ G hG Λ _ _ φ hφ hk
  exact injective_of_surjective_alt (faithful_perm G) φ hφ (by rwa [Nat.card_eq_fintype_card])

end GraphIso.Pyber
