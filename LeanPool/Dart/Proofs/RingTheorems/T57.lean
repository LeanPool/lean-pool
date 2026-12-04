/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P69.Def
public import LeanPool.Dart.Proofs.RingProperties.P86.Def

/-! # Database of Ring Theory logic entry 000057 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- The defining property of a (left) Ore domain, in the form used below: any two nonzero left
ideals meet nontrivially.

Mathlib's `OreLocalization.OreSet S` is the **left** Ore condition
(`oreDenom r s * r = oreNum r s * s`, i.e. `u * r = v * s` with `u ∈ S`), so for
`S = nonZeroDivisors R` and `R` a domain it says exactly that `R * x ⊓ R * y ≠ ⊥` for nonzero
`x, y`. -/
theorem oreDomain_inf_ne_bot {R : Type*} [Ring R] [IsDomain R]
    [OreLocalization.OreSet (nonZeroDivisors R)] (I J : Ideal R)
    {x y : R} (hxI : x ∈ I) (hx0 : x ≠ 0) (hyJ : y ∈ J) (hy0 : y ≠ 0) :
    ∃ z, z ∈ I ∧ z ∈ J ∧ z ≠ 0 := by
  have hy : y ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hy0
  have h := OreLocalization.ore_eq x ⟨y, hy⟩
  set u := OreLocalization.oreDenom x ⟨y, hy⟩ with hudef
  set v := OreLocalization.oreNum x ⟨y, hy⟩ with hvdef
  have hu0 : (u : R) ≠ 0 := nonZeroDivisors.coe_ne_zero u
  refine ⟨(u : R) * x, I.mul_mem_left _ hxI, ?_, mul_ne_zero hu0 hx0⟩
  rw [h]
  exact J.mul_mem_left _ hyJ

/-- DART `LOG_000057`: an Ore domain is a Goldie ring.

Per this repo's left-handed convention both properties are formalized on the left, so
this is the exact mirror of DART's "Ore domain on the right ⟹ Goldie on the right":
`P69.left R` is `IsDomain R ∧ Nonempty (OreSet (nonZeroDivisors R))` — and Mathlib's `OreSet`
*is* the left Ore condition — while `P86.left R` is left Goldie-ness (finite left uniform
dimension plus ACC on left annihilators).  DART's right-handed rule is recovered by
instantiating at `Rᵐᵒᵖ`.

The two conjuncts:

* **finite uniform dimension** (`P85`): a left Ore domain is a *uniform* left module over
  itself — any two nonzero left ideals meet — so there is not even an independent pair of
  nonzero left ideals, let alone an `ℕ`-indexed independent family.
* **ACC on left annihilators**: in a domain the left annihilator of a set `X` is `⊤` when
  `X ⊆ {0}` and `⊥` otherwise, so the poset of annihilator left ideals has at most the two
  elements `⊥, ⊤`; being finite, it is trivially well-founded.  (Only `IsDomain` is used
  here; the Ore condition is needed solely for the first conjunct.) -/
@[dart_ring_theorem]
theorem T57 : P69.left R → P86.left R := by
  dsimp [P69, P86, P85]
  rintro ⟨hdom, ⟨hore⟩⟩
  have := hdom
  have := hore
  constructor
  · -- Finite uniform dimension: no independent `ℕ`-family of nonzero left ideals.
    rintro ⟨f, hne, hind⟩
    obtain ⟨x, hxf, hx0⟩ := (Submodule.ne_bot_iff _).mp (hne 0)
    obtain ⟨y, hyf, hy0⟩ := (Submodule.ne_bot_iff _).mp (hne 1)
    obtain ⟨z, hz0, hz1, hzne⟩ := oreDomain_inf_ne_bot (f 0) (f 1) hxf hx0 hyf hy0
    have hdisj : Disjoint (f 0) (f 1) := hind.pairwiseDisjoint (by norm_num)
    exact hzne (Submodule.disjoint_def.mp hdisj z hz0 hz1)
  · -- ACC on left annihilators: there are only two of them.
    have hsub : {I : Ideal R | ∃ X : Set R, I = leftAnnihilator X} ⊆ {⊥, ⊤} := by
      rintro I ⟨X, rfl⟩
      by_cases hX : ∀ x ∈ X, x = (0 : R)
      · refine Or.inr ?_
        rw [Set.mem_singleton_iff, eq_top_iff]
        intro r _
        rw [mem_leftAnnihilator]
        intro x hx
        rw [hX x hx, mul_zero]
      · refine Or.inl ?_
        push Not at hX
        obtain ⟨x, hxX, hx0⟩ := hX
        rw [eq_bot_iff]
        intro r hr
        rw [mem_leftAnnihilator] at hr
        simpa using (mul_eq_zero.mp (hr x hxX)).resolve_right hx0
    have hfin : Finite {I : Ideal R // ∃ X : Set R, I = leftAnnihilator X} :=
      (((Set.finite_singleton (⊤ : Ideal R)).insert ⊥).subset hsub).to_subtype
    infer_instance

end DartLean
