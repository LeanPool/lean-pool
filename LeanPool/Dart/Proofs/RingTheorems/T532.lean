/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P165.Def
public import LeanPool.Dart.RingProperties.P173.Def
public import LeanPool.Dart.Proofs.RingProperties.P174.Def

/-! # Database of Ring Theory logic entry 000532 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

section Uniserial

variable {A : Type u} [CommRing A]

/-- A commutative `PreValuationRing` has a linearly ordered ideal lattice (`P76`): if `I ≰ J`,
pick `x ∈ I \ J`; for `y ∈ J` the valuation condition gives `x * c = y` (so `y ∈ I`) or
`y * c = x` (so `x ∈ J`, excluded). -/
theorem ideal_total_of_preValuationRing (h : PreValuationRing A) :
    ∀ I J : Ideal A, I ≤ J ∨ J ≤ I := by
  have _ := h
  intro I J
  by_cases hIJ : I ≤ J
  · exact Or.inl hIJ
  · refine Or.inr fun y hy ↦ ?_
    obtain ⟨x, hxI, hxJ⟩ := IsConcreteLE.not_le_iff_exists.mp hIJ
    obtain ⟨c, hc | hc⟩ := PreValuationRing.cond x y
    · exact hc ▸ I.mul_mem_right c hxI
    · exact absurd (hc ▸ J.mul_mem_right c hy) hxJ

/-- Conversely, a linearly ordered ideal lattice makes a commutative ring a `PreValuationRing`:
apply totality to the principal ideals `(a)` and `(b)`. -/
theorem preValuationRing_of_ideal_total (htot : ∀ I J : Ideal A, I ≤ J ∨ J ≤ I) :
    PreValuationRing A := by
  refine ⟨fun a b ↦ ?_⟩
  rcases htot (Ideal.span {a}) (Ideal.span {b}) with h | h
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self a))
    exact ⟨c, Or.inr (by rw [mul_comm]; exact hc)⟩
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self b))
    exact ⟨c, Or.inl (by rw [mul_comm]; exact hc)⟩

/-- Totality of the ideal lattice passes to quotients, since `Ideal.comap` along the (surjective)
quotient map is an order embedding. -/
theorem ideal_total_quotient (htot : ∀ I J : Ideal A, I ≤ J ∨ J ≤ I) (I : Ideal A) :
    ∀ J K : Ideal (A ⧸ I), J ≤ K ∨ K ≤ J := by
  intro J K
  have hsurj := Ideal.Quotient.mk_surjective (I := I)
  rcases htot (J.comap (Ideal.Quotient.mk I)) (K.comap (Ideal.Quotient.mk I)) with h | h
  · exact Or.inl ((Ideal.comap_le_comap_iff_of_surjective _ hsurj _ _).mp h)
  · exact Or.inr ((Ideal.comap_le_comap_iff_of_surjective _ hsurj _ _).mp h)

end Uniserial

/-- In a linearly ordered ideal lattice, a finite family of ideals has a smallest member. -/
theorem exists_min_ideal_of_total {A : Type u} [Ring A]
    (htot : ∀ I J : Ideal A, I ≤ J ∨ J ≤ I) {ι : Type u} (b : ι → Ideal A) :
    ∀ s : Finset ι, s.Nonempty → ∃ i₀ ∈ s, ∀ i ∈ s, b i₀ ≤ b i := by
  classical
  intro s
  induction s using Finset.induction with
  | empty => intro hs; simp at hs
  | insert j t hj ih =>
    intro _
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨j, by simp, by simp⟩
    · obtain ⟨i₀, hi₀, hmin⟩ := ih hne
      rcases htot (b j) (b i₀) with h | h
      · refine ⟨j, Finset.mem_insert_self _ _, fun i hi ↦ ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact le_rfl
        · exact h.trans (hmin i hi)
      · refine ⟨i₀, Finset.mem_insert_of_mem hi₀, fun i hi ↦ ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact h
        · exact hmin i hi

/-- Congruence-solvability (`P164`'s pairwise condition) implies linear compactness (`P170`):
a finitely solvable system is in particular pairwise solvable (take the two-element subsystem). -/
theorem linearlyCompact_of_congruenceSolvable {A : Type u} [Ring A] (h : CongruenceSolvable A) :
    P170.left A := by
  intro ι b r hfin
  refine h ι b r fun i j ↦ ?_
  classical
  obtain ⟨x, hx⟩ := hfin {i, j}
  exact ⟨x, hx i (by simp), hx j (by simp)⟩

/-- Over a ring with a linearly ordered ideal lattice the converse holds: pairwise solvability
already gives finite solvability, because the smallest ideal `b i₀` of a finite subsystem
provides a solution `x = r i₀` for the whole subsystem (`r i₀ - r i ∈ b i` follows from the
pairwise solution of `{i₀, i}` together with `b i₀ ≤ b i`). -/
theorem congruenceSolvable_of_linearlyCompact {A : Type u} [Ring A]
    (htot : ∀ I J : Ideal A, I ≤ J ∨ J ≤ I) (hlc : P170.left A) : CongruenceSolvable A := by
  intro ι b r hpair
  refine hlc ι b r fun s ↦ ?_
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  obtain ⟨i₀, hi₀, hmin⟩ := exists_min_ideal_of_total htot b s hne
  refine ⟨r i₀, fun i hi ↦ ?_⟩
  obtain ⟨x, hx₀, hxi⟩ := hpair i₀ i
  have hrw : r i₀ - r i = -(x - r i₀) + (x - r i) := by
    rw [neg_sub, sub_add_sub_cancel]
  rw [hrw]
  exact add_mem (neg_mem (hmin i hi hx₀)) hxi

/-- DART `LOG_000532`: *"ring is almost maximal ring AND ring is valuation ring `<==>`
ring is almost maximal valuation ring."*

All three properties (`P174`, `P173`, `P165`) are `SymmetricRingProperty`s built with
`ofCommRingProperty` (DART side code `0`), so no sidedness is involved.

Unfolded, the two sides are

* LHS: `R` is commutative, `R ⧸ I` is a *maximal ring* (commutative + linearly compact, `P171`)
  for every ideal `I ≠ ⊥`, and `R` is a `PreValuationRing`;
* RHS: `R` is commutative, its ideal lattice is linearly ordered (`P76`), and `R ⧸ I` is
  congruence-solvable for every `I ≠ ⊥`.

Two bridges make these match, and both are proved here in full:

1. *valuation ↔ uniserial* for commutative rings (`ideal_total_of_preValuationRing` /
   `preValuationRing_of_ideal_total`);
2. *linearly compact ↔ congruence-solvable* in the presence of a linearly ordered ideal lattice
   (`linearlyCompact_of_congruenceSolvable` needs nothing; the converse
   `congruenceSolvable_of_linearlyCompact` uses totality to upgrade pairwise solvability to
   finite solvability, and totality passes to the quotients `R ⧸ I`).

Note that this second bridge is exactly why the equivalence is *not* purely definitional and why
it is stated for valuation rings: over a general ring, "every pairwise-solvable system is
solvable" is strictly stronger than "every finitely-solvable system is solvable". -/
@[dart_ring_theorem]
theorem T532 : P174 R ∧ P173 R ↔ P165 R := by
  dsimp [P173, P174, P171, P165, IsAlmostMaximalValuation]
  constructor
  · rintro ⟨⟨hcomm, hq⟩, hc2, hval⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have htot := ideal_total_of_preValuationRing hval
    refine ⟨hcomm, htot, fun I hI ↦ ?_⟩
    obtain ⟨hcq, hlc⟩ := hq I hI
    exact congruenceSolvable_of_linearlyCompact (ideal_total_quotient htot I) hlc
  · rintro ⟨hcomm, htot, hcong⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨⟨hcomm, fun I hI ↦ ⟨inferInstance, linearlyCompact_of_congruenceSolvable (hcong I hI)⟩⟩,
      hcomm, preValuationRing_of_ideal_total htot⟩

end DartLean
