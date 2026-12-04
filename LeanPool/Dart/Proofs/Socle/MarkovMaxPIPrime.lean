/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Socle.MarkovMaxPICenter
public import LeanPool.Dart.Proofs.Radicals.MSystem
public import LeanPool.Dart.Proofs.RingProperties.P9.Def
public import LeanPool.Dart.Proofs.RingProperties.P51.Def
public import LeanPool.Dart.Proofs.RingTheorems.T18
public import LeanPool.Dart.Proofs.RingTheorems.T100180
public import Mathlib.RingTheory.SimpleRing.Field

/-! # Markov 1981, Theorem 1.5: condition (3) "every prime ideal is maximal"

V. T. Markov, *On B-rings with a polynomial identity*, J. Soviet Math. **31** (1985) 3238–3242.
Condition **(3)** of Theorem 1.5 ("any primary [= prime] ideal is maximal") is `PrimesSimple`:
every nontrivial prime image of `R` is a simple ring.

Proved here:

* `centerRegularQuot_of_primesSimple` — **Lemma 2.2, (3) ⟹ (4)**, no PI needed.  For central
  `c`, the set `U = {cᵐ(1 - c x)}` is an m-system; if `0 ∉ U`, a prime `P` avoids `U`
  (`exists_isPrimeIdeal_disjoint`), `R ⧸ P` is simple so its centre is a field, and inverting
  `c + P` puts `c (1 - c y)` in `P ∩ U`.
* `P4_of_primesSimple` — (3) + PI: every prime image is simple **Artinian** (simple ⟹
  primitive, `T18`; Kaplansky, `Kaplansky.P4_of_P74_of_P51`).
* `primesSimple_of_centerRegularQuot_of_rowen` — **(4) ⟹ (3) modulo Rowen's theorem**
  (`RowenCentral`: a nonzero ideal of a prime PI ring contains a nonzero central element, a
  central-polynomial result).  In a prime ring with regular centre every nonzero central element
  is a unit.  Combined with `centerRegularQuot_of_P148_left` this is (1) ⟹ (3), replacing
  Markov's Lemma 2.6 (Posner's theorem) by Rowen's theorem.
-/

@[expose] public section

universe u

namespace DartLean



namespace MarkovMaxPI

/-- **Markov's condition (3)**: every nontrivial prime surjective image of `R` is simple. -/
def PrimesSimple (R : Type u) [Ring R] : Prop :=
  ∀ (A : Type u) [Ring A] (f : R →+* A), Function.Surjective f → Nontrivial A → P9 A →
    IsSimpleRing A

/-- **Rowen's theorem** (central-polynomial core; L. H. Rowen, *Some results on the center of a
ring with polynomial identity*, Bull. AMS **79** (1973) 219–223): every nonzero two-sided ideal
of a prime PI ring contains a nonzero central element. -/
def RowenCentral : Prop :=
  ∀ (R : Type u) [Ring R], P9 R → P51 R → ∀ I : TwoSidedIdeal R, I ≠ ⊥ →
    ∃ c ∈ I, c ≠ 0 ∧ c ∈ Subring.center R

variable {R : Type u} [Ring R]

theorem PrimesSimple.comp {A : Type u} [Ring A] (h : PrimesSimple R) (f : R →+* A)
    (hf : Function.Surjective f) : PrimesSimple A := fun B _ g hg =>
  h B (g.comp f) (hg.comp hf)

theorem mk'_eq_zero_iff (P : TwoSidedIdeal R) (a : R) : P.ringCon.mk' a = 0 ↔ a ∈ P := by
  rw [TwoSidedIdeal.mem_iff, ← map_zero P.ringCon.mk']
  exact RingCon.eq _

/-- The quotient by a prime two-sided ideal is a nontrivial prime ring. -/
theorem quotient_of_isPrimeIdeal {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P) :
    Nontrivial P.ringCon.Quotient ∧ P9 P.ringCon.Quotient := by
  refine ⟨⟨⟨0, 1, fun h => hP.1 ?_⟩⟩, fun a b hab => ?_⟩
  · have h1 : P.ringCon.mk' 1 = 0 := by rw [map_one]; exact h.symm
    rw [mk'_eq_zero_iff] at h1
    exact (TwoSidedIdeal.one_mem_iff P).mp h1
  · obtain ⟨a, rfl⟩ := P.ringCon.mk'_surjective a
    obtain ⟨b, rfl⟩ := P.ringCon.mk'_surjective b
    have : ∀ r : R, a * r * b ∈ P := fun r => by
      rw [← mk'_eq_zero_iff, map_mul, map_mul]; exact hab _
    rcases hP.2 a b this with h | h
    · exact Or.inl ((mk'_eq_zero_iff P a).mpr h)
    · exact Or.inr ((mk'_eq_zero_iff P b).mpr h)

/-- **Markov Lemma 2.2 (first half)**: under (3), every central `c` satisfies `cᵐ = cᵐ⁺¹ x`. -/
theorem exists_pow_eq_of_primesSimple (h : PrimesSimple R) {c : R}
    (hc : c ∈ Subring.center R) : ∃ (m : ℕ) (x : R), c ^ m = c ^ (m + 1) * x := by
  have hcom : ∀ (k : ℕ) (g : R), Commute (c ^ k) g := fun k g =>
    Commute.pow_left (Subring.mem_center_iff.mp hc g).symm k
  by_contra hno
  push Not at hno
  set U : Set R := {u | ∃ (m : ℕ) (x : R), u = c ^ m * (1 - c * x)} with hU
  have hUms : IsMSystem U := by
    rintro _ ⟨m, x, rfl⟩ _ ⟨k, y, rfl⟩
    refine ⟨1, m + k, x + y - x * c * y, ?_⟩
    rw [mul_one, pow_add, mul_assoc, ← mul_assoc (1 - c * x), ← (hcom k _).eq]
    noncomm_ring
  have hU0 : (0 : R) ∉ U := by
    rintro ⟨m, x, hx⟩
    apply hno m x
    rw [mul_sub, mul_one, ← mul_assoc, ← pow_succ, eq_comm, sub_eq_zero] at hx
    exact hx
  have hcU : c ∈ U := ⟨1, 0, by simp⟩
  obtain ⟨P, hP, hdisj⟩ := exists_isPrimeIdeal_disjoint hUms ⟨c, hcU⟩ hU0
  obtain ⟨hnt, h9⟩ := quotient_of_isPrimeIdeal hP
  have hs := h _ P.ringCon.mk' P.ringCon.mk'_surjective hnt h9
  set π := P.ringCon.mk'
  have hπc : π c ∈ Subring.center P.ringCon.Quotient := Subring.mem_center_iff.mpr fun g => by
    obtain ⟨g, rfl⟩ := P.ringCon.mk'_surjective g
    rw [← map_mul, ← map_mul, (Subring.mem_center_iff.mp hc g)]
  have hπc0 : (⟨π c, hπc⟩ : Subring.center P.ringCon.Quotient) ≠ 0 := by
    intro h0
    apply hdisj c hcU
    rw [← mk'_eq_zero_iff]
    exact congrArg Subtype.val h0
  obtain ⟨z, hz⟩ := (IsSimpleRing.isField_center P.ringCon.Quotient).mul_inv_cancel hπc0
  obtain ⟨y, hy⟩ := P.ringCon.mk'_surjective z.val
  apply hdisj (c ^ 1 * (1 - c * y)) ⟨1, y, rfl⟩
  rw [← mk'_eq_zero_iff]
  have hz' : π c * z.val = 1 := congrArg Subtype.val hz
  change π (c ^ 1 * (1 - c * y)) = 0
  rw [map_mul, map_pow, map_sub, map_one, map_mul, pow_one, hy, hz', sub_self, mul_zero]

/-- **Markov Thm 1.5, (3) ⟹ (4)** (Lemma 2.2), with no PI hypothesis. -/
theorem centerRegularQuot_of_primesSimple (h : PrimesSimple R) : CenterRegularQuot R :=
  centerRegularQuot_of_forall fun _ _ f hf _ _ hc =>
    exists_pow_eq_of_primesSimple (h.comp f hf) hc

/-- **(3) + PI**: every nontrivial prime image is simple Artinian (Kaplansky). -/
theorem P4_of_primesSimple (h : PrimesSimple R) (h51 : P51 R) {A : Type u} [Ring A]
    (f : R →+* A) (hf : Function.Surjective f) [Nontrivial A] (h9 : P9 A) : P4 A :=
  have hs : IsSimpleRing A := h A f hf inferInstance h9
  Kaplansky.P4_of_P74_of_P51 (T18 (R := A) hs).1 (P51_of_surjective f hf h51)

/-- In a prime ring whose centre is von Neumann regular, nonzero central elements are units. -/
theorem exists_mul_eq_one_of_central (h9 : P9 R) {c : R} (hc : c ∈ Subring.center R)
    (hc0 : c ≠ 0) {y : R} (hcy : c * y * c = c) : c * y = 1 := by
  have hcom := Subring.mem_center_iff.mp hc
  rcases h9 c (c * y - 1) (fun r => by
      rw [mul_sub, mul_one, ← mul_assoc, ← hcom r, mul_assoc r, mul_assoc r, mul_assoc c,
        ← hcom y, ← mul_assoc c y c, hcy, sub_self]) with h | h
  · exact absurd h hc0
  · exact sub_eq_zero.mp h

/-- **(4) ⟹ (3) modulo Rowen's theorem** (and so (1) ⟹ (3), replacing Posner in Lemma 2.6). -/
theorem primesSimple_of_centerRegularQuot_of_rowen (rowen : RowenCentral.{u})
    (h51 : P51 R) (h4 : CenterRegularQuot R) : PrimesSimple R := by
  intro A _ f hf hnt h9
  have h11 : P11 A := fun a ha => (h9 a a ha).elim id id
  refine ⟨⟨fun I => ?_⟩⟩
  by_cases hI : I = ⊥
  · exact Or.inl hI
  right
  obtain ⟨c, hcI, hc0, hc⟩ := rowen A h9 (P51_of_surjective f hf h51) I hI
  obtain ⟨y, -, hcy⟩ := h4 A f hf h11 c hc
  have h1 := exists_mul_eq_one_of_central h9 hc hc0 hcy
  have : (1 : A) ∈ I := h1 ▸ I.mul_mem_right c y hcI
  exact (TwoSidedIdeal.one_mem_iff I).mp this

end MarkovMaxPI

end DartLean
