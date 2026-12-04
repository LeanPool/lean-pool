/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Valuation.Kaplansky

/-! # Gill's Lemma 2: maximality and almost maximality localize

**D. T. Gill, *Almost maximal valuation rings*, J. London Math. Soc. (2) 4 (1971), Lemma 2.**
If `R` is a maximal (resp. almost maximal) valuation ring and `P` a prime ideal then `R_P` is
maximal (resp. almost maximal).

`DartLean/Slop/Valuation/Kaplansky.lean` proves the *maximal* case for the localization at the
non-zerodivisors (all it needed there); this file redoes it for an arbitrary localization, and
deduces the almost maximal case from it via the fact that a localization of a quotient is a
quotient of a localization (Mathlib's `IsLocalization` instance for `S ⧸ I.map (algebraMap R S)`).
That is exactly what the *torch* case of the FGC classification needs: the total quotient ring of
a torch ring is a localization of one of its (almost maximal valuation) local rings.
-/

@[expose] public section

universe u

namespace DartLean



namespace Kaplansky

section GeneralLocalization

variable {S : Type u} [CommRing S] [PreValuationRing S]
variable {T : Type u} [CommRing T] [Algebra S T]

omit [PreValuationRing S] in
theorem isUnit_algebraMap' (M : Submonoid S) [IsLocalization M T] (u : M) :
    IsUnit (algebraMap S T u) := IsLocalization.map_units _ u

/-- Every element of a localization of a valuation ring is either in the image or a unit whose
inverse is in the image. -/
theorem mem_range_or_inv_mem_range' (M : Submonoid S) [IsLocalization M T] (x : T) :
    (∃ a : S, algebraMap S T a = x) ∨ (∃ a : S, algebraMap S T a * x = 1) := by
  obtain ⟨⟨a, u⟩, hx⟩ := IsLocalization.surj M x
  simp only at hx
  rcases ValuationRing.dvd_total a (u : S) with ⟨d, hd⟩ | ⟨d, hd⟩
  · right
    have hu : IsUnit (algebraMap S T (a * d)) := by
      rw [← hd]; exact isUnit_algebraMap' (T := T) M u
    rw [map_mul] at hu
    have ha : IsUnit (algebraMap S T a) := isUnit_of_mul_isUnit_left hu
    refine ⟨d, ha.mul_left_cancel ?_⟩
    rw [mul_one, ← mul_assoc, ← map_mul, ← hd, mul_comm (algebraMap S T (u : S)) x]
    exact hx
  · left
    refine ⟨d, (isUnit_algebraMap' (T := T) M u).mul_left_cancel ?_⟩
    rw [← map_mul, ← hd, ← hx]
    ring

/-- A localization of a valuation ring is a valuation ring. -/
theorem preValuationRing_localization (M : Submonoid S) [IsLocalization M T] :
    PreValuationRing T := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨⟨a, u⟩, hx⟩ := IsLocalization.surj M x
  obtain ⟨⟨b, v⟩, hy⟩ := IsLocalization.surj M y
  simp only at hx hy
  obtain ⟨eu, heu⟩ := (isUnit_algebraMap' (T := T) M u).exists_right_inv
  obtain ⟨ev, hev⟩ := (isUnit_algebraMap' (T := T) M v).exists_right_inv
  rcases ValuationRing.dvd_total a b with ⟨d, hd⟩ | ⟨d, hd⟩
  · refine ⟨algebraMap S T (u : S) * algebraMap S T d * ev, Or.inl ?_⟩
    calc x * (algebraMap S T (u : S) * algebraMap S T d * ev)
        = (x * algebraMap S T (u : S)) * algebraMap S T d * ev := by ring
      _ = algebraMap S T b * ev := by rw [hx, ← map_mul, ← hd]
      _ = y * (algebraMap S T (v : S) * ev) := by rw [← hy]; ring
      _ = y := by rw [hev, mul_one]
  · refine ⟨algebraMap S T (v : S) * algebraMap S T d * eu, Or.inr ?_⟩
    calc y * (algebraMap S T (v : S) * algebraMap S T d * eu)
        = (y * algebraMap S T (v : S)) * algebraMap S T d * eu := by ring
      _ = algebraMap S T a * eu := by rw [hy, ← map_mul, ← hd]
      _ = x * (algebraMap S T (u : S) * eu) := by rw [← hx]; ring
      _ = x := by rw [heu, mul_one]

/-- The contracted system is pairwise solvable when the differences of the centres contract. -/
theorem pairwise_comap' (M : Submonoid S) [IsLocalization M T] {ι : Type u} (b : ι → Ideal T)
    (t : ι → S)
    (h : ∀ i j, b i ≠ ⊤ → b j ≠ ⊤ → algebraMap S T (t i - t j) ∈ b i ⊔ b j) :
    ∀ i j, ∃ z : S, z - t i ∈ (b i).comap (algebraMap S T) ∧
      z - t j ∈ (b j).comap (algebraMap S T) := by
  have := preValuationRing_localization (T := T) M
  intro i j
  by_cases hi : b i = ⊤
  · exact ⟨t j, by rw [hi, Ideal.comap_top]; trivial, by simp⟩
  by_cases hj : b j = ⊤
  · exact ⟨t i, by simp, by rw [hj, Ideal.comap_top]; trivial⟩
  have hd := h i j hi hj
  rcases ideal_le_total T (b i) (b j) with hle | hle
  · rw [sup_eq_right.mpr hle] at hd
    exact ⟨t i, by simp, Ideal.mem_comap.mpr hd⟩
  · rw [sup_eq_left.mpr hle] at hd
    refine ⟨t j, Ideal.mem_comap.mpr ?_, by simp⟩
    have hrw : algebraMap S T (t j - t i) = -algebraMap S T (t i - t j) := by
      rw [← map_neg]; ring_nf
    rw [hrw]
    exact neg_mem hd

theorem congruenceSolvable_localization (M : Submonoid S) [IsLocalization M T] [Nontrivial T]
    (hcs : CongruenceSolvable S) : CongruenceSolvable T := by
  classical
  have := preValuationRing_localization (T := T) M
  intro ι b r hpair
  set π := algebraMap S T with hπ
  -- differences of centres lie in the sup
  have hdiff : ∀ i j, r i - r j ∈ b i ⊔ b j := by
    intro i j
    obtain ⟨x, hx1, hx2⟩ := hpair i j
    have : r i - r j = (x - r j) - (x - r i) := by ring
    rw [this]
    exact sub_mem (Ideal.mem_sup_right hx2) (Ideal.mem_sup_left hx1)
  have hnonunit : ∀ i, b i ≠ ⊤ → ∀ x ∈ b i, ¬ IsUnit x := fun i hi x hx hu =>
    hi (Ideal.eq_top_of_isUnit_mem _ hx hu)
  have hrange : ∀ x : T, ¬ IsUnit x → ∃ a : S, π a = x := by
    intro x hx
    rcases mem_range_or_inv_mem_range' (T := T) M x with h | ⟨a, ha⟩
    · exact h
    · exact absurd (isUnit_of_mul_isUnit_right (show IsUnit (π a * x) by rw [ha]; exact isUnit_one))
        hx
  by_cases hcase : ∃ i₀, b i₀ ≠ ⊤ ∧ ¬ ∃ a : S, π a = r i₀
  · -- Gill's second case: no centre is in the image of `S`, so all centres are units.
    obtain ⟨i₀, hi₀top, hi₀ran⟩ := hcase
    have hchoice : ∀ i, ∃ a : S, b i = ⊤ ∨ π a * r i = 1 := by
      intro j
      by_cases hj : b j = ⊤
      · exact ⟨0, Or.inl hj⟩
      have hjran : ¬ ∃ a : S, π a = r j := by
        rintro ⟨a, ha⟩
        refine hi₀ran ?_
        have hle : b i₀ ⊔ b j ≤ IsLocalRing.maximalIdeal T :=
          sup_le (IsLocalRing.le_maximalIdeal hi₀top) (IsLocalRing.le_maximalIdeal hj)
        have hmem := hle (hdiff i₀ j)
        have hnu : ¬ IsUnit (r i₀ - r j) :=
          mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hmem)
        obtain ⟨c, hc⟩ := hrange _ hnu
        exact ⟨c + a, by rw [map_add, hc, ha]; ring⟩
      rcases mem_range_or_inv_mem_range' (T := T) M (r j) with h | ⟨a, ha⟩
      · exact absurd h hjran
      · exact ⟨a, Or.inr ha⟩
    choose s hs using hchoice
    have hsunit : ∀ i, b i ≠ ⊤ → IsUnit (π (s i)) := fun i hi =>
      isUnit_of_mul_isUnit_left
        (show IsUnit (π (s i) * r i) by rw [(hs i).resolve_left hi]; exact isUnit_one)
    have hpc : ∀ i j, b i ≠ ⊤ → b j ≠ ⊤ → π (s i - s j) ∈ b i ⊔ b j := by
      intro i j hi hj
      have hi' := (hs i).resolve_left hi
      have hj' := (hs j).resolve_left hj
      have key : π (s i - s j) = (-(π (s i) * π (s j))) * (r i - r j) := by
        rw [map_sub]; linear_combination (π (s j)) * hi' - (π (s i)) * hj'
      rw [key]
      exact Ideal.mul_mem_left _ _ (hdiff i j)
    obtain ⟨z, hz⟩ := hcs ι (fun i => (b i).comap π) s (pairwise_comap' (T := T) M b s hpc)
    have hz0 : IsUnit (π z) := by
      have h1 : π (z - s i₀) ∈ b i₀ := hz i₀
      rw [map_sub] at h1
      have hrw : π z = (π z - π (s i₀)) + π (s i₀) := by ring
      rw [hrw]
      exact isUnit_add_of_mem_maximalIdeal (hsunit i₀ hi₀top)
        (IsLocalRing.le_maximalIdeal hi₀top h1)
    obtain ⟨w, hw⟩ := hz0.exists_right_inv
    refine ⟨w, fun i => ?_⟩
    by_cases hi : b i = ⊤
    · rw [hi]; trivial
    · have hi' := (hs i).resolve_left hi
      have h1 : π (z - s i) ∈ b i := hz i
      rw [map_sub] at h1
      have key : w - r i = (-(w * r i)) * (π z - π (s i)) := by
        linear_combination (r i) * hw - w * hi'
      rw [key]
      exact Ideal.mul_mem_left _ _ h1
  · -- Gill's first case: every centre is in the image of `S`.
    push Not at hcase
    have hchoice : ∀ i, ∃ a : S, b i = ⊤ ∨ π a = r i := by
      intro i
      by_cases hi : b i = ⊤
      · exact ⟨0, Or.inl hi⟩
      · obtain ⟨a, ha⟩ := hcase i hi
        exact ⟨a, Or.inr ha⟩
    choose t ht using hchoice
    have hpc : ∀ i j, b i ≠ ⊤ → b j ≠ ⊤ → π (t i - t j) ∈ b i ⊔ b j := by
      intro i j hi hj
      have hi' : π (t i) = r i := (ht i).resolve_left hi
      have hj' : π (t j) = r j := (ht j).resolve_left hj
      rw [map_sub, hi', hj']
      exact hdiff i j
    obtain ⟨z, hz⟩ := hcs ι (fun i => (b i).comap π) t (pairwise_comap' (T := T) M b t hpc)
    refine ⟨π z, fun i => ?_⟩
    by_cases hi : b i = ⊤
    · rw [hi]; trivial
    · have hi' : π (t i) = r i := (ht i).resolve_left hi
      have h2 : π (z - t i) ∈ b i := hz i
      rw [map_sub, hi'] at h2
      exact h2


/-- A system of congruences over a trivial ring is trivially solvable. -/
theorem congruenceSolvable_of_subsingleton {A : Type u} [Ring A] [Subsingleton A] :
    CongruenceSolvable A :=
  fun _ b r _ => ⟨0, fun i => by
    have : (0 : A) - r i = 0 := Subsingleton.elim _ _
    rw [this]
    exact (b i).zero_mem⟩

/-- **Gill 1971, Lemma 2, almost maximal case.**  A localization of an almost maximal valuation
ring is an almost maximal valuation ring.  (The proof reduces to the *maximal* case: a proper
quotient of the localization is a localization of the corresponding proper quotient of the base,
which is maximal by almost maximality.) -/
theorem isAlmostMaximalValuation_localization {S : Type u} [CommRing S]
    (hS : IsAlmostMaximalValuation S) {T : Type u} [CommRing T] [Algebra S T]
    (M : Submonoid S) [IsLocalization M T] : IsAlmostMaximalValuation T := by
  have hpv : PreValuationRing S := PreValuationRing.iff_ideal_total.mpr ⟨fun A B => hS.1 A B⟩
  have hpvT : PreValuationRing T := preValuationRing_localization (T := T) M
  refine ⟨fun A B => ideal_le_total T A B, fun K hK => ?_⟩
  by_cases hsub : Subsingleton (T ⧸ K)
  · exact congruenceSolvable_of_subsingleton
  rw [not_subsingleton_iff_nontrivial] at hsub
  have := hsub
  set I : Ideal S := K.under S with hI
  have hKmap : I.map (algebraMap S T) = K := IsLocalization.map_under M T K
  have hI0 : I ≠ ⊥ := by
    obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    obtain ⟨⟨a, u⟩, hau⟩ := IsLocalization.surj M x
    simp only at hau
    have haK : algebraMap S T a ∈ K := by
      rw [← hau]
      exact K.mul_mem_right _ hxK
    have ha0 : a ≠ 0 := by
      rintro rfl
      obtain ⟨eu, heu⟩ := (isUnit_algebraMap' (T := T) M u).exists_right_inv
      refine hx0 ?_
      calc x = (x * algebraMap S T (u : S)) * eu := by rw [mul_assoc, heu, mul_one]
        _ = 0 := by rw [hau, map_zero, zero_mul]
    intro hbot
    have haI : a ∈ I := haK
    rw [hbot, Submodule.mem_bot] at haI
    exact ha0 haI
  have : PreValuationRing (S ⧸ I) := preValuationRing_quotient I
  have hcs : CongruenceSolvable (S ⧸ I) := hS.2 I hI0
  have e : (T ⧸ I.map (algebraMap S T)) ≃+* (T ⧸ K) := Ideal.quotEquivOfEq hKmap
  have : Nontrivial (T ⧸ I.map (algebraMap S T)) := by
    obtain ⟨x, y, hxy⟩ := hsub.exists_pair_ne
    exact ⟨e.symm x, e.symm y, fun h => hxy (by
      rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, h])⟩
  exact CongruenceSolvable.of_ringEquiv e
    (congruenceSolvable_localization (S := S ⧸ I) (T := T ⧸ I.map (algebraMap S T))
      (Algebra.algebraMapSubmonoid (S ⧸ I) M) hcs)

end GeneralLocalization

end Kaplansky

end DartLean
