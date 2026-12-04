/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P63.Def
public import LeanPool.Dart.RingProperties.P64.Def
public import LeanPool.Dart.Proofs.ChainConditions.Goldie
public import LeanPool.Dart.Proofs.Radicals.Levitzki
public import LeanPool.Dart.Proofs.RingProperties.P46.Def
public import Mathlib.RingTheory.HopkinsLevitzki

/-! # Database of Ring Theory logic entry 000241 -/

@[expose] public section

namespace DartLean

namespace T241Aux

variable {R : Type*} [Ring R]

/-- The descending chain of left ideals `R * a ⊇ R * a² ⊇ ⋯`, packaged for
`IsArtinian.monotone_stabilizes`. Right multiplication (`LinearMap.mulRight`) is an endomorphism
of `R` as a **left** `R`-module (`(r • x) * a = r • (x * a)` is just associativity); its range is
the left ideal `R * a` and its kernel is the left annihilator `{c | c * a = 0}`, so the two chains
below are chains of left ideals — exactly what left DCC/ACC control. -/
def iterateImageChain (a : R) : ℕ →o (Submodule R R)ᵒᵈ where
  toFun m := LinearMap.range (LinearMap.mulRight R (a ^ m))
  monotone' i j hij := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    exact ⟨x * a ^ k, by
      simp only [LinearMap.mulRight_apply, mul_assoc, ← pow_add, Nat.add_comm k i]⟩

/-- The ascending chain of left annihilators `l.ann a ⊆ l.ann a² ⊆ ⋯`, packaged for
`monotone_stabilizes_iff_noetherian`. -/
def iterateAnnihilatorChain (a : R) : ℕ →o Submodule R R where
  toFun m := LinearMap.ker (LinearMap.mulRight R (a ^ m))
  monotone' i j hij := by
    intro c hc
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    simp only [LinearMap.mem_ker, LinearMap.mulRight_apply] at hc ⊢
    rw [pow_add, ← mul_assoc, hc, zero_mul]

/-- **A left Artinian ring is π-regular.**

Fitting's lemma applied to right multiplication by `a` on `R` as a left module. Left DCC makes
`R * aᵐ` stabilize and left ACC (Hopkins–Levitzki: left Artinian ⟹ left Noetherian) makes
`l.ann aᵐ` stabilize; at a common index `N ≥ 1` we get `a^N = w * a^N * a^N` from the first, and
then `(1 - a^N * w) * a^(2N) = 0` forces `(1 - a^N * w) * a^N = 0` by the second, i.e.
`a^N * w * a^N = a^N`. -/
theorem T241_piRegular_of_isArtinianRing (R : Type*) [Ring R] [IsArtinianRing R] (a : R) :
    ∃ (x : R) (n : ℕ), 0 < n ∧ a ^ n * x * a ^ n = a ^ n := by
  obtain ⟨n₁, h₁⟩ := IsArtinian.monotone_stabilizes (iterateImageChain a)
  obtain ⟨n₂, h₂⟩ :=
    monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherianRing R)
      (iterateAnnihilatorChain a)
  set N := max (max n₁ n₂) 1
  have hN1 : n₁ ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN2 : n₂ ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  -- the two stabilizations, between index `N` and index `N + N`
  -- (`(Submodule R R)ᵒᵈ` is definitionally `Submodule R R`, so these retype silently)
  have himg : LinearMap.range (LinearMap.mulRight R (a ^ N))
      = LinearMap.range (LinearMap.mulRight R (a ^ (N + N))) := by
    change iterateImageChain a N = iterateImageChain a (N + N)
    rw [← h₁ N hN1, h₁ (N + N) (hN1.trans (Nat.le_add_right _ _))]
  have hann : LinearMap.ker (LinearMap.mulRight R (a ^ N))
      = LinearMap.ker (LinearMap.mulRight R (a ^ (N + N))) := by
    change iterateAnnihilatorChain a N = iterateAnnihilatorChain a (N + N)
    rw [← h₂ N hN2, h₂ (N + N) (hN2.trans (Nat.le_add_right _ _))]
  -- `a ^ N ∈ R * a ^ (N + N)`, i.e. `a ^ N = w * a ^ N * a ^ N` for some `w`
  have hmem : a ^ N ∈ LinearMap.range (LinearMap.mulRight R (a ^ (N + N))) := by
    rw [← himg]
    exact ⟨1, by simp⟩
  obtain ⟨w, hw⟩ := hmem
  simp only [LinearMap.mulRight_apply, pow_add] at hw
  refine ⟨w, N, hNpos, ?_⟩
  -- `c := 1 - a ^ N * w` kills `a ^ (N + N)`, hence (by `hann`) already kills `a ^ N`
  have hc : (1 - a ^ N * w) * a ^ (N + N) = 0 := by
    rw [pow_add, sub_mul, one_mul, mul_assoc (a ^ N) w, hw, sub_self]
  have key : (1 - a ^ N * w) * a ^ N = 0 :=
    LinearMap.mem_ker.mp (by rw [hann]; exact LinearMap.mem_ker.mpr hc)
  rw [sub_mul, one_mul] at key
  exact (sub_eq_zero.mp key).symm

/-- **In a π-regular ring every element of the Jacobson radical is nilpotent.**

`aⁿ x aⁿ = aⁿ` makes `e := aⁿ x` idempotent, and `e` lies in `J(R)` (a two-sided ideal) as soon as
`a` does; but `1 - e` is a unit and `e * (1 - e) = 0`, so `e = 0` and `aⁿ = e * aⁿ = 0`. -/
theorem T241_isNilpotent_of_mem_jacobson (R : Type*) [Ring R]
    (hreg : ∀ a : R, ∃ (x : R) (n : ℕ), 0 < n ∧ a ^ n * x * a ^ n = a ^ n)
    {a : R} (ha : a ∈ Ring.jacobson R) : IsNilpotent a := by
  obtain ⟨x, n, hn, hx⟩ := hreg a
  have hpow : a ^ n ∈ Ring.jacobson R := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
    rw [pow_succ]
    exact Ideal.mul_mem_left _ _ ha
  have hemem : a ^ n * x ∈ Ring.jacobson R := Ideal.mul_mem_right _ _ hpow
  have hidem : (a ^ n * x) * (a ^ n * x) = a ^ n * x := by
    rw [← mul_assoc, hx]
  have hunit : IsUnit (1 - a ^ n * x) := isUnit_one_sub_of_mem_jacobson hemem
  have hzero : (a ^ n * x) * (1 - a ^ n * x) = 0 := by
    rw [mul_sub, mul_one, hidem, sub_self]
  have he : a ^ n * x = 0 := by
    obtain ⟨u, hu⟩ := hunit
    have h0 : a ^ n * x * (u : R) = 0 := by rw [hu]; exact hzero
    calc a ^ n * x = a ^ n * x * (u : R) * (↑u⁻¹ : R) := by simp [mul_assoc]
      _ = 0 := by rw [h0, zero_mul]
  exact ⟨n, by rw [← hx, he, zero_mul]⟩

/-- **Left Noetherian + π-regular ⟹ semiprimary.**

The semisimple half is now proved: `R ⧸ J(R)` is left Noetherian, π-regular and *semiprimitive*,
hence semiprime, hence — by **Goldie's theorem** (`DartLean/Slop/ChainConditions/Goldie.lean`) —
    left nonsingular
of finite left uniform dimension, in which every regular element is a unit (π-regularity), and
therefore semisimple: `Goldie.isSemisimpleRing_of_jacobson_eq_bot_of_piRegular`.

The nilpotence half is `DartLean.Levitzki.isNilpotent_jacobson`, i.e. Levitzki's theorem,
supplied by `DartLean/Slop/Radicals/Levitzki.lean`. -/
theorem T241_isSemiprimaryRing_of_piRegular (R : Type*) [Ring R] [IsNoetherianRing R]
    (hreg : ∀ a : R, ∃ (x : R) (n : ℕ), 0 < n ∧ a ^ n * x * a ^ n = a ^ n) :
    IsSemiprimaryRing R := by
  refine ⟨?_, DartLean.Levitzki.isNilpotent_jacobson fun a ha =>
    T241_isNilpotent_of_mem_jacobson R hreg ha⟩
  have hnq : IsNoetherianRing (R ⧸ Ring.jacobson R) :=
    isNoetherianRing_of_surjective R _ (Ideal.Quotient.mk (Ring.jacobson R))
      Ideal.Quotient.mk_surjective
  refine Goldie.isSemisimpleRing_of_jacobson_eq_bot_of_piRegular hnq
    (Ring.jacobson_quotient_jacobson R) ?_
  intro b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨x, n, hn, hx⟩ := hreg a
  refine ⟨Ideal.Quotient.mk _ x, n, hn, ?_⟩
  have := congrArg (Ideal.Quotient.mk (Ring.jacobson R)) hx
  simpa using this

end T241Aux

variable {R : Type*} [Ring R]

/-- DART `LOG_000241` (`app = "ring"`, `active = true`, `variety = 1`):
*"ring is Artinian on the right **<==>** ring is π-regular **AND** ring is Noetherian on the
right."*

Raw DART: `hyps = ring_deduced("has", 3, 63)`,
`concs = ring_deduced("has", 0, 46) AND ring_deduced("has", 3, 64)`. Side code `3` = right,
side code `0` = non-chiral (π-regularity is palindromic, and `P46` is a
`SymmetricRingProperty` here). Following this repo's left-handed convention (see
`DartLean/RingProperty.lean`), the two genuinely chiral properties are stated on the **left**;
the right-handed reading DART states is the instantiation of this theorem at `Rᵐᵒᵖ`.

## Extra hypotheses

None beyond `Ring R`. In particular no commutativity and no `Nontrivial` is needed for the
forward direction, which is fully proved here.

## Status

The forward direction (`⟹`) is proved: Hopkins–Levitzki gives left Noetherian
(`instance [IsArtinianRing R] : IsNoetherianRing R`), and `T241_piRegular_of_isArtinianRing`
gives π-regularity by a Fitting-lemma argument.

The converse (`←`, left Noetherian + π-regular ⟹ left Artinian) is proved as well.  Its last
missing ingredient was **Levitzki's theorem** (`DartLean.Levitzki.isNilpotent_jacobson`: a nil
    ideal of
a left Noetherian ring is nilpotent; Lam, *A First Course in Noncommutative Rings*, (10.30)), now
proved in `DartLean/Slop/Radicals/Levitzki.lean`.  The other ingredients:

* `T241_isNilpotent_of_mem_jacobson` — π-regularity makes `J(R)` nil (idempotents in `J` vanish);
* `T241_isSemiprimaryRing_of_piRegular` — the semisimplicity of `R ⧸ J(R)` now follows from
  **Goldie's theorem** (`DartLean/Slop/ChainConditions/Goldie.lean`), since `R ⧸ J(R)` is
    semiprimitive (hence
  semiprime), left Noetherian and π-regular, so it is left nonsingular of finite left uniform
  dimension and all its regular elements are units;
* given semiprimacy, Mathlib's Hopkins–Levitzki
  (`IsSemiprimaryRing.isNoetherian_iff_isArtinian`) finishes.

`#print axioms` for `T241` reports only `propext, Classical.choice, Quot.sound`.  The two halves
    are kept split off as `T241_mp` and `T241_mpr`. -/
theorem T241_mp : P63.left R → P46 R ∧ P64.left R := by
  dsimp [P63, P64, P46]
  intro h
  have : IsArtinianRing R := h
  exact ⟨T241Aux.T241_piRegular_of_isArtinianRing R, inferInstance⟩

/-- The converse half of `LOG_000241`: left Noetherian + π-regular ⟹ left Artinian. -/
theorem T241_mpr : P46 R ∧ P64.left R → P63.left R := by
  dsimp [P63, P64, P46]
  rintro ⟨hreg, hnoeth⟩
  have hnoeth' : IsNoetherianRing R := hnoeth
  have hsemi : IsSemiprimaryRing R := T241Aux.T241_isSemiprimaryRing_of_piRegular R hreg
  exact IsSemiprimaryRing.isNoetherian_iff_isArtinian.mp hnoeth'

@[dart_ring_theorem]
theorem T241 : P63.left R ↔ P46 R ∧ P64.left R := ⟨T241_mp, T241_mpr⟩

end DartLean
