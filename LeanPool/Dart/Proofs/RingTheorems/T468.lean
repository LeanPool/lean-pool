/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P2.Def
public import LeanPool.Dart.RingProperties.P8.Def
public import LeanPool.Dart.Proofs.RingProperties.P92.Def

/-! # Database of Ring Theory logic entry 000468 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000468`: *"ring is continuous on the right AND ring is domain `===>` ring is
division ring."*

`P92` (continuous) is a plain `RingProperty` and DART states it with side code `3` ("on the
right"); per this repo's left-handed convention that is formalized as `P92.left R`, i.e.
the *left*-module version of C1 + C2.  `P8` (domain) and `P2` (division ring) are symmetric.

Mathematical content: only the C2 half of continuity is used.  For `a ≠ 0` the map
`r ↦ r * a` is an injective `R`-linear endomorphism of `R` (injective because `R` is a domain),
so the left ideal `Ra = range` is isomorphic as a left `R`-module to `R = ⊤`, which is a direct
summand of `R`.  C2 then makes `Ra` a direct summand: `R = Ra ⊕ I'`.  Writing `1 = e + z` with
`e ∈ Ra`, `z ∈ I'`, the usual computation `e = e * e + e * z` puts `e - e * e ∈ Ra ⊓ I' = ⊥`, so
`e` is idempotent, and a domain has no idempotents besides `0` and `1`.  `e = 0` would force
`a ∈ Ra ⊓ I' = ⊥`, contradicting `a ≠ 0`; so `e = 1`, giving `b * a = 1`.  A one-sided inverse in
a domain is two-sided (`(a * b - 1) * a = 0` and `a ≠ 0`), so `a` is a unit. -/
@[dart_ring_theorem]
theorem T468 : P92.left R ∧ P8 R → P2 R := by
  dsimp [P92, P8, P2]
  rintro ⟨⟨-, hC2⟩, hdom⟩
  have _ := hdom
  refine ⟨inferInstance, fun a ha ↦ ?_⟩
  set f : R →ₗ[R] R := LinearMap.toSpanSingleton R R a with hfdef
  have hfa : ∀ r : R, f r = r * a := fun r ↦ rfl
  have hinj : Function.Injective f := by
    intro x y hxy
    rw [hfa, hfa] at hxy
    exact mul_right_cancel₀ ha hxy
  obtain ⟨I', hI'⟩ := hC2 (LinearMap.range f) ⊤ ⟨⊥, isCompl_top_bot⟩
    ⟨(LinearEquiv.ofInjective f hinj).symm.trans Submodule.topEquiv.symm⟩
  have h1 : (1 : R) ∈ LinearMap.range f ⊔ I' := by
    rw [hI'.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨e, he, z, hz, hsum⟩ := Submodule.mem_sup.mp h1
  -- `e` is idempotent: `e - e * e = e * z ∈ Ra ⊓ I' = ⊥`.
  have h2 : e * e + e * z = e := by rw [← mul_add, hsum, mul_one]
  have hez : e * z = e - e * e := eq_sub_of_add_eq' h2
  have hee : e * e ∈ LinearMap.range f := by
    simpa [smul_eq_mul] using (LinearMap.range f).smul_mem e he
  have hmemB : e - e * e ∈ I' := by
    rw [← hez]
    simpa [smul_eq_mul] using I'.smul_mem e hz
  have hzero : e - e * e = 0 := by
    have hmem : e - e * e ∈ LinearMap.range f ⊓ I' := ⟨sub_mem he hee, hmemB⟩
    rw [hI'.inf_eq_bot] at hmem
    simpa using hmem
  have hidem : e = e * e := sub_eq_zero.mp hzero
  have hsplit : e * (e - 1) = 0 := by
    rw [mul_sub, mul_one]
    exact sub_eq_zero.mpr hidem.symm
  rcases mul_eq_zero.mp hsplit with h | h
  · -- `e = 0` forces `a ∈ Ra ⊓ I' = ⊥`, contradicting `a ≠ 0`.
    exfalso
    rw [h, zero_add] at hsum
    have hz1 : (1 : R) ∈ I' := hsum ▸ hz
    have haI' : a ∈ I' := by simpa [smul_eq_mul] using I'.smul_mem a hz1
    have haR : a ∈ LinearMap.range f := ⟨1, by rw [hfa, one_mul]⟩
    have hmem : a ∈ LinearMap.range f ⊓ I' := ⟨haR, haI'⟩
    rw [hI'.inf_eq_bot] at hmem
    exact ha (by simpa using hmem)
  · -- `e = 1`, so `1 ∈ Ra`: some `b` has `b * a = 1`.
    have he1 : e = 1 := sub_eq_zero.mp h
    obtain ⟨b, hb⟩ := he
    have hba : b * a = 1 := by rw [← hfa b, hb, he1]
    have hab : a * b = 1 := by
      have h3 : (a * b - 1) * a = 0 := by
        rw [sub_mul, one_mul, mul_assoc, hba, mul_one, sub_self]
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact sub_eq_zero.mp h4
      · exact absurd h4 ha
    exact ⟨⟨a, b, hab, hba⟩, rfl⟩

end DartLean
