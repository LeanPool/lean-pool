/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P76.Def
public import LeanPool.Dart.Proofs.RingProperties.P159.Def
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! The local half works verbatim for a noncommutative local ring and its *left* ideals
(`Ideal R`, with `Ideal.span {a} = R a`). -/

@[expose] public section

universe u

namespace DartLean

namespace Arithmetical

section LocalRing



variable {R : Type u} [Ring R] [IsLocalRing R]

/-- Step 1 towards "local + distributive ⟹ chain ring": in a local ring whose ideal lattice is
distributive, `a` lies in `(b)` or in `(a + b)`.

Indeed `a = (a + b) - b ∈ (a) ⊓ ((a+b) ⊔ (b)) = ((a) ⊓ (a+b)) ⊔ ((a) ⊓ (b))`, so `a = u + v`
with `u = p * a ∈ (a+b)` and `v = r * a ∈ (b)`, whence `(p + r) * a = a`. If `r` is a unit then
`a ∈ (b)`; if `p` is a unit then `a ∈ (a+b)`; and if neither is, `p + r` is a nonunit, so
`1 - (p + r)` is a unit killing `a`, i.e. `a = 0 ∈ (b)`. -/
theorem mem_span_or_mem_span_add
    (h : ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K) (a b : R) :
    a ∈ Ideal.span {b} ∨ a ∈ Ideal.span {a + b} := by
  have ha : a ∈ Ideal.span {a} ⊓ (Ideal.span {a + b} ⊔ Ideal.span {b}) := by
    refine ⟨Ideal.mem_span_singleton_self a, ?_⟩
    have hab : (a + b) - b ∈ Ideal.span {a + b} ⊔ Ideal.span {b} :=
      sub_mem (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
        (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    simpa using hab
  rw [h] at ha
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp ha
  obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.mp hu.1
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hv.1
  by_cases hru : IsUnit r
  · obtain ⟨s, hs⟩ := hru.exists_left_inv
    refine Or.inl ?_
    have hav : a = s * v := by rw [← hr, ← mul_assoc, hs, one_mul]
    have : s * v ∈ Ideal.span {b} := Ideal.mul_mem_left _ _ hv.2
    rwa [← hav] at this
  by_cases hpu : IsUnit p
  · obtain ⟨s, hs⟩ := hpu.exists_left_inv
    refine Or.inr ?_
    have hau : a = s * u := by rw [← hp, ← mul_assoc, hs, one_mul]
    have : s * u ∈ Ideal.span {a + b} := Ideal.mul_mem_left _ _ hu.2
    rwa [← hau] at this
  · refine Or.inl ?_
    have hunit := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _
      (IsLocalRing.nonunits_add hpu hru)
    have hz : (1 - (p + r)) * a = 0 := by
      have hpra : (p + r) * a = a := by rw [add_mul, hp, hr, huv]
      rw [sub_mul, one_mul, hpra, sub_self]
    have ha0 : a = 0 := hunit.mul_right_eq_zero.mp hz
    rw [ha0]
    exact Ideal.zero_mem _

/-- Step 2: in a local ring whose ideal lattice is distributive, any two principal ideals are
comparable. -/
theorem mem_span_or_mem_span
    (h : ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K) (a b : R) :
    a ∈ Ideal.span {b} ∨ b ∈ Ideal.span {a} := by
  rcases mem_span_or_mem_span_add h a b with ha | ha
  · exact Or.inl ha
  rcases mem_span_or_mem_span_add h b a with hb | hb
  · exact Or.inr hb
  rw [add_comm b a] at hb
  obtain ⟨α, hα⟩ := Ideal.mem_span_singleton'.mp ha
  obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton'.mp hb
  by_cases hαu : IsUnit α
  · obtain ⟨s, hs⟩ := hαu.exists_left_inv
    have hc : a + b = s * a := by conv_rhs => rw [← hα, ← mul_assoc, hs, one_mul]
    exact Or.inr (Ideal.mem_span_singleton'.mpr ⟨β * s, by rw [mul_assoc, ← hc, hβ]⟩)
  by_cases hβu : IsUnit β
  · obtain ⟨s, hs⟩ := hβu.exists_left_inv
    have hc : a + b = s * b := by conv_rhs => rw [← hβ, ← mul_assoc, hs, one_mul]
    exact Or.inl (Ideal.mem_span_singleton'.mpr ⟨α * s, by rw [mul_assoc, ← hc, hα]⟩)
  · refine Or.inl ?_
    have hunit := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _
      (IsLocalRing.nonunits_add hαu hβu)
    have hz : (1 - (α + β)) * (a + b) = 0 := by
      have hab : (α + β) * (a + b) = a + b := by rw [add_mul, hα, hβ]
      rw [sub_mul, one_mul, hab, sub_self]
    have hab0 : a + b = 0 := hunit.mul_right_eq_zero.mp hz
    have ha0 : a = 0 := by rw [← hα, hab0, mul_zero]
    rw [ha0]
    exact Ideal.zero_mem _

/-- A **local** ring with distributive lattice of left ideals is a left chain (uniserial) ring:
its left ideals are linearly ordered. This is the local half of Jensen's theorem. -/
theorem total_of_isLocalRing (h : ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K)
    (I J : Ideal R) : I ≤ J ∨ J ≤ I := by
  by_contra hc
  push Not at hc
  obtain ⟨a, haI, haJ⟩ := IsConcreteLE.not_le_iff_exists.mp hc.1
  obtain ⟨b, hbJ, hbI⟩ := IsConcreteLE.not_le_iff_exists.mp hc.2
  rcases mem_span_or_mem_span h a b with hab | hab
  · exact haJ ((Ideal.span_singleton_le_iff_mem _).mpr hbJ hab)
  · exact hbI ((Ideal.span_singleton_le_iff_mem _).mpr haI hab)

end LocalRing

section Localization

variable {R : Type u} [CommRing R]

/-- Distributivity of the ideal lattice passes to every localization: every ideal of `S` is
extended from `R` (`IsLocalization.map_under`), and ideal extension along a localization map
preserves `⊓` (`IsLocalization.map_inf`) and `⊔`. -/
theorem distrib_of_isLocalization {S : Type u} [CommRing S] [Algebra R S] (M : Submonoid R)
    [IsLocalization M S] (h : ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K)
    (I J K : Ideal S) : I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K := by
  obtain ⟨I, rfl⟩ : ∃ I' : Ideal R, Ideal.map (algebraMap R S) I' = I :=
    ⟨I.under R, IsLocalization.map_under M S I⟩
  obtain ⟨J, rfl⟩ : ∃ J' : Ideal R, Ideal.map (algebraMap R S) J' = J :=
    ⟨J.under R, IsLocalization.map_under M S J⟩
  obtain ⟨K, rfl⟩ : ∃ K' : Ideal R, Ideal.map (algebraMap R S) K' = K :=
    ⟨K.under R, IsLocalization.map_under M S K⟩
  rw [← Ideal.map_sup, ← IsLocalization.map_inf M S, ← IsLocalization.map_inf M S,
    ← IsLocalization.map_inf M S, ← Ideal.map_sup, h]

/-- Local–global principle for containment of ideals: `I ≤ J` may be checked after localizing at
every maximal ideal. -/
theorem le_of_forall_localization_le {I J : Ideal R}
    (h : ∀ (m : Ideal R) [m.IsMaximal],
      Ideal.map (algebraMap R (Localization.AtPrime m)) I ≤
        Ideal.map (algebraMap R (Localization.AtPrime m)) J) :
    I ≤ J := by
  intro x hx
  by_contra hxJ
  have hne : J.colon {x} ≠ ⊤ := by
    intro hC
    refine hxJ ?_
    have h1 : (1 : R) ∈ J.colon {x} := hC ▸ Submodule.mem_top
    simpa using Submodule.mem_colon_singleton.mp h1
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  have hmem := h m (Ideal.mem_map_of_mem _ hx)
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl] at hmem
  obtain ⟨s, hs, hsx⟩ := hmem
  exact (Ideal.mem_primeCompl_iff.mp hs)
    (hle (Submodule.mem_colon_singleton.mpr (by simpa using hsx)))

/-- If every ideal lattice `Ideal (Localization.AtPrime m)` is a chain, the ideal lattice of `R`
is distributive. -/
theorem distrib_of_forall_localization_total
    (h : ∀ (m : Ideal R) [m.IsMaximal],
      ∀ I J : Ideal (Localization.AtPrime m), I ≤ J ∨ J ≤ I)
    (I J K : Ideal R) : I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K := by
  refine le_antisymm ?_
    (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right))
  refine le_of_forall_localization_le fun m _ ↦ ?_
  rw [IsLocalization.map_inf m.primeCompl, Ideal.map_sup, Ideal.map_sup,
    IsLocalization.map_inf m.primeCompl, IsLocalization.map_inf m.primeCompl]
  refine le_of_eq ?_
  rcases h m (Ideal.map (algebraMap R (Localization.AtPrime m)) J)
      (Ideal.map (algebraMap R (Localization.AtPrime m)) K) with hJK | hJK
  · rw [sup_eq_right.mpr hJK, sup_eq_right.mpr (inf_le_inf_left _ hJK)]
  · rw [sup_eq_left.mpr hJK, sup_eq_left.mpr (inf_le_inf_left _ hJK)]

end Localization

end Arithmetical

/-- **Jensen's theorem** for the two definitions DART gives of an *arithmetical* ring: for a
commutative ring, the ideal lattice is distributive if and only if the localization at every
maximal ideal is a uniserial (chain) ring. -/
theorem distrib_iff_forall_localization_total (R : Type u) [CommRing R] :
    (∀ I J K : Ideal R, I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K) ↔
      ∀ (m : Ideal R) [m.IsMaximal],
        ∀ I J : Ideal (Localization.AtPrime m), I ≤ J ∨ J ≤ I := by
  refine ⟨fun h m _ ↦ ?_, fun h ↦ Arithmetical.distrib_of_forall_localization_total h⟩
  exact Arithmetical.total_of_isLocalRing (Arithmetical.distrib_of_isLocalization m.primeCompl h)

/-- `P159` (formalized as "the ideal lattice is distributive") agrees with DART's primary
definition of *arithmetical*: `R` is commutative and `R` localized at each maximal ideal is
uniserial (`P76`). -/
theorem P159_iff_commRing (R : Type u) [CommRing R] :
    P159 R ↔
      ∀ (m : Ideal R) [m.IsMaximal], P76.left (Localization.AtPrime m) := by
  constructor
  · rintro ⟨_, h⟩ m _
    exact (distrib_iff_forall_localization_total R).mp h m
  · exact fun h ↦ ⟨inferInstance, (distrib_iff_forall_localization_total R).mpr h⟩

/-- The `Ring`-level form of `P159_iff_commRing`: `P159 R` says exactly that `R` is commutative
and each localization at a maximal ideal is uniserial. -/
theorem P159_iff (R : Type u) [Ring R] :
    P159 R ↔ ∃ _ : IsMulCommutative R,
      letI : CommRing R := IsMulCommutative.instCommRing
      ∀ (m : Ideal R) [m.IsMaximal], P76.left (Localization.AtPrime m) := by
  refine exists_congr fun _ ↦ ?_
  let : CommRing R := IsMulCommutative.instCommRing
  exact distrib_iff_forall_localization_total R

end DartLean
