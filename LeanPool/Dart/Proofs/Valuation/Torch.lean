/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Modules.VamosFGC
public import LeanPool.Dart.Proofs.Valuation.GillLocalization
public import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! # Torch rings

The third indecomposable type in the Vámos–Brandal–Wiegand classification of FGC rings:
a Bézout ring `R` with a nonzero prime `P` contained in every prime, uniserial as an `R`-module,
whose proper quotient `R ⧸ P` is an `h`-local domain, and all of whose localizations at maximal
ideals are almost maximal valuation rings (DART's `PROP_000167`; Vámos, *The decomposition of
finitely generated modules and fractionally self-injective rings*, J. London Math. Soc. (2) 16
(1977), p. 218).

The point of this file is Vámos's Lemma 11 for such a ring, i.e. `Vamos.HasFaithfulSummand R`:

* `P` is a **waist**: comparable with *every* ideal (`le_or_le`);
* hence the zero ideal is irreducible (`inf_ne_bot`), so a finitely generated faithful module has
  a faithful element, and the zero divisors form a prime ideal `Z`;
* hence the total quotient ring `Q(R) = R_Z` is **local**, and being Bézout it is a valuation ring;
* `Q(R)` is a localization of `R_m` for any maximal `m ⊇ Z`, so it is an almost maximal valuation
  ring (`Kaplansky.isAlmostMaximalValuation_localization`, Gill's Lemma 2), and it is not a domain
  (`P` is the nilradical), so it is **maximal** (Gill's Proposition 1) and therefore self-injective
  over `R` (`Vamos.baer_TQ_of_isBezout`).
-/

@[expose] public section

universe u

namespace DartLean



namespace Torch

open Kaplansky (TQ)

section Waist

variable {R : Type u} [CommRing R] [IsBezout R] {P : Ideal R}

omit [IsBezout R] in
/-- An element of a prime contained in every prime lies in the Jacobson radical. -/
theorem isUnit_one_sub (hPmin : ∀ Q : Ideal R, Q.IsPrime → P ≤ Q)
    {x : R} (hx : x ∈ P) : IsUnit (1 - x) := by
  by_contra hu
  have hne : Ideal.span ({1 - x} : Set R) ≠ ⊤ := fun h =>
    hu (Ideal.span_singleton_eq_top.mp h)
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  have h1 : (1 - x) ∈ m := hle (Ideal.subset_span (Set.mem_singleton _))
  have h2 : x ∈ m := hPmin m hm.isPrime hx
  exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m (by simpa using m.add_mem h1 h2) isUnit_one)

/-- **`P` is a waist**: in a Bézout ring, a prime ideal contained in every prime ideal is
comparable with every ideal. -/
theorem le_or_le (hP : P.IsPrime) (hPmin : ∀ Q : Ideal R, Q.IsPrime → P ≤ Q)
    (I : Ideal R) : I ≤ P ∨ P ≤ I := by
  by_cases hIP : I ≤ P
  · exact Or.inl hIP
  right
  rw [IsConcreteLE.not_le_iff_exists] at hIP
  obtain ⟨a, haI, haP⟩ := hIP
  intro b hb
  obtain ⟨d, hd⟩ := (IsBezout.isPrincipal_of_FG (Ideal.span {a, b})
    (Submodule.fg_span (Set.toFinite _))).principal
  obtain ⟨r, s, hrs⟩ : ∃ r s : R, r * a + s * b = d := by
    have h1 : d ∈ Ideal.span ({a, b} : Set R) := by
      rw [hd]; exact Submodule.mem_span_singleton_self d
    exact (Ideal.mem_span_pair).mp h1
  obtain ⟨a', ha'⟩ : ∃ a', a = d * a' := by
    have h1 : a ∈ Ideal.span ({a, b} : Set R) := Ideal.subset_span (by simp)
    rw [hd] at h1
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1
    exact ⟨c, by rw [← hc, smul_eq_mul]; ring⟩
  obtain ⟨b', hb'⟩ : ∃ b', b = d * b' := by
    have h1 : b ∈ Ideal.span ({a, b} : Set R) := Ideal.subset_span (by simp)
    rw [hd] at h1
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1
    exact ⟨c, by rw [← hc, smul_eq_mul]; ring⟩
  have hdP : d ∉ P := by
    intro hdP
    exact haP (by rw [ha']; exact P.mul_mem_right _ hdP)
  have hb'P : b' ∈ P := by
    rcases hP.mem_or_mem (show d * b' ∈ P by rw [← hb']; exact hb) with h | h
    · exact absurd h hdP
    · exact h
  have hkey : b * (1 - s * b') = (r * b') * a := by
    calc b * (1 - s * b') = b - (s * b) * b' := by ring
      _ = (r * a + s * b) * b' - (s * b) * b' := by rw [hrs, ← hb']
      _ = (r * b') * a := by ring
  have hunit : IsUnit (1 - s * b') := isUnit_one_sub hPmin (P.mul_mem_left s hb'P)
  obtain ⟨v, hv⟩ := hunit.exists_right_inv
  have : b = ((r * b') * a) * v := by
    calc b = b * ((1 - s * b') * v) := by rw [hv, mul_one]
      _ = (b * (1 - s * b')) * v := by ring
      _ = ((r * b') * a) * v := by rw [hkey]
  rw [this]
  exact I.mul_mem_right _ (I.mul_mem_left _ haI)

/-- **The zero ideal of a torch ring is irreducible.** -/
theorem inf_ne_bot (hP : P.IsPrime) (hPmin : ∀ Q : Ideal R, Q.IsPrime → P ≤ Q)
    (hPuni : ∀ I J : Ideal R, I ≤ P → J ≤ P → I ≤ J ∨ J ≤ I) (hP0 : P ≠ ⊥)
    (A B : Ideal R) (hA : A ≠ ⊥) (hB : B ≠ ⊥) : A ⊓ B ≠ ⊥ := by
  rcases le_or_le hP hPmin A with hAP | hPA
  · rcases le_or_le hP hPmin B with hBP | hPB
    · rcases hPuni A B hAP hBP with h | h
      · rwa [inf_eq_left.mpr h]
      · rwa [inf_eq_right.mpr h]
    · rwa [inf_eq_left.mpr (hAP.trans hPB)]
  · rcases le_or_le hP hPmin B with hBP | hPB
    · rwa [inf_eq_right.mpr (hBP.trans hPA)]
    · intro h
      exact hP0 (le_bot_iff.mp (h ▸ le_inf hPA hPB))

end Waist

section TotalQuotient

variable {R : Type u} [CommRing R] [IsBezout R] [Nontrivial R]

instance nontrivial_TQ : Nontrivial (TQ R) :=
  ⟨⟨algebraMap R (TQ R) 0, algebraMap R (TQ R) 1,
    fun h => zero_ne_one (Kaplansky.algebraMap_injective h)⟩⟩

omit [IsBezout R] [Nontrivial R] in
/-- A nonunit of the total quotient ring is killed by a nonzero element of `R`. -/
theorem exists_ne_zero_mul_eq_zero {x : TQ R} (hx : ¬ IsUnit x) :
    ∃ d : R, d ≠ 0 ∧ x * algebraMap R (TQ R) d = 0 := by
  obtain ⟨⟨a, u⟩, hau⟩ := IsLocalization.surj (nonZeroDivisors R) x
  simp only at hau
  by_cases ha : a ∈ nonZeroDivisors R
  · exact absurd (isUnit_of_mul_isUnit_left
      (show IsUnit (x * algebraMap R (TQ R) (u : R)) by
        rw [hau]; exact Kaplansky.isUnit_algebraMap ⟨a, ha⟩)) hx
  · rw [mem_nonZeroDivisors_iff_left] at ha
    push Not at ha
    obtain ⟨d, hd, hd0⟩ := ha
    refine ⟨d, hd0, ?_⟩
    obtain ⟨eu, heu⟩ := (Kaplansky.isUnit_algebraMap (S := R) u).exists_right_inv
    have h0 : algebraMap R (TQ R) a * algebraMap R (TQ R) d = 0 := by
      rw [← map_mul, hd, map_zero]
    linear_combination (eu * algebraMap R (TQ R) d) * hau
      - (x * algebraMap R (TQ R) d) * heu + eu * h0

omit [IsBezout R] in
/-- Conversely, an element of `Q(R)` killed by a nonzero element of `R` is a nonunit. -/
theorem not_isUnit_of_mul_eq_zero {x : TQ R} {d : R} (hd0 : d ≠ 0)
    (hx : x * algebraMap R (TQ R) d = 0) : ¬ IsUnit x := by
  intro hu
  obtain ⟨w, hw⟩ := hu.exists_left_inv
  have h1 : algebraMap R (TQ R) d = 0 := by
    calc algebraMap R (TQ R) d = (w * x) * algebraMap R (TQ R) d := by rw [hw, one_mul]
      _ = w * (x * algebraMap R (TQ R) d) := by ring
      _ = 0 := by rw [hx, mul_zero]
  exact hd0 (Kaplansky.algebraMap_injective (by simpa using h1))

omit [IsBezout R] in
/-- **If the zero ideal of `R` is irreducible then `Q(R)` is local.** -/
theorem isLocalRing_TQ (hirr : ∀ A B : Ideal R, A ≠ ⊥ → B ≠ ⊥ → A ⊓ B ≠ ⊥) :
    IsLocalRing (TQ R) := by
  refine IsLocalRing.of_nonunits_add ?_
  intro x y hx hy
  rw [mem_nonunits_iff] at hx hy ⊢
  obtain ⟨d, hd0, hd⟩ := exists_ne_zero_mul_eq_zero hx
  obtain ⟨e, he0, he⟩ := exists_ne_zero_mul_eq_zero hy
  have hDE : Ideal.span ({d} : Set R) ⊓ Ideal.span ({e} : Set R) ≠ ⊥ := by
    refine hirr _ _ ?_ ?_ <;>
      · intro h
        first
          | exact hd0 (by simpa [h, Submodule.mem_bot] using
              (Ideal.subset_span (Set.mem_singleton d) : d ∈ Ideal.span ({d} : Set R)))
          | exact he0 (by simpa [h, Submodule.mem_bot] using
              (Ideal.subset_span (Set.mem_singleton e) : e ∈ Ideal.span ({e} : Set R)))
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hDE
  obtain ⟨d', hd'⟩ := Ideal.mem_span_singleton'.mp hf.1
  obtain ⟨e', he'⟩ := Ideal.mem_span_singleton'.mp hf.2
  refine not_isUnit_of_mul_eq_zero hf0 ?_
  have h1 : x * algebraMap R (TQ R) f = 0 := by
    rw [← hd', map_mul, ← mul_assoc, mul_comm x, mul_assoc, hd, mul_zero]
  have h2 : y * algebraMap R (TQ R) f = 0 := by
    rw [← he', map_mul, ← mul_assoc, mul_comm y, mul_assoc, he, mul_zero]
  rw [add_mul, h1, h2, add_zero]

omit [Nontrivial R] in
/-- The total quotient ring of a Bézout ring is Bézout. -/
theorem isBezout_TQ : IsBezout (TQ R) := by
  refine ⟨fun J hJ => ?_⟩
  classical
  obtain ⟨G, hG⟩ := hJ
  obtain ⟨z, hz⟩ := Vamos.exists_span_singleton_of_finset_of_isBezout (S := R) G
  refine ⟨z, ?_⟩
  refine le_antisymm ?_ ?_
  · rw [← hG, Submodule.span_le]
    intro g hg
    have h1 : g ∈ Submodule.span R (G : Set (TQ R)) := Submodule.subset_span hg
    rw [hz] at h1
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1
    exact Submodule.mem_span_singleton.mpr ⟨algebraMap R (TQ R) c, by
      rw [smul_eq_mul, ← Algebra.smul_def, hc]⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff, ← hG]
    have h1 : z ∈ Submodule.span R (G : Set (TQ R)) := by
      rw [hz]; exact Submodule.mem_span_singleton_self z
    have h2 : Submodule.span R (G : Set (TQ R)) ≤
        (Submodule.span (TQ R) (G : Set (TQ R))).restrictScalars R :=
      Submodule.span_le.mpr fun y hy => Submodule.subset_span hy
    exact h2 h1

/-- A local Bézout ring is a valuation ring (in the chain-ring sense). -/
theorem preValuationRing_of_isLocalRing {A : Type u} [CommRing A] [IsLocalRing A] [IsBezout A] :
    PreValuationRing A := by
  rw [PreValuationRing.iff_dvd_total]
  refine ⟨fun a b => ?_⟩
  obtain ⟨d, hd⟩ := (IsBezout.isPrincipal_of_FG (Ideal.span {a, b})
    (Submodule.fg_span (Set.toFinite _))).principal
  obtain ⟨r, s, hrs⟩ : ∃ r s : A, r * a + s * b = d := by
    have h1 : d ∈ Ideal.span ({a, b} : Set A) := by
      rw [hd]; exact Submodule.mem_span_singleton_self d
    exact (Ideal.mem_span_pair).mp h1
  obtain ⟨a', ha'⟩ : ∃ a', a = d * a' := by
    have h1 : a ∈ Ideal.span ({a, b} : Set A) := Ideal.subset_span (by simp)
    rw [hd] at h1
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1
    exact ⟨c, by rw [← hc, smul_eq_mul]; ring⟩
  obtain ⟨b', hb'⟩ : ∃ b', b = d * b' := by
    have h1 : b ∈ Ideal.span ({a, b} : Set A) := Ideal.subset_span (by simp)
    rw [hd] at h1
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1
    exact ⟨c, by rw [← hc, smul_eq_mul]; ring⟩
  have hzero : d * (1 - (r * a' + s * b')) = 0 := by
    have : d = d * (r * a' + s * b') := by
      calc d = r * a + s * b := hrs.symm
        _ = d * (r * a' + s * b') := by rw [ha', hb']; ring
    calc d * (1 - (r * a' + s * b')) = d - d * (r * a' + s * b') := by ring
      _ = 0 := by rw [← this, sub_self]
  by_cases hu : IsUnit (r * a' + s * b')
  · rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu with h | h
    · left
      have ha'u : IsUnit a' := isUnit_of_mul_isUnit_right h
      obtain ⟨w, hw⟩ := ha'u.exists_right_inv
      refine ⟨b' * w, ?_⟩
      have hdd : d = d * a' * w := by rw [mul_assoc, hw, mul_one]
      calc b = d * b' := hb'
        _ = (d * a' * w) * b' := by rw [← hdd]
        _ = a * (b' * w) := by rw [ha']; ring
    · right
      have hb'u : IsUnit b' := isUnit_of_mul_isUnit_right h
      obtain ⟨w, hw⟩ := hb'u.exists_right_inv
      refine ⟨a' * w, ?_⟩
      have hdd : d = d * b' * w := by rw [mul_assoc, hw, mul_one]
      calc a = d * a' := ha'
        _ = (d * b' * w) * a' := by rw [← hdd]
        _ = b * (a' * w) := by rw [hb']; ring
  · have h1 : IsUnit (1 - (r * a' + s * b')) := by
      have := IsLocalRing.isUnit_or_isUnit_one_sub_self (r * a' + s * b')
      rcases this with h | h
      · exact absurd h hu
      · exact h
    obtain ⟨v, hv⟩ := h1.exists_right_inv
    have hd0 : d = 0 := by
      calc d = d * ((1 - (r * a' + s * b')) * v) := by rw [hv, mul_one]
        _ = (d * (1 - (r * a' + s * b'))) * v := by ring
        _ = 0 := by rw [hzero, zero_mul]
    have ha0 : a = 0 := by rw [ha', hd0, zero_mul]
    exact Or.inr ⟨0, by rw [ha0]; ring⟩

end TotalQuotient

section AlmostMaximalTQ

variable {R : Type u} [CommRing R] [IsBezout R] [Nontrivial R]

omit [IsBezout R] in
/-- With `Q(R)` local, some maximal ideal of `R` has all its complement consisting of
non-zerodivisors (its contraction contains the zero divisors). -/
theorem exists_maximal_primeCompl_le [IsLocalRing (TQ R)] :
    ∃ (m : Ideal R) (hm : m.IsMaximal),
      letI : m.IsPrime := hm.isPrime
      m.primeCompl ≤ nonZeroDivisors R := by
  set Z : Ideal R := (IsLocalRing.maximalIdeal (TQ R)).comap (algebraMap R (TQ R)) with hZ
  have hZne : Z ≠ ⊤ := by
    intro h
    have h1 : (1 : R) ∈ Z := by rw [h]; trivial
    have h2 : (1 : TQ R) ∈ IsLocalRing.maximalIdeal (TQ R) := by
      have := h1
      rw [hZ, Ideal.mem_comap, map_one] at this
      exact this
    exact (IsLocalRing.maximalIdeal.isMaximal (TQ R)).ne_top
      (Ideal.eq_top_of_isUnit_mem _ h2 isUnit_one)
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal Z hZne
  let : m.IsPrime := hm.isPrime
  refine ⟨m, hm, fun y hy => ?_⟩
  have hyZ : y ∉ Z := fun h => hy (hle h)
  have hunit : IsUnit (algebraMap R (TQ R) y) := by
    by_contra hu
    exact hyZ ((IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hu))
  rw [mem_nonZeroDivisors_iff_left]
  intro x hx
  have h1 : algebraMap R (TQ R) y * algebraMap R (TQ R) x = 0 := by
    rw [← map_mul, hx, map_zero]
  obtain ⟨w, hw⟩ := hunit.exists_left_inv
  have h2 : algebraMap R (TQ R) x = 0 := by
    calc algebraMap R (TQ R) x = (w * algebraMap R (TQ R) y) * algebraMap R (TQ R) x := by
          rw [hw, one_mul]
      _ = w * (algebraMap R (TQ R) y * algebraMap R (TQ R) x) := by ring
      _ = 0 := by rw [h1, mul_zero]
  exact Kaplansky.algebraMap_injective (by simpa using h2)

omit [IsBezout R] in
/-- **The total quotient ring of a torch ring is an almost maximal valuation ring** (Gill's
Lemma 2: it is a localization of `R_m`, which is almost maximal by hypothesis). -/
theorem isAlmostMaximalValuation_TQ [IsLocalRing (TQ R)]
    (hloc : ∀ (m : Ideal R) (hm : m.IsMaximal),
      letI : m.IsPrime := hm.isPrime
      IsAlmostMaximalValuation (Localization.AtPrime m)) :
    IsAlmostMaximalValuation (TQ R) := by
  obtain ⟨m, hm, hle⟩ := exists_maximal_primeCompl_le (R := R)
  let : m.IsPrime := hm.isPrime
  have hle : m.primeCompl ≤ nonZeroDivisors R := hle
  have hunits : ∀ y : m.primeCompl, IsUnit (algebraMap R (TQ R) (y : R)) := fun y =>
    Kaplansky.isUnit_algebraMap ⟨(y : R), hle y.property⟩
  let : Algebra (Localization.AtPrime m) (TQ R) :=
    (IsLocalization.lift (M := m.primeCompl) (S := Localization.AtPrime m) hunits).toAlgebra
  have : IsScalarTower R (Localization.AtPrime m) (TQ R) :=
    IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.lift_eq hunits x).symm
  have : IsLocalization ((nonZeroDivisors R).map (algebraMap R (Localization.AtPrime m)))
      (TQ R) :=
    IsLocalization.isLocalization_of_submonoid_le (S := Localization.AtPrime m) (T := TQ R)
      m.primeCompl (nonZeroDivisors R) hle
  exact Kaplansky.isAlmostMaximalValuation_localization (hloc m hm)
    ((nonZeroDivisors R).map (algebraMap R (Localization.AtPrime m)))

variable {P : Ideal R}

omit [IsBezout R] [Nontrivial R] in
/-- An element of a prime contained in every prime is nilpotent. -/
theorem isNilpotent_of_mem (hPmin : ∀ Q : Ideal R, Q.IsPrime → P ≤ Q) {p : R} (hp : p ∈ P) :
    IsNilpotent p := by
  rw [← mem_nilradical, nilradical_eq_sInf, Submodule.mem_sInf]
  intro J hJ
  exact hPmin J hJ hp

omit [IsBezout R] in
/-- **The total quotient ring of a torch ring is a maximal valuation ring** (Gill's
Proposition 1: it is almost maximal and not a domain, since `P ≠ 0` is nilpotent). -/
theorem congruenceSolvable_TQ [IsLocalRing (TQ R)] [PreValuationRing (TQ R)]
    (hPmin : ∀ Q : Ideal R, Q.IsPrime → P ≤ Q) (hP0 : P ≠ ⊥)
    (hloc : ∀ (m : Ideal R) (hm : m.IsMaximal),
      letI : m.IsPrime := hm.isPrime
      IsAlmostMaximalValuation (Localization.AtPrime m)) :
    CongruenceSolvable (TQ R) := by
  obtain ⟨p, hpP, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  have hnil : IsNilpotent (algebraMap R (TQ R) p) :=
    (isNilpotent_of_mem hPmin hpP).map (algebraMap R (TQ R))
  have hp0' : algebraMap R (TQ R) p ≠ 0 := fun h =>
    hp0 (Kaplansky.algebraMap_injective (by simpa using h))
  have hnd : ¬ ∀ a b : TQ R, a * b = 0 → a = 0 ∨ b = 0 := by
    intro hcon
    have : NoZeroDivisors (TQ R) := ⟨fun {a b} h => hcon a b h⟩
    exact hp0' hnil.eq_zero
  obtain ⟨t, ht0, ht2⟩ := Kaplansky.exists_sq_eq_zero hnd
  exact Kaplansky.congruenceSolvable_of_exists_sq_eq_zero
    (isAlmostMaximalValuation_TQ hloc).2 ht0 ht2

/-- **Vámos's Lemma 11 for a torch ring**: every finitely generated faithful module over a torch
ring has a direct summand isomorphic to the ring. -/
theorem hasFaithfulSummand (hP : P.IsPrime) (hPmin : ∀ Q : Ideal R, Q.IsPrime → P ≤ Q)
    (hPuni : ∀ I J : Ideal R, I ≤ P → J ≤ P → I ≤ J ∨ J ≤ I) (hP0 : P ≠ ⊥)
    (hloc : ∀ (m : Ideal R) (hm : m.IsMaximal),
      letI : m.IsPrime := hm.isPrime
      IsAlmostMaximalValuation (Localization.AtPrime m)) :
    Vamos.HasFaithfulSummand R := by
  have hirr := inf_ne_bot hP hPmin hPuni hP0
  have hlocTQ : IsLocalRing (TQ R) := isLocalRing_TQ hirr
  have : IsBezout (TQ R) := isBezout_TQ
  have : PreValuationRing (TQ R) := preValuationRing_of_isLocalRing
  exact Vamos.hasFaithfulSummand_of_isBezout (congruenceSolvable_TQ hPmin hP0 hloc) hirr

end AlmostMaximalTQ

section Quotients

variable {R : Type u} [CommRing R] [IsBezout R]

/-- A quotient of a Bézout ring is Bézout. -/
theorem isBezout_quotient (I : Ideal R) : IsBezout (R ⧸ I) := by
  classical
  refine ⟨fun J hJ => ?_⟩
  obtain ⟨G, hG⟩ := hJ
  -- lift the finitely many generators
  obtain ⟨g, hg⟩ : ∃ g : G → R, ∀ x : G, Ideal.Quotient.mk I (g x) = (x : R ⧸ I) := by
    choose g hg using fun x : G => Ideal.Quotient.mk_surjective (x : R ⧸ I)
    exact ⟨g, hg⟩
  obtain ⟨d, hd⟩ := (IsBezout.isPrincipal_of_FG (Ideal.span (Set.range g))
    (Submodule.fg_span (Set.finite_range g))).principal
  refine ⟨Ideal.Quotient.mk I d, ?_⟩
  have hmap : Ideal.map (Ideal.Quotient.mk I) (Ideal.span (Set.range g)) = J := by
    rw [Ideal.map_span, ← hG]
    congr 1
    ext y
    constructor
    · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
      simp [hg z]
    · intro hy
      exact ⟨g ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, hg ⟨y, hy⟩⟩
  rw [← hmap, hd, Ideal.map_span, Set.image_singleton]

variable {P : Ideal R}

omit [IsBezout R] in
/-- The localization of `R ⧸ I` at a maximal ideal is a quotient of a localization of `R`, hence
an almost maximal valuation ring. -/
theorem isAlmostMaximalValuation_localization_quotient (I : Ideal R)
    (hloc : ∀ (m : Ideal R) (hm : m.IsMaximal),
      letI : m.IsPrime := hm.isPrime
      IsAlmostMaximalValuation (Localization.AtPrime m))
    (n : Ideal (R ⧸ I)) (hn : n.IsMaximal) :
    letI : n.IsPrime := hn.isPrime
    IsAlmostMaximalValuation (Localization.AtPrime n) := by
  let : n.IsPrime := hn.isPrime
  set m : Ideal R := n.comap (Ideal.Quotient.mk I) with hm
  have hmmax : m.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  let : m.IsPrime := hmmax.isPrime
  have hIm : I ≤ m := by
    intro x hx
    have : Ideal.Quotient.mk I x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    simp only [hm, Ideal.mem_comap, this]
    exact Submodule.zero_mem _
  -- the two submonoids agree
  have hsub : Algebra.algebraMapSubmonoid (R ⧸ I) m.primeCompl = n.primeCompl := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨x, hy, rfl⟩
  -- `R_m ⧸ I R_m` is a localization of `R ⧸ I` at that submonoid
  have : IsLocalization n.primeCompl
      (Localization.AtPrime m ⧸ I.map (algebraMap R (Localization.AtPrime m))) := by
    rw [← hsub]
    infer_instance
  have e := IsLocalization.algEquiv n.primeCompl
    (Localization.AtPrime m ⧸ I.map (algebraMap R (Localization.AtPrime m)))
    (Localization.AtPrime n)
  exact DartLean.IsAlmostMaximalValuation.of_ringEquiv' e.toRingEquiv
    (Kaplansky.IsAlmostMaximalValuation.quotient (hloc m hmmax) _)

end Quotients

section FGC

variable {R : Type u} [CommRing R] [IsBezout R] {P : Ideal R}

/-- **Every quotient of a torch ring has the faithful-summand property.**  `P` is a waist, so an
ideal `I` either sits inside `P` — and then `R ⧸ I` is again a torch ring — or contains it, and
then `R ⧸ I` is a quotient of the `h`-local domain `R ⧸ P`. -/
theorem hasFaithfulSummand_quotient (hP : P.IsPrime) (hPmin : ∀ Q : Ideal R, Q.IsPrime → P ≤ Q)
    (hPuni : ∀ I J : Ideal R, I ≤ P → J ≤ P → I ≤ J ∨ J ≤ I) (hP0 : P ≠ ⊥)
    (hhl : IsHLocal (R ⧸ P))
    (hloc : ∀ (m : Ideal R) (hm : m.IsMaximal),
      letI : m.IsPrime := hm.isPrime
      IsAlmostMaximalValuation (Localization.AtPrime m))
    (I : Ideal R) : Vamos.HasFaithfulSummand (R ⧸ I) := by
  have : Nontrivial R := by
    refine ⟨0, 1, fun h => hP0 (le_bot_iff.mp fun x _ => ?_)⟩
    rw [Submodule.mem_bot]
    have : (1 : R) = 0 := h.symm
    calc x = 1 * x := (one_mul x).symm
      _ = 0 := by rw [this, zero_mul]
  have : IsBezout (R ⧸ I) := isBezout_quotient I
  by_cases hPI : P ≤ I
  · -- `R ⧸ I` is a quotient of the `h`-local domain `R ⧸ P`
    have : (P : Ideal R).IsPrime := hP
    have : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
    have : IsBezout (R ⧸ P) := isBezout_quotient P
    have hlocP : ∀ (n : Ideal (R ⧸ P)) (hn : n.IsMaximal),
        letI : n.IsPrime := hn.isPrime
        IsAlmostMaximalValuation (Localization.AtPrime n) :=
      fun n hn => isAlmostMaximalValuation_localization_quotient P hloc n hn
    have hq := Vamos.hasFaithfulSummand_quotient_of_isHLocal (R := R ⧸ P) hhl hlocP
      (I.map (Ideal.Quotient.mk P))
    exact hq.of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hPI)
  · -- `I < P`, so `R ⧸ I` is again a torch ring
    have hIP : I ≤ P := (le_or_le hP hPmin I).resolve_right hPI
    have : Nontrivial (R ⧸ I) := by
      refine Ideal.Quotient.nontrivial_iff.mpr fun h => hP.ne_top (top_le_iff.mp ?_)
      rw [← h]
      exact hIP
    set P' : Ideal (R ⧸ I) := P.map (Ideal.Quotient.mk I) with hP'
    have hker : RingHom.ker (Ideal.Quotient.mk I) ≤ P := by
      rw [Ideal.mk_ker]; exact hIP
    have hP'prime : P'.IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
    have hcm : ∀ A : Ideal (R ⧸ I), (A.comap (Ideal.Quotient.mk I)).map (Ideal.Quotient.mk I) = A :=
      fun A => Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective A
    have hP'min : ∀ Q : Ideal (R ⧸ I), Q.IsPrime → P' ≤ Q := by
      intro Q hQ
      have := hQ
      have h1 : (Q.comap (Ideal.Quotient.mk I)).IsPrime := Ideal.comap_isPrime _ _
      rw [hP', Ideal.map_le_iff_le_comap]
      exact hPmin _ h1
    have hP'0 : P' ≠ ⊥ := by
      intro h
      refine hPI ?_
      intro x hx
      have h1 : Ideal.Quotient.mk I x ∈ P' := Ideal.mem_map_of_mem _ hx
      rw [h, Submodule.mem_bot] at h1
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1
    have hP'uni : ∀ A B : Ideal (R ⧸ I), A ≤ P' → B ≤ P' →A ≤ B ∨ B ≤ A := by
      intro A B hA hB
      have hcomp : ∀ C : Ideal (R ⧸ I), C ≤ P' → C.comap (Ideal.Quotient.mk I) ≤ P := by
        intro C hC
        refine le_trans (Ideal.comap_mono hC) ?_
        rw [hP', Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
        refine sup_le le_rfl fun x hx => ?_
        have h1 : Ideal.Quotient.mk I x = 0 := by
          rw [Ideal.mem_comap, Submodule.mem_bot] at hx
          exact hx
        exact hIP (Ideal.Quotient.eq_zero_iff_mem.mp h1)
      rcases hPuni _ _ (hcomp A hA) (hcomp B hB) with h | h
      · left
        calc A = (A.comap (Ideal.Quotient.mk I)).map (Ideal.Quotient.mk I) := (hcm A).symm
          _ ≤ (B.comap (Ideal.Quotient.mk I)).map (Ideal.Quotient.mk I) := Ideal.map_mono h
          _ = B := hcm B
      · right
        calc B = (B.comap (Ideal.Quotient.mk I)).map (Ideal.Quotient.mk I) := (hcm B).symm
          _ ≤ (A.comap (Ideal.Quotient.mk I)).map (Ideal.Quotient.mk I) := Ideal.map_mono h
          _ = A := hcm A
    exact hasFaithfulSummand hP'prime hP'min hP'uni hP'0
      (fun n hn => isAlmostMaximalValuation_localization_quotient I hloc n hn)

/-- **A torch ring is FGC** (`T504`). -/
theorem isFGCRing (hP : P.IsPrime) (hPmin : ∀ Q : Ideal R, Q.IsPrime → P ≤ Q)
    (hPuni : ∀ I J : Ideal R, I ≤ P → J ≤ P → I ≤ J ∨ J ≤ I) (hP0 : P ≠ ⊥)
    (hhl : IsHLocal (R ⧸ P))
    (hloc : ∀ (m : Ideal R) (hm : m.IsMaximal),
      letI : m.IsPrime := hm.isPrime
      IsAlmostMaximalValuation (Localization.AtPrime m)) : IsFGCRing R :=
  Vamos.isFGCRing_of_hasFaithfulSummand
    (hasFaithfulSummand_quotient hP hPmin hPuni hP0 hhl hloc)

end FGC

end Torch

end DartLean
