/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Recovered.HalfAngle
public import Mathlib.RingTheory.Int.Basic

/-! Turn actual integer-valued homomorphisms on field units into the prime
tests. The final joint statement splits the prime two from the odd primes. -/

@[expose] public section

namespace A62U5.RoundTwo
variable {J F : Type*} [Fintype J] [DecidableEq J] [Field F]

/-- Order c at the selected input, zero at all others. A private simple
zero supplies c=1. Differencing two sign evaluations supplies c=2. -/
def HasOrders (X : J → F) (xn : ∀ j, X j ≠ 0) (c : ℤ) : Prop :=
  ∀ j, ∃ ord : Fˣ →* Multiplicative ℤ, ∀ k,
    (ord (Units.mk0 (X k) (xn k))).toAdd = if k = j then c else 0

theorem detect_prime_of_orders (X : J → F) (xn : ∀ j, X j ≠ 0) {c : ℤ}
    (order : HasOrders X xn c) {p : ℕ} (hp : p.Prime) (hc : ¬(p:ℤ) ∣ c) : Detects X p := by
  classical
  intro v b h j
  have hb : b ≠ 0 := by
    intro he
    rw [he,zero_pow hp.ne_zero] at h
    exact (Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero (v k) (xn k)) h
  let xu (k : J) := Units.mk0 (X k) (xn k)
  let bu := Units.mk0 b hb
  have eu : ∏ k, (xu k)^(v k) = bu^p := by
    apply Units.ext; rw [Units.coe_prod]; simpa [zmon,xu,bu,Units.val_zpow_eq_zpow_val,
      Units.val_pow_eq_pow_val] using h
  obtain ⟨ord,ho⟩ := order j
  have ho' (k) : (ord (xu k)).toAdd = if k = j then c else 0 := ho k
  have hm := congrArg (fun u : Fˣ => (ord u).toAdd) eu
  simp only [map_prod, map_zpow, map_pow, toAdd_prod, toAdd_zpow, toAdd_pow, zsmul_eq_mul,
    nsmul_eq_mul, ho', mul_ite, mul_zero, Fintype.sum_ite_eq'] at hm
  have he : (p:ℤ) ∣ v j * c := ⟨_,hm⟩
  exact ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp he).resolve_right hc

omit [Fintype J] in
theorem orders_of_contrast (X : J → F) (xn : ∀ j, X j ≠ 0) {c : ℤ}
    (pair : ∀ j, ∃ o₁ o₂ : Fˣ →* Multiplicative ℤ, ∀ k,
      (o₁ (Units.mk0 (X k) (xn k))).toAdd - (o₂ (Units.mk0 (X k) (xn k))).toAdd =
        if k = j then c else 0) : HasOrders X xn c := by
  intro j
  obtain ⟨a,b,h⟩ := pair j
  exact ⟨a/b,h⟩

theorem odd_detects (X : J → F) (xn : ∀ j, X j ≠ 0) (ord : HasOrders X xn 2)
    {p : ℕ} (hp : p.Prime) (hn : p ≠ 2) : Detects X p := by
  apply detect_prime_of_orders X xn ord hp
  intro h
  have hd : p ∣ 2 := by exact_mod_cast h
  exact hn (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hp.ne_one)

theorem private_simple_detects (X : J → F) (xn : ∀ j, X j ≠ 0) (ord : HasOrders X xn 1)
    {p : ℕ} (hp : p.Prime) : Detects X p :=
  detect_prime_of_orders X xn ord hp (Nat.prime_iff_prime_int.mp hp).not_dvd_one

/-- Both arithmetic routes in DRE7 §3 joined for every prime. No independence
in the full sign field is assumed; the numerical order data must be supplied
in the two different fields indicated in the signature. -/
theorem half_power_prime_tests {K : Type*} [Field K] [Algebra F K] [CharZero F] [CharZero K]
    (D : J ⊕ J → F) (L : J ⊕ J → K) (dn : ∀ t, D t ≠ 0)
    (sq : ∀ t, L t ^ 2 = algebraMap F K (D t))
    (apart : ∀ j, D (.inl j) ≠ D (.inr j))
    (gen : Algebra.adjoin F (Set.range L) = ⊤)
    (ordD : HasOrders D dn 1) (xn : ∀ j, halfX D L j ≠ 0)
    (ordX : HasOrders (halfX D L) xn 2)
    (p : ℕ) (hp : p.Prime) : Detects (halfX D L) p := by
  by_cases he : p = 2
  · subst p
    exact actual_half_classes D L dn sq apart gen
      (private_simple_detects D dn ordD Nat.prime_two)
  · exact odd_detects _ xn ordX hp he

end A62U5.RoundTwo
