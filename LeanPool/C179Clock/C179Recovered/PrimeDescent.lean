/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Recovered.KummerCharacters
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Push

/-! Upgrade prime Kummer tests to every denominator; explicitly absorb the
root of unity introduced when taking a prime root in the induction. -/

@[expose] public section

namespace A62U5.RoundTwo
variable {J B : Type*} [Fintype J] [Field B]

/-- The product of the sampled base elements with integer exponents. -/
def zmon (X : J → B) (v : J → ℤ) : B := ∏ j, (X j)^(v j)

/-- The property that a monomial which is a `q`th power has all exponents divisible by `q`. -/
def Detects (X : J → B) (q : ℕ) : Prop :=
  ∀ v : J → ℤ, ∀ b : B, zmon X v = b^q → ∀ j, (q : ℤ) ∣ v j

private theorem zmon_ne (X : J → B) (xn : ∀ j, X j ≠ 0) (v : J → ℤ) :
    zmon X v ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (xn j)

private theorem zmon_scaled (X : J → B) (u : J → ℤ) (p : ℕ) :
    zmon X (fun j => (p : ℤ)*u j) = (zmon X u)^p := by
  simp only [zmon, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro j _
  rw [mul_comm, zpow_mul, zpow_natCast]

theorem detect_all_from_primes (X : J → B) (xn : ∀ j, X j ≠ 0)
    {q : ℕ} (hq : 0 < q) {z : B} (zp : IsPrimitiveRoot z q)
    (test : ∀ p : ℕ, p.Prime → p ∣ q → Detects X p) : Detects X q := by
  induction q using Nat.strong_induction_on generalizing z with
  | ind q ih =>
    by_cases hq1 : q = 1
    · subst q; intro v b e j; simp
    obtain ⟨p,hp,d,eq⟩ := Nat.exists_prime_and_dvd hq1
    have hd : 0 < d := by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at eq; omega
    have lt : d < q := eq ▸ (Nat.lt_mul_iff_one_lt_left hd).mpr hp.one_lt
    have pd : p ∣ q := ⟨_,eq⟩
    have dd : d ∣ q := ⟨p,eq.trans (Nat.mul_comm _ _)⟩
    have rest := ih d lt hd (IsPrimitiveRoot.pow hq zp eq) (fun l hl hld => test l hl (hld.trans
      dd))
    intro v b he
    have hb : b ≠ 0 := by
      intro e; rw [e, zero_pow (Nat.ne_of_gt hq)] at he; exact zmon_ne X xn _ he
    have he' : zmon X v = (b^d)^p := by rw [← pow_mul, ← Nat.mul_comm p d, ← eq]; exact he
    choose u hu using test p hp pd v _ he'
    have hv : v = fun j => (p:ℤ)*u j := funext hu
    rw [hv, zmon_scaled] at he'
    let c := zmon X u / b^d
    have cp : c^p = 1 := by rw [show c = _ from rfl, div_pow, he', div_self (pow_ne_zero _
      (pow_ne_zero _ hb))]
    let : NeZero p := ⟨hp.ne_zero⟩
    have prim := IsPrimitiveRoot.pow hq zp (eq.trans (Nat.mul_comm _ _))
    obtain ⟨k,_,pk⟩ := prim.eq_pow_of_pow_eq_one cp
    have hroot : (z^k)^d = c := by rw [← pow_mul, Nat.mul_comm, pow_mul]; exact pk
    have reduced : zmon X u = (z^k*b)^d := by
      rw [mul_pow,hroot]
      exact (div_mul_cancel₀ _ (pow_ne_zero _ hb)).symm
    intro j
    obtain ⟨w,hw⟩ := rest u _ reduced j
    exact ⟨w, by rw [hu j,hw,eq,Nat.cast_mul,mul_assoc]⟩

theorem classes_of_detects (X : J → B) (xn : ∀ j, X j ≠ 0) {q : ℕ}
    (test : Detects X q) : DistinctClasses q X := by
  classical
  intro e f b h
  let v (j : J) := ((e j : ℕ):ℤ) - ((f j : ℕ):ℤ)
  have rel : zmon X v = b^q := by
    simp only [zmon, v, zpow_sub₀ (xn _), zpow_natCast, Finset.prod_div_distrib, h]
    exact mul_div_cancel_right₀ _ (Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (xn j)))
  funext j
  apply Fin.ext
  exact ((Nat.modEq_iff_dvd.mpr (test v b rel j)).eq_of_lt_of_lt (f j).isLt (e j).isLt).symm

end A62U5.RoundTwo
