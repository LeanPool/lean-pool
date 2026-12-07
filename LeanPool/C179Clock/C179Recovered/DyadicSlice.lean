/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Recovered.PrivateDivisor

/-! A physical rank obstruction for *every dyadic denominator*, with no order
homomorphisms, sign valuations, character independence, or low-rank tests as
premises. The input chart still requires private factored zeros, generated
radical fields and a specialization matching the actual exponential values. -/

@[expose] public section

namespace A62U5.RoundTwo
open Matrix
variable {J F : Type*} [Fintype J] [DecidableEq J] [Field F]

omit [Fintype J] in
private theorem order_inj {X : J → F} {xn : ∀ j, X j ≠ 0} (ord : HasOrders X xn 1) :
    Function.Injective X := by
  classical
  intro i j eq
  by_contra ne
  obtain ⟨ν,h⟩ := ord i
  have ueq : Units.mk0 (X i) (xn i) = Units.mk0 (X j) (xn j) := Units.ext eq
  have he := congrArg (fun u : Fˣ => (ν u).toAdd) ueq
  simp [h,Ne.symm ne] at he

omit [DecidableEq J] in
theorem quadratic_dyadic_tests [CharZero F] {K : Type*} [Field K] [CharZero K]
    [Algebra (RatFunc F) K] (a b c : J ⊕ J → F)
    (cn : ∀ k, c k ≠ 0) (an : ∀ k, a k ≠ 0) (ai : Function.Injective a)
    (dis : ∀ j k, a j ≠ b k) (L : J ⊕ J → K)
    (sq : ∀ t, L t ^ 2 = algebraMap (RatFunc F) K (quadCell a b c t))
    (gen : Algebra.adjoin (RatFunc F) (Set.range L) = ⊤) (r : ℕ) :
    (∀ j, halfX (quadCell a b c) L j ≠ 0) ∧
    ∀ p : ℕ, p.Prime → p ∣ 2^r → Detects (halfX (quadCell a b c) L) p := by
  classical
  have ord := private_quad_orders a b c cn an ai dis
  have apart (j : J) : quadCell a b c (.inl j) ≠ quadCell a b c (.inr j) := by
    intro eq
    have h := order_inj ord eq
    cases h
  refine ⟨halfX_ne _ _ sq apart, ?_⟩
  intro p hp hp2
  have he : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hp2)).resolve_left
    hp.ne_one
  subst p
  exact actual_half_classes _ L (quadCell_ne a b c cn) sq apart gen
    (private_simple_detects _ _ ord Nat.prime_two)

/-- Matrix cells with two copies of the row index and one column index. -/
abbrev SampleCells (I : Type*) := (I ⊕ I) × I

theorem dyadic_private_slice_no_guest {I H K T : Type*} [Fintype I] [Fintype H]
    [CharZero F] [Field K] [CharZero K] [Algebra (RatFunc F) K] [Field T]
    (hcard : Fintype.card H < Fintype.card I)
    (u v c : SampleCells I ⊕ SampleCells I → F) (cn : ∀ k, c k ≠ 0) (un : ∀ k, u k ≠ 0)
    (ui : Function.Injective u) (dis : ∀ j k, u j ≠ v k) (L : SampleCells I ⊕ SampleCells I → K)
    (sq : ∀ t, L t ^ 2 = algebraMap (RatFunc F) K (quadCell u v c t))
    (gen : Algebra.adjoin (RatFunc F) (Set.range L) = ⊤)
    [Algebra (signField (RatFunc F) L) T] {r m : ℕ} (hr : 1 < 2 ^ r) (hm : 0 < m)
    (cop : m.Coprime (2 ^ r)) (W : SampleCells I → T)
    (wp : ∀ j, W j ^ (2 ^ r) = algebraMap _ T (halfX (quadCell u v c) L j))
    (z : signField (RatFunc F) L) (zp : IsPrimitiveRoot z (2 ^ r))
    (genW : Algebra.adjoin (signField (RatFunc F) L) (Set.range W) = ⊤)
    (a : Matrix (I ⊕ I) I ℝ) (ι : T →+* ℂ)
    (hval : ∀ t k, ι (W (t, k)) = ((Real.exp (a t k / (2 ^ r : ℕ)) : ℝ) : ℂ))
    (hd : ∀ k, a (.inl k) k ≠ a (.inr k) k)
    (h : ℝ) (A : Matrix (I ⊕ I) H ℝ) (B : Matrix H I ℝ) :
    A * B ≠ (fun t k => Real.cosh (((m : ℝ) / (2 ^ r : ℕ)) * a t k + h)) := by
  obtain ⟨xn,tests⟩ := quadratic_dyadic_tests u v c cn un ui dis L sq gen r
  exact prime_sieve_no_guest hcard hr hm cop _ W xn wp z zp genW tests a ι hval hd h A B

end A62U5.RoundTwo
