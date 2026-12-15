/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Socle.MarkovMaxPIPrime
public import LeanPool.Dart.Proofs.RingProperties.P45.Def

/-! # Fisher–Snider: strong π-regularity is detected on prime factor rings

J. W. Fisher and R. L. Snider, *On the von Neumann regularity of rings with regular prime factor
rings*, Pacific J. Math. **54** (1974) 135–144, **Theorem 2.1**: a ring is left (right)
π-regular (= strongly π-regular, `P45`) iff each of its prime factor rings is.  Also stated as
A. A. Tuganbaev, *Rings Close to Regular*, Kluwer (2002), Theorem 23.2, (3) ⟹ (1).

Proof (Fisher–Snider's, transcribed to the right-handed `aⁿ ∈ aⁿ⁺¹R` of `P45`): if `a` has no
`aⁿ ∈ aⁿ⁺¹R`, Zorn gives a two-sided ideal `P` maximal with `aⁿ ∉ aⁿ⁺¹R + P` for all `n > 0`
(`IsSPRBad a`); it is prime, because if `K, L ⊋ P` are good at a common exponent `N`, then
`aᴺ - a²ᴺ⁺¹X ∈ K` and `aᴺ - a²ᴺ⁺¹Y ∈ L` and their product `a²ᴺ - a²ᴺ⁺¹(⋯)` lies in `P`. -/

@[expose] public section

namespace DartLean



namespace FisherSnider

variable {R : Type*} [Ring R]

open _root_.TwoSidedIdeal

/-- `a` is strongly π-regular modulo `I`: `aⁿ - aⁿ⁺¹y ∈ I` for some `n > 0` and `y`. -/
def SPRMod (a : R) (I : TwoSidedIdeal R) : Prop :=
  ∃ (n : ℕ) (y : R), 0 < n ∧ a ^ n - a ^ (n + 1) * y ∈ I

theorem SPRMod.mono {a : R} {I J : TwoSidedIdeal R} (h : SPRMod a I) (hIJ : I ≤ J) :
    SPRMod a J := by
  obtain ⟨n, y, hn, hy⟩ := h
  exact ⟨n, y, hn, hIJ hy⟩

/-- Raising the exponent: `aⁿ - aⁿ⁺¹y ∈ I` gives `aᵏ⁺ⁿ - aᵏ⁺ⁿ⁺¹y ∈ I`. -/
theorem shift_mem {a y : R} {I : TwoSidedIdeal R} {n : ℕ} (h : a ^ n - a ^ (n + 1) * y ∈ I)
    (k : ℕ) : a ^ (k + n) - a ^ (k + n + 1) * y ∈ I := by
  have := I.mul_mem_left (a ^ k) _ h
  rwa [mul_sub, ← mul_assoc, ← pow_add, ← pow_add, ← add_assoc] at this

/-- Iterating: `aⁿ - aⁿ⁺¹y ∈ I` gives `aⁿ - aⁿ⁺ᵏyᵏ ∈ I`. -/
theorem iter_mem {a y : R} {I : TwoSidedIdeal R} {n : ℕ} (h : a ^ n - a ^ (n + 1) * y ∈ I) :
    ∀ k : ℕ, a ^ n - a ^ (n + k) * y ^ k ∈ I := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 := I.mul_mem_right _ (y ^ k) (shift_mem h k)
    have h3 := add_mem ih h2
    convert h3 using 1
    rw [sub_mul, show k + n = n + k by omega, show n + k + 1 = n + (k + 1) by omega,
      pow_succ' y k, mul_assoc]
    abel

/-- **Fisher–Snider, elementwise.** If `a` is strongly π-regular modulo every prime two-sided
ideal, then `a` is strongly π-regular. -/
theorem exists_pow_eq_of_forall_isPrimeIdeal (a : R)
    (h : ∀ P : TwoSidedIdeal R, IsPrimeIdeal P → SPRMod a P) :
    ∃ (n : ℕ) (y : R), 0 < n ∧ a ^ n = a ^ (n + 1) * y := by
  by_contra hno
  set S : Set (TwoSidedIdeal R) := {I | ¬ SPRMod a I} with hS
  have hbot : (⊥ : TwoSidedIdeal R) ∈ S := by
    rintro ⟨n, y, hn, hy⟩
    exact hno ⟨n, y, hn, sub_eq_zero.mp ((TwoSidedIdeal.mem_bot R).mp hy)⟩
  have hbound : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcS hchain
    rcases c.eq_empty_or_nonempty with rfl | ⟨I₀, hI₀⟩
    · exact ⟨⊥, hbot, by simp⟩
    · refine ⟨TwoSidedIdeal.mk' {y : R | ∃ I ∈ c, y ∈ I} ⟨I₀, hI₀, I₀.zero_mem⟩ ?_ ?_ ?_ ?_,
        ?_, ?_⟩
      · rintro y z ⟨I, hI, hy⟩ ⟨J, hJ, hz⟩
        rcases hchain.total hI hJ with h | h
        · exact ⟨J, hJ, add_mem (h hy) hz⟩
        · exact ⟨I, hI, add_mem hy (h hz)⟩
      · rintro y ⟨I, hI, hy⟩
        exact ⟨I, hI, neg_mem hy⟩
      · rintro y z ⟨I, hI, hz⟩
        exact ⟨I, hI, I.mul_mem_left _ _ hz⟩
      · rintro y z ⟨I, hI, hy⟩
        exact ⟨I, hI, I.mul_mem_right _ _ hy⟩
      · rintro ⟨n, y, hn, hmem⟩
        rw [TwoSidedIdeal.mem_mk'] at hmem
        obtain ⟨I, hI, hmem⟩ := hmem
        exact hcS hI ⟨n, y, hn, hmem⟩
      · intro z hz y hy
        rw [TwoSidedIdeal.mem_mk']
        exact ⟨z, hz, hy⟩
  obtain ⟨P, hPS, hPmax⟩ := zorn_le₀ S hbound
  refine hPS (h P ⟨?_, ?_⟩)
  · rintro rfl
    exact hPS ⟨1, 0, one_pos, TwoSidedIdeal.mem_top R⟩
  · intro a' b' hab
    by_contra hcon
    rw [not_or] at hcon
    have hgood : ∀ z : R, z ∉ P → SPRMod a (span ((P : Set R) ∪ {z})) := by
      intro z hz
      by_contra hc
      have hle : P ≤ span ((P : Set R) ∪ {z}) := by
        rw [TwoSidedIdeal.le_iff]
        exact fun w hw ↦ TwoSidedIdeal.subset_span (Set.subset_union_left hw)
      exact hz (hPmax hc hle (TwoSidedIdeal.subset_span (by simp)))
    obtain ⟨n, x, hn, hx⟩ := hgood a' hcon.1
    obtain ⟨m, y, hm, hy⟩ := hgood b' hcon.2
    -- common exponent `N = m + n`
    have hx' := iter_mem (shift_mem hx m) (m + n + 1)
    have hy' := iter_mem (shift_mem (show a ^ m - a ^ (m + 1) * y ∈ _ from hy) n)
      (n + m + 1)
    rw [show n + m = m + n by omega] at hy'
    have hprod := mul_mem_of_mem_span P hab _ hx' _ hy'
    refine hPS ⟨(m + n) * 2, a ^ (m + n) * y ^ (m + n + 1) + x ^ (m + n + 1) * a ^ (m + n)
      - x ^ (m + n + 1) * a ^ (m + n + (m + n + 1)) * y ^ (m + n + 1), by omega, ?_⟩
    convert hprod using 1
    set N := m + n
    have e1 : a ^ (N + (N + 1)) = a ^ (N * 2 + 1) := by ring_nf
    have e2 : a ^ (N * 2) = a ^ N * a ^ N := by rw [← pow_add]; ring_nf
    have hc : a ^ N * a ^ (N * 2 + 1) = a ^ (N * 2 + 1) * a ^ N :=
      (Commute.pow_pow_self a N (N * 2 + 1)).eq
    rw [e1, e2]
    generalize a ^ N = A at hc ⊢
    generalize a ^ (N * 2 + 1) = C at hc ⊢
    generalize x ^ (N + 1) = X
    generalize y ^ (N + 1) = Y
    rw [show (A - C * X) * (A - C * Y) = A * A - (A * C) * Y - C * X * A + C * X * C * Y by
      noncomm_ring, hc]
    noncomm_ring

/-- **Fisher–Snider, Theorem 2.1 ((b) ⟹ (a))**: if every prime factor ring `R ⧸ P` is strongly
π-regular, so is `R`. -/
theorem P45_of_forall_isPrimeIdeal
    (h : ∀ P : TwoSidedIdeal R, IsPrimeIdeal P → P45 P.ringCon.Quotient) : P45 R := by
  intro a
  refine exists_pow_eq_of_forall_isPrimeIdeal a fun P hP => ?_
  obtain ⟨n, y, hn, hy⟩ := h P hP (P.ringCon.mk' a)
  obtain ⟨y, rfl⟩ := P.ringCon.mk'_surjective y
  refine ⟨n, y, hn, ?_⟩
  rw [← MarkovMaxPI.mk'_eq_zero_iff, map_sub, map_mul, map_pow, map_pow, hy, sub_self]

end FisherSnider

end DartLean
