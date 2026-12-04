/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Radicals.PrimeRadical
public import LeanPool.Dart.Proofs.Radicals.TNilpotent
public import LeanPool.Dart.Proofs.RingProperties.P11.Def
public import LeanPool.Dart.Proofs.RingProperties.P45.Def

/-! # General ring theory for the Markov max-PI core

Three facts, none of them about polynomial identities, used in
`MarkovMaxPICore.lean` (V. T. Markov, *On B-rings with a polynomial identity*, J. Soviet Math.
**31** (1985) 3238–3242, Lemmas 2.3 and 2.7):

* `P45_of_lift` — **strong π-regularity lifts modulo a nilpotent ideal**: if every product of
  `n` elements of a two-sided ideal `K` vanishes and `R ⧸ K` is strongly π-regular (witnessed in
  `R`), then `R` is strongly π-regular.  The proof runs down the left-annihilator filtration
  `annSeq K j = {z | k₁ ⋯ kⱼ z = 0 for kᵢ ∈ K}`; in each layer `a^m` acts like `a^{m+1} b`.
* `exists_pow_eq_zero_of_subset_primeRadical` — **the prime radical is locally nilpotent**
  (finite subsets generate nilpotent multiplicative sets; Levitzki).  Zorn: an ideal maximal
  among those containing no power `Sᵠ` is prime.
* `P11_quotient_primeRadical` — the quotient by the prime radical is semiprime.

Powers `S ^ q` of a set are pointwise (`open Pointwise`).
-/

@[expose] public section



universe u

namespace DartLean

namespace MarkovMaxPICore

open Pointwise

variable {R : Type u} [Ring R]

/-! ### Products of lists and pointwise powers -/

theorem list_prod_mem_pow {S : Set R} :
    ∀ l : List R, (∀ x ∈ l, x ∈ S) → l.prod ∈ S ^ l.length
  | [], _ => by simp
  | x :: l, h => by
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact Set.mul_mem_mul (h x (by simp)) (list_prod_mem_pow l fun y hy => h y (by simp [hy]))

theorem finite_pow {S : Set R} (hS : S.Finite) : ∀ n : ℕ, (S ^ n).Finite
  | 0 => by simp
  | n + 1 => by rw [pow_succ]; exact (finite_pow hS n).mul hS

/-! ### Lifting strong π-regularity through a nilpotent ideal -/

/-- The left-annihilator filtration of a two-sided ideal `K`: `annSeq K 0 = 0` and
`annSeq K (j+1) = {z | K z ⊆ annSeq K j}`. -/
def annSeq (K : TwoSidedIdeal R) : ℕ → TwoSidedIdeal R
  | 0 => ⊥
  | j + 1 => TwoSidedIdeal.mk' {z | ∀ k ∈ K, k * z ∈ annSeq K j}
      (fun k _ => by rw [mul_zero]; exact (annSeq K j).zero_mem)
      (fun hx hy k hk => by rw [mul_add]; exact (annSeq K j).add_mem (hx k hk) (hy k hk))
      (fun hx k hk => by rw [mul_neg]; exact (annSeq K j).neg_mem (hx k hk))
      (fun {x y} hy k hk => by
        rw [← mul_assoc]; exact hy _ (K.mul_mem_right _ _ hk))
      (fun {x y} hx k hk => by
        rw [← mul_assoc]; exact (annSeq K j).mul_mem_right _ _ (hx k hk))

theorem mem_annSeq_succ {K : TwoSidedIdeal R} {j : ℕ} {z : R} :
    z ∈ annSeq K (j + 1) ↔ ∀ k ∈ K, k * z ∈ annSeq K j := by
  simp [annSeq, TwoSidedIdeal.mem_mk']

theorem mem_annSeq_of_prod {K : TwoSidedIdeal R} :
    ∀ (j : ℕ) (z : R), (∀ l : List R, (∀ x ∈ l, x ∈ K) → l.length = j → l.prod * z = 0) →
      z ∈ annSeq K j
  | 0, z, h => by
    have := h [] (by simp) rfl
    simp only [List.prod_nil, one_mul] at this
    simp [annSeq, this]
  | j + 1, z, h => mem_annSeq_succ.mpr fun k hk => mem_annSeq_of_prod j _ fun l hl hlen => by
    have hall : ∀ x ∈ l ++ [k], x ∈ K := by
      simp only [List.mem_append, List.mem_singleton]
      rintro x (hx | rfl)
      exacts [hl x hx, hk]
    have := h (l ++ [k]) hall (by simp [hlen])
    rwa [List.prod_append, List.prod_singleton, mul_assoc] at this

/-- **Strong π-regularity lifts modulo a nilpotent ideal.**  If every product of `n` elements of
`K` is `0` and every `a` has `a^m - a^{m+1} b ∈ K` (`m > 0`), then `R` is strongly π-regular. -/
theorem P45_of_lift (K : TwoSidedIdeal R) (n : ℕ)
    (hnil : ∀ l : List R, (∀ x ∈ l, x ∈ K) → l.length = n → l.prod = 0)
    (h : ∀ a : R, ∃ (m : ℕ) (b : R), 0 < m ∧ a ^ m - a ^ (m + 1) * b ∈ K) : P45 R := by
  intro a
  obtain ⟨m, b, hm, hK⟩ := h a
  have htop : ∀ z : R, z ∈ annSeq K n := fun z =>
    mem_annSeq_of_prod n z fun l hl hlen => by rw [hnil l hl hlen, zero_mul]
  -- one layer: `a^m z ≡ a^{m+p} z'` modulo the next layer down
  have layer : ∀ (j : ℕ) (z : R), z ∈ annSeq K (j + 1) → ∀ p : ℕ,
      ∃ z' ∈ annSeq K (j + 1), a ^ m * z - a ^ (m + p) * z' ∈ annSeq K j := by
    intro j z hz p
    induction p with
    | zero => exact ⟨z, hz, by rw [add_zero, sub_self]; exact (annSeq K j).zero_mem⟩
    | succ p ih =>
      obtain ⟨z', hz', hmem⟩ := ih
      refine ⟨b * z', (annSeq K (j + 1)).mul_mem_left _ _ hz', ?_⟩
      have hk : (a ^ m - a ^ (m + 1) * b) * z' ∈ annSeq K j := mem_annSeq_succ.mp hz' _ hK
      have hk' := (annSeq K j).mul_mem_left (a ^ p) _ hk
      have : a ^ m * z - a ^ (m + (p + 1)) * (b * z') =
          (a ^ m * z - a ^ (m + p) * z') + a ^ p * ((a ^ m - a ^ (m + 1) * b) * z') := by
        have e1 : a ^ (m + (p + 1)) = a ^ p * a ^ (m + 1) := by rw [← pow_add]; ring_nf
        have e2 : a ^ (m + p) = a ^ p * a ^ m := by rw [← pow_add, add_comm]
        rw [e1, e2]; noncomm_ring
      rw [this]
      exact (annSeq K j).add_mem hmem hk'
  -- descend the filtration
  have main : ∀ i : ℕ, ∃ (N : ℕ) (y : R), 0 < N ∧ a ^ N - a ^ (N + 1) * y ∈ annSeq K (n - i) := by
    intro i
    induction i with
    | zero => exact ⟨1, 0, one_pos, htop _⟩
    | succ i ih =>
      obtain ⟨N, y, hN, hy⟩ := ih
      rcases Nat.eq_zero_or_pos (n - i) with h0 | hpos
      · exact ⟨N, y, hN, by rw [show n - (i + 1) = 0 by omega]; rwa [h0] at hy⟩
      · obtain ⟨j, hj⟩ : ∃ j, n - i = j + 1 := ⟨n - i - 1, by omega⟩
        rw [hj] at hy
        obtain ⟨z', -, hz'⟩ := layer j _ hy (N + 1)
        refine ⟨m + N, y + z', by omega, ?_⟩
        rw [show n - (i + 1) = j by omega]
        have : a ^ (m + N) - a ^ (m + N + 1) * (y + z') =
            a ^ m * (a ^ N - a ^ (N + 1) * y) - a ^ (m + (N + 1)) * z' := by
          have e1 : a ^ (m + N + 1) = a ^ m * a ^ (N + 1) := by rw [← pow_add]; ring_nf
          have e2 : a ^ (m + (N + 1)) = a ^ m * a ^ (N + 1) := by rw [← pow_add]
          have e3 : a ^ (m + N) = a ^ m * a ^ N := by rw [← pow_add]
          rw [e1, e2, e3]; noncomm_ring
        rw [this]; exact hz'
  obtain ⟨N, y, hN, hy⟩ := main n
  rw [Nat.sub_self] at hy
  refine ⟨N, y, hN, sub_eq_zero.mp ?_⟩
  simpa [annSeq] using hy

/-- A two-sided ideal all of whose `n`-fold products vanish (`n ≥ 1`) is left T-nilpotent. -/
theorem isLeftTNilpotent_of_prod (K : TwoSidedIdeal R) (n : ℕ)
    (hnil : ∀ l : List R, (∀ x ∈ l, x ∈ K) → l.length = n + 1 → l.prod = 0) :
    IsLeftTNilpotent K.asIdeal := fun f hf =>
  ⟨n, hnil _ (fun x hx => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact (TwoSidedIdeal.mem_asIdeal).mp (hf i)) (by simp)⟩

/-! ### The prime radical is locally nilpotent -/

/-- **Levitzki: the prime radical is locally nilpotent.**  A finite subset `S` of the prime radical
has some pointwise power `S ^ q = {0}`. -/
theorem exists_pow_eq_zero_of_subset_primeRadical {S : Set R} (hS : S.Finite)
    (hrad : ∀ x ∈ S, x ∈ primeRadical R) : ∃ q : ℕ, ∀ x ∈ S ^ q, x = 0 := by
  by_contra hcon
  push Not at hcon
  set F : Set (TwoSidedIdeal R) := {I | ∀ q : ℕ, ¬ (S ^ q ⊆ (I : Set R))} with hF
  have hbot : (⊥ : TwoSidedIdeal R) ∈ F := fun q hq => by
    obtain ⟨x, hx, hx0⟩ := hcon q
    exact hx0 (by simpa using hq hx)
  have hbound : ∀ c ⊆ F, IsChain (· ≤ ·) c → ∃ ub ∈ F, ∀ z ∈ c, z ≤ ub := by
    intro c hcF hchain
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
      · intro q hq
        have hsub : S ^ q ⊆ ⋃₀ ((fun I : TwoSidedIdeal R => (I : Set R)) '' c) := by
          intro x hx
          have := hq hx
          simp only [SetLike.mem_coe, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] at this
          obtain ⟨I, hI, hxI⟩ := this
          exact ⟨I, ⟨I, hI, rfl⟩, hxI⟩
        have hdir : DirectedOn (fun x1 x2 => x1 ⊆ x2)
            ((fun I : TwoSidedIdeal R => (I : Set R)) '' c) := by
          rintro _ ⟨I, hI, rfl⟩ _ ⟨J, hJ, rfl⟩
          rcases hchain.total hI hJ with h | h
          · exact ⟨J, ⟨J, hJ, rfl⟩, fun x hx => h hx, subset_rfl⟩
          · exact ⟨I, ⟨I, hI, rfl⟩, subset_rfl, fun x hx => h hx⟩
        obtain ⟨_, ⟨I, hI, rfl⟩, hIsub⟩ := DirectedOn.exists_mem_subset_of_finite_of_subset_sUnion
          (Set.Nonempty.image _ ⟨I₀, hI₀⟩) hdir (finite_pow hS q) hsub
        exact hcF hI q hIsub
      · intro z hz y hy
        rw [TwoSidedIdeal.mem_mk']
        exact ⟨z, hz, hy⟩
  obtain ⟨P, hPF, hPmax⟩ := zorn_le₀ F hbound
  have hPrime : IsPrimeIdeal P := by
    refine ⟨fun htop => hPF 0 (by rw [htop]; intro x _; exact TwoSidedIdeal.mem_top R), ?_⟩
    intro a b hab
    by_contra hc
    rw [not_or] at hc
    obtain ⟨ha, hb⟩ := hc
    have hPle : ∀ y : R, P ≤ TwoSidedIdeal.span ((P : Set R) ∪ {y}) := fun y => by
      rw [TwoSidedIdeal.le_iff]
      exact fun z hz => TwoSidedIdeal.subset_span (Set.subset_union_left hz)
    have hex : ∀ y : R, y ∉ P → ∃ q, S ^ q ⊆ (TwoSidedIdeal.span ((P : Set R) ∪ {y}) : Set R) :=
      fun y hy => by
        by_contra hno
        push Not at hno
        exact hy (hPmax hno (hPle y) (TwoSidedIdeal.subset_span (by simp)))
    obtain ⟨q₁, hq₁⟩ := hex a ha
    obtain ⟨q₂, hq₂⟩ := hex b hb
    refine hPF (q₁ + q₂) ?_
    rw [pow_add]
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hz
    exact mul_mem_of_mem_span P hab x (hq₁ hx) y (hq₂ hy)
  refine hPF 1 ?_
  rw [pow_one]
  exact fun x hx => mem_primeRadical.mp (hrad x hx) P hPrime

/-- The quotient by the prime radical is semiprime. -/
theorem P11_quotient_primeRadical :
    P11 (R ⧸ (primeRadical R).asIdeal) := by
  intro a ha
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal, mem_primeRadical]
  intro P hP
  have : ∀ r : R, a * r * a ∈ P := fun r => by
    have h := ha (Ideal.Quotient.mk _ r)
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal,
      mem_primeRadical] at h
    exact h P hP
  exact (hP.2 a a this).elim id id

end MarkovMaxPICore

end DartLean
