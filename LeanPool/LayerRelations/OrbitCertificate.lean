/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.LayerOrbit
public import Mathlib.Data.Nat.PrimeFin

/-!
# A finite test for minimality

Finite tests for the least onset and period of a classified sequence. The start may be zero.
Only the displacement has to be strictly positive.
-/

@[expose] public section

namespace NP13

/-- Test the shift `P` at `s` and, if `s > 0`, at `s - 1`.
At `s` also test the shorter shift `P / p` for each prime divisor `p` of `P`. -/
def OrbitCertificate {α : Type*} (E : ℕ → α) (s P : ℕ) : Prop :=
  0 < P ∧ E s = E (s + P) ∧
    (1 ≤ s → E (s - 1) ≠ E (s - 1 + P)) ∧
    ∀ p ∈ P.primeFactors, E s ≠ E (s + P / p)

/-- The prime tests exclude every proper multiple of the actual period. -/
private theorem certified_parameters {α : Type*} {E : ℕ → α} {t d s P : ℕ}
    (rule : ∀ i e : ℕ, 0 < e → (E i = E (i + e) ↔ t ≤ i ∧ d ∣ e))
    (cert : OrbitCertificate E s P) : s = t ∧ P = d := by
  obtain ⟨hP, first, prev, tests⟩ := cert
  obtain ⟨ts, dvd⟩ := (rule s P hP).mp first
  constructor
  · apply Nat.le_antisymm _ ts
    by_contra! earlier
    exact prev (by omega) ((rule (s - 1) P hP).mpr ⟨by omega, dvd⟩)
  · obtain ⟨k, hk⟩ := dvd
    by_cases one : k = 1
    · simpa [one] using hk
    obtain ⟨p, hp, pk⟩ := Nat.exists_prime_and_dvd one
    have dp : d * p ∣ P := by rw [hk]; exact Nat.mul_dvd_mul_left d pk
    have pP : p ∣ P := (Nat.dvd_mul_left p d).trans dp
    have pos := Nat.div_pos (Nat.le_of_dvd hP pP) hp.pos
    have smaller : d ∣ P / p := by rwa [Nat.dvd_div_iff_mul_dvd pP, Nat.mul_comm p d]
    exact (tests p (Nat.mem_primeFactors.mpr ⟨hp, pP, hP.ne'⟩)
      ((rule s (P / p) pos).mpr ⟨ts, smaller⟩)).elim

/-- A global repetition rule for the sequence suffices to justify the finite test. -/
theorem orbit_certificate_of_rule {α : Type*} {E : ℕ → α} {t d : ℕ}
    (rule : ∀ i e : ℕ, 0 < e → (E i = E (i + e) ↔ t ≤ i ∧ d ∣ e))
    (s P : ℕ) :
    OrbitCertificate E s P ↔
      0 < P ∧ ∀ i e : ℕ, 0 < e → (E i = E (i + e) ↔ s ≤ i ∧ P ∣ e) := by
  constructor
  · intro cert
    obtain ⟨rfl, rfl⟩ := certified_parameters rule cert
    exact ⟨cert.1, rule⟩
  · rintro ⟨hP, fact⟩
    refine ⟨hP, (fact s P hP).mpr ⟨le_rfl, dvd_refl _⟩, ?_, ?_⟩
    · intro hs eq
      have := ((fact (s - 1) P hP).mp eq).1
      omega
    · intro p mem eq
      obtain ⟨hp, dvd, _⟩ := Nat.mem_primeFactors.mp mem
      have pos := Nat.div_pos (Nat.le_of_dvd hP dvd) hp.pos
      have ge := Nat.le_of_dvd pos ((fact s (P / p) pos).mp eq).2
      exact (Nat.not_lt_of_ge ge) (Nat.div_lt_self hP hp.one_lt)

/-- For actual layer relations the required global rule comes from classification. -/
theorem orbit_certificate_iff {Q B : Type} (finiteQ : Fintype Q) {k : ℕ} (φ : Q → List Q)
    (u : ∀ x, (φ x).length = k) (h : Q → B) (s P : ℕ) :
    OrbitCertificate (At φ h) s P ↔
      0 < P ∧ ∀ i e : ℕ, 0 < e → (At φ h i = At φ h (i + e) ↔ s ≤ i ∧ P ∣ e) := by
  let : Fintype Q := finiteQ
  obtain ⟨_, _, _, _, _, _, rule⟩ := classify φ u h
  exact orbit_certificate_of_rule rule s P

/-- The same test written with prime divisibility instead of a finite set. -/
theorem at_certificate_iff {Q B : Type} (finiteQ : Fintype Q) {k : ℕ} (φ : Q → List Q)
    (u : ∀ x, (φ x).length = k) (h : Q → B) (s P : ℕ) :
    (0 < P ∧ At φ h s = At φ h (s + P) ∧
      (1 ≤ s → At φ h (s - 1) ≠ At φ h (s - 1 + P)) ∧
      ∀ p : ℕ, Nat.Prime p → p ∣ P → At φ h s ≠ At φ h (s + P / p)) ↔
    (0 < P ∧ ∀ i e : ℕ, 0 < e → (At φ h i = At φ h (i + e) ↔ s ≤ i ∧ P ∣ e)) := by
  refine Iff.trans ?_ (orbit_certificate_iff finiteQ φ u h s P)
  constructor
  · rintro ⟨hP, first, prev, tests⟩
    refine ⟨hP, first, prev, ?_⟩
    intro p mem
    obtain ⟨hp, dvd, _⟩ := Nat.mem_primeFactors.mp mem
    exact tests p hp dvd
  · rintro ⟨hP, first, prev, tests⟩
    exact ⟨hP, first, prev, fun p hp dvd => tests p (Nat.mem_primeFactors.mpr ⟨hp, dvd, hP.ne'⟩)⟩

/-- A successful finite check also certifies the exact number of relations. -/
theorem R_of_orbit_certificate {Q B : Type} (finiteQ : Fintype Q) {k : ℕ} (φ : Q → List Q)
    (u : ∀ x, (φ x).length = k) (h : Q → B) {s P : ℕ}
    (cert : OrbitCertificate (At φ h) s P) : R φ h = s + P := by
  let : Fintype Q := finiteQ
  obtain ⟨_, _, _, _, size, _, rule⟩ := classify φ u h
  obtain ⟨rfl, rfl⟩ := certified_parameters rule cert
  exact size

end NP13
