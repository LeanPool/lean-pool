/-
Copyright (c) 2027 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.GaussCyclotomy.Constructible
public import LeanPool.MohrMascheroni.Theorem
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.NumberTheory.Fermat
import Mathlib.Tactic.NormNum.Prime

/-!
# The regular polygons that ruler and compass construct

C. F. Gauss, *Disquisitiones Arithmeticae* (1801), arts. 365–366; P. L. Wantzel (1837) for the
necessity.

`Constructible.lean` treats « with ruler and compass » as an algebraic notion, the four operations
and square roots. Here this notion is compared with the geometric one of the project
`MohrMascheroni`, where a point is constructed as an intersection of lines and circles drawn from
constructed points. The two agree on the points constructed from `0` and `1`
(`rulerCompassConstructible_iff`), so that the theorem of Gauss and Wantzel holds for the regular
polygon itself (`regular_polygon_iff`).
-/

@[expose] public section

open Complex ComplexConjugate MohrMascheroni

namespace GaussCyclotomy

/-! ### The algebraic and the geometric notion -/

/-- The numbers found by quadratic equations form a field. -/
def quadSubfield : Subfield ℂ where
  carrier := {z | Quad z}
  zero_mem' := by simpa using Quad.rat 0
  one_mem' := by simpa using Quad.rat 1
  add_mem' := Quad.add
  mul_mem' := Quad.mul
  neg_mem' := Quad.neg
  inv_mem' _ := Quad.inv

theorem mem_quadSubfield {z : ℂ} : z ∈ quadSubfield ↔ Quad z := Iff.rfl

theorem quadSubfield_isEuclideanSubfield : IsEuclideanSubfield quadSubfield where
  I_mem := Quad.I
  conj_mem {z} hz := by
    obtain ⟨h1, h2⟩ := Quad.re_im hz
    have h := h1.quad.sub (h2.quad.mul Quad.I)
    have e : (z.re : ℂ) - z.im * I = conj z := by apply Complex.ext <;> simp
    rwa [e] at h
  sqrt_mem {x} hx h := Quad.root h (by rw [← ofReal_pow, Real.sq_sqrt hx])

/-- A real number found by square roots belongs to every subfield which contains the square roots
of its nonnegative real elements. -/
theorem Constructible.mem_of_isEuclideanSubfield {F : Subfield ℂ} (hF : IsEuclideanSubfield F)
    {x : ℝ} (h : Constructible x) : (x : ℂ) ∈ F := by
  induction h with
  | rat q => simp
  | add _ _ h1 h2 => simpa using F.add_mem h1 h2
  | mul _ _ h1 h2 => simpa using F.mul_mem h1 h2
  | inv _ h1 => simpa using F.inv_mem h1
  | @sqrt x _ h1 =>
    rcases le_total 0 x with hx | hx
    · exact hF.sqrt_mem hx h1
    · simp [Real.sqrt_eq_zero_of_nonpos hx]

/-- The points which ruler and compass construct from `0` and `1` are the complex numbers found
from the rational numbers by the four operations and quadratic equations. -/
theorem rulerCompassConstructible_iff {z : ℂ} :
    RulerCompassConstructible {0, 1} z ↔ Quad z := by
  constructor
  · intro h
    refine h.mem_of_isEuclideanSubfield quadSubfield_isEuclideanSubfield ?_
    rintro _ (rfl | rfl)
    · exact quadSubfield.zero_mem
    · exact quadSubfield.one_mem
  · intro h
    rw [← compassConstructible_iff, compassConstructible_zero_one_iff]
    intro F hF
    obtain ⟨h1, h2⟩ := h.re_im
    rw [← re_add_im z]
    exact F.add_mem (h1.mem_of_isEuclideanSubfield hF)
      (F.mul_mem (h2.mem_of_isEuclideanSubfield hF) hF.I_mem)

/-- A length is constructed with ruler and compass from a unit if and only if it is found from the
rational numbers by the four operations and square roots. -/
theorem rulerCompassConstructible_ofReal_iff {x : ℝ} :
    RulerCompassConstructible {0, 1} (x : ℂ) ↔ Constructible x := by
  rw [rulerCompassConstructible_iff]
  exact ⟨fun h ↦ by simpa using h.re_im.1, Constructible.quad⟩

/-! ### The numbers of sides -/

/-- Art. 366: the number of the numbers below `N` and prime to it is a power of `2` if and only if
`N` is the product of a power of `2` and of different primes of the form `2 ^ (2 ^ v) + 1`. -/
theorem totient_pow_two_iff_prod {N : ℕ} (hN : N ≠ 0) :
    (∃ k : ℕ, N.totient = 2 ^ k) ↔ ∃ (a : ℕ) (s : Finset ℕ),
      (∀ p ∈ s, p.Prime ∧ ∃ v : ℕ, p = 2 ^ 2 ^ v + 1) ∧ N = 2 ^ a * ∏ p ∈ s, p := by
  rw [totient_pow_two_iff hN]
  constructor
  · intro h
    refine ⟨N.factorization 2, N.primeFactors.erase 2, fun p hp ↦ ?_, ?_⟩
    · rw [Finset.mem_erase, Nat.mem_primeFactors] at hp
      obtain ⟨⟨m, hm⟩, -⟩ := h p hp.2.1 hp.2.2.1 hp.1
      have hm0 : m ≠ 0 := by
        rintro rfl
        exact hp.1 (by simpa using hm)
      obtain ⟨v, rfl⟩ := Nat.pow_of_pow_add_prime one_lt_two hm0 (hm ▸ hp.2.1)
      exact ⟨hp.2.1, v, hm⟩
    · have h1 : ∏ p ∈ N.primeFactors.erase 2, p =
          ∏ p ∈ N.primeFactors.erase 2, p ^ N.factorization p := by
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        rw [Finset.mem_erase, Nat.mem_primeFactors] at hp
        have h2 := (h p hp.2.1 hp.2.2.1 hp.1).2
        rw [hp.2.1.pow_dvd_iff_le_factorization hN] at h2
        have h3 := (hp.2.1.dvd_iff_one_le_factorization hN).1 hp.2.2.1
        rw [show N.factorization p = 1 by omega, pow_one]
      have h4 := Nat.prod_factorization_pow_eq_self hN
      rw [Finsupp.prod, Nat.support_factorization] at h4
      rw [h1]
      by_cases h2 : 2 ∈ N.primeFactors
      · rw [Finset.mul_prod_erase _ (fun p ↦ p ^ N.factorization p) h2, h4]
      · rw [Finset.erase_eq_of_notMem h2, h4, ← Nat.support_factorization,
          Finsupp.notMem_support_iff] at *
        rw [h2, pow_zero, one_mul]
  · rintro ⟨a, s, hs, rfl⟩ p hp hpN hp2
    have hps : p ∈ s := by
      rcases (Nat.Prime.dvd_mul hp).1 hpN with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h)) hp2
      · obtain ⟨q, hq, h⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h
        rwa [(Nat.prime_dvd_prime_iff_eq hp (hs q hq).1).1 h]
    obtain ⟨-, v, hv⟩ := hs p hps
    refine ⟨⟨2 ^ v, hv⟩, fun h ↦ ?_⟩
    rw [← Finset.mul_prod_erase s (fun q ↦ q) hps, mul_left_comm, sq] at h
    have h1 := Nat.dvd_of_mul_dvd_mul_left hp.pos h
    rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h2))
    · obtain ⟨q, hq, h3⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h2
      rw [Finset.mem_erase] at hq
      exact hq.1 ((Nat.prime_dvd_prime_iff_eq hp (hs q hq.2).1).1 h3).symm

/-! ### The theorem -/

/-- The vertex next to `1` of the regular polygon with `N` sides in the unit circle is constructed
with ruler and compass from the centre and the vertex `1` if and only if `N` is the product of a
power of `2` and of different primes of the form `2 ^ (2 ^ v) + 1`. -/
theorem vertex_iff {N : ℕ} (hN : N ≠ 0) :
    RulerCompassConstructible {0, 1} (exp (2 * Real.pi * I / N)) ↔
      ∃ (a : ℕ) (s : Finset ℕ),
        (∀ p ∈ s, p.Prime ∧ ∃ v : ℕ, p = 2 ^ 2 ^ v + 1) ∧ N = 2 ^ a * ∏ p ∈ s, p := by
  rw [← totient_pow_two_iff_prod hN, ← constructible_iff hN, ← quad_exp_iff,
    rulerCompassConstructible_iff]
  have e : exp (2 * Real.pi * I / N) = exp ((2 * Real.pi / N : ℝ) * I) := by
    congr 1
    push_cast
    ring
  rw [e]

/-- **The theorem of Gauss and Wantzel** (arts. 365, 366). Ruler and compass construct the regular
polygon with `N` sides in a circle, from the centre and one vertex, if and only if `N` is the
product of a power of `2` and of different primes of the form `2 ^ (2 ^ v) + 1`. The vertices are
the roots of `z ^ N = 1`. -/
theorem regular_polygon_iff {N : ℕ} (hN : N ≠ 0) :
    (∀ z : ℂ, z ^ N = 1 → RulerCompassConstructible {0, 1} z) ↔
      ∃ (a : ℕ) (s : Finset ℕ),
        (∀ p ∈ s, p.Prime ∧ ∃ v : ℕ, p = 2 ^ 2 ^ v + 1) ∧ N = 2 ^ a * ∏ p ∈ s, p := by
  have hr := isPrimitiveRoot_exp N hN
  have : NeZero N := ⟨hN⟩
  rw [← vertex_iff hN]
  refine ⟨fun h ↦ h _ hr.pow_eq_one, fun h z hz ↦ ?_⟩
  obtain ⟨k, -, rfl⟩ := hr.eq_pow_of_pow_eq_one hz
  rw [rulerCompassConstructible_iff] at h ⊢
  exact quadSubfield.pow_mem h k

/-- Art. 365: ruler and compass construct the regular polygon with `17` sides. -/
theorem heptadecagon (z : ℂ) (hz : z ^ 17 = 1) : RulerCompassConstructible {0, 1} z :=
  (regular_polygon_iff (by norm_num)).2 ⟨0, {17}, by
    simpa using ⟨by norm_num, 2, by norm_num⟩, by simp⟩ z hz

end GaussCyclotomy
