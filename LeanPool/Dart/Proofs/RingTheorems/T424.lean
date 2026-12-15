/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P43.Def
public import LeanPool.Dart.RingProperties.P32.Def
public import LeanPool.Dart.Proofs.RingProperties.P155.Def
public import Mathlib.Tactic.NoncommRing

/-! # Database of Ring Theory logic entry 000424 -/

@[expose] public section

namespace DartLean

open Polynomial

variable {R : Type*} [Ring R]

/-- The Armendariz condition, spelled out (this is `P155 R`). -/
private abbrev Arm (R : Type*) [Ring R] : Prop :=
  ∀ f g : Polynomial R, f * g = 0 → ∀ i j : ℕ, f.coeff i * g.coeff j = 0

private theorem one_sub_idem {e : R} (he : e * e = e) : (1 - e) * (1 - e) = 1 - e := by
  have h : (1 - e) * (1 - e) = 1 - e - e + e * e := by noncomm_ring
  rw [h, he]; abel

/-! ### Armendariz implies abelian

The argument inside the proof of Theorem 6 of D. D. Anderson and V. Camillo, *Armendariz rings
and Gaussian rings*, Comm. Algebra **26** (1998), 2265–2272, pp. 2267–2268. Only the "linear"
instance of the Armendariz condition is used, and von Neumann regularity (the standing hypothesis
of their Theorem 6) enters only in the last line of their proof, so these lemmas hold in any
Armendariz ring. -/

/-- Anderson–Camillo p. 2267: in an Armendariz ring `b·r(a) ∩ a·r(b) = 0` (`r(-)` = right
annihilator). Concretely: `a * u = 0`, `b * v = 0` and `b * u = a * v` force `a * v = 0`.
Witness: `(b + aX)(-v + uX) = -bv + (bu - av)X + auX² = 0`. -/
private theorem ann_inter (harm : Arm R) {a b u v : R} (hau : a * u = 0) (hbv : b * v = 0)
    (h : b * u = a * v) : a * v = 0 := by
  have h1 : b * -v = 0 := by rw [mul_neg, hbv, neg_zero]
  have h2 : b * u + a * -v = 0 := by rw [mul_neg, ← sub_eq_add_neg, h, sub_self]
  have hfg : ((monomial 0 b + monomial 1 a) * (monomial 0 (-v) + monomial 1 u) : Polynomial R)
      = 0 := by
    simp only [add_mul, mul_add, monomial_mul_monomial, h1, hau, map_zero, zero_add, add_zero]
    rw [← map_add, add_comm, h2, map_zero]
  have hco := harm _ _ hfg 1 0
  simp only [coeff_add, coeff_monomial] at hco
  simpa using hco

/-- Anderson–Camillo p. 2268: in an Armendariz ring, idempotents `e`, `f` with `f * e = 0`
satisfy `e * f = 0`. -/
private theorem idem_mul_eq_zero (harm : Arm R) {e f : R} (he : e * e = e) (hf : f * f = f)
    (h : f * e = 0) : e * f = 0 := by
  have hau : (1 - f) * f = 0 := by rw [sub_mul, one_mul, hf, sub_self]
  have hbv : e * (e * f - f) = 0 := by rw [mul_sub, ← mul_assoc, he, sub_self]
  have hfef : f * e * f = 0 := by rw [h, zero_mul]
  have hkey : (1 - f) * (e * f - f) = e * f := by
    have expand : (1 - f) * (e * f - f) = e * f - f - f * e * f + f * f := by noncomm_ring
    rw [expand, hfef, hf]; abel
  have := ann_inter harm hau hbv hkey.symm
  rwa [hkey] at this

/-- Anderson–Camillo p. 2268: in an Armendariz ring `e R (1 - e) = 0` for every idempotent `e`. -/
private theorem idem_mul_mul_one_sub (harm : Arm R) {e : R} (he : e * e = e) (r : R) :
    e * r * (1 - e) = 0 := by
  have h1 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he, sub_self]
  have h2 : e * r * (1 - e) * e = 0 := by rw [mul_assoc, h1, mul_zero]
  have he' : (1 - e) * (1 - e) = 1 - e := one_sub_idem he
  have hxx : (e + e * r * (1 - e)) * (e + e * r * (1 - e)) = e + e * r * (1 - e) := by
    have expand : (e + e * r * (1 - e)) * (e + e * r * (1 - e))
        = e * e + e * (e * r * (1 - e)) + e * r * (1 - e) * e
          + e * r * (1 - e) * (e * r * (1 - e)) := by noncomm_ring
    have h3 : e * r * (1 - e) * (e * r * (1 - e)) = 0 := by
      rw [← mul_assoc (e * r * (1 - e)) (e * r) (1 - e), ← mul_assoc (e * r * (1 - e)) e r, h2,
        zero_mul, zero_mul]
    have h4 : e * (e * r * (1 - e)) = e * r * (1 - e) := by rw [← mul_assoc, ← mul_assoc, he]
    rw [expand, he, h2, h3, h4, add_zero, add_zero]
  have hzero : (1 - e) * (e + e * r * (1 - e)) = 0 := by
    rw [mul_add, h1, ← mul_assoc, ← mul_assoc, h1, zero_mul, zero_mul, add_zero]
  have hmain := idem_mul_eq_zero harm hxx he' hzero
  have hxe : (e + e * r * (1 - e)) * (1 - e) = e * r * (1 - e) := by
    have ha : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
    have hb : e * r * (1 - e) * (1 - e) = e * r * (1 - e) := by
      rw [mul_assoc (e * r) (1 - e) (1 - e), he']
    rw [add_mul, ha, hb, zero_add]
  rwa [hxe] at hmain

/-- In an Armendariz ring idempotents are central (Anderson–Camillo, proof of Theorem 6). -/
private theorem idem_central (harm : Arm R) {e : R} (he : e * e = e) (r : R) : e * r = r * e := by
  have h1 := idem_mul_mul_one_sub harm he r
  have h2 := idem_mul_mul_one_sub harm (one_sub_idem he) r
  rw [sub_sub_cancel, sub_mul, one_mul, sub_mul] at h2
  rw [mul_sub, mul_one] at h1
  have e1 : e * r = e * r * e := sub_eq_zero.mp h1
  have e2 : r * e = e * r * e := sub_eq_zero.mp h2
  rw [e1, e2]

/-! ### The zero-insertion lemma -/

/-- If `a * b = 0` and `a * r ^ k * b = 0` for some `k ≥ 2`, then `a * r * b = 0`.

Witness: `f = a(1 + rX + ⋯ + r^{k-1}X^{k-1})`, `g = (1 - rX)b`; the product telescopes to
`a b - a r^k b X^k = 0`, and `f.coeff 1 * g.coeff 0 = a r b`. -/
private theorem insert_of_pow (harm : Arm R) {a b : R} (hab : a * b = 0) (r : R) {k : ℕ}
    (hk : 2 ≤ k) (hrk : a * r ^ k * b = 0) : a * r * b = 0 := by
  set f : Polynomial R := ∑ i ∈ Finset.range k, monomial i (a * r ^ i) with hfdef
  set g : Polynomial R := monomial 0 b - monomial 1 (r * b) with hgdef
  have hfg : f * g = 0 := by
    have hstep : ∀ i ∈ Finset.range k,
        (monomial i (a * r ^ i) : Polynomial R) * g
          = monomial i (a * r ^ i * b) - monomial (i + 1) (a * r ^ (i + 1) * b) := by
      intro i _
      rw [hgdef, mul_sub, monomial_mul_monomial, monomial_mul_monomial]
      simp [pow_succ, mul_assoc]
    rw [hfdef, Finset.sum_mul, Finset.sum_congr rfl hstep, Finset.sum_range_sub'
      (fun i => (monomial i (a * r ^ i * b) : Polynomial R))]
    rw [pow_zero, mul_one, hab, hrk, map_zero, map_zero, sub_zero]
  have hco := harm f g hfg 1 0
  have hf1 : f.coeff 1 = a * r := by
    rw [hfdef, finsetSum_coeff]
    rw [Finset.sum_eq_single 1]
    · simp
    · intro i _ hi; simp [coeff_monomial, hi]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hg0 : g.coeff 0 = b := by simp [hgdef, coeff_monomial]
  rwa [hf1, hg0] at hco

/-- In a finite ring some power `r ^ k` with `k ≥ 2` is idempotent. -/
private theorem exists_pow_idem [Finite R] (r : R) :
    ∃ k : ℕ, 2 ≤ k ∧ r ^ k * r ^ k = r ^ k := by
  obtain ⟨p, q, hpq, hval⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => r ^ n)
  set m := min p q with hm
  set n := max p q with hn
  have hmn : m < n := lt_of_le_of_ne (min_le_max) (by
    rcases lt_or_gt_of_ne hpq with h | h
    · simp [hm, hn, min_eq_left h.le, max_eq_right h.le]; omega
    · simp [hm, hn, min_eq_right h.le, max_eq_left h.le]; omega)
  have hval' : r ^ m = r ^ n := by
    rcases lt_or_gt_of_ne hpq with h | h
    · rw [hm, hn, min_eq_left h.le, max_eq_right h.le]; exact hval
    · rw [hm, hn, min_eq_right h.le, max_eq_left h.le]; exact hval.symm
  set d := n - m with hd
  have hd1 : 1 ≤ d := by omega
  have hper : ∀ i, m ≤ i → r ^ (i + d) = r ^ i := by
    intro i hi
    induction i with
    | zero =>
      have hm0 : m = 0 := Nat.le_zero.mp hi
      have hdn : d = n := by omega
      rw [Nat.zero_add, hdn, ← hval', hm0]
    | succ j ih =>
      rcases Nat.lt_or_ge m (j + 1) with h | h
      · have := ih (by omega)
        rw [show j + 1 + d = (j + d) + 1 by omega, pow_succ, pow_succ, this]
      · have hmj : m = j + 1 := by omega
        rw [← hmj, show m + d = n by omega]; exact hval'.symm
  have hper' : ∀ i, m ≤ i → ∀ t : ℕ, r ^ (i + d * t) = r ^ i := by
    intro i hi t
    induction t with
    | zero => simp
    | succ s ih => rw [show i + d * (s + 1) = (i + d * s) + d by ring, hper _ (by omega), ih]
  refine ⟨d * (2 * m + 2), ?_, ?_⟩
  · calc 2 ≤ 1 * (2 * m + 2) := by omega
      _ ≤ d * (2 * m + 2) := Nat.mul_le_mul_right _ hd1
  · rw [← pow_add]
    have hge : m ≤ d * (2 * m + 2) := by
      calc m ≤ 1 * (2 * m + 2) := by omega
        _ ≤ d * (2 * m + 2) := Nat.mul_le_mul_right _ hd1
    exact hper' _ hge (2 * m + 2)

/-- DART `LOG_000424`: *"ring is Armendariz AND ring is finite `===>` ring is semicommutative."*

All three properties (`P155` Armendariz, `P43` finite, `P32` semicommutative) are
`SymmetricRingProperty`s carrying DART side code `0`.

Proof: given `a * b = 0` and `x : R`, finiteness supplies `k ≥ 2` with `e = x ^ k` idempotent;
`e` is central because Armendariz rings are abelian (Anderson–Camillo, proof of Theorem 6,
pp. 2267–2268), so `a * x ^ k * b = e * (a * b) = 0`; then the telescoping witness
`f = a(1 + xX + ⋯ + x^{k-1}X^{k-1})`, `g = (1 - xX)b` has `f * g = 0`, and the Armendariz
condition on `f.coeff 1 * g.coeff 0` gives `a * x * b = 0`.

This is exactly DART's cited source, C. Huh, Y. Lee and A. Smoktunowicz, *Armendariz rings and
semicommutative rings*, Comm. Algebra **30** (2002), 751–761, **Proposition 16, p. 760**:
"Locally finite Armendariz rings are semicommutative and especially finite Armendariz rings are
semicommutative."  Their proof is the one formalized here: `insert_of_pow` is their Lemma 7(1)
(p. 755, with the roles of the two factors mirrored), `idem_central` is their Corollary 8 (p. 756),
which they credit — correctly — to the proof of Theorem 6 of Anderson–Camillo.

**DART accuracy note.** The rule is true, and the finiteness hypothesis is load-bearing but not
sharp: finiteness is used *only* to produce an idempotent power of `x`, so HLS state the result for
*locally finite* rings.  Armendariz alone does not suffice (HLS Example 2, p. 753 = DART's
`RING_000114`, is semicommutative but not Armendariz; the separating example in the other
direction is infinite-dimensional). -/
@[dart_ring_theorem]
theorem T424 : P155 R ∧ P43 R → P32 R := by
  dsimp [P32, P43, P155]
  rintro ⟨harm, hfin⟩ a b hab x
  obtain ⟨k, hk, hidem⟩ := exists_pow_idem (R := R) x
  refine insert_of_pow harm hab x hk ?_
  rw [mul_assoc, idem_central harm hidem b, ← mul_assoc, hab, zero_mul]

end DartLean
