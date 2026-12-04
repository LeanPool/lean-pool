/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Socle.MarkovMaxPI
public import LeanPool.Dart.Proofs.Socle.MaxRingCenter
public import LeanPool.Dart.Proofs.RingProperties.P11.Def
public import LeanPool.Dart.Proofs.RingProperties.P45.Def
public import LeanPool.Dart.Proofs.RingProperties.P46.Def

/-! # Markov 1981, Theorem 1.5: the core-free arrows into condition (4)

V. T. Markov, *On B-rings with a polynomial identity*, J. Soviet Math. **31** (1985) 3238–3242
(transl. of Trudy Sem. Petrovsk. **7** (1981)).  Theorem 1.5 lists ten equivalent conditions on a
semiprime ("semiprimary" in the translation) PI ring; condition **(4)** is

  *for every semiprime ideal `S`, the centre of `R ⧸ S` is von Neumann regular*

(`CenterRegularQuot` below, phrased with arbitrary surjections so that it is visibly inherited by
quotients and needs no ideal correspondence).

This file proves, **without any polynomial identity and without central polynomials**:

* `exists_central_weakInverse_of_pow` — the computation finishing Markov's Lemmas 2.2 and 2.9:
  in a semiprime ring, a central `c` with `cᵐ = cᵐ⁺¹x` has a *central* weak inverse.
  (Our route: `e = cᵐxᵐ` is an idempotent, central by semiprimeness; `c(1-e)` is central
  nilpotent, so `0`; `y = cᵐ⁻¹xᵐe` is the central inverse of `c` in `eR`.)
* `centerRegularQuot_of_P148_left` — **(1) ⟹ (4)** (and (2) ⟹ (4) via `Rᵐᵒᵖ`):
  a semiprime image of a left max ring is left max, and central elements of a left max ring
  satisfy `dᵏ = x dᵏ⁺¹` (`MaxRingCenter.exists_pow_eq_mul_pow_succ`).  Markov instead goes
  (1) ⟹ (3) through Posner's theorem (Lemma 2.6); this direct route avoids Posner entirely.
* `centerRegularQuot_of_P46` / `_of_P45` — **(10) ⟹ (4)**, **(9) ⟹ (4)** (Lemma 2.9).
* `P45_of_uniform` / `P46_of_uniform_left_right` — the trivial arrows (5)/(6) ⟹ (9) and
  Lemma 2.1, (5) ∧ (6) ⟹ (10).

The converse arrows (4) ⟹ (1), (2), (5), (6), (7) (Markov's Lemmas 2.3–2.5, 2.7, 2.8) are in
`DartLean/Slop/MarkovMaxPICore*.lean` (via Razmyslov's central polynomial, without Azumaya
algebras). -/

@[expose] public section

universe u

namespace DartLean



namespace MarkovMaxPI

/-- **Markov's condition (4)**: every semiprime surjective image of `R` has a von Neumann regular
centre (each central `c` has a central `y` with `c y c = c`). -/
def CenterRegularQuot (R : Type u) [Ring R] : Prop :=
  ∀ (A : Type u) [Ring A] (f : R →+* A), Function.Surjective f → P11 A →
    ∀ c ∈ Subring.center A, ∃ y ∈ Subring.center A, c * y * c = c

section central

variable {A : Type*} [Ring A]

/-- In a semiprime ring a central nilpotent element is zero. -/
theorem eq_zero_of_central_of_pow_eq_zero (hA : P11 A) {z : A} (hz : z ∈ Subring.center A) :
    ∀ n : ℕ, z ^ (n + 1) = 0 → z = 0 := by
  have hc : ∀ (k : ℕ) (g : A), Commute (z ^ k) g := fun k g =>
    Commute.pow_left (Subring.mem_center_iff.mp hz g).symm k
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro h
    apply ih
    refine hA _ fun r => ?_
    calc z ^ (n + 1) * r * z ^ (n + 1) = r * (z ^ (n + 1 + 1) * z ^ n) := by
          rw [(hc (n + 1) r).eq, mul_assoc, ← pow_add, ← pow_add]; ring_nf
      _ = 0 := by rw [h, zero_mul, mul_zero]

/-- **Markov, end of Lemmas 2.2/2.9.**  In a semiprime ring, a central element `c` with
`cᵐ = cᵐ⁺¹ x` (for some `m` and some, not necessarily central, `x`) has a central weak inverse:
`c y c = c` with `y` central. -/
theorem exists_central_weakInverse_of_pow (hA : P11 A) {c : A} (hcen : c ∈ Subring.center A)
    {m : ℕ} {x : A} (h : c ^ m = c ^ (m + 1) * x) :
    ∃ y ∈ Subring.center A, c * y * c = c := by
  have hc : ∀ (k : ℕ) (g : A), Commute (c ^ k) g := fun k g =>
    Commute.pow_left (Subring.mem_center_iff.mp hcen g).symm k
  have hc1 : ∀ g : A, Commute c g := fun g => by simpa using hc 1 g
  -- bump the exponent so that it is positive
  set n := m + 1 with hn
  have h' : c ^ n = c ^ (n + 1) * x := by
    rw [pow_succ' c m, h, ← mul_assoc, ← pow_succ']
  have hit : c ^ n = c ^ (n + n) * x ^ n := P45.pow_eq_pow_add_mul_pow c x n h' n
  have hxc : ∀ k : ℕ, x ^ n * c ^ k = c ^ k * x ^ n := fun k => ((hc k (x ^ n)).eq).symm
  set e := c ^ n * x ^ n with he
  have F2 : e * e = e := by
    calc e * e = c ^ n * (x ^ n * c ^ n) * x ^ n := by rw [he]; noncomm_ring
      _ = c ^ (n + n) * x ^ n * x ^ n := by rw [hxc, ← mul_assoc, ← pow_add]
      _ = e := by rw [← hit]
  have F3 : (1 - e) * c ^ n = 0 := by
    calc (1 - e) * c ^ n = c ^ n - c ^ n * (x ^ n * c ^ n) := by rw [he]; noncomm_ring
      _ = 0 := by rw [hxc, ← mul_assoc, ← pow_add, ← hit, sub_self]
  have F4 : ∀ r : A, (1 - e) * r * e = 0 := fun r => by
    calc (1 - e) * r * e = (1 - e) * (c ^ n * r) * x ^ n := by
          rw [(hc n r).eq, he]; noncomm_ring
      _ = 0 := by rw [← mul_assoc, F3, zero_mul, zero_mul]
  have F5 : ∀ r : A, e * r * (1 - e) = 0 := fun r => by
    refine hA _ fun s => ?_
    calc e * r * (1 - e) * s * (e * r * (1 - e))
        = e * r * ((1 - e) * s * e) * r * (1 - e) := by noncomm_ring
      _ = 0 := by rw [F4]; noncomm_ring
  have F6 : ∀ g : A, g * e = e * g := fun g => by
    have h1 := F4 g
    have h2 := F5 g
    calc g * e = g * e - (1 - e) * g * e := by rw [h1, sub_zero]
      _ = e * g * e := by noncomm_ring
      _ = e * g - e * g * (1 - e) := by noncomm_ring
      _ = e * g := by rw [h2, sub_zero]
  have hecen : e ∈ Subring.center A := Subring.mem_center_iff.mpr F6
  -- `c (1 - e)` is central nilpotent, hence `0`
  have F7 : c * e = c := by
    have hzc : c * (1 - e) ∈ Subring.center A :=
      Subring.mul_mem _ hcen (Subring.sub_mem _ (Subring.one_mem _) hecen)
    have hidem : IsIdempotentElem (1 - e) := (IsIdempotentElem.one_sub F2)
    have hz : (c * (1 - e)) ^ (m + 1) = 0 := by
      rw [(hc1 (1 - e)).mul_pow, ← hn, hidem.pow_succ_eq m, (hc n (1 - e)).eq, F3]
    have := eq_zero_of_central_of_pow_eq_zero hA hzc m hz
    rw [mul_sub, mul_one, sub_eq_zero] at this
    exact this.symm
  set s := c ^ m * x ^ n with hs
  have hcs : c * s = e := by rw [hs, he, ← mul_assoc, ← pow_succ']
  have hsc : s * c = e := by
    rw [hs, he, mul_assoc, ← (hc1 (x ^ n)).eq, ← mul_assoc, ← pow_succ]
  clear_value s e
  refine ⟨s * e, Subring.mem_center_iff.mpr fun g => ?_, ?_⟩
  · have hcy : c * (s * e) = e := by rw [← mul_assoc, hcs, F2]
    have hyc : s * e * c = e := by rw [mul_assoc, ← F6 c, ← mul_assoc, hsc, F2]
    have hye : s * e * e = s * e := by rw [mul_assoc, F2]
    have hey : e * (s * e) = s * e := by rw [← mul_assoc, ← F6 s, mul_assoc, F2]
    symm
    calc s * e * g = s * e * (e * g) := by rw [← mul_assoc, hye]
      _ = s * e * (g * (c * (s * e))) := by rw [← F6 g, hcy]
      _ = s * e * c * g * (s * e) := by
          rw [← mul_assoc g c, ← (hc1 g).eq]; simp only [mul_assoc]
      _ = e * g * (s * e) := by rw [hyc]
      _ = g * (s * e) := by rw [← F6 g, mul_assoc, hey]
  · rw [← mul_assoc, hcs, F2, ← F6 c, F7]

end central

section arrows

variable {R : Type u} [Ring R]

/-- **Lemma 2.9 engine.**  If every central element of every semiprime image of `R` satisfies
`cᵐ = cᵐ⁺¹ x` for some `m`, `x`, then `R` satisfies Markov's condition (4). -/
theorem centerRegularQuot_of_forall
    (h : ∀ (A : Type u) [Ring A] (f : R →+* A), Function.Surjective f → P11 A →
      ∀ c ∈ Subring.center A, ∃ (m : ℕ) (x : A), c ^ m = c ^ (m + 1) * x) :
    CenterRegularQuot R := by
  intro A _ f hf hA c hc
  obtain ⟨m, x, hx⟩ := h A f hf hA c hc
  exact exists_central_weakInverse_of_pow hA hc hx

/-- **Markov Thm 1.5, (1) ⟹ (4)** (left-module form), with no PI hypothesis and no Posner:
the centre of every semiprime image of a left max ring is von Neumann regular. -/
theorem centerRegularQuot_of_P148_left (h : P148.left R) : CenterRegularQuot R := by
  refine centerRegularQuot_of_forall fun A _ f hf _ c hc => ?_
  have hA := P148_left_of_surjective f hf h
  have hc' : ∀ a : A, c * a = a * c := fun a => (Subring.mem_center_iff.mp hc a).symm
  obtain ⟨k, x, hk⟩ := MaxRingCenter.exists_pow_eq_mul_pow_succ hc' hA
  exact ⟨k, x, hk.trans (Commute.pow_left (hc' x) (k + 1)).eq.symm⟩

/-- Condition (4) is left–right symmetric. -/
theorem CenterRegularQuot.of_op (h : CenterRegularQuot Rᵐᵒᵖ) : CenterRegularQuot R := by
  intro A _ f hf hA c hc
  have hf' : Function.Surjective (RingHom.op f) := fun a =>
    ⟨MulOpposite.op (hf a.unop).choose, by simp [(hf a.unop).choose_spec]⟩
  have hcop : MulOpposite.op c ∈ Subring.center Aᵐᵒᵖ := Subring.mem_center_iff.mpr fun g => by
    apply MulOpposite.unop_injective
    simp [(Subring.mem_center_iff.mp hc g.unop)]
  obtain ⟨y, hy, hcy⟩ := h Aᵐᵒᵖ (RingHom.op f) hf' (P11.symmetric hA) _ hcop
  refine ⟨y.unop, Subring.mem_center_iff.mpr fun g => ?_, ?_⟩
  · have := congrArg MulOpposite.unop (Subring.mem_center_iff.mp hy (MulOpposite.op g))
    simpa using this.symm
  · have := congrArg MulOpposite.unop hcy
    simpa [mul_assoc] using this

/-- **Markov Thm 1.5, (2) ⟹ (4)** (right max rings). -/
theorem centerRegularQuot_of_P148_right (h : P148.right R) : CenterRegularQuot R :=
  CenterRegularQuot.of_op (centerRegularQuot_of_P148_left h)

/-- **Markov Thm 1.5, (10) ⟹ (4)** (Lemma 2.9 via (10) ⟹ (9)): π-regular ⟹ condition (4). -/
theorem centerRegularQuot_of_P46 (h : P46 R) : CenterRegularQuot R := by
  refine centerRegularQuot_of_forall fun A _ f hf _ c hc => ?_
  have hc' : ∀ a : A, c * a = a * c := fun a => (Subring.mem_center_iff.mp hc a).symm
  obtain ⟨r, rfl⟩ := hf c
  obtain ⟨x, n, hn, hx⟩ := h r
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hx' : f r ^ (k + 1) * f x * f r ^ (k + 1) = f r ^ (k + 1) := by
    simpa [map_pow] using congrArg f hx
  have hcx := (Commute.pow_left (hc' (f x)) (k + 1)).eq
  refine ⟨k + 1, f r ^ k * f x, ?_⟩
  calc f r ^ (k + 1) = f r ^ (k + 1) * f r ^ (k + 1) * f x := by
        rw [mul_assoc, hcx, ← mul_assoc, hx']
    _ = f r ^ (k + 1 + 1) * (f r ^ k * f x) := by
        rw [← mul_assoc, ← pow_add, ← pow_add, show k + 1 + (k + 1) = k + 1 + 1 + k by omega]

/-- **Markov Thm 1.5, strongly π-regular ⟹ (9) ⟹ (4).** -/
theorem centerRegularQuot_of_P45 (h : P45 R) : CenterRegularQuot R := by
  refine centerRegularQuot_of_forall fun A _ f hf _ c _ => ?_
  obtain ⟨r, rfl⟩ := hf c
  obtain ⟨n, y, -, hy⟩ := h r
  exact ⟨n, f y, by simpa [map_pow] using congrArg f hy⟩

/-- **Markov Lemma 2.1, elementwise:** `aᵐ = aᵐ⁺¹x` and `aᵐ = y aᵐ⁺¹` make `a²ᵐ` regular. -/
theorem pow_mul_pow_eq_of_two_sided {a x y : R} {m : ℕ} (hx : a ^ m = a ^ (m + 1) * x)
    (hy : a ^ m = y * a ^ (m + 1)) :
    a ^ (m + m) * (x ^ m * y ^ m) * a ^ (m + m) = a ^ (m + m) := by
  have hR : a ^ m = a ^ (m + m) * x ^ m := P45.pow_eq_pow_add_mul_pow a x m hx m
  have hbump : ∀ j : ℕ, a ^ (m + j) = y * a ^ (m + j + 1) := fun j => by
    rw [pow_add, hy, mul_assoc, ← pow_add, show m + 1 + j = m + j + 1 by omega]
  have hL : ∀ k : ℕ, a ^ m = y ^ k * a ^ (m + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih, hbump k, ← mul_assoc, ← pow_succ, add_assoc]
  calc a ^ (m + m) * (x ^ m * y ^ m) * a ^ (m + m)
      = (a ^ (m + m) * x ^ m) * (y ^ m * a ^ (m + m)) := by noncomm_ring
    _ = a ^ (m + m) := by rw [← hR, ← hL m, pow_add]

end arrows

end MarkovMaxPI

end DartLean
