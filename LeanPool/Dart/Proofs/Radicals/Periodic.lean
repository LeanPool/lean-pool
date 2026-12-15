/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.LittleWedderburn
public import Mathlib.Tactic.NoncommRing

/-!
# Periodic rings and Jacobson's commutativity theorem

A ring is **periodic** when for every `x` there is an `n(x) > 1` with `x ^ n(x) = x` — the
predicate behind DART's `PROP_000151` (`P151`). **Jacobson's theorem** says every such ring is
commutative (`DartLean.mul_comm_of_isPeriodicRing`); it is DART's `LOG_000401` (`T401`).

Mathlib has neither the notion nor the theorem: `Mathlib/RingTheory/LittleWedderburn.lean` lists
"a ring is commutative if all its elements have finite order" as *future work*, citing exactly the
paper formalized here.

## The proof

We follow S. W. Dolan, *A proof of Jacobson's theorem*, Canad. Math. Bull. **19** (1976), 59–61,
which is elementary and choice-free: the only outside input is Wedderburn's little theorem
(`littleWedderburn`, via `Finite.isDomain_to_isField`). Dolan's four steps appear here as

* `IsPeriodicRing.exists_hat` (his Lemma 2): `â := a ^ (n(a) - 1)` is a **central idempotent**;
* `lemma1` (his Lemma 1): if a finite field `K` maps into `R` and the image of `a : K` is not
  central, then `b * a - a * b = s * b ≠ 0` for some `b : R`, `s : K`. This is the
  linear-algebra step: the commuting operators `T(x) = xa - ax` and `s • -` satisfy
  `∏_{s ∈ K} (T - s) = T ^ q - T = 0`, and if the conclusion failed one could replace each factor
  by `T`, forcing `T = 0`;
* `lemma3_absurd` (his Lemma 3): for `a` not central, `X(a) := ℤ⟨a⟩` is a **finite** commutative
  ring, and replacing `a` by `e * a` for a suitable central idempotent `e` strictly decreases the
  number of non-units, so the descent ends at a finite field, where Lemma 1 applies;
* `lemma4_absurd` (his Lemma 4): the same descent for the two-generator ring `X(a, b)`, available
  once `b * a = t * b` with `t ∈ X(a)`; it ends at a finite division ring, which Wedderburn makes
  commutative — contradicting `a * b ≠ b * a`.

Dolan multiplies by central idempotents and works in the corner ring `eR`, which has `e` rather
than `1` as its identity. Here we instead pass to the quotient `R ⧸ ann(e)`, which is isomorphic
to `eR` but is honestly unital, so all the subrings involved are genuine `Subring`s and the
descent is an induction on `Set.ncard (NonUnits _)` over a *varying ring*.
-/

@[expose] public section

universe u

open Polynomial

namespace DartLean

variable {R : Type u} [Ring R]

/-- A ring is **periodic** if every element satisfies `x ^ n = x` for some `n > 1` depending on
`x`. This is definitionally the predicate of `P151` (DART's `PROP_000151`). -/
def IsPeriodicRing (R : Type u) [Ring R] : Prop := ∀ x : R, ∃ n : ℕ, 1 < n ∧ x ^ n = x

namespace IsPeriodicRing

/-- Periodicity passes to quotients (indeed to any surjective image). -/
theorem of_surjective {S : Type u} [Ring S] (h : IsPeriodicRing R) {f : R →+* S}
    (hf : Function.Surjective f) : IsPeriodicRing S := by
  intro y
  obtain ⟨x, rfl⟩ := hf y
  obtain ⟨n, hn, hx⟩ := h x
  exact ⟨n, hn, by rw [← map_pow, hx]⟩

/-- If `x ^ n = x` then `x ^ (k * (n - 1) + 1) = x`. -/
theorem pow_mul_pred_add_one {x : R} {n : ℕ} (hn : 1 < n) (hx : x ^ n = x) (k : ℕ) :
    x ^ (k * (n - 1) + 1) = x := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hrw : (k + 1) * (n - 1) + 1 = (k * (n - 1) + 1) + (n - 1) := by
        rw [add_mul, one_mul]; omega
      rw [hrw, pow_add, ih, ← pow_succ']
      rw [show n - 1 + 1 = n by omega, hx]

/-- The powers of a periodic element repeat among the first `n` of them. -/
theorem exists_pow_eq_pow_lt {x : R} {n : ℕ} (hn : 1 < n) (hx : x ^ n = x) (i : ℕ) :
    ∃ j < n, x ^ i = x ^ j := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact ⟨0, by omega, rfl⟩
  · have hmod : (i - 1) % (n - 1) < n - 1 := Nat.mod_lt _ (by omega)
    refine ⟨(i - 1) % (n - 1) + 1, by omega, ?_⟩
    have hkey : i = ((i - 1) / (n - 1)) * (n - 1) + 1 + ((i - 1) % (n - 1)) := by
      have hd : (i - 1) / (n - 1) * (n - 1) + (i - 1) % (n - 1) = i - 1 := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
      omega
    conv_lhs => rw [hkey]
    rw [pow_add, pow_mul_pred_add_one hn hx, ← pow_succ']

/-- Every element of a periodic ring has finite additive order: Dolan's observation that
`a ^ m = a` and `(2a) ^ m = 2a` force `(2 ^ m - 2) • a = 0`. -/
theorem exists_nsmul_eq_zero (h : IsPeriodicRing R) (x : R) : ∃ N : ℕ, 0 < N ∧ N • x = 0 := by
  obtain ⟨n₁, hn₁, hx₁⟩ := h x
  obtain ⟨n₂, hn₂, hx₂⟩ := h ((2 : ℕ) • x)
  set m := (n₂ - 1) * (n₁ - 1) + 1 with hm
  have hm2 : 2 ≤ m := by
    have : 0 < (n₂ - 1) * (n₁ - 1) := Nat.mul_pos (by omega) (by omega)
    omega
  have hxm : x ^ m = x := pow_mul_pred_add_one hn₁ hx₁ _
  have h2m : ((2 : ℕ) • x) ^ m = (2 : ℕ) • x := by
    have := pow_mul_pred_add_one hn₂ hx₂ (n₁ - 1)
    rwa [show (n₁ - 1) * (n₂ - 1) + 1 = m by rw [hm]; ring] at this
  have hsmulpow : ∀ (k : ℕ) (y : R), (k • y) ^ m = (k ^ m) • y ^ m := by
    intro k y
    rw [nsmul_eq_mul, nsmul_eq_mul, (Nat.cast_commute k y).mul_pow, Nat.cast_pow]
  rw [hsmulpow, hxm] at h2m
  refine ⟨2 ^ m - 2, by have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm2; omega, ?_⟩
  have hkey : (2 ^ m - 2) • x + (2 : ℕ) • x = (2 : ℕ) • x := by
    rw [← add_nsmul, Nat.sub_add_cancel (by
      have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega); omega)]
    exact h2m
  have h0 : (2 ^ m - 2) • x + (2 : ℕ) • x = 0 + (2 : ℕ) • x := by rw [zero_add]; exact hkey
  exact add_right_cancel h0

/-- A single positive integer kills every element of a periodic ring. -/
theorem exists_torsion (h : IsPeriodicRing R) : ∃ N : ℕ, 0 < N ∧ ∀ x : R, N • x = 0 := by
  obtain ⟨N, hN, h1⟩ := exists_nsmul_eq_zero h 1
  refine ⟨N, hN, fun x => ?_⟩
  have h2 : (N • (1 : R)) * x = 0 := by rw [h1, zero_mul]
  rw [nsmul_eq_mul, mul_one] at h2
  rwa [nsmul_eq_mul]

/-- A periodic ring is reduced: `x * x = 0` forces `x = 0`, since
`x = x ^ n = x ^ (n - 2) * x ^ 2`. -/
theorem sq_eq_zero (h : IsPeriodicRing R) {x : R} (hx : x * x = 0) : x = 0 := by
  obtain ⟨n, hn, hxn⟩ := h x
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [← hxn, pow_add, pow_two, hx, mul_zero]

/-- **Dolan's Lemma 2**: `â := a ^ (n(a) - 1)` is a central idempotent with `â * a = a`.

Idempotence is `a ^ (2n-2) = a ^ (n-2) * a ^ n = a ^ (n-1)`. Centrality is the slick part:
`u := âb - âbâ` satisfies `u * â = 0`, hence `u * u = 0`, hence `u = 0` because the ring is
reduced; the mirrored computation gives `bâ = âbâ`, so `âb = bâ`. -/
theorem exists_hat (h : IsPeriodicRing R) (a : R) :
    ∃ (e : R) (i : ℕ), 0 < i ∧ e = a ^ i ∧ e * e = e ∧ (∀ b : R, e * b = b * e) ∧ e * a = a := by
  obtain ⟨n, hn, ha⟩ := h a
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  refine ⟨a ^ (k + 1), k + 1, by omega, rfl, ?_, ?_, ?_⟩
  · rw [← pow_add, show k + 1 + (k + 1) = k + (k + 2) by omega, pow_add, ha, ← pow_succ]
  · intro b
    set e : R := a ^ (k + 1) with he_def
    have hidem : e * e = e := by
      rw [he_def, ← pow_add, show k + 1 + (k + 1) = k + (k + 2) by omega, pow_add, ha, ← pow_succ]
    have hu : e * b - e * b * e = 0 := by
      refine sq_eq_zero h ?_
      have hue : (e * b - e * b * e) * e = 0 := by
        simp only [sub_mul, mul_assoc, hidem, sub_self]
      have key : ∀ c : R, (e * b - e * b * e) * (e * c) = 0 := fun c => by
        rw [← mul_assoc, hue, zero_mul]
      rw [mul_sub, key b, ← mul_assoc, key b, zero_mul, sub_zero]
    have hv : b * e - e * b * e = 0 := by
      refine sq_eq_zero h ?_
      have hev : e * (b * e - e * b * e) = 0 := by
        simp only [mul_sub, ← mul_assoc, hidem, sub_self]
      have key : ∀ c : R, (c * e) * (b * e - e * b * e) = 0 := fun c => by
        rw [mul_assoc, hev, mul_zero]
      rw [sub_mul, key b, key (e * b), sub_zero]
    exact (sub_eq_zero.mp hu).trans (sub_eq_zero.mp hv).symm
  · rw [← pow_succ, show k + 1 + 1 = k + 2 by omega, ha]

end IsPeriodicRing

namespace Periodic

open IsPeriodicRing

/-! ### Finiteness of finitely generated subrings -/

section Finiteness

theorem finite_addSubgroup_closure_aux {N : ℕ} [NeZero N] [Module (ZMod N) R] {T : Set R}
    (hT : T.Finite) : ((AddSubgroup.closure T : AddSubgroup R) : Set R).Finite := by
  have : Module.Finite (ZMod N) ↥(Submodule.span (ZMod N) T) :=
    Module.Finite.span_of_finite (ZMod N) hT
  have : Finite ↥(Submodule.span (ZMod N) T) := Module.finite_of_finite (R := ZMod N)
  have hfin : Set.Finite ((Submodule.span (ZMod N) T : Submodule (ZMod N) R) : Set R) :=
    Set.toFinite _
  refine hfin.subset ?_
  exact (AddSubgroup.closure_le (Submodule.toAddSubgroup (Submodule.span (ZMod N) T))).2
    Submodule.subset_span

/-- A finitely generated additive subgroup of an `N`-torsion ring is finite. -/
theorem finite_addSubgroup_closure {N : ℕ} (hN : 0 < N) (htor : ∀ x : R, N • x = 0)
    {T : Set R} (hT : T.Finite) : ((AddSubgroup.closure T : AddSubgroup R) : Set R).Finite :=
  haveI : NeZero N := ⟨hN.ne'⟩
  @finite_addSubgroup_closure_aux R _ N _ (AddCommGroup.zmodModule htor) T hT

/-- The additive closure of a multiplicatively closed set is multiplicatively closed. -/
theorem mul_mem_addSubgroup_closure {T : Set R}
    (hT : ∀ x ∈ T, ∀ y ∈ T, x * y ∈ AddSubgroup.closure T) :
    ∀ x ∈ AddSubgroup.closure T, ∀ y ∈ AddSubgroup.closure T,
      x * y ∈ AddSubgroup.closure T := by
  have step1 : ∀ t ∈ T, ∀ z ∈ AddSubgroup.closure T, t * z ∈ AddSubgroup.closure T := by
    intro t ht z hz
    have hle : AddSubgroup.closure T ≤
        (AddSubgroup.closure T).comap (AddMonoidHom.mulLeft t) :=
      (AddSubgroup.closure_le _).2 (fun w hw => hT t ht w hw)
    exact hle hz
  intro x hx y hy
  have hle : AddSubgroup.closure T ≤
      (AddSubgroup.closure T).comap (AddMonoidHom.mulRight y) :=
    (AddSubgroup.closure_le _).2 (fun t ht => step1 t ht y hy)
  exact hle hx

/-- A multiplicatively closed additive generating set spans a subring. -/
def subringOfClosure (T : Set R) (h1 : (1 : R) ∈ AddSubgroup.closure T)
    (hT : ∀ x ∈ T, ∀ y ∈ T, x * y ∈ AddSubgroup.closure T) : Subring R where
  carrier := (AddSubgroup.closure T : Set R)
  one_mem' := h1
  mul_mem' := fun hx hy => mul_mem_addSubgroup_closure hT _ hx _ hy
  zero_mem' := (AddSubgroup.closure T).zero_mem
  add_mem' := fun hx hy => (AddSubgroup.closure T).add_mem hx hy
  neg_mem' := fun hx => (AddSubgroup.closure T).neg_mem hx

theorem subring_closure_subset (T s : Set R) (h1 : (1 : R) ∈ AddSubgroup.closure T)
    (hT : ∀ x ∈ T, ∀ y ∈ T, x * y ∈ AddSubgroup.closure T)
    (hs : s ⊆ (AddSubgroup.closure T : Set R)) :
    ((Subring.closure s : Subring R) : Set R) ⊆ (AddSubgroup.closure T : Set R) := by
  intro x hx
  have hle : Subring.closure s ≤ subringOfClosure T h1 hT := Subring.closure_le.2 hs
  exact hle hx

end Finiteness

/-! ### Dolan's rings `X(a)` and `X(a, b)` -/

section PowSets

/-- All powers `a ^ i`, `i : ℕ` (including `a ^ 0 = 1`). -/
def powSet (a : R) : Set R := Set.range fun i : ℕ => a ^ i

theorem pow_mem_powSet (a : R) (i : ℕ) : a ^ i ∈ powSet a := ⟨i, rfl⟩

theorem powSet_finite {a : R} {n : ℕ} (hn : 1 < n) (ha : a ^ n = a) : (powSet a).Finite := by
  refine Set.Finite.subset (Set.finite_range (fun i : Fin n => a ^ (i : ℕ))) ?_
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, hj, hij⟩ := exists_pow_eq_pow_lt hn ha i
  exact ⟨⟨j, hj⟩, hij.symm⟩

theorem powSet_mul_closed (a : R) :
    ∀ x ∈ powSet a, ∀ y ∈ powSet a, x * y ∈ AddSubgroup.closure (powSet a) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact AddSubgroup.subset_closure (by rw [← pow_add]; exact pow_mem_powSet a (i + j))

theorem one_mem_closure_powSet (a : R) : (1 : R) ∈ AddSubgroup.closure (powSet a) :=
  AddSubgroup.subset_closure ⟨0, pow_zero a⟩

/-- `X(a)`, the subring generated by `a`, sits inside the additive closure of the powers
of `a`. -/
theorem subring_closure_singleton_subset (a : R) :
    ((Subring.closure ({a} : Set R) : Subring R) : Set R) ⊆
      (AddSubgroup.closure (powSet a) : Set R) :=
  subring_closure_subset _ _ (one_mem_closure_powSet a) (powSet_mul_closed a)
    (Set.singleton_subset_iff.2 (AddSubgroup.subset_closure ⟨1, pow_one a⟩))

/-- **`X(a)` is finite** (Dolan's Lemma 3, first half). -/
theorem finite_subring_closure_singleton (h : IsPeriodicRing R) (a : R) :
    ((Subring.closure ({a} : Set R) : Subring R) : Set R).Finite := by
  obtain ⟨n, hn, ha⟩ := h a
  obtain ⟨N, hN, htor⟩ := exists_torsion h
  exact Set.Finite.subset (finite_addSubgroup_closure hN htor (powSet_finite hn ha))
    (subring_closure_singleton_subset a)

/-- Products `a ^ i * b ^ j`. -/
def powSet₂ (a b : R) : Set R := {z | ∃ i j : ℕ, z = a ^ i * b ^ j}

theorem powSet₂_finite {a b : R} {n m : ℕ} (hn : 1 < n) (ha : a ^ n = a) (hm : 1 < m)
    (hb : b ^ m = b) : (powSet₂ a b).Finite := by
  refine Set.Finite.subset (Set.Finite.image2 (· * ·) (powSet_finite hn ha)
    (powSet_finite hm hb)) ?_
  rintro _ ⟨i, j, rfl⟩
  exact ⟨a ^ i, pow_mem_powSet a i, b ^ j, pow_mem_powSet b j, rfl⟩

theorem one_mem_closure_powSet₂ (a b : R) : (1 : R) ∈ AddSubgroup.closure (powSet₂ a b) :=
  AddSubgroup.subset_closure ⟨0, 0, by simp⟩

section Relation

variable {a b : R}

/-- If `b * a = t * b` with `t` a `ℤ`-combination of powers of `a`, then `b` moves past every
power of `a`. -/
theorem exists_comm_pow (hrel : ∃ t ∈ AddSubgroup.closure (powSet a), b * a = t * b) (k : ℕ) :
    ∃ t ∈ AddSubgroup.closure (powSet a), b * a ^ k = t * b := by
  induction k with
  | zero => exact ⟨1, one_mem_closure_powSet a, by simp⟩
  | succ k ih =>
      obtain ⟨t, ht, hk⟩ := ih
      obtain ⟨s, hs, h1⟩ := hrel
      refine ⟨t * s, mul_mem_addSubgroup_closure (powSet_mul_closed a) _ ht _ hs, ?_⟩
      rw [pow_succ, ← mul_assoc, hk, mul_assoc, h1, ← mul_assoc]

theorem exists_comm_mem (hrel : ∃ t ∈ AddSubgroup.closure (powSet a), b * a = t * b) :
    ∀ y ∈ AddSubgroup.closure (powSet a),
      ∃ t ∈ AddSubgroup.closure (powSet a), b * y = t * b := by
  intro y hy
  induction hy using AddSubgroup.closure_induction with
  | mem z hz =>
      obtain ⟨k, rfl⟩ := hz
      exact exists_comm_pow hrel k
  | zero => exact ⟨0, (AddSubgroup.closure (powSet a)).zero_mem, by simp⟩
  | add z w _ _ ihz ihw =>
      obtain ⟨t, ht, hz⟩ := ihz
      obtain ⟨s, hs, hw⟩ := ihw
      exact ⟨t + s, (AddSubgroup.closure (powSet a)).add_mem ht hs, by
        rw [mul_add, hz, hw, add_mul]⟩
  | neg z _ ihz =>
      obtain ⟨t, ht, hz⟩ := ihz
      exact ⟨-t, (AddSubgroup.closure (powSet a)).neg_mem ht, by
        rw [mul_neg, hz, neg_mul]⟩

theorem exists_comm_powb (hrel : ∃ t ∈ AddSubgroup.closure (powSet a), b * a = t * b) (j : ℕ) :
    ∀ y ∈ AddSubgroup.closure (powSet a),
      ∃ t ∈ AddSubgroup.closure (powSet a), b ^ j * y = t * b ^ j := by
  induction j with
  | zero => intro y hy; exact ⟨y, hy, by simp⟩
  | succ j ih =>
      intro y hy
      obtain ⟨s, hs, h1⟩ := exists_comm_mem hrel y hy
      obtain ⟨t, ht, h2⟩ := ih s hs
      refine ⟨t, ht, ?_⟩
      rw [pow_succ, mul_assoc, h1, ← mul_assoc, h2, mul_assoc, ← pow_succ]

theorem mem_closure_powSet₂ (m : ℕ) :
    ∀ w ∈ AddSubgroup.closure (powSet a), w * b ^ m ∈ AddSubgroup.closure (powSet₂ a b) := by
  intro w hw
  induction hw using AddSubgroup.closure_induction with
  | mem z hz =>
      obtain ⟨k, rfl⟩ := hz
      exact AddSubgroup.subset_closure ⟨k, m, rfl⟩
  | zero => simp
  | add z w _ _ ihz ihw => rw [add_mul]; exact (AddSubgroup.closure _).add_mem ihz ihw
  | neg z _ ihz => rw [neg_mul]; exact (AddSubgroup.closure _).neg_mem ihz

theorem powSet₂_mul_closed (hrel : ∃ t ∈ AddSubgroup.closure (powSet a), b * a = t * b) :
    ∀ x ∈ powSet₂ a b, ∀ y ∈ powSet₂ a b, x * y ∈ AddSubgroup.closure (powSet₂ a b) := by
  rintro _ ⟨i, j, rfl⟩ _ ⟨k, l, rfl⟩
  obtain ⟨t, ht, h1⟩ := exists_comm_powb hrel j (a ^ k)
    (AddSubgroup.subset_closure (pow_mem_powSet a k))
  have hmul : a ^ i * b ^ j * (a ^ k * b ^ l) = (a ^ i * t) * b ^ (j + l) := by
    rw [pow_add]
    calc a ^ i * b ^ j * (a ^ k * b ^ l) = a ^ i * (b ^ j * a ^ k) * b ^ l := by
          simp only [mul_assoc]
      _ = a ^ i * (t * b ^ j) * b ^ l := by rw [h1]
      _ = a ^ i * t * (b ^ j * b ^ l) := by simp only [mul_assoc]
  rw [hmul]
  exact mem_closure_powSet₂ _ _ (mul_mem_addSubgroup_closure (powSet_mul_closed a) _
    (AddSubgroup.subset_closure (pow_mem_powSet a i)) _ ht)

theorem subring_closure_pair_subset (hrel : ∃ t ∈ AddSubgroup.closure (powSet a), b * a = t * b) :
    ((Subring.closure ({a, b} : Set R) : Subring R) : Set R) ⊆
      (AddSubgroup.closure (powSet₂ a b) : Set R) := by
  refine subring_closure_subset _ _ (one_mem_closure_powSet₂ a b) (powSet₂_mul_closed hrel) ?_
  refine Set.pair_subset ?_ ?_
  · exact AddSubgroup.subset_closure ⟨1, 0, by simp⟩
  · exact AddSubgroup.subset_closure ⟨0, 1, by simp⟩

/-- **`X(a, b)` is finite** (Dolan's Lemma 4, first half): available as soon as `b * a = t * b`
for some `t ∈ X(a)`, which is what normalizes words in `a` and `b` to the form `a ^ i * b ^ j`. -/
theorem finite_subring_closure_pair (h : IsPeriodicRing R)
    (hrel : ∃ t ∈ AddSubgroup.closure (powSet a), b * a = t * b) :
    ((Subring.closure ({a, b} : Set R) : Subring R) : Set R).Finite := by
  obtain ⟨n, hn, ha⟩ := h a
  obtain ⟨m, hm, hb⟩ := h b
  obtain ⟨N, hN, htor⟩ := exists_torsion h
  exact Set.Finite.subset
    (finite_addSubgroup_closure hN htor (powSet₂_finite hn ha hm hb))
    (subring_closure_pair_subset hrel)

end Relation
end PowSets

/-! ### Dolan's Lemma 1 -/

section Lemma1

variable {K : Type u} [Field K]

/-- Left multiplication by `f c`, as a ring hom into the additive endomorphisms of `R`. -/
private def Lmul (f : K →+* R) : K →+* AddMonoid.End R where
  toFun c := AddMonoidHom.mulLeft (f c)
  map_one' := AddMonoidHom.ext fun x => by simp; rfl
  map_mul' c d := AddMonoidHom.ext fun x => by
    change f (c * d) * x = f c * (f d * x)
    rw [map_mul, mul_assoc]
  map_zero' := AddMonoidHom.ext fun x => by simp; rfl
  map_add' c d := AddMonoidHom.ext fun x => by
    change f (c + d) * x = f c * x + f d * x
    rw [map_add, add_mul]

/-- Right multiplication by `f c`; a ring hom because `K` is commutative. -/
private def Rmul (f : K →+* R) : K →+* AddMonoid.End R where
  toFun c := AddMonoidHom.mulRight (f c)
  map_one' := AddMonoidHom.ext fun x => by simp; rfl
  map_mul' c d := AddMonoidHom.ext fun x => by
    change x * f (c * d) = (x * f d) * f c
    rw [mul_comm c d, map_mul, mul_assoc]
  map_zero' := AddMonoidHom.ext fun x => by simp; rfl
  map_add' c d := AddMonoidHom.ext fun x => by
    change x * f (c + d) = x * f c + x * f d
    rw [map_add, mul_add]

@[simp] private lemma Lmul_apply (f : K →+* R) (c : K) (x : R) : Lmul f c x = f c * x := rfl
@[simp] private lemma Rmul_apply (f : K →+* R) (c : K) (x : R) : Rmul f c x = x * f c := rfl

/-- `X ^ q - X = ∏_{s ∈ K} (X - s)` over a finite field of order `q`. -/
theorem prod_X_sub_C_univ [Fintype K] : ∏ s : K, (X - C s) = X ^ (Fintype.card K) - X := by
  have hmonic : (X ^ (Fintype.card K) - X : K[X]).Monic := by
    apply monic_X_pow_sub
    simpa using Fintype.one_lt_card (α := K)
  have hroots := FiniteField.roots_X_pow_card_sub_X K
  have hdeg : (X ^ (Fintype.card K) - X : K[X]).natDegree = Fintype.card K :=
    Polynomial.natDegree_X_pow_sub_X Fintype.one_lt_card
  have hmul := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic (by rw [hroots, hdeg]; simp)
  rw [hroots] at hmul
  rw [← hmul]
  rfl

/-- **Dolan's Lemma 1.** If a finite field `K` maps into `R` and the image of `a : K` is not
central, then `b * a - a * b = s * b ≠ 0` for some `b : R` and `s : K`.

The operators `T(x) = x·a - a·x` and left multiplications by elements of `K` commute, `T ^ q = T`
(a Frobenius computation, since `p • K = 0` and `a ^ q = a`), and evaluating
`∏_{s ∈ K} (X - s) = X ^ q - X` at `T` gives `∏_{s ∈ K} (T - s) = 0`. If the conclusion failed,
`(T - s)(c) = 0` would always force `T(c) = 0`, and one could replace the factors by `T` one at a
time, getting `T ^ q = 0`, hence `T = 0`, i.e. `a` central. -/
theorem lemma1 [Finite K] (f : K →+* R) (a : K) (hnc : ∃ y : R, y * f a ≠ f a * y) :
    ∃ (b : R) (s : K), b * f a - f a * b = f s * b ∧ f s * b ≠ 0 := by
  classical
  have : Fintype K := Fintype.ofFinite K
  by_contra hcon
  push Not at hcon
  set T : AddMonoid.End R := Rmul f a - Lmul f a with hT
  have hTapp : ∀ x : R, T x = x * f a - f a * x := fun x => rfl
  have hcomm : ∀ s : K, Commute (Lmul f s) T := by
    intro s
    refine AddMonoidHom.ext fun x => ?_
    change f s * (x * f a - f a * x) = (f s * x) * f a - f a * (f s * x)
    have hsa : f s * f a = f a * f s := by rw [← map_mul, ← map_mul, mul_comm]
    calc f s * (x * f a - f a * x) = f s * x * f a - (f s * f a) * x := by noncomm_ring
      _ = f s * x * f a - (f a * f s) * x := by rw [hsa]
      _ = f s * x * f a - f a * (f s * x) := by noncomm_ring
  obtain ⟨p, hp⟩ := CharP.exists K
  have hpp : p.Prime := CharP.char_is_prime K p
  obtain ⟨m, -, hcard⟩ := FiniteField.card K p
  have hpsmul : ∀ (g : K →+* AddMonoid.End R) (c : K), (p : AddMonoid.End R) * g c = 0 := by
    intro g c
    rw [← nsmul_eq_mul, ← map_nsmul]
    have hc : (p : ℕ) • c = 0 := by rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    rw [hc, map_zero]
  have h1 : Rmul f a + Lmul f (-a) = T := by rw [hT, map_neg]; abel
  have hco : Commute (Rmul f a) (Lmul f (-a)) := by
    refine AddMonoidHom.ext fun x => ?_
    change (f (-a) * x) * f a = f (-a) * (x * f a)
    rw [mul_assoc]
  have hTq : T ^ (Fintype.card K) = T := by
    obtain ⟨r, hr⟩ := hco.exists_add_pow_prime_pow_eq hpp m
    rw [h1] at hr
    calc T ^ (Fintype.card K) = T ^ (p ^ (m : ℕ)) := by rw [hcard]
      _ = Rmul f a ^ (p ^ (m : ℕ)) + Lmul f (-a) ^ (p ^ (m : ℕ))
            + (p : AddMonoid.End R) * Rmul f a * Lmul f (-a) * r := hr
      _ = Rmul f (a ^ (p ^ (m : ℕ))) + Lmul f ((-a) ^ (p ^ (m : ℕ))) := by
            rw [map_pow, map_pow, hpsmul (Rmul f) a]; simp
      _ = Rmul f a + Lmul f (-a) := by
            rw [← hcard, FiniteField.pow_card, FiniteField.pow_card]
      _ = T := h1
  set l : List K := Finset.univ.toList with hl
  have hlen : l.length = Fintype.card K := by
    rw [hl, Finset.length_toList, Finset.card_univ]
  have hprodpoly : (l.map (fun s => X - C s)).prod = X ^ (Fintype.card K) - X := by
    rw [hl, Finset.prod_map_toList]
    exact prod_X_sub_C_univ
  let Φ : K[X] →+* AddMonoid.End R := Polynomial.eval₂RingHom' (Lmul f) T (fun c => hcomm c)
  have hprod : (l.map (fun s => T - Lmul f s)).prod = 0 := by
    have hmap : Φ ((l.map (fun s => X - C s)).prod) = (l.map (fun s => T - Lmul f s)).prod := by
      rw [map_list_prod, List.map_map]
      congr 1
      refine List.map_congr_left fun s _ => ?_
      simp only [Function.comp_apply]
      change eval₂ (Lmul f) T (X - C s) = T - Lmul f s
      rw [eval₂_sub, eval₂_X, eval₂_C]
    rw [← hmap, hprodpoly]
    change eval₂ (Lmul f) T (X ^ (Fintype.card K) - X) = 0
    rw [eval₂_sub, eval₂_X_pow, eval₂_X, hTq, sub_self]
  have key : ∀ (t : List K) (k : ℕ), (t.map (fun s => T - Lmul f s)).prod * T ^ k = 0 →
      T ^ (t.length + k) = 0 := by
    intro t
    induction t with
    | nil => intro k h; simpa using h
    | cons s t ih =>
        intro k h
        rw [List.map_cons, List.prod_cons, mul_assoc] at h
        have hg : T * ((t.map (fun s => T - Lmul f s)).prod * T ^ k) = 0 := by
          refine AddMonoidHom.ext fun x => ?_
          set y := ((t.map (fun s => T - Lmul f s)).prod * T ^ k) x with hy
          have h0 : (y * f a - f a * y) - f s * y = 0 :=
            congrArg (fun F : AddMonoid.End R => F x) h
          have h0' : y * f a - f a * y = f s * y := sub_eq_zero.mp h0
          have h2 := hcon y s h0'
          change y * f a - f a * y = (0 : R)
          rw [h0', h2]
        have hcT : Commute T ((t.map (fun s => T - Lmul f s)).prod) := by
          refine Commute.list_prod_right _ _ fun z hz => ?_
          obtain ⟨s, -, rfl⟩ := List.mem_map.mp hz
          exact (Commute.refl T).sub_right (hcomm s).symm
        have hstep : (t.map (fun s => T - Lmul f s)).prod * T ^ (k + 1) = 0 := by
          rw [pow_succ']
          calc (t.map (fun s => T - Lmul f s)).prod * (T * T ^ k)
              = T * ((t.map (fun s => T - Lmul f s)).prod * T ^ k) := by
                rw [← mul_assoc, ← hcT.eq, mul_assoc]
            _ = 0 := hg
        have hfin := ih (k + 1) hstep
        rw [List.length_cons, show t.length + 1 + k = t.length + (k + 1) by omega]
        exact hfin
  have hzero : T ^ (Fintype.card K) = 0 := by
    have := key l 0 (by simpa using hprod)
    rwa [hlen, Nat.add_zero] at this
  have hT0 : T = 0 := by rw [← hTq, hzero]
  obtain ⟨y, hy⟩ := hnc
  apply hy
  have h3 : y * f a - f a * y = (0 : R) := congrArg (fun F : AddMonoid.End R => F y) hT0
  exact sub_eq_zero.mp h3

end Lemma1

/-! ### Counting non-units -/

section Units

/-- `x` is invertible inside the subring `S`. -/
def IsUnitIn (S : Subring R) (x : R) : Prop := ∃ y ∈ S, x * y = 1 ∧ y * x = 1

/-- The non-units of a subring; Dolan's descent decreases their number. -/
def NonUnits (S : Subring R) : Set R := {x ∈ (S : Set R) | ¬ IsUnitIn S x}

theorem zero_mem_nonUnits (S : Subring R) (h1 : (1 : R) ≠ 0) : (0 : R) ∈ NonUnits S := by
  refine ⟨S.zero_mem, ?_⟩
  rintro ⟨y, -, hy, -⟩
  exact h1 (by rw [← hy, zero_mul])

/-- A finite subring whose only non-unit is `0` is a finite division ring, hence — by Wedderburn's
little theorem — commutative. -/
theorem comm_of_nonUnits_eq_zero (S : Subring R) (hfin : (S : Set R).Finite) (h1 : (1 : R) ≠ 0)
    (h : ∀ x ∈ NonUnits S, x = 0) : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x := by
  have : Finite ↥S := hfin.to_subtype
  have : Nontrivial ↥S := ⟨⟨1, 0, fun hc => h1 (congrArg Subtype.val hc)⟩⟩
  have hunit : ∀ z : ↥S, z ≠ 0 → IsUnit z := by
    intro z hz
    have hz' : IsUnitIn S (z : R) := by
      by_contra hc
      exact hz (Subtype.ext (h _ ⟨z.property, hc⟩))
    obtain ⟨y, hy, e1, e2⟩ := hz'
    exact isUnit_iff_exists.2 ⟨⟨y, hy⟩, Subtype.ext e1, Subtype.ext e2⟩
  have hnzd : NoZeroDivisors ↥S := by
    constructor
    intro x y hxy
    by_contra hc
    push Not at hc
    obtain ⟨u, hu⟩ := hunit x hc.1
    apply hc.2
    have h2 : (u⁻¹ : (↥S)ˣ) * (x * y) = 0 := by rw [hxy, mul_zero]
    rwa [← mul_assoc, ← hu, Units.inv_mul, one_mul] at h2
  have hdom : IsDomain ↥S := { }
  intro x hx y hy
  exact congrArg Subtype.val ((Finite.isDomain_to_isField ↥S).mul_comm ⟨x, hx⟩ ⟨y, hy⟩)

/-- In the terminal case of Dolan's descent the subring is a **finite field**. -/
theorem exists_finite_field (S : Subring R) (hfin : (S : Set R).Finite) (h1 : (1 : R) ≠ 0)
    (h : ∀ x ∈ NonUnits S, x = 0) :
    ∃ (K : Type u) (_ : Field K) (_ : Fintype K) (f : K →+* R),
      (∀ k : K, f k ∈ S) ∧ ∀ x ∈ S, ∃ k : K, f k = x := by
  have hcomm := comm_of_nonUnits_eq_zero S hfin h1 h
  have : Finite ↥S := hfin.to_subtype
  have : Nontrivial ↥S := ⟨⟨1, 0, fun hc => h1 (congrArg Subtype.val hc)⟩⟩
  have hunit : ∀ z : ↥S, IsUnit z ∨ z = 0 := by
    intro z
    by_cases hz : z = 0
    · exact Or.inr hz
    · refine Or.inl ?_
      have hz' : IsUnitIn S (z : R) := by
        by_contra hc
        exact hz (Subtype.ext (h _ ⟨z.property, hc⟩))
      obtain ⟨y, hy, e1, e2⟩ := hz'
      exact isUnit_iff_exists.2 ⟨⟨y, hy⟩, Subtype.ext e1, Subtype.ext e2⟩
  let : CommRing ↥S :=
    { (inferInstance : Ring ↥S) with
      mul_comm := fun x y => Subtype.ext (hcomm x x.property y y.property) }
  let : Field ↥S := Field.ofIsUnitOrEqZero hunit
  exact ⟨↥S, inferInstance, Fintype.ofFinite _, S.subtype, fun k => k.property,
    fun x hx => ⟨⟨x, hx⟩, rfl⟩⟩

/-- The counting step: a map that kills a nonzero non-unit `x`, or makes it a unit,
strictly decreases the number of non-units. -/
theorem ncard_nonUnits_lt {R' : Type u} [Ring R'] (π : R →+* R')
    (hnt : (1 : R') ≠ 0) (s : Set R) (hfin : ((Subring.closure s : Subring R) : Set R).Finite)
    {x : R} (hx : x ∈ NonUnits (Subring.closure s)) (hx0 : x ≠ 0)
    (hcase : π x = 0 ∨ IsUnitIn (Subring.closure (π '' s)) (π x)) :
    (NonUnits (Subring.closure (π '' s))).ncard < (NonUnits (Subring.closure s)).ncard := by
  have h1 : (1 : R) ≠ 0 := fun hc => hnt (by rw [← map_one π, hc, map_zero])
  have hmapS : ((Subring.closure (π '' s) : Subring R') : Set R') =
      π '' ((Subring.closure s : Subring R) : Set R) := by
    rw [← RingHom.map_closure]; rfl
  have hfinNU : (NonUnits (Subring.closure s)).Finite := hfin.subset fun y hy => hy.1
  have hunit : ∀ y ∈ (Subring.closure s : Subring R), IsUnitIn (Subring.closure s) y →
      IsUnitIn (Subring.closure (π '' s)) (π y) := by
    rintro y - ⟨z, hz, e1, e2⟩
    refine ⟨π z, ?_, ?_, ?_⟩
    · change π z ∈ ((Subring.closure (π '' s) : Subring R') : Set R')
      rw [hmapS]; exact ⟨z, hz, rfl⟩
    · rw [← map_mul, e1, map_one]
    · rw [← map_mul, e2, map_one]
  have hsub : NonUnits (Subring.closure (π '' s)) ⊆
      π '' (NonUnits (Subring.closure s) \ {x}) := by
    rintro y' ⟨hy'S, hy'nu⟩
    rw [show ((Subring.closure (π '' s) : Subring R') : Set R') = _ from hmapS] at hy'S
    obtain ⟨y, hyS, rfl⟩ := hy'S
    by_cases hyx : y = x
    · subst hyx
      have h0 : π y = 0 := hcase.resolve_right hy'nu
      exact ⟨0, ⟨zero_mem_nonUnits _ h1, fun hc => hx0 hc.symm⟩, by rw [map_zero, h0]⟩
    · exact ⟨y, ⟨⟨hyS, fun hu => hy'nu (hunit y hyS hu)⟩, hyx⟩, rfl⟩
  calc (NonUnits (Subring.closure (π '' s))).ncard
      ≤ (π '' (NonUnits (Subring.closure s) \ {x})).ncard :=
        Set.ncard_le_ncard hsub (Set.Finite.image _ hfinNU.sdiff)
    _ ≤ (NonUnits (Subring.closure s) \ {x}).ncard := Set.ncard_image_le hfinNU.sdiff
    _ < (NonUnits (Subring.closure s)).ncard :=
        Set.ncard_sdiff_singleton_lt_of_mem hx hfinNU

end Units

/-! ### The descent -/

section Quot

/-- The annihilator of a central element, as a two-sided ideal. Quotienting by it replaces
Dolan's corner ring `eR` by an honestly unital ring. -/
def annIdeal (e : R) (he : ∀ z : R, e * z = z * e) : Ideal R where
  carrier := {z | e * z = 0}
  zero_mem' := mul_zero e
  add_mem' := by
    intro x y hx hy
    change e * (x + y) = 0
    rw [mul_add, show e * x = 0 from hx, show e * y = 0 from hy, add_zero]
  smul_mem' := by
    intro c z hz
    change e * (c * z) = 0
    rw [← mul_assoc, he c, mul_assoc, show e * z = 0 from hz, mul_zero]

theorem mem_annIdeal {e : R} {he : ∀ z : R, e * z = z * e} {z : R} :
    z ∈ annIdeal e he ↔ e * z = 0 := Iff.rfl

instance annIdeal_isTwoSided (e : R) (he : ∀ z : R, e * z = z * e) :
    (annIdeal e he).IsTwoSided :=
  ⟨by
    intro x y hx
    change e * (x * y) = 0
    rw [← mul_assoc, show e * x = 0 from hx, zero_mul]⟩

end Quot

section Descent

/-- **One descent step** of Dolan's Lemmas 3 and 4: a central idempotent `e` that keeps the
commutator `b * a - a * b` alive while either killing the chosen non-unit `x` or turning it into
a unit. -/
theorem descent_step (h : IsPeriodicRing R) (S : Subring R) {a b x : R}
    (hab : a * b ≠ b * a) (hxS : x ∈ S) (_hx0 : x ≠ 0) :
    ∃ e : R, (∀ z : R, e * z = z * e) ∧ e * e = e ∧ e * (b * a - a * b) ≠ 0 ∧
      (e * x = 0 ∨ ∃ y ∈ S, x * y = e ∧ y * x = e) := by
  set c : R := b * a - a * b with hc
  have hc0 : c ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  obtain ⟨e₁, i, hi, he₁pow, he₁idem, he₁c, he₁a⟩ := exists_hat h c
  by_cases hcase : e₁ * x = 0
  · exact ⟨e₁, he₁c, he₁idem, by rw [he₁a]; exact hc0, Or.inl hcase⟩
  · obtain ⟨e₂, j, hj, he₂pow, he₂idem, he₂c, he₂x⟩ := exists_hat h x
    refine ⟨e₂, he₂c, he₂idem, ?_, Or.inr ⟨x ^ (j - 1), ?_, ?_, ?_⟩⟩
    · intro hzero
      apply hcase
      have he₂e₁ : e₂ * e₁ = 0 := by
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        rw [he₁pow, pow_succ', ← mul_assoc, hzero, zero_mul]
      calc e₁ * x = e₁ * (e₂ * x) := by rw [he₂x]
        _ = (e₂ * e₁) * x := by rw [← mul_assoc, he₂c e₁]
        _ = 0 := by rw [he₂e₁, zero_mul]
    · exact pow_mem hxS _
    · rw [← pow_succ', show j - 1 + 1 = j by omega, he₂pow]
    · rw [← pow_succ, show j - 1 + 1 = j by omega, he₂pow]

/-- The image of the additive closure of the powers of `a`. -/
theorem map_mem_closure_powSet {R' : Type u} [Ring R'] (π : R →+* R') {a : R} :
    ∀ t ∈ AddSubgroup.closure (powSet a), π t ∈ AddSubgroup.closure (powSet (π a)) := by
  intro t ht
  have hle : AddSubgroup.closure (powSet a) ≤
      (AddSubgroup.closure (powSet (π a))).comap (π : R →+* R').toAddMonoidHom := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨i, rfl⟩
    exact AddSubgroup.subset_closure ⟨i, by simp⟩
  exact hle ht

/-- **Dolan's Lemma 4**, as a contradiction: if `a` and `b` do not commute but `b * a = t * b`
for some `t ∈ X(a)`, the descent on `X(a, b)` ends at a finite division ring, which Wedderburn's
theorem makes commutative. -/
private theorem lemma4_absurd : ∀ (k : ℕ) {R : Type u} [Ring R], IsPeriodicRing R →
    ∀ a b : R, (∃ t ∈ AddSubgroup.closure (powSet a), b * a = t * b) → a * b ≠ b * a →
      (NonUnits (Subring.closure ({a, b} : Set R))).ncard = k → False := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro R _ h a b hrel hab hcard
    have hfin := finite_subring_closure_pair h hrel
    have h1 : (1 : R) ≠ 0 := by
      intro hone
      refine hab ?_
      have hz : ∀ z : R, z = 0 := fun z => by rw [← one_mul z, hone, zero_mul]
      rw [hz (a * b), hz (b * a)]
    have haS : a ∈ Subring.closure ({a, b} : Set R) := Subring.subset_closure (by simp)
    have hbS : b ∈ Subring.closure ({a, b} : Set R) := Subring.subset_closure (by simp)
    by_cases hall : ∀ x ∈ NonUnits (Subring.closure ({a, b} : Set R)), x = 0
    · exact hab (comm_of_nonUnits_eq_zero _ hfin h1 hall a haS b hbS)
    · push Not at hall
      obtain ⟨x, hxNU, hx0⟩ := hall
      obtain ⟨e, hecomm, hidem, hec, hcase⟩ :=
        descent_step h (Subring.closure ({a, b} : Set R)) hab hxNU.1 hx0
      have he0 : e ≠ 0 := fun h0 => hec (by rw [h0, zero_mul])
      set I := annIdeal e hecomm with hI
      set π := Ideal.Quotient.mk I with hπ
      have hker : ∀ z : R, π z = 0 ↔ e * z = 0 := fun z => Ideal.Quotient.eq_zero_iff_mem
      have hπe : π e = 1 := by
        have hsub : e - 1 ∈ I := by
          change e * (e - 1) = 0
          rw [mul_sub, mul_one, hidem, sub_self]
        exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) e 1).2 hsub
      have hnt : (1 : R ⧸ I) ≠ 0 := by
        rw [← map_one π, Ne, hker, mul_one]
        exact he0
      have hper : IsPeriodicRing (R ⧸ I) := h.of_surjective Ideal.Quotient.mk_surjective
      have hab' : π a * π b ≠ π b * π a := by
        intro hcomm'
        refine hec ?_
        have hz : π (b * a - a * b) = 0 := by
          rw [map_sub, map_mul, map_mul, hcomm', sub_self]
        exact (hker _).1 hz
      have hrel' : ∃ t ∈ AddSubgroup.closure (powSet (π a)), π b * π a = t * π b := by
        obtain ⟨t, ht, hbt⟩ := hrel
        exact ⟨π t, map_mem_closure_powSet π t ht, by rw [← map_mul, ← map_mul, hbt]⟩
      have hcase' : π x = 0 ∨ IsUnitIn (Subring.closure (π '' ({a, b} : Set R))) (π x) := by
        rcases hcase with hcx | ⟨y, hy, e1, e2⟩
        · exact Or.inl ((hker _).2 hcx)
        · refine Or.inr ⟨π y, Subring.mem_closure_image_of π hy, ?_, ?_⟩
          · rw [← map_mul, e1, hπe]
          · rw [← map_mul, e2, hπe]
      have hlt := ncard_nonUnits_lt π hnt ({a, b} : Set R) hfin
        hxNU hx0 hcase'
      rw [Set.image_pair, hcard] at hlt
      exact ih _ hlt hper (π a) (π b) hrel' hab' rfl

/-- **Dolan's Lemma 3** (plus Lemma 1), as a contradiction: no element of a periodic ring can
fail to be central. The descent on `X(a)` ends at a finite field, Lemma 1 then produces `b` with
`b * a - a * b = s * b ≠ 0`, i.e. `b * a = (a + s) * b` with `a + s ∈ X(a)`, and Lemma 4
finishes. -/
private theorem lemma3_absurd : ∀ (k : ℕ) {R : Type u} [Ring R], IsPeriodicRing R →
    ∀ a : R, (∃ y : R, a * y ≠ y * a) →
      (NonUnits (Subring.closure ({a} : Set R))).ncard = k → False := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro R _ h a hnc hcard
    obtain ⟨b, hab⟩ := hnc
    have hfin := finite_subring_closure_singleton h a
    have h1 : (1 : R) ≠ 0 := by
      intro hone
      refine hab ?_
      have hz : ∀ z : R, z = 0 := fun z => by rw [← one_mul z, hone, zero_mul]
      rw [hz (a * b), hz (b * a)]
    have haS : a ∈ Subring.closure ({a} : Set R) := Subring.subset_closure rfl
    by_cases hall : ∀ x ∈ NonUnits (Subring.closure ({a} : Set R)), x = 0
    · obtain ⟨K, iField, iFintype, f, hfmem, hfsurj⟩ := exists_finite_field _ hfin h1 hall
      let := iField
      let := iFintype
      obtain ⟨a₀, ha₀⟩ := hfsurj a haS
      obtain ⟨b', s, hbs, hbs0⟩ := lemma1 f a₀ ⟨b, by rw [ha₀]; exact fun hcon => hab hcon.symm⟩
      rw [ha₀] at hbs
      have hsmem : f s ∈ AddSubgroup.closure (powSet a) :=
        subring_closure_singleton_subset a (hfmem s)
      have hamem : a ∈ AddSubgroup.closure (powSet a) :=
        AddSubgroup.subset_closure ⟨1, pow_one a⟩
      refine lemma4_absurd _ h a b' ⟨a + f s, (AddSubgroup.closure _).add_mem hamem hsmem, ?_⟩
        ?_ rfl
      · rw [add_mul, ← hbs]; abel
      · intro hcomm'
        exact hbs0 (by rw [← hbs, hcomm', sub_self])
    · push Not at hall
      obtain ⟨x, hxNU, hx0⟩ := hall
      obtain ⟨e, hecomm, hidem, hec, hcase⟩ :=
        descent_step h (Subring.closure ({a} : Set R)) hab hxNU.1 hx0
      have he0 : e ≠ 0 := fun h0 => hec (by rw [h0, zero_mul])
      set I := annIdeal e hecomm with hI
      set π := Ideal.Quotient.mk I with hπ
      have hker : ∀ z : R, π z = 0 ↔ e * z = 0 := fun z => Ideal.Quotient.eq_zero_iff_mem
      have hπe : π e = 1 := by
        have hsub : e - 1 ∈ I := by
          change e * (e - 1) = 0
          rw [mul_sub, mul_one, hidem, sub_self]
        exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) e 1).2 hsub
      have hnt : (1 : R ⧸ I) ≠ 0 := by
        rw [← map_one π, Ne, hker, mul_one]
        exact he0
      have hper : IsPeriodicRing (R ⧸ I) := h.of_surjective Ideal.Quotient.mk_surjective
      have hab' : π a * π b ≠ π b * π a := by
        intro hcomm'
        refine hec ?_
        have hz : π (b * a - a * b) = 0 := by
          rw [map_sub, map_mul, map_mul, hcomm', sub_self]
        exact (hker _).1 hz
      have hcase' : π x = 0 ∨ IsUnitIn (Subring.closure (π '' ({a} : Set R))) (π x) := by
        rcases hcase with hcx | ⟨y, hy, e1, e2⟩
        · exact Or.inl ((hker _).2 hcx)
        · refine Or.inr ⟨π y, Subring.mem_closure_image_of π hy, ?_, ?_⟩
          · rw [← map_mul, e1, hπe]
          · rw [← map_mul, e2, hπe]
      have hlt := ncard_nonUnits_lt π hnt ({a} : Set R) hfin
        hxNU hx0 hcase'
      rw [Set.image_singleton, hcard] at hlt
      exact ih _ hlt hper (π a) ⟨π b, fun hcon => hab' hcon⟩ rfl

end Descent
end Periodic

/-- **Jacobson's commutativity theorem.** A periodic ring — one where every `x` satisfies
`x ^ n(x) = x` for some `n(x) > 1`, the exponent depending on `x` — is commutative.

Formalized following S. W. Dolan, *A proof of Jacobson's theorem*, Canad. Math. Bull. **19**
(1976), 59–61. -/
theorem mul_comm_of_isPeriodicRing (h : IsPeriodicRing R) (x y : R) : x * y = y * x := by
  by_contra hc
  exact Periodic.lemma3_absurd _ h x ⟨y, hc⟩ rfl

end DartLean
