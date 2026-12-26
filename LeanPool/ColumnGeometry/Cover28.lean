/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ColumnGeometry.Slices28

/-!
# Covering the weight-28 support by two translates

Outside the slice of weight sixteen, a simultaneous period precludes three
slices of weight four. The other twelve points occupy a single slice.
-/

@[expose] public section

namespace LeanPool.ColumnGeometry.Low.Cubic28
open Finset

noncomputable section

variable {G : Type} [AddCommGroup G]

variable (e : ∀ x : G, x + x = 0)

include e

open scoped Classical in
theorem chooseOne (H : Finset G) (hc : closed H) (size : H.card = 32)
    (f : G → Bool) (q : cube f) (a b c : G)
    (sumw : wt H (tr f a) + wt H (tr f b) + wt H (tr f c) = 12)
    (not4 : ¬(wt H (tr f a) = 4 ∧ wt H (tr f b) = 4 ∧ wt H (tr f c) = 4)) :
    ∃ r ∈ ({a, b, c} : Finset G), ∀ s ∈ ({a, b, c} : Finset G), wt H (tr f s) ≠ 0 → s = r := by
  have l x := minCube32 e H hc size _ (shiftCube f q x)
  have la := l a
  have lb := l b
  have lc := l c
  have m := whenEmpty e H hc size f q
  have ab := m a b
  have ac := m a c
  have ba := m b a
  have bc := m b c
  have ca := m c a
  have cb := m c b
  have alt : (wt H (tr f b) = 0 ∧ wt H (tr f c) = 0) ∨
      (wt H (tr f a) = 0 ∧ wt H (tr f c) = 0) ∨
      (wt H (tr f a) = 0 ∧ wt H (tr f b) = 0) := by omega
  rcases alt with ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩
  · refine ⟨a, by simp, ?_⟩
    intro s hs ne
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> first | rfl | contradiction
  · refine ⟨b, by simp, ?_⟩
    intro s hs ne
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> first | rfl | contradiction
  · refine ⟨c, by simp, ?_⟩
    intro s hs ne
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> first | rfl | contradiction

variable [Fintype G]

open scoped Classical in
theorem minD (size : Fintype.card G = 128) (f : G → Bool) (q : cube f)
    (ap : ∀ u ∈ Per univ f, u = 0) (v : G) (nv : v ≠ 0) :
    32 ≤ wt univ (D f v) := by
  have d := mt (per univ f v (mem_univ _)).mpr (mt (ap v) nv)
  have z := positive univ (D f v)
  have sz : ((univ : Finset G).card : ℤ) = 128 := by simp [size]
  by_contra! h
  have t := (low28 e univ full _ (q v) (by omega) (by omega) (by omega)).1
  omega

open scoped Classical in
/-- A cubic without a nonzero period cannot have three occupied
low-weight slices. Two derivatives would then be complementary on
the exceptional slice and zero elsewhere. -/
theorem notAllFour (size : Fintype.card G = 128) (f : G → Bool) (q : cube f)
    (ap : ∀ u ∈ Per univ f, u = 0)
    (H : Finset G) (hc : closed H) (sz : H.card = 32) (u t a b c : G)
    (pu : ∀ r ∈ ({a, b, c} : Finset G), ∀ x ∈ H, tr f r (x + u) = tr f r x)
    (on : ∀ x ∈ H, D f u (t + x) = true)
    (parts : ∀ p : G → ℤ, ∑ y : G, p y = (∑ x ∈ H, p (t + x)) + (∑ x ∈ H, p (a + x)) +
        (∑ x ∈ H, p (b + x)) + (∑ x ∈ H, p (c + x))) :
    ¬(wt H (tr f a) = 4 ∧ wt H (tr f b) = 4 ∧ wt H (tr f c) = 4) := by
  rintro ⟨wa, wb, wc⟩
  obtain ⟨d, hd, d0, du, pd⟩ := commonShift e H hc sz f q a b c u wa wb wc
  have nz : d + u ≠ 0 := by
    intro z
    apply du
    rw [← inv e d u, z, zero_add]
  have l := minD e size f q ap d d0
  have m := minD e size f q ap (d + u) nz
  let p (x : G) := bit (D f d x) + bit (D f (d + u) x)
  have z (r) (hr : r ∈ ({a, b, c} : Finset G)) : ∑ x ∈ H, p (r + x) = 0 := by
    apply sum_eq_zero
    intro x hx
    have h1 := pd r hr x hx
    have h2 := pu r hr _ (hc.2 _ hx _ hd)
    simp only [tr, ← add_assoc] at h1 h2
    simp only [p, D, ← add_assoc, h2, h1]
    simp [bit]
  have t1 : ∑ x ∈ H, p (t + x) = 32 := by
    have eq : (∑ x ∈ H, p (t + x)) = ∑ _ ∈ H, (1 : ℤ) := by
      apply sum_congr rfl
      intro x hx
      have r := on _ (hc.2 _ hx _ hd)
      simp only [D, ← add_assoc] at r
      simp only [p, D, ← add_assoc]
      exact (by decide : ∀ i j k : Bool, xor j k = true →
        bit (xor i j) + bit (xor i k) = 1) _ _ _ r
    simp [eq, sz]
  have total : wt univ (D f d) + wt univ (D f (d + u)) = 32 := by
    unfold wt
    rw [← sum_add_distrib, parts p, t1, z a (by simp), z b (by simp), z c (by simp)]
    omega
  omega

omit e in
open scoped Classical in
theorem coverRows (H : Finset G) (t a b c y : G)
    (parts : ∀ p : G → ℤ, ∑ y : G, p y = (∑ x ∈ H, p (t + x)) + (∑ x ∈ H, p (a + x)) +
        (∑ x ∈ H, p (b + x)) + (∑ x ∈ H, p (c + x))) :
    ∃ s ∈ ({t, a, b, c} : Finset G), ∃ x ∈ H, y = s + x := by
  by_contra! bad
  let p (x : G) : ℤ := if y = x then 1 else 0
  have z (r : G) (hr : r ∈ ({t, a, b, c} : Finset G)) : ∑ x ∈ H, p (r + x) = 0 := by
    exact sum_eq_zero fun x hx => by simp [p, bad r hr x hx]
  have eq := parts p
  rw [z t (by simp), z a (by simp), z b (by simp), z c (by simp)] at eq
  simp [p] at eq

open scoped Classical in
theorem twoCover (size : Fintype.card G = 128) (f : G → Bool) (q : cube f)
    (w : wt univ f = 28) (ap : ∀ u ∈ Per univ f, u = 0) :
    ∃ (H : Finset G) (t r : G), closed H ∧ H.card = 32 ∧ t + r ∉ H ∧
      ∀ y : G, f y = true → ∃ x ∈ H, y = t + x ∨ y = r + x := by
  obtain ⟨u, wu⟩ := small28 e size f q w ap
  obtain ⟨H, t, a, b, c, hc, sz, _, _, pu, on, parts, tot⟩ := split28 e size f q u wu
  have n4 := notAllFour e size f q ap H hc sz u t a b c pu on parts
  obtain ⟨r, hr, pick⟩ := chooseOne e H hc sz f q a b c (by omega) n4
  refine ⟨H, t, r, hc, sz, ?_, ?_⟩
  · intro ht
    have eq := pu r hr _ ht
    have dz := on 0 hc.1
    have h : r + (t + r) = t := by rw [add_comm t r, ← add_assoc, e, zero_add]
    simp only [tr, ← add_assoc, h] at eq
    simp [D, eq] at dz
  · intro y hy
    obtain ⟨s, hs, x, hx, ys⟩ := coverRows H t a b c y parts
    refine ⟨x, hx, ?_⟩
    rcases mem_insert.mp hs with h | h
    · exact Or.inl (h ▸ ys)
    · have ne : wt H (tr f s) ≠ 0 := by
        intro z
        have l := (zero _ _).mp z x hx
        rw [tr, ← ys, hy] at l
        contradiction
      rw [pick s h ne] at ys
      exact Or.inr ys

end

end LeanPool.ColumnGeometry.Low.Cubic28
