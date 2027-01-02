/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.ThreeTerms

/-!
# Realizing winding numbers with three angular modes
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real

variable {d k l p q : ℕ} {u B : ℝ} {D : ℤ}

lemma extra {t : ℝ} (h : sn k t = 0) (j : ℕ) :
    sin (↑(2 * k * j) * t) = 0 ∧ cos (↑(2 * k * j) * t) = 1 := by
  have H := multiple (dvd_mul_right k j) h
  have E : ↑(2 * k * j) * t = (↑(k * j) : ℝ) * t + ↑(k * j) * t := by push_cast;ring
  unfold sn at H
  rw [E, sin_add, cos_add, H]
  rw [mul_zero, zero_mul, zero_add, zero_mul, sub_zero, ←sq, cos_sq H]
  exact ⟨rfl, rfl⟩

lemma build (hk : k > 0) (hB : B ≠ 0) (hd : d ∣ k) (hl : d ∣ l)
    (j : ℕ) (u : ℝ) (zero : ∀ t, sn d t = 0 → rot j u t ≠ 0)
    (hw : Winds (w (sn d) (rot j u)) D) :
    ∃ p q u, l < p ∧ p < q ∧ Index k (tri l p q B u) D := by
  let p := d + 2 * k * (l + 1)
  let q := j + k + d + 2 * k * (p + 1)
  have pl : l < p := by unfold p;nlinarith
  have pq : p < q := by unfold q;nlinarith
  have ps (x) (hx : sn k x = 0) : sn p x = sn d x := by
    unfold p sn
    rw [Nat.cast_add, add_mul, sin_add, (extra hx _).1, (extra hx _).2];ring
  have qs (x) (hx : sn k x = 0) : rot q u x = rot (j + k + d) u x := by
    unfold q rot
    rw [Nat.cast_add, add_mul, add_sub_right_comm, cos_add, (extra hx _).1, (extra hx _).2];ring
  have J := triple_jets k B u pl pq
  refine ⟨p, q, u, pl, pq, ?_⟩
  let C := moments l p q B u
  filter_upwards [stabilized hk J, J.regular, self_mem_nhdsWithin] with r sg reg hr
  have pr : 0 < r := hr
  let V := tri l p q B u r
  have v : Loop V := ⟨reg.1, by simpa [V] using reg.2 0⟩
  have out (t) (ht : sn k t = 0) (hz : sn d t ≠ 0) : V t * V (2 * π - t) < 0 := by
    have H : sn k (2 * π - t) = 0 := by rw [sn_mirror, ht, neg_zero]
    by_cases h : sn l t = 0
    · have a (x) (e : sn l x = 0) (ne : sn p x ≠ 0) : First C x p := by
        constructor
        · simpa [C, moments, pl.ne'] using ne
        intro i hi
        simp [C, moments, hi.ne, (hi.trans pq).ne, e]
      have hp : sn p t ≠ 0 := by rw [ps _ ht];exact hz
      have A := sg t ht p (a t h hp)
      have Z := sg _ H p (a _ (by rw [sn_mirror, h, neg_zero])
        (by rw [sn_mirror];exact neg_ne_zero.mpr hp))
      simp only [moments, pl.ne', ite_false, ite_true, sn_mirror] at A Z
      exact opp A Z
    have a (x) (e : sn l x ≠ 0) : First C x l :=
      ⟨by simpa [C, moments] using mul_ne_zero hB e, fun i hi => J.low i hi x⟩
    have A := sg t ht l (a t h)
    have Z := sg _ H l (a _ (by rw [sn_mirror];exact neg_ne_zero.mpr h))
    rw [J.leading] at A
    rw [J.leading, sn_mirror, mul_neg] at Z
    exact opp A Z
  have inc (t) (ht : sn d t = 0) :
      0 < V t * (cos (k * t) * cos (d * t) * rot j u t) := by
    have k0 := multiple hd ht
    let a := cos (k * t) * cos (d * t)
    have a2 : a ^ 2 = 1 := by unfold a;rw [mul_pow, cos_sq k0, cos_sq ht, one_mul]
    have eq : rot q u t = a * rot j u t := by
      rw [qs _ k0, ←phase_adjust hd j u ht]
      change _ = a * (a * _)
      rw [←mul_assoc, ←sq, a2, one_mul]
    have hn : a * rot j u t ≠ 0 := mul_ne_zero (by intro h;rw [h] at a2;norm_num at a2) (zero _ ht)
    unfold V tri
    rw [multiple hl ht, ps _ k0, ht, eq]
    simp only [mul_zero, zero_add]
    change 0 < r ^ q * (a * rot j u t) * (a * rot j u t)
    rw [mul_assoc, ←sq]
    positivity
  have nz (t) (ht : sn k t = 0) : V t ≠ 0 := by
    intro hv
    by_cases h : sn d t = 0
    · have A := inc t h;simp [hv] at A
    have Z := out t ht h;simp [hv] at Z
  exact (normalize pr v nz).mpr ((reflect hk hd v (rot_loop j u) out inc).mpr hw)
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
