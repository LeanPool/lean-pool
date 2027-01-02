/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Final.ArticleFinal

/-!
# A prescribed negative index using three frequencies
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum

open Finset Filter Topology unitInterval Real
lemma twice_frequency {k l p q d : ℕ} (hk : k > 0) (hd : d ∣ k) (hl : d ∣ l)
    (pl : l < p) (pq : p < q) (pe : k.gcd p = d) (ek : ∃ a : ℕ, k = 2 * d * a)
    (eq : q = 2 * k) : Index k (tri l p q 1 0) (-(d : ℤ)) := by
  let B : ℝ := 1
  let u : ℝ := 0
  have hB : B ≠ 0 := one_ne_zero
  have J := triple_jets k B u pl pq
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
      have hp : sn p t ≠ 0 := fun h => hz (pe ▸ grid_meet ht h)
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
      0 < V t * (cos (k * t) * cos (d * t) * rot d 0 t) := by
    have k0 := multiple hd ht
    have hp : d ∣ p := by rw [←pe];exact Nat.gcd_dvd_right k p
    have k1 : cos (k * t) = 1 := by
      obtain ⟨a, ha⟩ := ek
      rw [ha]; exact (extra ht a).2
    have q1 : rot q u t = 1 := by
      rw [show q = 2 * k * 1 by omega, rot, show u = 0 by rfl, sub_zero]
      exact (extra k0 1).2
    unfold V tri
    rw [multiple hl ht, multiple hp ht, q1, k1, rot, sub_zero]
    simp only [mul_zero, zero_add, mul_one, one_mul, ←sq, cos_sq ht]
    positivity
  have nz (t) (ht : sn k t = 0) : V t ≠ 0 := by
    intro hv
    by_cases h : sn d t = 0
    · have A := inc t h;simp [hv] at A
    have Z := out t ht h;simp [hv] at Z
  exact (normalize pr v nz).mpr ((reflect hk hd v (rot_loop d 0) out inc).mpr (negative d))
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
end
