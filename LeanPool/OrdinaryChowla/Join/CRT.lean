/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-! # Differences of uniform multiples in a cyclic group

For coprime steps the representatives need not form subgroups. Place
each pair in a slot indexed by its difference and a quotient, allowing
one extra slot for the change from a wrapped to an ordinary difference.
Centering the test bounds the error by the number of empty slots.
-/

@[expose] public section
open Finset
open scoped BigOperators

namespace Chowla.Join

/-- Residues whose canonical representatives are divisible by the step. -/
def multiples (L p : ℕ) [NeZero L] : Finset (ZMod L) :=
  univ.filter fun x => p ∣ x.val

@[simp] theorem mem_multiples {L p : ℕ} [NeZero L] {x : ZMod L} :
    x ∈ multiples L p ↔ p ∣ x.val := by
  simp [multiples]

theorem multiples_nonempty (L p : ℕ) [NeZero L] : (multiples L p).Nonempty :=
  ⟨0, by simp⟩

variable {L P p q : ℕ} [NeZero L]

/-- Rounding the representative down to a multiple and retaining the
remainder gives this lower bound even if the step does not divide L. -/
theorem le_card_multiples_mul (L : ℕ) [NeZero L] (hp : 0 < p) :
    L ≤ (multiples L p).card * p := by
  let f : ZMod L → ZMod L × ℕ := fun x => (↑(p * (x.val / p)), x.val % p)
  have hval (x : ZMod L) : (f x).1.val = p * (x.val / p) :=
    ZMod.val_natCast_of_lt ((Nat.mul_div_le x.val p).trans_lt x.val_lt)
  have hmap : Set.MapsTo f (↑(univ : Finset (ZMod L))) (↑(multiples L p ×ˢ range p)) := by
    intro x _
    exact mem_product.mpr ⟨mem_multiples.mpr ((hval x).symm ▸ dvd_mul_right p _),
      mem_range.mpr (Nat.mod_lt x.val hp)⟩
  have hinj : Set.InjOn f (↑(univ : Finset (ZMod L))) := by
    intro x _ y _ hxy
    have hrecon (z : ZMod L) : (f z).2 + (f z).1.val = z.val := by
      rw [hval]
      exact Nat.mod_add_div _ _
    exact ZMod.val_injective L ((hrecon x).symm.trans (by rw [hxy, hrecon]))
  simpa only [card_univ, ZMod.card, card_product, card_range] using
    card_le_card_of_injOn f hmap hinj

/-- On a fixed difference the representative of the second coordinate has
one possible jump. Increment the quotient at this jump. -/
private def slot (p q : ℕ) (z : ZMod L × ZMod L) : ℕ × ZMod L :=
  (z.1.val / (p * q) + (if z.2.val ≤ z.1.val then 1 else 0), z.1 - z.2)

private theorem slot_inj_ordered (hpq : p.Coprime q) {x y z w : ZMod L}
    (hx : p ∣ x.val) (hy : q ∣ y.val) (hz : p ∣ z.val) (hw : q ∣ w.val)
    (hxz : x.val ≤ z.val) (he : slot p q (x, y) = slot p q (z, w)) :
    (x, y) = (z, w) := by
  change (x.val / (p * q) + (if y.val ≤ x.val then 1 else 0), x - y) =
    (z.val / (p * q) + (if w.val ≤ z.val then 1 else 0), z - w) at he
  obtain ⟨hk, hd⟩ := Prod.mk.inj he
  have hh : x.val / (p * q) = z.val / (p * q) ∧ z.val - x.val = w.val - y.val := by
    by_cases hxy : y.val ≤ x.val
    · by_cases hzw : w.val ≤ z.val
      · rw [ite_eq_left hxy, ite_eq_left hzw] at hk
        have h := congrArg ZMod.val hd
        rw [ZMod.val_sub hxy, ZMod.val_sub hzw] at h
        omega
      · have hyw : y.val ≤ w.val := by omega
        have h := congrArg ZMod.val (sub_eq_sub_iff_sub_eq_sub.mp hd.symm)
        rw [ZMod.val_sub hxz, ZMod.val_sub hyw] at h
        omega
    · by_cases hzw : w.val ≤ z.val
      · rw [ite_eq_right hxy, ite_eq_left hzw] at hk
        have h := Nat.div_le_div_right (c := p * q) hxz
        omega
      · rw [ite_eq_right hxy, ite_eq_right hzw] at hk
        have h := congrArg ZMod.val (show y - x = w - z by
          rw [← neg_sub, hd, neg_sub])
        rw [ZMod.val_sub (not_le.mp hxy).le, ZMod.val_sub (not_le.mp hzw).le] at h
        omega
  have hmod : x.val % (p * q) = z.val % (p * q) :=
    (Nat.modEq_iff_dvd' hxz).mpr
      (hpq.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub hz hx) (hh.2.symm ▸ Nat.dvd_sub hw hy))
  have h : x = z := ZMod.val_injective L (by
    calc
      x.val = x.val % (p * q) + p * q * (x.val / (p * q)) := (Nat.mod_add_div _ _).symm
      _ = z.val := by rw [hmod, hh.1, Nat.mod_add_div])
  subst z
  exact Prod.ext rfl (sub_right_inj.mp hd)

private theorem slot_inj (L : ℕ) [NeZero L] (hpq : p.Coprime q) :
    Set.InjOn (slot (L := L) p q) ↑((multiples L p ×ˢ multiples L q) : Finset _) := by
  rintro ⟨x, y⟩ hxy ⟨z, w⟩ hzw he
  obtain ⟨hx, hy⟩ := mem_product.mp hxy
  obtain ⟨hz, hw⟩ := mem_product.mp hzw
  simp only [mem_multiples] at hx hy hz hw
  rcases le_total x.val z.val with h | h
  · exact slot_inj_ordered hpq hx hy hz hw h he
  · exact (slot_inj_ordered hpq hz hw hx hy h he.symm).symm

/-- A centered bounded function on a rectangle sums to zero. An injective
sample of the rectangle thus has discrepancy controlled by its complement. -/
private theorem expect_slot_bound {α β : Type*} [Fintype β] [Nonempty β]
    (S : Finset α) (f : α → ℕ × β) (k : ℕ) (hi : Set.InjOn f (↑S))
    (hf : ∀ z ∈ S, (f z).1 < k) (B : β → ℂ) (hB : ∀ t, ‖B t‖ ≤ 1) :
    (S.card : ℝ) * ‖(𝔼 z ∈ S, B (f z).2) - 𝔼 t, B t‖ ≤
      ((k * Fintype.card β - S.card : ℕ) : ℝ) * 2 := by
  classical
  let T := range k ×ˢ (univ : Finset β)
  have hsub : S.image f ⊆ T := by
    intro u hu
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hu
    exact mem_product.mpr ⟨mem_range.mpr (hf z hz), mem_univ _⟩
  let m : ℂ := 𝔼 t, B t
  let g : ℕ × β → ℂ := fun z => m - B z.2
  have hm : ‖m‖ ≤ 1 := (RCLike.norm_expect_le (K := ℂ)).trans
    (expect_le univ_nonempty (fun t _ => hB t))
  have hzero : ∑ z ∈ T, g z = 0 := by
    unfold T
    rw [sum_product]
    apply sum_eq_zero
    intro i _
    simp only [g, m, sum_sub_distrib, sum_const, card_smul_expect, sub_self]
  have hsum : ∑ z ∈ T \ S.image f, g z =
      (S.card : ℂ) * ((𝔼 z ∈ S, B (f z).2) - m) := by
    rw [sum_sdiff_eq_sub hsub, hzero, sum_image hi, zero_sub]
    simp only [g, sum_sub_distrib, sum_const, nsmul_eq_mul, neg_sub, mul_sub, card_mul_expect]
  have hg (z : ℕ × β) : ‖g z‖ ≤ 2 :=
    (norm_sub_le m (B z.2)).trans ((add_le_add hm (hB z.2)).trans_eq one_add_one_eq_two)
  have h := norm_sum_le_of_le (T \ S.image f) (n := fun _ => 2) (fun z _ => hg z)
  rw [hsum, norm_mul, Complex.norm_natCast, sum_const, nsmul_eq_mul,
    card_sdiff_of_subset hsub, card_image_of_injOn hi] at h
  simpa only [T, card_product, card_range, card_univ] using h

/-- The product of the two progression cardinalities is at least L²/(pq). -/
private theorem pair_count_lower (L : ℕ) [NeZero L] (hp : 0 < p) (hq : 0 < q) :
    L * L ≤ (multiples L p ×ˢ multiples L q).card * (p * q) := by
  rw [card_product, mul_mul_mul_comm]
  exact Nat.mul_le_mul (le_card_multiples_mul L hp) (le_card_multiples_mul L hq)

/-- The first two samples have total discrepancy at most 4L before
normalization. This does not require any coprimality with the group order. -/
theorem crt_sum_bound (hp : 0 < p) (hq : 0 < q) (hpq : p.Coprime q)
    (B : ZMod L → ℂ) (hB : ∀ x, ‖B x‖ ≤ 1) :
    ((multiples L p ×ˢ multiples L q).card : ℝ) *
      ‖(𝔼 x ∈ multiples L p, 𝔼 y ∈ multiples L q, B (x - y)) - 𝔼 u, B u‖ ≤
        4 * (L : ℝ) := by
  let S := multiples L p ×ˢ multiples L q
  let k := L / (p * q) + 2
  have hslot (z : ZMod L × ZMod L) (_ : z ∈ S) : (slot p q z).1 < k := by
    have h := Nat.div_le_div_right (c := p * q) z.1.val_lt.le
    simp only [slot, k]
    split <;> omega
  have hcard : L / (p * q) * L ≤ S.card := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hp hq)
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans (pair_count_lower L hp hq)
  have hmiss : (k * L - S.card) * 2 ≤ 4 * L := by
    unfold k
    rw [Nat.add_mul]
    omega
  have h := expect_slot_bound S (slot p q) k (slot_inj L hpq) hslot B hB
  rw [ZMod.card] at h
  rw [← expect_product' (multiples L p) (multiples L q) (fun x y => B (x - y))]
  exact h.trans (by exact_mod_cast hmiss)

/-- Uniform difference estimate for two coprime steps in the same dyadic
band, tested against any one-bounded complex function. -/
theorem crt_mean_sub (hP : 0 < P) (hL : 4 * P ≤ L)
    (hp : P ≤ p) (hp' : p < 2 * P) (hq : P ≤ q) (hq' : q < 2 * P)
    (hpq : p.Coprime q) (B : ZMod L → ℂ) (hB : ∀ x, ‖B x‖ ≤ 1) :
    ‖(𝔼 x ∈ multiples L p, 𝔼 y ∈ multiples L q, B (x - y)) - 𝔼 u, B u‖ ≤
      32 * (P : ℝ) ^ 2 / L := by
  let S := multiples L p ×ˢ multiples L q
  have hpos : 0 < S.card :=
    card_pos.mpr ((multiples_nonempty L p).product (multiples_nonempty L q))
  have hsize : 4 * L * L ≤ S.card * (32 * P ^ 2) := by
    calc
      4 * L * L = 4 * (L * L) := mul_assoc _ _ _
      _ ≤ 4 * (S.card * (p * q)) :=
        Nat.mul_le_mul_left _ (pair_count_lower L (hP.trans_le hp) (hP.trans_le hq))
      _ ≤ 4 * (S.card * (2 * P * (2 * P))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hp'.le hq'.le))
      _ = S.card * (16 * P ^ 2) := by ring
      _ ≤ S.card * (32 * P ^ 2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide : 16 ≤ 32))
  have hL' : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hs : (0 : ℝ) < S.card := by exact_mod_cast hpos
  apply (le_div_iff₀ hL').mpr
  apply le_of_mul_le_mul_left _ hs
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right
    (crt_sum_bound (hP.trans_le hp) (hP.trans_le hq) hpq B hB) hL'.le).trans
      (by exact_mod_cast hsize)

end Chowla.Join
