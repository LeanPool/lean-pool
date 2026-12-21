/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Join.CRT
public import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Small differences of two uniform multiples

In the central window, a difference that changes by a period when lifted
to the integers must connect two endpoints. We count those pairs before
normalizing, so no divisibility of the period is needed.
-/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Join

/-- Distribution of the cyclic difference between two uniform multiples. -/
def mu (L p : ℕ) [NeZero L] (x : ZMod L) : ℝ :=
  𝔼 a ∈ multiples L p, 𝔼 b ∈ multiples L p, if b - a = x then (1 : ℝ) else 0

/-- Main term on signed differences that are ordinary multiples. -/
def ideal (L p : ℕ) (x : ZMod L) : ℝ :=
  if (p : ℤ) ∣ x.valMinAbs then (p : ℝ) / L else 0

theorem mu_expect (L p : ℕ) [NeZero L] (F : ZMod L → ℝ) :
    (𝔼 a ∈ multiples L p, 𝔼 b ∈ multiples L p, F (b - a)) =
      ∑ x : ZMod L, mu L p x * F x := by
  simp only [mu, expect_mul, ite_mul, one_mul, zero_mul]
  rw [← expect_sum_comm]
  apply expect_congr rfl
  intro a _
  rw [← expect_sum_comm]
  simp

/-- A set of distinct multiples in an interval of length d has at most
one more element than the integer part of d / p. -/
private theorem count_residue {α : Type*} (S : Finset α) (f : α → ℤ) {p d : ℕ} {c : ℤ}
    (hf : ∀ z ∈ S, (p : ℤ) ∣ f z) (hinj : Function.Injective f)
    (h : ∀ z ∈ S, c ≤ f z ∧ f z < c + d) :
    S.card * p ≤ d + p := by
  let g := fun z => (f z - c).toNat
  have hg (z : α) (hz : z ∈ S) : (g z : ℤ) = f z - c :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (h z hz).1)
  have hmap : Set.MapsTo (fun z => g z / p) (↑S) (↑(range (d / p + 1))) := by
    intro z hz
    have hz' := (h z hz).2
    have hg' := hg z hz
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (show g z ≤ d by omega)))
  have hi : Set.InjOn (fun z => g z / p) (↑S) := by
    intro x hx y hy hxy
    change g x / p = g y / p at hxy
    have hmod : g x % p = g y % p := by
      apply Nat.modEq_iff_dvd.mpr
      rw [hg x hx, hg y hy, sub_sub_sub_cancel_right]
      exact dvd_sub (hf y hy) (hf x hx)
    have he : g x = g y := by
      calc
        g x = g x % p + p * (g x / p) := (Nat.mod_add_div _ _).symm
        _ = g y := by rw [hmod, hxy, Nat.mod_add_div]
    have he' := congrArg (fun n : ℕ => (n : ℤ)) he
    change (g x : ℤ) = g y at he'
    rw [hg x hx, hg y hy] at he'
    exact hinj (sub_left_inj.mp he')
  have hc := card_le_card_of_injOn _ hmap hi
  rw [card_range] at hc
  apply (Nat.mul_le_mul_right p hc).trans
  rw [Nat.add_mul, one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

private def window (L N : ℕ) [NeZero L] : Finset (ZMod L) :=
  univ.filter fun x => |x.valMinAbs| < (N : ℤ)

private def aligned (L p N : ℕ) [NeZero L] : Finset (ZMod L) :=
  (window L N).filter fun x => (p : ℤ) ∣ x.valMinAbs

private def ends (L p N : ℕ) [NeZero L] : Finset (ZMod L) :=
  (multiples L p).filter fun x => x.val < N ∨ L ≤ x.val + N

variable {L p N : ℕ} [NeZero L]

private theorem count_vals (S : Finset (ZMod L)) (hS : S ⊆ multiples L p)
    {d : ℕ} {c : ℤ} (h : ∀ z ∈ S, c ≤ z.val ∧ (z.val : ℤ) < c + d) :
    S.card * p ≤ d + p := by
  refine count_residue S (fun z => (z.val : ℤ)) ?_ ?_ h
  · intro z hz
    exact_mod_cast mem_multiples.mp (hS hz)
  · intro x y hxy
    change (x.val : ℤ) = y.val at hxy
    exact ZMod.val_injective L (by exact_mod_cast hxy)

private theorem count_all (L p : ℕ) [NeZero L] : (multiples L p).card * p ≤ L + p := by
  refine count_vals (c := 0) _ (Subset.refl _) ?_
  intro z _
  have := z.val_lt
  omega

private theorem count_aligned (L : ℕ) [NeZero L] (hpn : p ≤ N) :
    (aligned L p N).card * p ≤ 3 * N := by
  have hi : (aligned L p N).card * p ≤ 2 * N + p := by
    refine count_residue (c := -(N : ℤ)) _ ZMod.valMinAbs
      (fun _ hz => (mem_filter.mp hz).2) ZMod.injective_valMinAbs ?_
    intro z hz
    have hx : |z.valMinAbs| < (N : ℤ) := (mem_filter.mp (mem_filter.mp hz).1).2
    obtain ⟨_, _⟩ := abs_lt.mp hx
    omega
  omega

private theorem count_ends (L : ℕ) [NeZero L] (hpn : p ≤ N) :
    (ends L p N).card * p ≤ 4 * N := by
  let A := (multiples L p).filter fun x => x.val < N
  let B := (multiples L p).filter fun x => L ≤ x.val + N
  have ha : A.card * p ≤ N + p := by
    refine count_vals (c := 0) _ (filter_subset _ _) ?_
    intro z hz
    have hz' : z.val < N := (mem_filter.mp hz).2
    omega
  have hb : B.card * p ≤ N + p := by
    refine count_vals (c := (L : ℤ) - N) _ (filter_subset _ _) ?_
    intro z hz
    have hz' : L ≤ z.val + N := (mem_filter.mp hz).2
    have := z.val_lt
    omega
  have he : ends L p N = A ∪ B := by
    ext x
    simp only [ends, A, B, mem_filter, mem_union, and_or_left]
  rw [he]
  apply (Nat.mul_le_mul_right p (card_union_le A B)).trans
  rw [Nat.add_mul]
  omega

/-- Ordered pairs in a set with a fixed difference. -/
private def hits (S : Finset (ZMod L)) (x : ZMod L) : ℝ :=
  ((S.filter fun a => x + a ∈ S).card : ℝ)

omit [NeZero L] in
private theorem hits_eq (S : Finset (ZMod L)) (x : ZMod L) :
    hits S x = ∑ a ∈ S, ∑ b ∈ S, if b - a = x then (1 : ℝ) else 0 := by
  simp [hits, sub_eq_iff_eq_add]

private theorem mul_mu (L p : ℕ) [NeZero L] (x : ZMod L) :
    ((multiples L p).card : ℝ) ^ 2 * mu L p x = hits (multiples L p) x := by
  rw [mu, ← expect_product' (multiples L p) (multiples L p)
    (fun a b => if b - a = x then (1 : ℝ) else 0), sq, ← Nat.cast_mul,
    ← card_product, card_mul_expect, sum_product, hits_eq]

private theorem sum_hits_le (S D : Finset (ZMod L)) :
    (∑ x ∈ D, hits S x) ≤ (S.card : ℝ) ^ 2 := by
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ D)
    (f := hits S) (fun x _ _ => by unfold hits; positivity)).trans
  simp only [hits_eq]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (ZMod L))) (t := S)]
  simp [sq]

private theorem wrap {x : ZMod L} (hx : |x.valMinAbs| < (N : ℤ)) (a : ZMod L) :
    ((x + a).val : ℤ) - a.val = x.valMinAbs ∨
      ((a.val < N ∨ L ≤ a.val + N) ∧ ((x + a).val < N ∨ L ≤ (x + a).val + N)) := by
  have hw := x.val_eq_ite_valMinAbs
  have ha := a.val_lt
  have hv := x.val_lt
  obtain ⟨hd1, hd2⟩ := abs_lt.mp hx
  by_cases hc : x.val + a.val < L
  · have h := ZMod.val_add_of_lt hc
    split at hw <;> omega
  · have h := ZMod.val_add_val_of_le (not_lt.mp hc)
    split at hw <;> omega

private theorem hits_lower {x : ZMod L} (hx : |x.valMinAbs| < (N : ℤ))
    (hp : (p : ℤ) ∣ x.valMinAbs) :
    ((multiples L p).card : ℝ) ≤ hits (multiples L p) x + (ends L p N).card := by
  let Q := multiples L p
  let A := ends L p N
  have hA : A ⊆ Q := filter_subset _ _
  have hs : Q \ A ⊆ Q.filter fun a => x + a ∈ Q := by
    intro a ha
    obtain ⟨ha, ha'⟩ := mem_sdiff.mp ha
    refine mem_filter.mpr ⟨ha, mem_multiples.mpr ?_⟩
    have hd : (p : ℤ) ∣ a.val := by exact_mod_cast mem_multiples.mp ha
    rcases wrap hx a with h | h
    · have he : ((x + a).val : ℤ) = x.valMinAbs + a.val := sub_eq_iff_eq_add.mp h
      have h' : (p : ℤ) ∣ (x + a).val := he.symm ▸ dvd_add hp hd
      exact_mod_cast h'
    · exact (ha' (mem_filter.mpr ⟨ha, h.1⟩)).elim
  have h := card_le_card hs
  rw [card_sdiff_of_subset hA] at h
  unfold hits
  exact_mod_cast Nat.sub_le_iff_le_add.mp h

private theorem hits_unaligned {x : ZMod L} (hx : |x.valMinAbs| < (N : ℤ))
    (hp : ¬ (p : ℤ) ∣ x.valMinAbs) :
    hits (multiples L p) x ≤ hits (ends L p N) x := by
  unfold hits
  apply Nat.cast_le.mpr
  apply card_le_card
  intro a ha
  obtain ⟨ha, hb⟩ := mem_filter.mp ha
  rcases wrap hx a with h | h
  · have hd : (p : ℤ) ∣ a.val := by exact_mod_cast mem_multiples.mp ha
    have he : (p : ℤ) ∣ (x + a).val := by exact_mod_cast mem_multiples.mp hb
    exact (hp (h ▸ dvd_sub he hd)).elim
  · exact mem_filter.mpr ⟨mem_filter.mpr ⟨ha, h.1⟩, mem_filter.mpr ⟨hb, h.2⟩⟩

private theorem scaled_ideal (hp : 0 < p) (hpl : p ≤ L) :
    ((multiples L p).card : ℝ) ≤ ((multiples L p).card : ℝ) ^ 2 * ((p : ℝ) / L) ∧
    ((multiples L p).card : ℝ) ^ 2 * ((p : ℝ) / L) ≤ ((multiples L p).card : ℝ) + 2 := by
  let M := ((multiples L p).card : ℝ)
  have hm : 0 ≤ M := by unfold M; positivity
  have hl : (0 : ℝ) < L := by exact_mod_cast hp.trans_le hpl
  have hlo : (L : ℝ) ≤ M * p := by unfold M; exact_mod_cast le_card_multiples_mul L hp
  have hhi : M * p ≤ (L : ℝ) + p := by unfold M; exact_mod_cast count_all L p
  have hp' : (p : ℝ) ≤ L := by exact_mod_cast hpl
  change M ≤ M ^ 2 * ((p : ℝ) / L) ∧ M ^ 2 * ((p : ℝ) / L) ≤ M + 2
  rw [← mul_div_assoc, le_div_iff₀ hl, div_le_iff₀ hl]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hlo hm]
  · linarith only [mul_le_mul_of_nonneg_left hhi hm, hhi, hp']

private theorem scaled_error (hp : 0 < p) (hpl : p ≤ L)
    {x : ZMod L} (hx : |x.valMinAbs| < (N : ℤ)) :
    ((multiples L p).card : ℝ) ^ 2 * |mu L p x - ideal L p x| ≤
      (if (p : ℤ) ∣ x.valMinAbs then ((ends L p N).card : ℝ) + 2 else 0) +
      hits (ends L p N) x := by
  have habs (a b : ℝ) : a ^ 2 * |b| = |a ^ 2 * b| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg a)]
  rw [habs, mul_sub, mul_mu, ideal]
  split
  next hd =>
    have h := hits_lower hx hd
    have hu : hits (multiples L p) x ≤ ((multiples L p).card : ℝ) :=
      Nat.cast_le.mpr (card_filter_le _ _)
    obtain ⟨hl, hr⟩ := scaled_ideal hp hpl
    have h₀ : 0 ≤ hits (ends L p N) x := by unfold hits; positivity
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hu.trans hl))]
    linarith only [h, hr, h₀]
  next hd =>
    rw [mul_zero, sub_zero, zero_add, abs_of_nonneg (by unfold hits; positivity)]
    exact hits_unaligned hx hd

private theorem sum_scaled_error (hp : 0 < p) (hpl : p ≤ L) (N : ℕ) :
    ((multiples L p).card : ℝ) ^ 2 * (∑ x ∈ window L N, |mu L p x - ideal L p x|) ≤
      ((aligned L p N).card : ℝ) * (((ends L p N).card : ℝ) + 2) +
      ((ends L p N).card : ℝ) ^ 2 := by
  rw [mul_sum]
  apply (sum_le_sum (fun x hx => scaled_error hp hpl
    (show |x.valMinAbs| < (N : ℤ) from (mem_filter.mp hx).2))).trans
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  exact add_le_add le_rfl (sum_hits_le _ _)

/-- The integer main term on the short window has mass at most 3N/L. -/
theorem ideal_mass (hp : 0 < p) (hpn : p ≤ N) (hl : 10 * N ≤ L) :
    (∑ x : ZMod L with |x.valMinAbs| < (N : ℤ), ideal L p x) ≤ 3 * ((N : ℝ) / L) := by
  have hl' : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  change (∑ x ∈ window L N, ideal L p x) ≤ _
  unfold ideal
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast count_aligned L hpn) hl'.le

/-- The total error on small differences is quadratic in the relative length
of the window, including the contribution from pairs crossing the period. -/
theorem mu_distance (hp : 0 < p) (hpn : p ≤ N) (hl : 10 * N ≤ L) :
    (∑ x : ZMod L with |x.valMinAbs| < (N : ℤ), |mu L p x - ideal L p x|) ≤
      100 * ((N : ℝ) / L) ^ 2 := by
  let A := ((ends L p N).card : ℝ)
  let I := ((aligned L p N).card : ℝ)
  let M := ((multiples L p).card : ℝ)
  let S := ∑ x ∈ window L N, |mu L p x - ideal L p x|
  have hA : A * p ≤ 4 * (N : ℝ) := by unfold A; exact_mod_cast count_ends L hpn
  have hI : I * p ≤ 3 * (N : ℝ) := by unfold I; exact_mod_cast count_aligned L hpn
  have hM : (L : ℝ) ≤ M * p := by unfold M; exact_mod_cast le_card_multiples_mul L hp
  have hS : 0 ≤ S := sum_nonneg fun _ _ => abs_nonneg _
  have hA' : 0 ≤ A := by unfold A; positivity
  have hpn' : (p : ℝ) ≤ N := by exact_mod_cast hpn
  have hL : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have ha : (A + 2) * p ≤ 6 * (N : ℝ) := by linarith only [hA, hpn']
  change S ≤ _
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hL 2)]
  calc
    S * (L : ℝ) ^ 2 ≤ S * (M * p) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hM _) hS
    _ = (M ^ 2 * S) * p ^ 2 := by ring
    _ ≤ (I * (A + 2) + A ^ 2) * p ^ 2 :=
      mul_le_mul_of_nonneg_right (sum_scaled_error hp (by omega : p ≤ L) N) (by positivity)
    _ = (I * p) * ((A + 2) * p) + (A * p) ^ 2 := by ring
    _ ≤ (3 * (N : ℝ)) * (6 * (N : ℝ)) + (4 * (N : ℝ)) ^ 2 :=
      add_le_add (mul_le_mul hI ha (by positivity) (by positivity))
        (pow_le_pow_left₀ (by positivity) hA _)
    _ ≤ 100 * (N : ℝ) ^ 2 := by linarith only [sq_nonneg (N : ℝ)]

end Chowla.Join
