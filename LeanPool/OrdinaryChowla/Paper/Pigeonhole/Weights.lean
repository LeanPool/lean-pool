/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Gram.Grid
public import LeanPool.OrdinaryChowla.Sieve.PrimeCount
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Keeping one ratio with enough harmonic weight -/

@[expose] public section
noncomputable section

/-! ## A dense narrow strip somewhere in each dyadic prime band

The elementary lower bound on the number of primes in [YM,2YM) gives a
dense strip of relative width at most 2^ξ, with base Y(M+i) for some i<M.
This does not prescribe the location of the strip.
-/

section

open Filter Finset
open Real (log)

namespace Chowla.Paper.Pigeonhole
open Law (primes mem_primes)
open Gram (strip)

/-- Enough primes before deletion of the divisors of the block length. -/
def Good (ξ : ℝ) (x : ℕ) : Prop :=
  (x : ℝ) * ξ ≤ 32 * (strip x ξ).card * log x

/-- Size and covering conditions for the multiplicative mesh. -/
structure Mesh (ξ : ℝ) (M : ℕ) : Prop where
  two : 2 ≤ M
  cost : (M : ℝ) * ξ ≤ 2
  cover : (M : ℝ) + 1 ≤ M * (2 : ℝ) ^ ξ

variable {ξ : ℝ} {M Y : ℕ}

lemma mesh (hξ : 0 < ξ) (hu : ξ ≤ 1 / 2) : ∃ M : ℕ, Mesh ξ M := by
  let M := ⌊2 / ξ⌋₊
  have hm : (M : ℝ) * ξ ≤ 2 := (le_div_iff₀ hξ).mp (Nat.floor_le (by positivity))
  have hm' : 3 / 2 ≤ (M : ℝ) * ξ := by
    have ht := (div_lt_iff₀ hξ).mp (Nat.lt_floor_add_one (2 / ξ))
    change 2 < ((M : ℝ) + 1) * ξ at ht
    linarith only [ht, hu]
  refine ⟨M, Nat.le_floor ((le_div_iff₀ hξ).mpr (by push_cast; linarith)), hm, ?_⟩
  have hl : 2 / 3 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<2)]
  have he := (add_le_add_left (mul_le_mul_of_nonneg_right hl hξ.le) 1).trans
    (Real.add_one_le_exp (log 2 * ξ))
  linarith only [hm', mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) M)]

private lemma cover_one (hm : Mesh ξ M) (hy : 2 ≤ Y) {p : ℕ}
    (hp : p ∈ primes (Y * M)) : ∃ i ∈ range M, p ∈ strip (Y * (M + i)) ξ := by
  have hy' : 0 < Y := by omega
  obtain ⟨⟨hl, hu⟩, hprime⟩ := mem_primes.mp hp
  have hd : M ≤ p / Y := (Nat.le_div_iff_mul_le hy').mpr (by rwa [mul_comm])
  have ht : p / Y < 2 * M := (Nat.div_lt_iff_lt_mul hy').mpr
    (by rw [mul_assoc, mul_comm M]; exact hu)
  let i := p / Y - M
  have hi : M + i=p / Y := by unfold i; omega
  have hm2 := hm.two
  have hz : Y * (M + i) ≤ p := by rw [hi, mul_comm]; exact Nat.div_mul_le_self p Y
  have hz' : Y * (M + i) < p := by
    refine hz.lt_of_ne fun he => ?_
    have hu' : Y < p := by rw [← he]; exact lt_mul_of_one_lt_right hy' (by omega)
    exact (hprime.eq_one_or_self_of_dvd Y (by rw [← he]; exact dvd_mul_right _ _)).elim
      (by omega) (ne_of_lt hu')
  have ha : p < Y * (M + i) + Y := by
    rw [hi, ← Nat.mul_succ, mul_comm]
    exact (Nat.div_lt_iff_lt_mul hy').mp (Nat.lt_succ_self _)
  have hdy : p < 2 * (Y * (M + i)) := by
    have := Nat.le_mul_of_pos_right Y (show 0 < M + i by omega)
    omega
  refine ⟨i, mem_range.mpr (by unfold i; omega), mem_filter.mpr
    ⟨mem_primes.mpr ⟨⟨hz'.le, hdy⟩, hprime⟩, hz', ?_⟩⟩
  apply lt_of_lt_of_le (Nat.cast_lt (α:=ℝ) |>.mpr ha)
  push_cast
  have he : 1 ≤ (2 : ℝ) ^ ξ := by
    by_contra! h
    have := mul_lt_mul_of_pos_left h (by positivity : 0 < (M : ℝ))
    linarith [hm.cover]
  have hh := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) i)
  have hb : (M : ℝ) + i + 1 ≤ (M + i) * (2 : ℝ) ^ ξ := by linarith [hm.cover]
  linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) Y)]

private lemma largest (hm : Mesh ξ M) (hy : 2 ≤ Y) :
    ∃ i ∈ range M, (primes (Y * M)).card ≤ M * (strip (Y * (M + i)) ξ).card := by
  classical
  let F (i : ℕ) := strip (Y * (M + i)) ξ
  have hs : primes (Y * M) ⊆ (range M).biUnion F := fun _ hp =>
    mem_biUnion.mpr (cover_one hm hy hp)
  have hm2 := hm.two
  obtain ⟨i, hi, hmax⟩ := exists_max_image (range M) (fun i => (F i).card)
    ⟨0, mem_range.mpr (by omega)⟩
  refine ⟨i, hi, (card_le_card hs).trans (card_biUnion_le.trans ?_)⟩
  calc
    _ ≤ ∑ _j ∈ range M, (F i).card := sum_le_sum hmax
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]

lemma strip_somewhere (hm : Mesh ξ M) (hξ : 0 < ξ) (hy : 2 ≤ Y)
    (hc : (↑(Y * M) : ℝ) ≤ 8 * log (↑(Y * M) : ℝ) * (primes (Y * M)).card) :
    ∃ i : Fin M, Good ξ (Y * (M + i.val)) := by
  obtain ⟨i, hi, h⟩ := largest hm hy
  have hi' := mem_range.mp hi
  have hm2 := hm.two
  have hy' : 0 < Y := by omega
  have hm' : 0 < M := by omega
  let S := strip (Y * (M + i)) ξ
  have hlo : Y * M ≤ Y * (M + i) := Nat.mul_le_mul_left _ (by omega)
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hy' hm') : 0 < (↑(Y * M) : ℝ))
    (Nat.cast_le.mpr hlo)
  have hlog' : 0 ≤ log (↑(Y * M) : ℝ) := Real.log_nonneg
    (by exact_mod_cast (Nat.mul_pos hy' hm'))
  have hcnt : (Y : ℝ) ≤ 8 * S.card * log (↑(Y * (M + i)) : ℝ) := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hm' : 0 < (M : ℝ))
    rw [← Nat.cast_mul]
    apply hc.trans
    have ht : ((primes (Y * M)).card : ℝ) ≤ (M : ℝ) * S.card := by exact_mod_cast h
    linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ 8 * log (↑(Y * M) : ℝ) by positivity),
      mul_le_mul_of_nonneg_right hlog (show 0 ≤ (M : ℝ) * S.card by positivity)]
  have hu : (↑(Y * (M + i)) : ℝ) * ξ ≤ 4 * Y := by
    have hil : (i : ℝ) ≤ M := Nat.cast_le.mpr hi'.le
    have hz : ((M : ℝ) + i) * ξ ≤ 4 := by linarith [hm.cost, mul_le_mul_of_nonneg_right hil hξ.le]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α:=ℝ) Y)]
  refine ⟨⟨i, hi'⟩, ?_⟩
  change (↑(Y * (M + i)) : ℝ) * ξ ≤ 32 * S.card * log (↑(Y * (M + i)) : ℝ)
  linarith only [hcnt, hu]

end Chowla.Paper.Pigeonhole

end

/-! ## Two matching dense strips at an integer ratio

Choose one occupied mesh cell at each of M+1 successive dilates.
The first pigeonhole fixes the same cell at two dilates. The second
pigeonhole will preserve both dilates and that cell on many dyadic scales.
-/

section

open Filter Finset

namespace Chowla.Paper.Pigeonhole

/-- A tag t=(u,B) specifies bases 2^k u and 2^k u B. -/
def Match (ξ : ℝ) (t : ℕ × ℕ) (k : ℕ) : Prop :=
  Good ξ (2 ^ k * t.1) ∧ Good ξ (2 ^ k * t.1 * t.2)

private lemma repeat_cell {M : ℕ} (c : Fin (M + 1) → Fin M) :
    ∃ r s : Fin (M + 1), r.val < s.val ∧ c r = c s := by
  have hh : ¬ Function.Injective c := by
    intro h
    have ht := Fintype.card_le_of_injective c h
    simp at ht
  unfold Function.Injective at hh
  push Not at hh
  obtain ⟨r, s, h, hne⟩ := hh
  have h' : r.val ≠ s.val := fun he => hne (Fin.ext he)
  rcases lt_or_gt_of_ne h' with h'|h'
  · exact ⟨r, s, h', h⟩
  · exact ⟨s, r, h', h.symm⟩

theorem tags {ξ : ℝ} (hξ : 0 < ξ) (hu : ξ ≤ 1 / 2) {D : ℕ} (hD : 2 ≤ D) :
    ∃ F : Finset (ℕ × ℕ), (∀ t ∈ F, 0 < t.1 ∧ D ≤ t.2) ∧
      ∀ᶠ k : ℕ in atTop, ∃ t ∈ F, Match ξ t k := by
  obtain ⟨M, hm⟩ := mesh hξ hu
  have hm2 := hm.two
  let U := ((range M) ×ˢ ((range (M + 1)) ×ˢ (range (M + 1)))).filter
    (fun v => v.2.1 < v.2.2)
  let T (v : ℕ × ℕ × ℕ) := (D ^ v.2.1 * (M + v.1), D ^ (v.2.2 - v.2.1))
  refine ⟨U.image T, ?_, ?_⟩
  · intro t ht
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
    have hr := (mem_filter.mp hv).2
    exact ⟨Nat.mul_pos (pow_pos (by omega) _) (by omega),
      le_self_pow₀ (by omega : 1 ≤ D) (Nat.sub_pos_of_lt hr).ne'⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp Sieve.eventually_prime_count
  have ht : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually_ge_atTop N, ht.eventually_ge_atTop 2] with k hk hk'
  have hsel (r : Fin (M + 1)) :
      ∃ i : Fin M, Good ξ ((2 ^ k * D ^ r.val) * (M + i.val)) := by
    have hlo : 2 ^ k ≤ 2 ^ k * D ^ r.val := Nat.le_mul_of_pos_right _ (by positivity)
    exact strip_somewhere hm hξ (hk'.trans hlo)
      (hN _ ((hk.trans hlo).trans (Nat.le_mul_of_pos_right _ (by omega))))
  choose c hc using hsel
  obtain ⟨r, s, hrs, he⟩ := repeat_cell c
  let v := ((c r).val, r.val, s.val)
  have hv : v ∈ U := mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (c r).isLt,
    mem_product.mpr ⟨mem_range.mpr r.isLt, mem_range.mpr s.isLt⟩⟩, hrs⟩
  refine ⟨T v, mem_image_of_mem T hv, ?_, ?_⟩
  · change Good ξ (2 ^ k * (D ^ r.val * (M + (c r).val)))
    rw [← mul_assoc]
    exact hc r
  · change Good ξ (2 ^ k * (D ^ r.val * (M + (c r).val)) * D ^ (s.val - r.val))
    rw [he, mul_assoc, mul_right_comm (D ^ r.val), ← pow_add, Nat.add_sub_of_le hrs.le,
      ← mul_assoc]
    exact hc s

end Chowla.Paper.Pigeonhole

end

open Filter Finset

namespace Chowla.Paper.Pigeonhole
open Gram

open scoped Classical in
/-- Grid slots meeting the matching condition at parameter `t`. -/
def matchedSlots (H J : ℕ) (ξ : ℝ) (t : ℕ × ℕ) :=
  (slots H J).filter (Match ξ t)

variable {ξ ε : ℝ} {H J : ℕ} {F : Finset (ℕ × ℕ)}

lemma slots_cover (hξ : 0 < ξ) (hF : ∀ k ∈ slots H J, ∃ t ∈ F, Match ξ t k) :
    (∑ k ∈ slots H J, slotWeight ξ k) ≤
      ∑ t ∈ F, ∑ k ∈ matchedSlots H J ξ t, slotWeight ξ k := by
  classical
  unfold matchedSlots
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨t, ht, ht'⟩ := hF k hk
  refine le_trans (b := if Match ξ t k then slotWeight ξ k else 0) (by rw [ite_eq_left ht']) ?_
  exact single_le_sum (f := fun t => if Match ξ t k then slotWeight ξ k else 0)
    (fun i _ => by unfold slotWeight; split <;> positivity) ht

lemma heavy_tag (hξ : 0 < ξ) (he : 0 < ε)
    (hF : ∀ᶠ k : ℕ in atTop, ∃ t ∈ F, Match ξ t k) :
    ∃ J : ℕ, ∀ᶠ H : ℕ in atTop, ∃ t ∈ F,
      10 ^ 6 < (∑ k ∈ matchedSlots H J ξ t, slotWeight ξ k) * ε ^ 2 := by
  obtain ⟨J, hJ⟩ := exists_nat_gt ((F.card : ℝ) * 10 ^ 6 / (ξ / 512 * ε ^ 2))
  have h := (div_lt_iff₀ (by positivity : 0 < ξ / 512 * ε ^ 2)).mp hJ
  rw [← mul_assoc] at h
  obtain ⟨N, hN⟩ := eventually_atTop.mp hF
  refine ⟨J, ?_⟩
  filter_upwards [firstSlot_atTop.eventually_gt_atTop 0,
    firstSlot_atTop.eventually_ge_atTop N] with H hH hn
  have hs := slots_cover (H := H) (J := J) hξ
    (fun k hk => hN k (hn.trans (mem_Ico.mp hk).1))
  have ht := h.trans_le (mul_le_mul_of_nonneg_right
    ((slot_sum hH hξ.le J).trans hs) (sq_nonneg _))
  by_contra! hh
  apply (not_le.mpr ht)
  rw [sum_mul]
  have hp := sum_le_sum hh
  rw [sum_const, nsmul_eq_mul] at hp
  exact hp

end Chowla.Paper.Pigeonhole
