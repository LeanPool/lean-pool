/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Bins.Basic
public import LeanPool.OrdinaryChowla.Sieve.PrimeCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Extracting dense bins in a dyadic interval

Partition the dyadic interval into n² equal parts. Discard each part
with fewer than Y / (16 n² log Y) primes. The elementary dyadic lower
bound ensures enough primes remain, and the threshold gives the cap
required by the ascent. No prime count in a short interval is needed.
-/

@[expose] public section
noncomputable section

open Finset Chowla.Entropy Chowla.Law
namespace Chowla.Bins

/-- Conditions on a single bin in the slot construction. -/
structure Fits (n : ℕ) (A Z : ℝ) (b : Bin) : Prop where
  lo : A ≤ b.x
  hi : ∀ p ∈ b.S, (p : ℝ) < Z
  narrow : ∀ p ∈ b.S, (p : ℝ) ≤ (1 + 1 / (n : ℝ) ^ 2) * b.x
  cap : b.cap ≤ 256 * (n : ℝ) ^ 2 * Real.log b.x

theorem Admissible.fits {n : ℕ} {A Z : ℝ} {s : Slot}
    (h : Admissible n A Z s) (i : s.Label) : Fits n A Z (s.bin i) :=
  ⟨h.lo i, h.hi i, h.narrow i, h.cap i⟩

/-- Reindex a disjoint family using the finite type required by a slot. -/
theorem pack {n : ℕ} {A Z : ℝ} {ι : Type} [Fintype ι] (b : ι → Bin)
    (hd : ∀ i j, i ≠ j → Disjoint (b i).S (b j).S)
    (hf : ∀ i, Fits n A Z (b i)) (hm : 0 < ∑ i, (b i).mass) :
    ∃ s : Slot, s.V = ∑ i, (b i).mass ∧ Admissible n A Z s := by
  have hpos : 0 < Fintype.card ι := by
    by_contra! h
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp at hm
  let e := (Fintype.equivFin ι).symm
  let s : Slot := ⟨Fintype.card ι, hpos, fun i => b (e i),
    fun i j hij => hd _ _ (e.injective.ne hij)⟩
  refine ⟨s, e.sum_comp (fun i => (b i).mass), ?_⟩
  refine ⟨fun i => (hf (e i)).lo, fun i => (hf (e i)).hi, fun i => (hf (e i)).narrow,
    fun i => ?_, fun i => (hf (e i)).cap⟩
  exact (div_le_one (s.bin i).x_pos).mp (s.bin i).mass_le_one

namespace Shell

/-- Conditions sufficient for a whole band of good bins. -/
structure Large (n Y : ℕ) : Prop where
  hn : 2 ≤ n
  hY : 200 ^ 4 ≤ Y
  hnY : 4096 * (n : ℝ) ^ 4 ≤ Y

variable {n Y i p : ℕ}

/-- Subinterval index and lower endpoint. -/
def index (n Y p : ℕ) : ℕ := (p - Y) * n ^ 2 / Y

/-- Left endpoint of bin `i` in the subdivision of the dyadic interval. -/
def left (n Y i : ℕ) : ℝ := Y + (i : ℝ) * Y / (n : ℝ) ^ 2

/-- Primes in the dyadic interval assigned to bin `i`. -/
def piece (n Y i : ℕ) : Finset ℕ := (primes Y).filter fun p => index n Y p = i

/-- Indices of bins containing enough primes for the density estimate. -/
def kept (n Y : ℕ) : Finset ℕ :=
  (range (n ^ 2)).filter fun i =>
    (Y : ℝ) ≤ 16 * (n : ℝ) ^ 2 * Real.log Y * (piece n Y i).card

variable (d : Large n Y)

theorem left_lo (n Y i : ℕ) : (Y : ℝ) ≤ left n Y i := by
  unfold left
  exact le_add_of_nonneg_right (by positivity)

theorem sub_band {p : ℕ} (hp : p ∈ piece n Y i) : Y ≤ p ∧ p < 2 * Y :=
  (mem_primes.mp (mem_filter.mp hp).1).1

theorem prime (p : ℕ) (hp : p ∈ piece n Y i) : p.Prime :=
  (mem_primes.mp (mem_filter.mp hp).1).2

include d in
theorem pos : 0 < (Y : ℝ) := by
  exact_mod_cast (show 0 < Y from (by have := d.hY; omega))

include d in
theorem npos : 0 < (n : ℝ) := by
  exact_mod_cast (show 0 < n from (by have := d.hn; omega))

include d in
theorem log_lower : 8 ≤ Real.log Y := by
  have hY : (2 : ℝ) ^ 16 ≤ Y := by
    exact_mod_cast (show 2 ^ 16 ≤ Y by have := d.hY; omega)
  have h := Real.log_le_log (by positivity) hY
  rw [Real.log_pow] at h
  norm_num at h
  linarith only [h, Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]

include d in
theorem index_lt (hp : p ∈ primes Y) : index n Y p < n ^ 2 := by
  obtain ⟨h₁, h₂⟩ := (mem_primes.mp hp).1
  have hy := d.hY
  have hn := d.hn
  rw [index, Nat.div_lt_iff_lt_mul (by omega), mul_comm (n ^ 2)]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)

include d in
theorem piece_range (hp : p ∈ piece n Y i) :
    left n Y i ≤ p ∧ (p : ℝ) ≤ (1 + 1 / (n : ℝ) ^ 2) * left n Y i := by
  have hY : 0 < Y := by have := d.hY; omega
  have hn := npos d
  have hpr := (sub_band hp).1
  have hi := (mem_filter.mp hp).2
  have hlow : i * Y ≤ (p - Y) * n ^ 2 := by
    rw [← hi]
    exact Nat.div_mul_le_self _ _
  have hupp : (p - Y) * n ^ 2 < (i + 1) * Y := by
    rw [← Nat.div_lt_iff_lt_mul hY, ← hi]
    exact Nat.lt_succ_self _
  have hlow' : (i : ℝ) * Y ≤ ((p : ℝ) - Y) * (n : ℝ) ^ 2 := by
    rw [← Nat.cast_sub hpr]
    exact_mod_cast hlow
  have hupp' : ((p : ℝ) - Y) * (n : ℝ) ^ 2 < (i + 1 : ℝ) * Y := by
    rw [← Nat.cast_sub hpr]
    exact_mod_cast hupp
  constructor
  · unfold left
    rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    exact hlow'
  · have h : (p : ℝ) ≤ left n Y i + (Y : ℝ) / (n : ℝ) ^ 2 := by
      unfold left
      rw [add_assoc, ← add_div, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      linarith only [hupp']
    rw [add_mul, one_mul, one_div, inv_mul_eq_div]
    exact h.trans (add_le_add_right (div_le_div_of_nonneg_right (left_lo n Y i) (by positivity)) _)

include d in
theorem large_threshold : 32 * (n : ℝ) ^ 2 * Real.log Y ≤ Y := by
  have hy := pos d
  have hlog : Real.log Y ≤ 2 * Real.sqrt Y := by
    have h := Real.log_le_self (Real.sqrt_nonneg (Y : ℝ))
    rw [Real.log_sqrt hy.le] at h
    linarith
  have hroot : 64 * (n : ℝ) ^ 2 ≤ Real.sqrt Y := by
    apply Real.le_sqrt_of_sq_le
    linarith only [d.hnY]
  calc
    _ ≤ 32 * (n : ℝ) ^ 2 * (2 * Real.sqrt Y) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (64 * (n : ℝ) ^ 2) * Real.sqrt Y := by ring
    _ ≤ Real.sqrt Y * Real.sqrt Y := mul_le_mul_of_nonneg_right hroot (by positivity)
    _ = _ := Real.mul_self_sqrt hy.le

include d in
theorem piece_large (hi : i ∈ kept n Y) : 2 ≤ (piece n Y i).card := by
  have hn := npos d
  have hl : 0 < Real.log Y := by linarith only [log_lower d]
  have h : (2 : ℝ) ≤ (piece n Y i).card := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 16 * (n : ℝ) ^ 2 * Real.log Y)
    linarith only [large_threshold d, (mem_filter.mp hi).2]
  exact_mod_cast h

include d in
theorem piece_small (i : ℕ) : ∑ p ∈ piece n Y i, (p : ℝ)⁻¹ ≤ 1 / 2 := by
  have hy := pos d
  have hc : ((piece n Y i).card : ℝ) * Real.log Y ≤ 2 * (2 * (Y : ℝ)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum (fun p hp => Real.log_le_log hy
      (Nat.cast_le.mpr (sub_band hp).1))) (sum_log_primes_le (by positivity) _ prime ?_)
    intro p hp
    exact_mod_cast (sub_band hp).2.le
  have hcount : ((piece n Y i).card : ℝ) ≤ Y / 2 := by
    linarith only [hc, mul_le_mul_of_nonneg_left (log_lower d) (Nat.cast_nonneg (piece n Y i).card)]
  calc
    _ ≤ ∑ _p ∈ piece n Y i, (Y : ℝ)⁻¹ :=
      sum_le_sum fun p hp => by
        simpa only [one_div] using one_div_le_one_div_of_le hy (Nat.cast_le.mpr (sub_band hp).1)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ hy]
      linarith only [hcount]

/-- Each retained part defines one actual bin. -/
def bin (d : Large n Y) (i : ↥(kept n Y)) : Bin where
  x := left n Y i.val
  S := piece n Y i.val
  hx := le_trans (by exact_mod_cast (show 1 ≤ Y by have := d.hY; omega)) (left_lo n Y _)
  hm := piece_large d i.property
  hp := prime
  lo p hp := (piece_range d hp).1
  hi p hp := by
    have h : (p : ℝ) ≤ 2 * Y := by exact_mod_cast (sub_band hp).2.le
    exact h.trans (mul_le_mul_of_nonneg_left (left_lo n Y _) (by norm_num))
  small := piece_small d _

theorem bin_hi (i : ↥(kept n Y)) : (bin d i).x ≤ 2 * (Y : ℝ) := by
  obtain ⟨p, hp⟩ := card_pos.mp (bin d i).m_pos
  exact ((bin d i).lo p hp).trans (by exact_mod_cast (sub_band hp).2.le)

theorem bin_fits (i : ↥(kept n Y)) : Fits n (Y : ℝ) (2 * Y) (bin d i) := by
  refine ⟨left_lo _ _ _, fun p hp => ?_, fun p hp => (piece_range d hp).2, ?_⟩
  · exact_mod_cast (sub_band hp).2
  · rw [Bin.cap, div_le_iff₀ (show 0 < ((bin d i).m : ℝ) by exact_mod_cast (bin d i).m_pos)]
    have h := (mem_filter.mp i.property).2
    change (Y : ℝ) ≤ 16 * (n : ℝ) ^ 2 * Real.log Y * (bin d i).m at h
    have hlog : Real.log Y ≤ Real.log (bin d i).x := Real.log_le_log (pos d) (left_lo n Y _)
    have hinc := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog (show 0 ≤ 16 * (n : ℝ) ^ 2 by positivity))
      (Nat.cast_nonneg (bin d i).m)
    linarith only [bin_hi d i, h, hinc]

theorem bin_disjoint (i j : ↥(kept n Y)) (hne : i ≠ j) :
    Disjoint (bin d i).S (bin d j).S := by
  refine disjoint_left.mpr fun p hi hj => hne (Subtype.ext ?_)
  exact (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2

include d in
theorem kept_count :
    (Y : ℝ) ≤ 16 * Real.log Y * (∑ i ∈ kept n Y, ((piece n Y i).card : ℝ)) := by
  let T : ℝ := 16 * (n : ℝ) ^ 2 * Real.log Y
  have htotal : (primes Y).card = ∑ i ∈ range (n ^ 2), (piece n Y i).card :=
    card_eq_sum_card_fiberwise (s := primes Y) (f := index n Y) (t := range (n ^ 2))
      fun _ hp => mem_range.mpr (index_lt d hp)
  have hfull : ((primes Y).card : ℝ) =
      ∑ i ∈ range (n ^ 2), ((piece n Y i).card : ℝ) := by exact_mod_cast htotal
  have hus : T * (primes Y).card ≤
      T * (∑ i ∈ kept n Y, ((piece n Y i).card : ℝ)) + (n : ℝ) ^ 2 * Y := by
    rw [hfull, kept, sum_filter, mul_sum, mul_sum]
    have hy : (n : ℝ) ^ 2 * Y = ∑ _i ∈ range (n ^ 2), (Y : ℝ) := by
      rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_pow]
    rw [hy, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    split
    · exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    · next h =>
      rw [mul_zero, zero_add]
      exact (not_le.mp h).le
  have hn := npos d
  apply le_of_mul_le_mul_left _ (pow_pos hn 2)
  unfold T at hus
  linarith only [hus, mul_le_mul_of_nonneg_left (Sieve.prime_count d.hY)
    (show (0 : ℝ) ≤ (n : ℝ) ^ 2 by positivity)]

theorem mass_lower :
    1 / (32 * Real.log Y) ≤ ∑ i : ↥(kept n Y), (bin d i).mass := by
  have hy := pos d
  have hl : 0 < Real.log Y := by linarith only [log_lower d]
  have hcount : (∑ i ∈ kept n Y, ((piece n Y i).card : ℝ)) ≤
      2 * (Y : ℝ) * (∑ i : ↥(kept n Y), (bin d i).mass) := by
    rw [← sum_coe_sort, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h := mul_le_mul_of_nonneg_right (bin_hi d i) (bin d i).mass_pos.le
    rw [Bin.mass, mul_div_cancel₀ _ (bin d i).x_pos.ne'] at h
    exact h
  rw [div_le_iff₀ (by positivity : 0 < 32 * Real.log Y)]
  apply le_of_mul_le_mul_left _ hy
  linarith only [kept_count d, mul_le_mul_of_nonneg_left hcount hl.le]

include d in
theorem exists_slot :
    ∃ s : Slot, 1 / (32 * Real.log Y) ≤ s.V ∧ Admissible n (Y : ℝ) (2 * Y) s := by
  have hl : 0 < Real.log Y := by linarith only [log_lower d]
  have h := mass_lower d
  obtain ⟨s, hs, hf⟩ := pack (bin d) (bin_disjoint d) (bin_fits d)
    (lt_of_lt_of_le (by positivity) h)
  exact ⟨s, h.trans_eq hs.symm, hf⟩

end Shell
end Chowla.Bins
