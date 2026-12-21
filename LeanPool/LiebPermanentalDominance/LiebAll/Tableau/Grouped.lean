/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Partitions
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Evaluate
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Cell

/-! # Rounded short-support estimates by cycle type -/

public section

namespace Lieb.Tableau
namespace Machine

open Equiv Finset LiebAll.Cycles LiebAll.Cycles.Bands

variable {n l k m H : ℕ} {p : Nat.Partition n} {v : Table}

/-- The upward-rounded contribution of a cycle type with its multiplicity divisor. -/
@[expose] def charge (d : ℕ) (q : List ℕ) (r : ℕ × ℕ) : ℕ :=
  ceilQuot (units * r.1^d) (r.2^d * divisor q)

theorem charge_le (d : ℕ) (q : List ℕ) (r : ℕ × ℕ)
    (hb : ∀ a ∈ q, 2 ≤ a) (hr : 0 < r.2) :
    units * ratio r ^ d ≤ (divisor q : ℝ) * charge d q r := by
  have hd := divisor_pos hb
  rw [mul_comm (divisor q : ℝ), ← div_le_iff₀ (Nat.cast_pos.mpr hd)]
  refine le_trans ?_ (div_le_ceilQuot _ _ (Nat.mul_pos (pow_pos hr d) hd))
  simp only [ratio, div_pow, Nat.cast_mul, Nat.cast_pow, ]
  exact le_of_eq (by ring)

/-- The sum of the charged coefficient bounds over cycle types of the prescribed size. -/
@[expose] def total (m : ℕ) (v : Table) (d k l : ℕ) : ℕ :=
  ((types l k).map fun q => charge d q (bound m v q)).sum

theorem total_sound (hv : Sound p (invRoot n) H H v) (hm : 0 < m) (hmn : m ≤ n)
    (hl : l ≤ H) (hlm : l ≤ m) (d k : ℕ)
    {α : Type} (s : Finset α) (f : α → Perm (Fin l))
    (hf : Function.Injective f) (hd : ∀ i ∈ s, ∀ x, f i x ≠ x)
    (hk : ∀ i ∈ s, k = 0 ∨ (f i).cycleType.card = k) :
    units * ((∑ i ∈ s, charNorm p (hlm.trans hmn) (f i) ^ d) / l.factorial) ≤
      total m v d k l := by
  rw [← mul_div_assoc, mul_sum, total, Nat.cast_list_sum, List.map_map]
  apply group_sum s f hf hd k hk
  · exact fun _ => Nat.cast_nonneg _
  intro i hi q hq hb ht
  have hle := bound_sound hv hm hmn hl hlm (f i) q hq hb ht
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle _)
    (Nat.cast_nonneg _)).trans (charge_le _ _ _ hb (bound_pos hm q (hq.trans_le hlm)))

theorem energy_le_total (hv : Sound p (invRoot n) H H v) (hm : 0 < m) (hmn : m ≤ n)
    (hl : l ≤ H) (hlm : l ≤ m) :
    units * Tableau.mass p l ≤ total m v 2 0 l := by
  rw [Tableau.mass, dite_eq_left (hlm.trans hmn), ← energy_charNorm]
  exact total_sound hv hm hmn hl hlm _ _ _ id Function.injective_id
    (fun _ hi => (mem_filter.mp hi).2) (fun _ _ => Or.inl rfl)

theorem mass_le_total (hv : Sound p (invRoot n) H H v) (hm : 0 < m) (hmn : m ≤ n)
    (hl : l ≤ H) (hlm : l ≤ m) (k : ℕ) :
    units * LiebAll.Cycles.mass l k (charNorm p (hlm.trans hmn)) ≤ total m v 1 k l := by
  have h := total_sound hv hm hmn hl hlm 1 k (univ : Finset (Class (Fin l) k))
    Subtype.val Subtype.val_injective (fun i _ => i.property.1) (fun i _ => Or.inr i.property.2)
  simpa only [LiebAll.Cycles.mass, charNorm, abs_of_nonneg (norm_nonneg _), pow_one] using h

end Machine

end Lieb.Tableau
