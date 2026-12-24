/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200Greedy
public import LeanPool.ConservedThermalRegister.C200CarryPacking

/-! # Finite native inner code with uniform carry tolerance and maximal error -/

@[expose] public section

namespace C200.Coding
open Finset U3
variable {d k j : ℕ}

/-- Raw joint-noise probability that a fixed displacement can cause a rival hit
under some allowed carry pair. Rational probabilities are supplied by the
manuscript's approximate finite Gaussian table, not independent report noise. -/
def rivalTable (q : Bundle d k → ℚ) (A : Side d k → Finset (G d)) (H : Finset (Bundle d k))
    (t : G d) : ℚ :=
  ∑ v, if t ∈ hits A (carryDiff H) v then q v else 0

/-- The union failure certificate is computed on the joint raw block alone.
It does not take incoming carries or neighboring block decisions as arguments. -/
def rawBad (c : Fin j → G d) (A : Side d k → Finset (G d)) (H : Finset (Bundle d k))
    (i : Fin j) (v : Bundle d k) : Prop :=
  v 0 ∉ A (differences v) ∨ ∃ z : Fin j, z ≠ i ∧ c z - c i ∈ hits A (carryDiff H) v

instance (c : Fin j → G d) (A : Side d k → Finset (G d)) (H : Finset (Bundle d k)) (i : Fin j)
    (v : Bundle d k) : Decidable (rawBad c A H i v) := by unfold rawBad; infer_instance

/-- Every raw-law failure at a fixed word is bounded by its missed mass plus
the sum of the appropriate joint-law rival risks (one bound per word). -/
theorem rawBad_bound (q : Bundle d k → ℚ) (hq : ∀ v, 0 ≤ q v) (A : Side d k → Finset (G d))
    (H : Finset (Bundle d k)) (c : Fin j → G d) (i : Fin j) :
    (∑ v, if rawBad c A H i v then q v else 0) ≤
      (∑ v, if v 0 ∉ A (differences v) then q v else 0) + wordRisk (rivalTable q A H) c i :=
  by
  let T (v : Bundle d k) (z : Fin j) : ℚ :=
    if i = z then 0 else if c z - c i ∈ hits A (carryDiff H) v then q v else 0
  have tpos (v : Bundle d k) (z : Fin j) : 0 ≤ T v z := by
    dsimp [T]
    split <;>
      first
      | rfl
      | (split <;> simp [hq])
  have bound (v : Bundle d k) :
    (if rawBad c A H i v then q v else 0) ≤
      (if v 0 ∉ A (differences v) then q v else 0) + ∑ z, T v z :=
    by
    have sp := sum_nonneg fun z (_ : z ∈ univ) => tpos v z
    by_cases miss : v 0 ∉ A (differences v)
    · simp [rawBad, miss, sp]
    · simp only [rawBad, miss, false_or, ↓reduceIte, zero_add]
      split
      · rename_i h; obtain ⟨z, ne, hit⟩ := h
        have sm := single_le_sum (f := T v) (fun l _ => tpos v l) (mem_univ z)
        simpa [T, Ne.symm ne, hit] using sm
      · exact sp
  have r := sum_le_sum (s := univ) (fun v _ => bound v)
  rw [sum_add_distrib, sum_comm (f := T)] at r
  have ident (z : Fin j) :
    (∑ v, T v z) = (if i = z then 0 else rivalTable q A H (c z - c i)) := by
    by_cases e : i = z <;> simp [T, e, rivalTable]
  simpa only [ident, wordRisk] using r

/-- End-to-end finite constructive packing bound for the manuscript's two-weight
native carry window. The miss budget is under the finite approximate joint bundle table q, and
any subsequent true-law comparison needs only this one raw union event. -/
theorem inner_code (q : Bundle d k → ℚ) (hq : ∀ v, 0 ≤ q v) (hn : ∑ v, q v = 1)
    (A : Side d k → Finset (G d)) (cap : ℕ) (hc : ∀ s, (A s).card ≤ cap) (J m : ℕ)
    (hm : 0 < m) (g₁ g₂ : G d) :
    let H := vectorWindow k J g₁ g₂
    let W := rivalTable q A H
    let c := scannedBook d W (2 * m)
    let thr := (2 * (m : ℚ) - 1) * (∑ z, W z) / (Fintype.card (G d) : ℚ)
    let keep := retained W c thr
    m ≤ keep.card ∧
      ∀ i ∈ keep,
        (∑ v, if rawBad c A H i v then q v else 0) ≤
            (∑ v, if v 0 ∉ A (differences v) then q v else 0) +
              2 * (2 * (m : ℚ) - 1) * (cap * (4 * J + 1) ^ (2 * (k + 1)) : ℕ) /
                (Fintype.card (G d) : ℚ) ∧
          ∀ v,
            ¬rawBad c A H i v →
              ∀ h ∈ H,
                univ.filter (fun z => c z ∈ hits A H (diagonal (c i) + v + h)) = { i } :=
  by
  let H := vectorWindow k J g₁ g₂
  let W := rivalTable q A H
  let c := scannedBook d W (2 * m)
  have wp (x) : 0 ≤ W x := sum_nonneg fun v _ => by split <;> simp [hq]
  obtain ⟨hc0, hc1⟩ := constructed_half d m hm W wp
  refine ⟨hc0, ?_⟩
  intro i hi
  constructor
  · have u := rawBad_bound q hq A H c i
    have w := hc1 i hi
    have vol := sum_rival_mass q hq hn A (carryDiff H) cap hc
    have card := carry_diff_volume (k := k) J g₁ g₂
    have size : (carryDiff H).card * cap ≤ cap * (4 * J + 1) ^ (2 * (k + 1)) := by
      rw [Nat.mul_comm cap]; exact Nat.mul_le_mul_right _ card
    have cost : (∑ x, W x) ≤ ((cap * (4 * J + 1) ^ (2 * (k + 1)) : ℕ) : ℚ) :=
      vol.trans (by exact_mod_cast size)
    have nn : 0 < (Fintype.card (G d) : ℚ) := by exact_mod_cast Fintype.card_pos
    have mp : (1 : ℚ) ≤ m := by exact_mod_cast hm
    have s : 0 ≤ 2 * (2 * (m : ℚ) - 1) := by linarith
    apply u.trans
    apply add_le_add_right
    apply w.trans
    rw [← mul_div_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left cost s) nn.le
  · intro v hv h hh
    have good := not_or.mp hv
    exact
      unique_accept c A H hh i (by simpa using good.1) (fun z ne hit => good.2 ⟨z, ne, hit⟩)

end C200.Coding
