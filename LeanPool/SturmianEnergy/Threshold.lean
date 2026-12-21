/-
Copyright (c) 2026 Christian Rolando. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Rolando
-/
/- Modified for Lean Pool. The upstream source is MIT-licensed.
The original MIT copyright and permission notice is reproduced in LeanPool/SturmianEnergy.lean.
-/
module

public import LeanPool.SturmianEnergy.Words
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Sturmian energy — Theorem T3: Exact universal threshold `p = 2`

For every real `1 < p < 2` and every `K : ℕ`, there exists `k ≥ max 2 K` such that
for `s = 3 * k`, `r = 3 * k - 2`:
- `A = Finset.range (3 * k) \ {k - 1, 2 * k - 1} = AStar (3 * k) (3 * k - 2)`
- `B = Finset.range (3 * k) \ {k, 2 * k - 1}` is admissible
- `H p A - H p B = (1 / p) ^ (k - 1) * (2 * (1 / p) - 1 - (1 / p) ^ (k + 1))`
- `H p B < H p A`.
-/

@[expose] public section

namespace SturmianEnergy

/-- The candidate set for the two-hole counterexample family (`s = 3k, r = 3k - 2`). -/
def candA (k : ℕ) : Finset ℕ :=
  Finset.range (3 * k) \ {k - 1, 2 * k - 1}

/-- The competitor set obtained by shifting the first hole one step to the right. -/
def candB (k : ℕ) : Finset ℕ :=
  Finset.range (3 * k) \ {k, 2 * k - 1}

/-- Geometric sum identity for `Fz` on a block of `a`'s, avoiding division by `1 - z`. -/
lemma one_sub_mul_Fz_replicate_a (z : ℝ) (n : ℕ) :
    (1 - z) * Fz z (List.replicate n Letter.a) = 1 - z ^ n := by
  induction n with
  | zero => simp [Fz]
  | succ n ih =>
    rw [List.replicate_succ, Fz]
    simp only [indA]
    calc (1 - z) * (1 + z * Fz z (List.replicate n Letter.a))
        = (1 - z) + z * ((1 - z) * Fz z (List.replicate n Letter.a)) := by ring
      _ = (1 - z) + z * (1 - z ^ n) := by rw [ih]
      _ = 1 - z ^ (n + 1) := by rw [pow_succ']; ring

lemma candA_eq_AStar {k : ℕ} (hk : 2 ≤ k) :
    candA k = AStar (3 * k) (3 * k - 2) := by
  ext x
  simp only [candA, Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
    not_or]
  have hr : 2 ≤ 3 * k - 2 := by omega
  have hrs : 3 * k - 2 ≤ 3 * k := by omega
  by_cases hlast : x = 3 * k - 1
  · subst hlast
    constructor
    · intro _; exact mem_AStar_last
    · intro _; refine ⟨by omega, by omega, by omega⟩
  · constructor
    · rintro ⟨hxlt, hne1, hne2⟩
      rw [mem_AStar_iff_lt (by omega)]
      have hm_eq : 3 * k - 2 - 1 = 3 * (k - 1) := by omega
      rw [hm_eq]
      by_cases h1 : x < k - 1
      · refine ⟨x, by omega, ?_⟩
        have hnum : x * (3 * k) = 3 * (x * k) := by ring
        rw [hnum, Nat.mul_div_mul_left _ _ (by omega : 0 < 3)]
        have hlo : x * (k - 1) ≤ x * k := Nat.mul_le_mul_left x (by omega)
        have hhi : x * k < (x + 1) * (k - 1) := by
          zify [show 1 ≤ k by omega] at h1 ⊢
          nlinarith
        have hge : x ≤ x * k / (k - 1) := (Nat.le_div_iff_mul_le (by omega)).mpr hlo
        have hlt : x * k / (k - 1) < x + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hhi
        omega
      · by_cases h2 : x < 2 * k - 1
        · refine ⟨x - 1, by omega, ?_⟩
          have hx_ge : k ≤ x := by omega
          have hx_le : x ≤ 2 * k - 2 := by omega
          have hnum : (x - 1) * (3 * k) = 3 * ((x - 1) * k) := by ring
          rw [hnum, Nat.mul_div_mul_left _ _ (by omega : 0 < 3)]
          have hlo : x * (k - 1) ≤ (x - 1) * k := by
            zify [show 1 ≤ k by omega, show 1 ≤ x by omega] at hx_ge ⊢
            nlinarith
          have hhi : (x - 1) * k < (x + 1) * (k - 1) := by
            zify [show 1 ≤ k by omega, show 1 ≤ x by omega, show 2 ≤ 2 * k by omega] at hx_le ⊢
            nlinarith
          have hge : x ≤ (x - 1) * k / (k - 1) := (Nat.le_div_iff_mul_le (by omega)).mpr hlo
          have hlt : (x - 1) * k / (k - 1) < x + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hhi
          omega
        · refine ⟨x - 2, by omega, ?_⟩
          have hx_ge : 2 * k ≤ x := by omega
          have hx_le : x ≤ 3 * k - 2 := by omega
          have hnum : (x - 2) * (3 * k) = 3 * ((x - 2) * k) := by ring
          rw [hnum, Nat.mul_div_mul_left _ _ (by omega : 0 < 3)]
          have hlo : x * (k - 1) ≤ (x - 2) * k := by
            zify [show 1 ≤ k by omega, show 2 ≤ x by omega] at hx_ge ⊢
            nlinarith
          have hhi : (x - 2) * k < (x + 1) * (k - 1) := by
            zify [show 1 ≤ k by omega, show 2 ≤ x by omega, show 2 ≤ 3 * k by omega] at hx_le ⊢
            nlinarith
          have hge : x ≤ (x - 2) * k / (k - 1) := (Nat.le_div_iff_mul_le (by omega)).mpr hlo
          have hlt : (x - 2) * k / (k - 1) < x + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hhi
          omega
    · intro hx
      have hxlt : x < 3 * k := Finset.mem_range.mp ((AStar_admissible hr hrs).1 hx)
      rw [mem_AStar_iff_lt (by omega)] at hx
      rcases hx with ⟨i, hi, rfl⟩
      have hm_eq : 3 * k - 2 - 1 = 3 * (k - 1) := by omega
      have hdiv_eq : i * (3 * k) / (3 * k - 2 - 1) = i * k / (k - 1) := by
        rw [hm_eq, show i * (3 * k) = 3 * (i * k) by ring,
          Nat.mul_div_mul_left _ _ (by omega : 0 < 3)]
      rw [hdiv_eq] at hxlt ⊢
      refine ⟨hxlt, ?_, ?_⟩
      · intro hbad
        have hlo : (k - 1) * (k - 1) ≤ i * k := by
          calc (k - 1) * (k - 1) = (i * k / (k - 1)) * (k - 1) := by rw [hbad]
            _ ≤ i * k := Nat.div_mul_le_self _ _
        have hhi : i * k < k * (k - 1) := by
          have := Nat.lt_div_mul_add (a := i * k) (show 0 < k - 1 by omega)
          rw [hbad] at this
          have hsum : (k - 1) * (k - 1) + (k - 1) = k * (k - 1) := by
            zify [show 1 ≤ k by omega]; ring
          omega
        by_cases hik : i ≤ k - 2
        · have : i * k ≤ (k - 2) * k := Nat.mul_le_mul_right k hik
          zify [show 1 ≤ k by omega, show 2 ≤ k by omega] at hlo this
          nlinarith
        · have : (k - 1) * k ≤ i * k := Nat.mul_le_mul_right k (by omega)
          have hcomm : (k - 1) * k = k * (k - 1) := Nat.mul_comm _ _
          omega
      · intro hbad
        have hlo : (2 * k - 1) * (k - 1) ≤ i * k := by
          calc (2 * k - 1) * (k - 1) = (i * k / (k - 1)) * (k - 1) := by rw [hbad]
            _ ≤ i * k := Nat.div_mul_le_self _ _
        have hhi : i * k < (2 * k) * (k - 1) := by
          have := Nat.lt_div_mul_add (a := i * k) (show 0 < k - 1 by omega)
          rw [hbad] at this
          have hsum : (2 * k - 1) * (k - 1) + (k - 1) = (2 * k) * (k - 1) := by
            zify [show 1 ≤ k by omega, show 1 ≤ 2 * k by omega]; ring
          omega
        by_cases hik : i ≤ 2 * k - 3
        · have : i * k ≤ (2 * k - 3) * k := Nat.mul_le_mul_right k hik
          zify [show 1 ≤ k by omega, show 1 ≤ 2 * k by omega, show 3 ≤ 2 * k by omega] at hlo this
          nlinarith
        · have : (2 * k - 2) * k ≤ i * k := Nat.mul_le_mul_right k (by omega)
          have hcomm : (2 * k - 2) * k = (2 * k) * (k - 1) := by
            zify [show 1 ≤ k by omega, show 2 ≤ 2 * k by omega]; ring
          omega

lemma candB_admissible {k : ℕ} (hk : 2 ≤ k) :
    Admissible (3 * k) (3 * k - 2) (candB k) := by
  constructor
  · exact Finset.sdiff_subset
  · unfold candB
    have hsub : ({k, 2 * k - 1} : Finset ℕ) ⊆ Finset.range (3 * k) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_range]
      omega
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_range]
    have hne : k ≠ 2 * k - 1 := by omega
    rw [Finset.card_pair hne]

/-- Word representation of `candA k` as `u.reverse ++ [b, a] ++ w`. -/
lemma wordOfSet_candA {k : ℕ} (hk : 2 ≤ k) :
    wordOfSet (3 * k) (candA k) =
      (List.replicate (k - 1) Letter.a).reverse ++ [Letter.b, Letter.a] ++
        (List.replicate (k - 2) Letter.a ++ [Letter.b] ++ List.replicate k Letter.a) := by
  rw [List.reverse_replicate]
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    have hi : i < 3 * k := by simpa using h1
    rw [wordOfSet_getElem (3 * k) (candA k) i hi]
    simp only [candA, Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton, not_or, hi, true_and]
    by_cases hlt1 : i < k - 1
    · have hne1 : i ≠ k - 1 := by omega
      have hne2 : i ≠ 2 * k - 1 := by omega
      simp [hne1, hne2, List.getElem_append_left, hlt1]
    · by_cases heq1 : i = k - 1
      · subst i
        rw [List.getElem_append_left (by simp)]
        rw [List.getElem_append_right (by simp)]
        simp
      · by_cases heq2 : i = k
        · subst i
          rw [List.getElem_append_left (by simp; omega)]
          rw [List.getElem_append_right (by simp)]
          have hsub : k - (k - 1) = 1 := by omega
          simp [hsub, show k ≠ k - 1 by omega, show k ≠ 2 * k - 1 by omega]
        · rw [List.getElem_append_right (by simp; omega)]
          have hidx :
              i - (List.replicate (k - 1) Letter.a ++ [Letter.b, Letter.a]).length =
                i - (k + 1) := by
            simp; omega
          simp only [hidx]
          by_cases hlt2 : i < 2 * k - 1
          · rw [List.getElem_append_left (by simp; omega)]
            rw [List.getElem_append_left (by simp; omega)]
            simp [show i ≠ k - 1 by omega, show i ≠ 2 * k - 1 by omega]
          · by_cases heq3 : i = 2 * k - 1
            · subst i
              rw [List.getElem_append_left (by simp; omega)]
              rw [List.getElem_append_right (by simp; omega)]
              have hsub : 2 * k - 1 - (k + 1) - (k - 2) = 0 := by omega
              simp [hsub]
            · rw [List.getElem_append_right (by simp; omega)]
              simp [show i ≠ k - 1 by omega, show i ≠ 2 * k - 1 by omega]

/-- Word representation of `candB k` as `u.reverse ++ [b, a].reverse ++ w`. -/
lemma wordOfSet_candB {k : ℕ} (hk : 2 ≤ k) :
    wordOfSet (3 * k) (candB k) =
      (List.replicate (k - 1) Letter.a).reverse ++ [Letter.b, Letter.a].reverse ++
        (List.replicate (k - 2) Letter.a ++ [Letter.b] ++ List.replicate k Letter.a) := by
  rw [List.reverse_replicate]
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    have hi : i < 3 * k := by simpa using h1
    rw [wordOfSet_getElem (3 * k) (candB k) i hi]
    simp only [candB, Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton, not_or, hi, true_and]
    by_cases hlt1 : i < k - 1
    · have hne1 : i ≠ k := by omega
      have hne2 : i ≠ 2 * k - 1 := by omega
      simp [hne1, hne2, List.getElem_append_left, hlt1]
    · by_cases heq1 : i = k - 1
      · subst i
        rw [List.getElem_append_left (by simp)]
        rw [List.getElem_append_right (by simp)]
        simp [show k - 1 ≠ k by omega, show k - 1 ≠ 2 * k - 1 by omega]
      · by_cases heq2 : i = k
        · subst i
          rw [List.getElem_append_left (by simp; omega)]
          rw [List.getElem_append_right (by simp)]
          have hsub : k - (k - 1) = 1 := by omega
          simp [hsub]
        · rw [List.getElem_append_right (by simp; omega)]
          have hidx :
              i - (List.replicate (k - 1) Letter.a ++ [Letter.b, Letter.a].reverse).length =
                i - (k + 1) := by
            simp; omega
          simp only [hidx]
          by_cases hlt2 : i < 2 * k - 1
          · rw [List.getElem_append_left (by simp; omega)]
            rw [List.getElem_append_left (by simp; omega)]
            simp [show i ≠ k by omega, show i ≠ 2 * k - 1 by omega]
          · by_cases heq3 : i = 2 * k - 1
            · subst i
              rw [List.getElem_append_left (by simp; omega)]
              rw [List.getElem_append_right (by simp; omega)]
              have hsub : 2 * k - 1 - (k + 1) - (k - 2) = 0 := by omega
              simp [hsub]
            · rw [List.getElem_append_right (by simp; omega)]
              simp [show i ≠ k by omega, show i ≠ 2 * k - 1 by omega]

/-- Exact energy gap for the two-hole family in Rolando’s Theorem 1.2, equation (3).
`H p (candA k) - H p (candB k) = z^(k - 1) * (2 * z - 1 - z^(k + 1))` with `z = 1 / p`.
This first equality holds in Lean for every real `p`, with totalized division at `p = 0`. -/
theorem two_hole_energy_diff (p : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    H p (candA k) - H p (candB k) =
      (1 / p) ^ (k - 1) * (2 * (1 / p) - 1 - (1 / p) ^ (k + 1)) := by
  set z := (1 : ℝ) / p
  have hA_sub : candA k ⊆ Finset.range (3 * k) := Finset.sdiff_subset
  have hB_sub : candB k ⊆ Finset.range (3 * k) := Finset.sdiff_subset
  rw [← Ez_wordOfSet p hA_sub, ← Ez_wordOfSet p hB_sub]
  rw [wordOfSet_candA hk, wordOfSet_candB hk]
  rw [reflection_identity]
  set u := List.replicate (k - 1) Letter.a
  set w := List.replicate (k - 2) Letter.a ++ [Letter.b] ++ List.replicate k Letter.a
  have hv : Fz z [Letter.b, Letter.a] - Fz z [Letter.b, Letter.a].reverse = z - 1 := by
    simp [Fz, indA]
  have hu : Fz z u = Fz z (List.replicate (k - 2) Letter.a) + z ^ (k - 2) := by
    have hrep : u = List.replicate (k - 2) Letter.a ++ [Letter.a] := by
      have heq : k - 1 = (k - 2) + 1 := by omega
      change List.replicate (k - 1) Letter.a = _
      rw [heq, List.replicate_add, List.replicate_one]
    rw [hrep, Fz_append, Fz_singleton, List.length_replicate, indA, mul_one]
  have hw : Fz z w = Fz z (List.replicate (k - 2) Letter.a) +
      z ^ (k - 1) * Fz z (List.replicate k Letter.a) := by
    change Fz z (List.replicate (k - 2) Letter.a ++ [Letter.b] ++ List.replicate k Letter.a) = _
    rw [List.append_assoc, Fz_append, List.length_replicate]
    simp only [List.singleton_append, Fz, indA, zero_add]
    have hpow : z ^ (k - 2) * (z * Fz z (List.replicate k Letter.a)) =
        z ^ (k - 1) * Fz z (List.replicate k Letter.a) := by
      have heq : k - 1 = (k - 2) + 1 := by omega
      rw [heq, pow_succ]
      ring
    rw [hpow]
  have hgeom := one_sub_mul_Fz_replicate_a z k
  have hpow1 : z * z ^ (k - 2) = z ^ (k - 1) := by
    have heq : k - 1 = (k - 2) + 1 := by omega
    rw [heq, pow_succ']
  rw [hv, hu, hw]
  calc z * (Fz z (List.replicate (k - 2) Letter.a) + z ^ (k - 2) -
        (Fz z (List.replicate (k - 2) Letter.a) + z ^ (k - 1) * Fz z (List.replicate k Letter.a))) *
        (z - 1)
      = (z * z ^ (k - 2)) * (z - 1) +
        z ^ (k - 1) * z * ((1 - z) * Fz z (List.replicate k Letter.a)) := by ring
    _ = z ^ (k - 1) * (z - 1) + z ^ (k - 1) * z * (1 - z ^ k) := by
          rw [hpow1, hgeom]
    _ = z ^ (k - 1) * (2 * z - 1 - z ^ (k + 1)) := by
          rw [pow_succ']
          ring

/-- **Theorem T3 (Exact universal threshold `p = 2`).**
For every real `1 < p < 2` and every `K : ℕ`, there exists `k ≥ max 2 K` such that
for `s = 3 * k` and `r = 3 * k - 2`,
`A = Finset.range (3 * k) \ {k - 1, 2 * k - 1} = AStar (3 * k) (3 * k - 2)`,
`B = Finset.range (3 * k) \ {k, 2 * k - 1}` is admissible, and `H p B < H p A`. -/
theorem theorem_T3 {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (K : ℕ) :
    ∃ k ≥ max 2 K,
      let s := 3 * k
      let r := 3 * k - 2
      let A := Finset.range s \ {k - 1, 2 * k - 1}
      let B := Finset.range s \ {k, 2 * k - 1}
      A = AStar s r ∧ Admissible s r B ∧ H p B < H p A := by
  set z := (1 : ℝ) / p
  have hp0 : 0 < p := by linarith
  have hz_pos : 0 < z := one_div_pos.mpr hp0
  have hz_lt1 : z < 1 := (div_lt_one hp0).mpr hp1
  have hz_gt_half : (1 : ℝ) / 2 < z := one_div_lt_one_div_of_lt hp0 hp2
  have hε : 0 < 2 * z - 1 := by linarith
  have htend : Filter.Tendsto (fun n : ℕ => z ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hz_pos) hz_lt1
  rw [Metric.tendsto_atTop] at htend
  rcases htend (2 * z - 1) hε with ⟨N, hN⟩
  refine ⟨max (max 2 K) N, le_max_left _ _, ?_⟩
  set k := max (max 2 K) N
  have hk2 : 2 ≤ k := le_trans (le_max_left 2 K) (le_max_left _ _)
  have hkN : N ≤ k + 1 := le_trans (le_max_right _ _) (Nat.le_succ k)
  refine ⟨candA_eq_AStar hk2, candB_admissible hk2, ?_⟩
  have hdiff : H p (candA k) - H p (candB k) = z ^ (k - 1) * (2 * z - 1 - z ^ (k + 1)) :=
    two_hole_energy_diff p hk2
  have hdist := hN (k + 1) hkN
  rw [Real.dist_eq, sub_zero, abs_of_pos (pow_pos hz_pos (k + 1))] at hdist
  have hpos : 0 < z ^ (k - 1) * (2 * z - 1 - z ^ (k + 1)) :=
    mul_pos (pow_pos hz_pos (k - 1)) (by linarith)
  change H p (candB k) < H p (candA k)
  linarith

end SturmianEnergy
