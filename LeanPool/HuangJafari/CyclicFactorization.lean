/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

-- Modified for Lean Pool.

module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel

/-! # A relative Hajós step for factorizations of cyclic groups -/

@[expose] public section

open scoped BigOperators NNRat

namespace HuangJafari

private theorem exists_carry_into_subgroup {d n : ℕ} [NeZero d] (hd_pos : 0 < d)
    {β : Fin n → ℕ} (hβ2 : ∀ i : Fin n, 2 ≤ β i)
    {g : Fin n → ZMod d}
    (hφ_bij : Function.Bijective (fun c : (∀ i : Fin n, Fin (β i)) ↦ ∑ i : Fin n, (c i : ℕ) • g i))
    (J : Finset (Fin n)) (hJ_lt : J.card < n)
    (H : AddSubgroup (ZMod d))
    (hHJ : ∀ x : ZMod d, x ∈ H ↔
      ∃ c : (∀ i : Fin n, Fin (β i)), (∀ i ∉ J, (c i : ℕ) = 0) ∧
        (∑ i : Fin n, (c i : ℕ) • g i) = x) :
    ∃ j : Fin n, j ∉ J ∧ β j • g j ∈ H := by
  classical
  have hβ0 : ∀ i : Fin n, 0 < β i := fun i ↦ by have := hβ2 i; omega
  let φ : (∀ i : Fin n, Fin (β i)) → ZMod d := fun c ↦ ∑ i : Fin n, (c i : ℕ) • g i
  have hex_out : ∃ i₀ : Fin n, i₀ ∉ J := by
    by_contra hall
    have hJ_univ : J = Finset.univ := by
      ext i
      simp only [Finset.mem_univ, iff_true]
      by_contra hi
      exact hall ⟨i, hi⟩
    rw [hJ_univ, Finset.card_univ, Fintype.card_fin] at hJ_lt
    omega
  rcases hex_out with ⟨i₀, hi₀_not_J⟩
  let e₀ : ∀ i : Fin n, Fin (β i) :=
    fun i ↦ if i = i₀ then ⟨1, by have := hβ2 i; omega⟩ else ⟨0, hβ0 i⟩
  have he₀_not_H : φ e₀ ∉ H := by
    intro hmem
    rcases (hHJ (φ e₀)).mp hmem with ⟨c, hc0, hceq⟩
    have hc_eq : c = e₀ := hφ_bij.1 hceq
    have hci₀ : (c i₀ : ℕ) = 0 := hc0 i₀ hi₀_not_J
    rw [hc_eq] at hci₀
    simp [e₀] at hci₀
  have h1_not_H : (1 : ZMod d) ∉ H := by
    intro h1
    apply he₀_not_H
    have hall : ∀ x : ZMod d, x ∈ H := fun x ↦ by
      simpa [ZMod.natCast_zmod_val] using H.nsmul_mem h1 x.val
    exact hall (φ e₀)
  have hex_k : ∃ m : ℕ, 0 < m ∧ (m : ZMod d) ∈ H :=
    ⟨d, hd_pos, by simp⟩
  let k : ℕ := Nat.find hex_k
  have hk_pos : 0 < k := (Nat.find_spec hex_k).1
  have hk_mem : (k : ZMod d) ∈ H := (Nat.find_spec hex_k).2
  have hk_iff : ∀ m : ℕ, (m : ZMod d) ∈ H ↔ k ∣ m := by
    intro m
    constructor
    · intro hm
      let r : ℕ := m % k
      have hr_lt : r < k := Nat.mod_lt m hk_pos
      have hdiv : (m / k) • (k : ZMod d) + (r : ZMod d) = (m : ZMod d) := by
        have h1 : k * (m / k) + r = m := Nat.div_add_mod m k
        calc
          (m / k) • (k : ZMod d) + (r : ZMod d)
              = (((m / k) * k + r : ℕ) : ZMod d) := by push_cast; simp [nsmul_eq_mul]
          _ = ((k * (m / k) + r : ℕ) : ZMod d) := by rw [mul_comm]
          _ = (m : ZMod d) := by rw [h1]
      have hr_mem : (r : ZMod d) ∈ H := by
        have hsub : (m : ZMod d) - (m / k) • (k : ZMod d) ∈ H :=
          H.sub_mem hm (H.nsmul_mem hk_mem (m / k))
        have heq : (r : ZMod d) = (m : ZMod d) - (m / k) • (k : ZMod d) := by
          rw [← hdiv, add_sub_cancel_left]
        exact heq ▸ hsub
      have hr0 : r = 0 := by
        by_contra hr_ne
        have hr_pos : 0 < r := by omega
        exact Nat.find_min hex_k hr_lt ⟨hr_pos, hr_mem⟩
      exact Nat.dvd_of_mod_eq_zero hr0
    · rintro ⟨q, rfl⟩
      have hq : ((k * q : ℕ) : ZMod d) = q • (k : ZMod d) := by
        push_cast
        rw [nsmul_eq_mul, mul_comm]
      rw [hq]
      exact H.nsmul_mem hk_mem q
  have hk_dvd_d : k ∣ d := (hk_iff d).mp (by simp)
  let : NeZero k := ⟨hk_pos.ne'⟩
  let quotient := ZMod.castHom hk_dvd_d (ZMod k)
  let χ := ZMod.stdAddChar.compAddMonoidHom quotient.toAddMonoidHom
  have hχ_eq_one (x : ZMod d) : χ x = 1 ↔ x ∈ H := by
    change ZMod.stdAddChar (quotient x) = 1 ↔ x ∈ H
    rw [← (ZMod.stdAddChar (N := k)).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff]
    rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff, hk_iff]
  have hχ_sum (s : Finset (Fin n)) (f : Fin n → ZMod d) :
      χ (∑ a ∈ s, f a) = ∏ a ∈ s, χ (f a) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, χ.map_add_eq_mul, ih, Finset.prod_insert ha]
  have hsum_zero : (∑ x : ZMod d, χ x) = 0 := by
    apply AddChar.sum_eq_zero_iff_ne_zero.mpr
    intro heq
    have hχ1 : χ 1 = 1 := by rw [heq, AddChar.zero_apply]
    exact h1_not_H ((hχ_eq_one 1).mp hχ1)
  have hprod_zero : (∏ i : Fin n, ∑ r : Fin (β i), (χ (g i)) ^ (r : ℕ)) = 0 := by
    rw [Fintype.prod_sum]
    have h1 : (∑ c : (∀ i : Fin n, Fin (β i)), ∏ i : Fin n, (χ (g i)) ^ (c i : ℕ)) =
        ∑ c : (∀ i : Fin n, Fin (β i)), χ (φ c) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      dsimp only [φ]
      rw [hχ_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [χ.map_nsmul_eq_pow]
    rw [h1]
    exact (Fintype.sum_bijective φ hφ_bij _ _ (fun _ ↦ rfl)).trans hsum_zero
  rcases Finset.prod_eq_zero_iff.mp hprod_zero with ⟨j, _, hj_zero⟩
  have hj_not_J : j ∉ J := by
    intro hjJ
    let ej : ∀ i : Fin n, Fin (β i) :=
      fun i ↦ if i = j then ⟨1, by have := hβ2 i; omega⟩ else ⟨0, hβ0 i⟩
    have hej_supp : ∀ i ∉ J, (ej i : ℕ) = 0 := by
      intro i hi
      have hij : i ≠ j := fun h ↦ hi (h ▸ hjJ)
      simp [ej, hij]
    have hej_sum : (∑ i : Fin n, (ej i : ℕ) • g i) = g j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hrest : ∑ i ∈ Finset.univ.erase j, (ej i : ℕ) • g i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        simp [ej, Finset.ne_of_mem_erase hi]
      rw [hrest, add_zero]
      simp [ej]
    have hgj_H : g j ∈ H := (hHJ (g j)).mpr ⟨ej, hej_supp, hej_sum⟩
    have hχgj : χ (g j) = 1 := (hχ_eq_one (g j)).mpr hgj_H
    have hsum_β : (∑ r : Fin (β j), (χ (g j)) ^ (r : ℕ)) = (β j : ℂ) := by
      simp [hχgj]
    rw [hsum_β] at hj_zero
    exact Nat.cast_ne_zero.mpr (by have := hβ2 j; omega) hj_zero
  have hβjg_H : β j • g j ∈ H := by
    have hgeom : (χ (g j)) ^ (β j) - 1 = 0 := by
      rw [← geom_sum_mul (χ (g j)) (β j), ← Fin.sum_univ_eq_sum_range, hj_zero, zero_mul]
    have hpow1 : (χ (g j)) ^ (β j) = 1 := sub_eq_zero.mp hgeom
    exact (hχ_eq_one (β j • g j)).mp (by rw [χ.map_nsmul_eq_pow, hpow1])
  exact ⟨j, hj_not_J, hβjg_H⟩

/-- A digit factorization of a cyclic group can extend a proper subgroup supported on a subset
of the digit positions by one more position whose carry lies in that subgroup. -/
theorem cyclic_hajos_step {d n : ℕ} [NeZero d] (hd_pos : 0 < d)
    {β : Fin n → ℕ} (hβ2 : ∀ i : Fin n, 2 ≤ β i)
    {g : Fin n → ZMod d}
    (hφ_bij : Function.Bijective (fun c : (∀ i : Fin n, Fin (β i)) ↦ ∑ i : Fin n, (c i : ℕ) • g i))
    (J : Finset (Fin n)) (hJ_lt : J.card < n)
    (H : AddSubgroup (ZMod d))
    (hHJ : ∀ x : ZMod d, x ∈ H ↔
      ∃ c : (∀ i : Fin n, Fin (β i)), (∀ i ∉ J, (c i : ℕ) = 0) ∧
        (∑ i : Fin n, (c i : ℕ) • g i) = x) :
    ∃ (j : Fin n) (H' : AddSubgroup (ZMod d)),
      j ∉ J ∧ β j • g j ∈ H ∧
      (∀ x : ZMod d, x ∈ H' ↔
        ∃ c : (∀ i : Fin n, Fin (β i)), (∀ i ∉ insert j J, (c i : ℕ) = 0) ∧
          (∑ i : Fin n, (c i : ℕ) • g i) = x) := by
  classical
  have hβ0 : ∀ i : Fin n, 0 < β i := fun i ↦ by have := hβ2 i; omega
  obtain ⟨j, hj_not_J, hβjg_H⟩ := exists_carry_into_subgroup hd_pos hβ2 hφ_bij J hJ_lt H hHJ
  let H' : AddSubgroup (ZMod d) :=
    { carrier := { x : ZMod d | ∃ h ∈ H, ∃ r : ℕ, x = h + r • g j }
      zero_mem' := ⟨0, H.zero_mem, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨h₁, hh₁, r₁, rfl⟩ ⟨h₂, hh₂, r₂, rfl⟩
        refine ⟨h₁ + h₂, H.add_mem hh₁ hh₂, r₁ + r₂, ?_⟩
        rw [add_nsmul]
        abel
      neg_mem' := by
        rintro _ ⟨h, hh, r, rfl⟩
        let M : ℕ := d * (r + 1)
        have hr_le : r ≤ M := calc
          r ≤ r + 1 := by omega
          _ = 1 * (r + 1) := by ring
          _ ≤ d * (r + 1) := Nat.mul_le_mul_right (r + 1) hd_pos
        have hMg : M • g j = 0 := by
          have hd0 : d • g j = 0 := by simp [nsmul_eq_mul]
          change (d * (r + 1)) • g j = 0
          rw [mul_nsmul, hd0, smul_zero]
        refine ⟨-h, H.neg_mem hh, M - r, ?_⟩
        symm
        apply eq_neg_of_add_eq_zero_left
        have hMr : M - r + r = M := by omega
        calc
          ((-h + (M - r) • g j) + (h + r • g j))
              = (-h + h) + ((M - r) • g j + r • g j) := by abel
          _ = 0 + (M - r + r) • g j := by rw [neg_add_cancel, ← add_nsmul]
          _ = M • g j := by rw [zero_add, hMr]
          _ = 0 := hMg }
  refine ⟨j, H', hj_not_J, hβjg_H, ?_⟩
  intro x
  constructor
  · rintro ⟨h, hh, r, rfl⟩
    let q : ℕ := r / β j
    let rem : ℕ := r % β j
    have hrem_lt : rem < β j := Nat.mod_lt r (hβ0 j)
    have hr_split : r • g j = q • (β j • g j) + rem • g j := by
      conv_lhs => rw [← Nat.div_add_mod r (β j)]
      rw [add_nsmul, mul_nsmul]
    let h₁ : ZMod d := h + q • (β j • g j)
    have hh₁ : h₁ ∈ H := H.add_mem hh (H.nsmul_mem hβjg_H q)
    rcases (hHJ h₁).mp hh₁ with ⟨c₀, hc₀_supp, hc₀_sum⟩
    have hc₀_j : (c₀ j : ℕ) = 0 := hc₀_supp j hj_not_J
    let c : ∀ i : Fin n, Fin (β i) := Function.update c₀ j ⟨rem, hrem_lt⟩
    refine ⟨c, ?_, ?_⟩
    · intro i hi
      have hij : i ≠ j := fun heq ↦ hi (heq ▸ Finset.mem_insert_self j J)
      have hiJ : i ∉ J := fun hm ↦ hi (Finset.mem_insert_of_mem hm)
      simpa [c, hij] using hc₀_supp i hiJ
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hrest : ∑ i ∈ Finset.univ.erase j, (c i : ℕ) • g i =
          ∑ i ∈ Finset.univ.erase j, (c₀ i : ℕ) • g i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [c, Finset.ne_of_mem_erase hi]
      have hc₀_erase : ∑ i ∈ Finset.univ.erase j, (c₀ i : ℕ) • g i = h₁ := by
        rw [← hc₀_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hc₀_j, zero_nsmul, zero_add]
      rw [hrest, hc₀_erase]
      simp only [c, Function.update_self]
      rw [hr_split]
      dsimp [h₁, rem]
      abel
  · rintro ⟨c, hc_supp, rfl⟩
    let c₀ : ∀ i : Fin n, Fin (β i) := fun i ↦ if i = j then ⟨0, hβ0 i⟩ else c i
    have hc₀_supp : ∀ i ∉ J, (c₀ i : ℕ) = 0 := by
      intro i hiJ
      by_cases hij : i = j
      · simp [c₀, hij]
      · have hi_ins : i ∉ insert j J := by simp [hij, hiJ]
        simpa [c₀, hij] using hc_supp i hi_ins
    have hc₀_H : (∑ i : Fin n, (c₀ i : ℕ) • g i) ∈ H :=
      (hHJ _).mpr ⟨c₀, hc₀_supp, rfl⟩
    refine ⟨∑ i : Fin n, (c₀ i : ℕ) • g i, hc₀_H, (c j : ℕ), ?_⟩
    rw [← Finset.add_sum_erase _ (fun i ↦ (c i : ℕ) • g i) (Finset.mem_univ j)]
    rw [← Finset.add_sum_erase _ (fun i ↦ (c₀ i : ℕ) • g i) (Finset.mem_univ j)]
    have hrest : ∑ i ∈ Finset.univ.erase j, (c i : ℕ) • g i =
        ∑ i ∈ Finset.univ.erase j, (c₀ i : ℕ) • g i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [c₀, Finset.ne_of_mem_erase hi]
    simp only [c₀, ↓reduceIte, zero_nsmul, zero_add, hrest]
    abel

end HuangJafari
