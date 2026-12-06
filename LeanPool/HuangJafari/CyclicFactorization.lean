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
import TauCeti.GroupTheory.Subgroup.CyclicExtension

/-! # A relative Hajós step for factorizations of cyclic groups -/

@[expose] public section

open scoped BigOperators NNRat

namespace HuangJafari

private theorem exists_carry_into_subgroup {d n : ℕ} [NeZero d]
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
  let proj := QuotientAddGroup.mk' H
  have hcyclic : IsAddCyclic (ZMod d ⧸ H) :=
    isAddCyclic_of_surjective proj (QuotientAddGroup.mk'_surjective H)
  let k := Nat.card (ZMod d ⧸ H)
  let : NeZero k := ⟨Nat.card_pos.ne'⟩
  let coordinates := (zmodAddCyclicAddEquiv hcyclic).symm
  let χ := ZMod.stdAddChar.compAddMonoidHom (coordinates.toAddMonoidHom.comp proj)
  have hχ_eq_one (x : ZMod d) : χ x = 1 ↔ x ∈ H := by
    change ZMod.stdAddChar (coordinates (proj x)) = 1 ↔ x ∈ H
    rw [← (ZMod.stdAddChar (N := k)).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff,
      ← coordinates.map_zero, coordinates.injective.eq_iff]
    exact QuotientAddGroup.eq_zero_iff x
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
theorem cyclic_hajos_step {d n : ℕ} [NeZero d]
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
  obtain ⟨j, hj_not_J, hβjg_H⟩ := exists_carry_into_subgroup hβ2 hφ_bij J hJ_lt H hHJ
  let base : Subgroup (Multiplicative (ZMod d)) := AddSubgroup.toSubgroup H
  let generator := Multiplicative.ofAdd (g j)
  let H' := AddSubgroup.toSubgroup.symm (base ⊔ Subgroup.zpowers generator)
  have hnormal : generator ∈ Subgroup.normalizer (base : Set (Multiplicative (ZMod d))) := by
    rw [Subgroup.normalizer_eq_top]
    exact Subgroup.mem_top _
  have hbounded (x : ZMod d) : x ∈ H' ↔
      ∃ h : base, ∃ r : Fin (β j), (h : Multiplicative (ZMod d)).toAdd + (r : ℕ) • g j = x :=
    base.mem_sup_zpowers_iff_exists_mul_pow (hβ0 j) hnormal hβjg_H
  refine ⟨j, H', hj_not_J, hβjg_H, ?_⟩
  intro x
  rw [hbounded x]
  constructor
  · rintro ⟨h, r, rfl⟩
    rcases (hHJ (h : Multiplicative (ZMod d)).toAdd).mp h.property with
      ⟨c₀, hc₀_supp, hc₀_sum⟩
    have hc₀_j : (c₀ j : ℕ) = 0 := hc₀_supp j hj_not_J
    let c : ∀ i : Fin n, Fin (β i) := Function.update c₀ j r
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
      have hc₀_erase : ∑ i ∈ Finset.univ.erase j, (c₀ i : ℕ) • g i =
          (h : Multiplicative (ZMod d)).toAdd := by
        rw [← hc₀_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hc₀_j, zero_nsmul, zero_add]
      rw [hrest, hc₀_erase]
      simp only [c, Function.update_self, add_comm]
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
    refine ⟨⟨Multiplicative.ofAdd (∑ i : Fin n, (c₀ i : ℕ) • g i), hc₀_H⟩, c j, ?_⟩
    change (∑ i : Fin n, (c₀ i : ℕ) • g i) + (c j : ℕ) • g j = _
    rw [← Finset.add_sum_erase _ (fun i ↦ (c i : ℕ) • g i) (Finset.mem_univ j)]
    rw [← Finset.add_sum_erase _ (fun i ↦ (c₀ i : ℕ) • g i) (Finset.mem_univ j)]
    have hrest : ∑ i ∈ Finset.univ.erase j, (c i : ℕ) • g i =
        ∑ i ∈ Finset.univ.erase j, (c₀ i : ℕ) • g i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [c₀, Finset.ne_of_mem_erase hi]
    simp only [c₀, ↓reduceIte, zero_nsmul, zero_add, hrest]
    abel

end HuangJafari
