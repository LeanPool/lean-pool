/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Defs

/-!
# Occupancy counts

For words `x ∈ (ℤ/mℤ)^n`:

* the cap event `E` (some residue occurs more than `cap` times) has at most
  `m · C(n, cap+1) · m^(n-cap-1)` members, the counting form of (11);
* the words within Hamming distance `T` of a constant number at most `m · 2^n · m^T`, the
  counting form of `P(x ∈ N_m) ≤ m 2^n m^{-(n-T)}`.
-/

@[expose] public section


namespace SharpSingularity

open Finset

variable {n : ℕ}

theorem ncard_eq_card_filter {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    Set.ncard {i | P i} = (univ.filter P).card := by
  have : {i | P i} = ↑(univ.filter P) := by ext; simp
  rw [this, Set.ncard_coe_finset]

/-- Words agreeing with a fixed function on a set `U`. -/
theorem card_agree_on (m : ℕ) [NeZero m] (U : Finset (Fin n)) (f : Fin n → ZMod m) :
    (univ.filter fun x : Fin n → ZMod m => ∀ i ∈ U, x i = f i).card = m ^ (n - U.card) := by
  classical
  -- such words are determined by their values off `U`
  have e : {x : Fin n → ZMod m // ∀ i ∈ U, x i = f i} ≃ ({i // i ∉ U} → ZMod m) :=
    { toFun := fun x i => x.val i.val
      invFun := fun y => ⟨fun i => if h : i ∈ U then f i else y ⟨i, h⟩, fun i hi => by simp [hi]⟩
      left_inv := fun x => by
        ext i
        by_cases h : i ∈ U
        · simp [h, x.property i h]
        · simp [h]
      right_inv := fun y => by
        ext i
        simp [i.property] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, ZMod.card,
    Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

open Classical in
/-- **The cap event, counting form of (11).** -/
theorem card_capExceeded_le (m : ℕ) [NeZero m] (cap : ℕ) :
    (univ.filter fun x : Fin n → ZMod m => CapExceeded cap x).card ≤
      m * (n.choose (cap + 1) * m ^ (n - (cap + 1))) := by
  classical
  have hsub : (univ.filter fun x : Fin n → ZMod m => CapExceeded cap x) ⊆
      (univ : Finset (ZMod m)).biUnion fun a =>
        (powersetCard (cap + 1) (univ : Finset (Fin n))).biUnion fun U =>
          univ.filter fun x : Fin n → ZMod m => ∀ i ∈ U, x i = a := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    obtain ⟨a, ha⟩ := hx
    rw [ncard_eq_card_filter] at ha
    obtain ⟨U, hU, hUc⟩ := exists_subset_card_eq (s := univ.filter fun i => x i = a)
      (n := cap + 1) ha
    simp only [mem_biUnion, mem_univ, true_and, mem_powersetCard, mem_filter]
    exact ⟨a, U, ⟨subset_univ _, hUc⟩, fun i hi => (mem_filter.mp (hU hi)).2⟩
  refine (card_le_card hsub).trans ?_
  refine card_biUnion_le.trans ?_
  refine (sum_le_sum (fun a _ => ?_) :
    _ ≤ ∑ _a : ZMod m, n.choose (cap + 1) * m ^ (n - (cap + 1))).trans
    (le_of_eq (by rw [sum_const, card_univ, ZMod.card, smul_eq_mul]))
  refine card_biUnion_le.trans ?_
  refine le_of_eq ?_
  rw [sum_congr rfl fun U hU => by rw [card_agree_on, (mem_powersetCard.mp hU).2], sum_const,
    card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

open Classical in
/-- **Near-constant words.** -/
theorem card_nearConst_le (m : ℕ) [NeZero m] (T : ℕ) :
    (univ.filter fun x : Fin n → ZMod m => NearConst T x).card ≤ m * (2 ^ n * m ^ T) := by
  classical
  -- a near-constant word is determined by the constant, the exceptional set, and its values
  have hsub : (univ.filter fun x : Fin n → ZMod m => NearConst T x) ⊆
      (univ : Finset (ZMod m)).biUnion fun c =>
        ((univ : Finset (Fin n)).powerset.filter fun U => U.card ≤ T).biUnion fun U =>
          univ.filter fun x : Fin n → ZMod m => ∀ i ∈ univ \ U, x i = c := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    obtain ⟨c, hc⟩ := hx
    rw [ncard_eq_card_filter] at hc
    simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_powerset, mem_sdiff]
    refine ⟨c, univ.filter fun i => x i ≠ c, ⟨subset_univ _, hc⟩, fun i hi => ?_⟩
    simpa using hi
  refine (card_le_card hsub).trans ?_
  refine card_biUnion_le.trans ?_
  refine (sum_le_sum (fun c _ => ?_) : _ ≤ ∑ _c : ZMod m, 2 ^ n * m ^ T).trans
    (le_of_eq (by rw [sum_const, card_univ, ZMod.card, smul_eq_mul]))
  refine card_biUnion_le.trans ?_
  calc ∑ U ∈ (univ : Finset (Fin n)).powerset.filter (fun U => U.card ≤ T),
        (univ.filter fun x : Fin n → ZMod m => ∀ i ∈ univ \ U, x i = c).card
      ≤ ∑ U ∈ (univ : Finset (Fin n)).powerset.filter (fun U => U.card ≤ T), m ^ T := by
        refine sum_le_sum fun U hU => ?_
        rw [card_agree_on, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
        have hUn : U.card ≤ n := by
          simpa using card_le_card (subset_univ U)
        have hUT := (mem_filter.mp hU).2
        rcases Nat.eq_zero_or_pos m with h0 | hpos
        · exact absurd h0 (NeZero.ne m)
        · exact Nat.pow_le_pow_right hpos (by omega)
    _ ≤ 2 ^ n * m ^ T := by
        rw [sum_const, smul_eq_mul]
        refine Nat.mul_le_mul_right _ ?_
        refine (card_filter_le _ _).trans (le_of_eq ?_)
        rw [card_powerset, card_univ, Fintype.card_fin]

end SharpSingularity
