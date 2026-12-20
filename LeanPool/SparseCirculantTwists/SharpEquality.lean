/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.General

/-! Every opposite pair is indispensable when the size bound is tight. -/

@[expose] public section

noncomputable section
namespace Twist.Sharp

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {m : ℕ} [NeZero m]

omit [NeZero m] in
/-- A connected subset of positive jumps suffices when the other
cosines are nonnegative. -/
theorem stable_of_subgraph {T U : Finset G} {χ : G →+ ZMod m}
    (hU : U ⊆ T) (hc : (cayley U).Connected)
    (hp : ∀ u v, (cayley U).Adj u v → 0 < Real.cos (charAngle χ u - charAngle χ v))
    (hn : ∀ u v, (cayley T).Adj u v → 0 ≤ Real.cos (charAngle χ u - charAngle χ v)) :
    CharStable T χ := by
  intro x hx hs
  obtain ⟨i, j, hij, hne⟩ := edge_variation hc x hx hs
  have nonneg (u v) (hv : v ∈ (cayley T).neighborFinset u) :
      0 ≤ Real.cos (charAngle χ u - charAngle χ v) * (x u - x v) ^ 2 :=
    mul_nonneg (hn u v (((cayley T).mem_neighborFinset _ _).mp hv)) (sq_nonneg _)
  have he : (cayley T).Adj i j := ⟨hij.1, hij.2.imp (fun h => hU h) (fun h => hU h)⟩
  unfold form
  refine div_pos (Finset.sum_pos' (fun u _ => Finset.sum_nonneg (nonneg u))
    ⟨i, Finset.mem_univ _, Finset.sum_pos' (nonneg i) ⟨j,
    ((cayley T).mem_neighborFinset _ _).mpr he, ?_⟩⟩) (by norm_num)
  exact mul_pos (hp _ _ hij) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))

private def box (a : ZMod m) : Fin 4 :=
  ⟨4 * a.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).mpr
    (Nat.mul_lt_mul_of_pos_left a.val_lt (by decide))⟩

private theorem box_positive {a b : ZMod m} (h : box a = box b) :
    0 < Real.cos (angle (a - b)) := by
  have he : 4 * (a * 1).val / m = 4 * (b * 1).val / m := by
    simpa only [box, mul_one] using congrArg Fin.val h
  simpa only [twist, mul_one] using cos_pos_of_box he

private theorem box_three_nonneg {a : ZMod m} (h : box a = 3) :
    0 ≤ Real.cos (angle a) := by
  have he : 4 * a.val / m = 3 := congrArg Fin.val h
  have ht : 3 * (m : ℝ) ≤ 4 * a.val := by
    exact_mod_cast (Nat.le_div_iff_mul_le (NeZero.pos m)).mp he.ge
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have ha : (a.val : ℝ) < m := by exact_mod_cast a.val_lt
  rw [← Real.cos_sub_two_pi]
  apply Real.cos_nonneg_of_mem_Icc
  unfold angle
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hm]
    linarith only [mul_le_mul_of_nonneg_left ht Real.pi_pos.le]
  · rw [sub_le_iff_le_add, div_le_iff₀ hm]
    linarith only [mul_lt_mul_of_pos_left ha Real.pi_pos, mul_pos hm Real.pi_pos]

omit [Fintype G] [DecidableEq G] in
private theorem self_equal {a : G} (ha : -a = a) {χ ψ : G →+ ZMod m}
    (h : (if χ a = 0 then (0 : Fin 2) else 1) = (if ψ a = 0 then 0 else 1)) :
    χ a = ψ a := by
  have he (φ : G →+ ZMod m) (hp : φ a ≠ 0) :
      (φ a).val = m - (φ a).val := by
    have e := ZMod.neg_val (φ a)
    rwa [ite_eq_right hp, ← map_neg, ha] at e
  split_ifs at h with hχ hψ hψ
  · exact hχ.trans hψ.symm
  · contradiction
  · contradiction
  · have h₁ := he χ hχ
    have h₂ := he ψ hψ
    have h₃ := (χ a).val_lt
    have h₄ := (ψ a).val_lt
    apply ZMod.val_injective
    omega

omit [Fintype G] [DecidableEq G] in
private theorem adjacent_of_jump {χ : G →+ ZMod m} {T : Finset G} {P : ℝ → Prop}
    (h : ∀ a ∈ T, P (Real.cos (charAngle χ a))) {u v : G} (e : (cayley T).Adj u v) :
    P (Real.cos (charAngle χ u - charAngle χ v)) := by
  unfold charAngle
  rcases e.2 with ha | ha
  · rw [periodic_sub _ Real.cos_add_two_pi, ← map_sub]
    exact h _ ha
  · rw [← Real.cos_neg, neg_sub, periodic_sub _ Real.cos_add_two_pi, ← map_sub]
    exact h _ ha

/-- A code for the actual character group, with two bits per pair
and one per involution. -/
private def code (J B : Finset G) (ψ : AddChar G ℂ) :
    (↥J → Fin 4) × (↥B → Fin 2) :=
  ((fun i => box (charExponent ψ i.val)),
    fun b => if charExponent ψ b.val = 0 then 0 else 1)

variable {J B : Finset G}

private theorem code_inj (hB : ∀ b ∈ B, -b = b) (hc : (cayley (J ∪ B)).Connected)
    (hn : ∀ χ : G →+ ZMod (Fintype.card G), χ ≠ 0 → ¬CharStable (J ∪ B) χ) :
    Function.Injective (code J B) := by
  intro χ ψ he
  by_contra hne
  let f := charExponent χ - charExponent ψ
  have hf : f ≠ 0 := sub_ne_zero.mpr (fun e => hne (charExponent_injective e))
  apply hn f hf
  apply char_stable_of_positive hc
  suffices h : ∀ a ∈ J ∪ B, 0 < Real.cos (charAngle f a) from
    fun _ _ => adjacent_of_jump (P := fun r => 0 < r) h
  intro a ha
  change 0 < Real.cos (angle (charExponent χ a - charExponent ψ a))
  rcases Finset.mem_union.mp ha with hj | hb
  · exact box_positive (congrFun (congrArg Prod.fst he) ⟨a, hj⟩)
  · have e : charExponent χ a = charExponent ψ a :=
      self_equal (hB a hb) (congrFun (congrArg Prod.snd he) ⟨a, hb⟩)
    simp [e, angle]

private theorem code_surj (hB : ∀ b ∈ B, -b = b) (hc : (cayley (J ∪ B)).Connected)
    (hn : ∀ χ : G →+ ZMod (Fintype.card G), χ ≠ 0 → ¬CharStable (J ∪ B) χ)
    (hs : Fintype.card G = 4 ^ J.card * 2 ^ B.card) :
    Function.Surjective (code J B) := by
  classical
  refine ((Fintype.bijective_iff_injective_and_card _).mpr ⟨code_inj hB hc hn, ?_⟩).2
  rw [AddChar.card_eq, hs, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe]

/-- Tight packing separates each involution from all the other involutions. -/
theorem separate_bit (hB : ∀ b ∈ B, -b = b) (hc : (cayley (J ∪ B)).Connected)
    (hn : ∀ χ : G →+ ZMod (Fintype.card G), χ ≠ 0 → ¬CharStable (J ∪ B) χ)
    (hs : Fintype.card G = 4 ^ J.card * 2 ^ B.card) (i : G) (hi : i ∈ B) :
    ∃ χ : G →+ ZMod (Fintype.card G), χ i ≠ 0 ∧ ∀ b ∈ B, b ≠ i → χ b = 0 := by
  classical
  obtain ⟨ψ, he⟩ := code_surj hB hc hn hs (fun _ => 0, fun a => if a.val = i then 1 else 0)
  let χ := charExponent ψ
  have hb (b : G) (h : b ∈ B) :
      (if χ b = 0 then (0 : Fin 2) else 1) = (if b = i then 1 else 0) :=
    congrFun (congrArg Prod.snd he) ⟨b, h⟩
  refine ⟨χ, ?_, ?_⟩
  · intro e
    have := hb i hi
    simp [e] at this
  · intro b h hne
    by_contra e
    have := hb b h
    simp [hne, e] at this

/-- At equality, removing any one ordinary pair disconnects the graph.
J contains one representative per ordinary pair and B the involutions.
The hypotheses only require the size identity and self - inversion on B. -/
theorem pair_indispensable (hB : ∀ b ∈ B, -b = b) (hc : (cayley (J ∪ B)).Connected)
    (hn : ∀ χ : G →+ ZMod (Fintype.card G), χ ≠ 0 → ¬CharStable (J ∪ B) χ)
    (hs : Fintype.card G = 4 ^ J.card * 2 ^ B.card) (i : G) (hi : i ∈ J) :
    ¬(cayley (J.erase i ∪ B)).Connected := by
  classical
  have surj := code_surj hB hc hn hs
  obtain ⟨ψ, he⟩ := surj ((fun a => if a.val = i then 3 else 0), fun _ => 0)
  let χ := charExponent ψ
  have hj (a : G) (ha : a ∈ J) : box (χ a) = if a = i then 3 else 0 :=
    congrFun (congrArg Prod.fst he) ⟨a, ha⟩
  have hb (b : G) (h : b ∈ B) : χ b = 0 := by
    have e : (if χ b = 0 then (0 : Fin 2) else 1) = 0 :=
      congrFun (congrArg Prod.snd he) ⟨b, h⟩
    split_ifs at e with hh
    · exact hh
    · contradiction
  have h3 : box (χ i) = 3 := by simpa using hj i hi
  have h0 : χ ≠ 0 := by
    intro e
    have h := congrArg Fin.val h3
    simp [e, box] at h
  have hp (a : G) (ha : a ∈ J.erase i ∪ B) : 0 < Real.cos (charAngle χ a) := by
    rcases Finset.mem_union.mp ha with h | h
    · obtain ⟨hne, hm⟩ := Finset.mem_erase.mp h
      have e : box (χ a) = box (0 : ZMod (Fintype.card G)) := by
        simpa [hne, box] using hj a hm
      simpa only [charAngle, sub_zero] using box_positive e
    · simp [charAngle, hb a h, angle]
  have hw (a : G) (ha : a ∈ J ∪ B) : 0 ≤ Real.cos (charAngle χ a) := by
    by_cases h : a = i
    · subst a
      exact box_three_nonneg h3
    apply (hp a ?_).le
    exact Finset.mem_union.mpr ((Finset.mem_union.mp ha).imp
      (fun e => Finset.mem_erase.mpr ⟨h, e⟩) id)
  intro hc'
  exact hn χ h0 (stable_of_subgraph (Finset.union_subset_union (Finset.erase_subset _ _)
    (Finset.Subset.refl _))
    hc' (fun _ _ => adjacent_of_jump (P := fun r => 0 < r) hp)
    (fun _ _ => adjacent_of_jump (P := fun r => 0 ≤ r) hw))

end Twist.Sharp
