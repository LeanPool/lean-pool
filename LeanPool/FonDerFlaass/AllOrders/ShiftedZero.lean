/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.ShiftedBest
public import LeanPool.FonDerFlaass.AllOrders.ShiftedDefs

/-! # Shifted Zero -/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section

namespace FonDerFlaassV2

variable {V : Type}

open scoped Classical in
theorem noCore_score_nonpos {G : V → V → Prop} {S A B : Finset V} (t : ℤ)
    (hno : ¬hasCore G S t) (hAS : A ⊆ S) (hBS : B ⊆ S) (hd : Disjoint A B)
    (ha : t ≤ (A.card : ℤ)) (hb : t ≤ (B.card : ℤ)) : score G A B t ≤ 0 := by
  by_contra! hp
  have hprod : 0 < ((A.card : ℤ) - t) * ((B.card : ℤ) - t) :=
    (err_nonneg G A B).trans_lt (sub_pos.mp hp)
  have ha' : t < (A.card : ℤ) := by
    by_contra! h
    have he : (A.card : ℤ) - t = 0 := by omega
    rw [he, zero_mul] at hprod
    omega
  have hb' : t < (B.card : ℤ) := by
    by_contra! h
    have he : (B.card : ℤ) - t = 0 := by omega
    rw [he, mul_zero] at hprod
    omega
  exact hno ⟨A, B, hAS, hBS, hd, ha', hb', hp⟩

open scoped Classical in
theorem zeroCore_best {G : V → V → Prop} {S A B : Finset V} (t : ℤ)
    (hno : ¬hasCore G S t) (hz : score G A B t = 0) : bestCore G S A B t := by
  intro X Y hx hy hd htx hty
  have hp := noCore_score_nonpos t hno hx hy hd htx hty
  unfold pot
  rw [hz, mul_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (by omega) hp

open scoped Classical in
private theorem zeroCore_cap_left {G : V → V → Prop} (ho : oriented G)
    {S A B : Finset V} (t α β : ℤ) (hno : ¬hasCore G S t)
    (hAS : A ⊆ S) (hBS : B ⊆ S) (hd : Disjoint A B)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β)
    (hz : score G A B t = 0) (u : V) (hu : u ∈ A) :
    deg (adj G) A u + deg (fun v w => ¬adj G v w) B u ≤ β := by
  by_cases hα0 : α = 0
  · have he : err G A B = 0 := by
      unfold score at hz
      rw [ha, hb, hα0] at hz
      nlinarith only [hz]
    have hJ := coreJ_arcs_adj ho hd
    rw [he, mul_zero] at hJ
    have huU : u ∈ A ∪ B := mem_union_left B hu
    have hle : deg (jj G A B) (A ∪ B) u ≤ arcs (jj G A B) (A ∪ B) :=
      single_le_sum (fun v _ => deg_nonneg (jj G A B) (A ∪ B) v) huU
    rw [hJ, ←coreJ_adj, coreJ_deg_left (adj G) hd hu] at hle
    omega
  · have hec : ((A.erase u).card : ℤ) = (A.card : ℤ) - 1 := by
      have h := card_erase_add_one hu
      omega
    have hp := noCore_score_nonpos t hno ((erase_subset u A).trans hAS) hBS
      (hd.mono_left (erase_subset u A)) (by omega) (by omega)
    rw [score_erase_left ho A B t u hu, hz, hb] at hp
    omega

open scoped Classical in
theorem zeroCore_caps {G : V → V → Prop} (ho : oriented G)
    {S A B : Finset V} (t α β : ℤ) (hno : ¬hasCore G S t)
    (hAS : A ⊆ S) (hBS : B ⊆ S) (hd : Disjoint A B)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β)
    (hz : score G A B t = 0) :
    (∀ u ∈ A, deg (jj G A B) (A ∪ B) u ≤ β) ∧
      (∀ u ∈ B, deg (jj G A B) (A ∪ B) u ≤ α) := by
  constructor
  · intro u hu
    rw [←coreJ_adj, coreJ_deg_left (adj G) hd hu]
    exact zeroCore_cap_left ho t α β hno hAS hBS hd hα hβ ha hb hz u hu
  · intro u hu
    rw [←coreJ_adj, coreJ_deg_right (adj G) hd hu]
    exact zeroCore_cap_left ho t β α hno hBS hAS hd.symm hβ hα hb ha
      (by rw [score_swap]; exact hz) u hu

open scoped Classical in
theorem zeroCore_extend {G : V → V → Prop} (ho : oriented G)
    {A B C : Finset V} (t : ℤ) (hno : ¬hasCore G (A ∪ B ∪ C) t)
    (hd : Disjoint A B) (hc : Disjoint (A ∪ B) C)
    (ha : t ≤ (A.card : ℤ)) (hb : t ≤ (B.card : ℤ)) (hz : score G A B t = 0)
    (U : Finset V) (hu : U ⊆ C) :
    0 ≤ (∑ z ∈ U, 2 * outerDelta (adj G) A B t z) +
      ∑ z ∈ U, ∑ w ∈ U, outerBias (adj G) (outerType (adj G) A B) z w := by
  let P := outerType (adj G) A B
  let X := U.filter P
  let Y := U.filter fun v => ¬P v
  have hx : X ⊆ C := (filter_subset P U).trans hu
  have hy : Y ⊆ C := (filter_subset _ U).trans hu
  have hxy : Disjoint X Y := by
    exact disjoint_left.mpr fun v hv hw => (mem_filter.mp hw).2 (mem_filter.mp hv).2
  have hun : U = X ∪ Y := by
    ext v
    by_cases h : P v <;> simp [X, Y, h]
  have hca := (disjoint_union_left.mp hc).1
  have hcb := (disjoint_union_left.mp hc).2
  have hax := hca.mono_right hx
  have hby := hcb.mono_right hy
  have hup : Disjoint (A ∪ X) (B ∪ Y) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hd, hca.mono_right hy⟩,
      disjoint_union_right.mpr ⟨(hcb.mono_right hx).symm, hxy⟩⟩
  have hsa : A ∪ X ⊆ A ∪ B ∪ C :=
    union_subset (subset_union_left.trans subset_union_left) (hx.trans subset_union_right)
  have hsb : B ∪ Y ⊆ A ∪ B ∪ C :=
    union_subset (subset_union_right.trans subset_union_left) (hy.trans subset_union_right)
  have haf := card_le_card (show A ⊆ A ∪ X from subset_union_left)
  have hbf := card_le_card (show B ⊆ B ∪ Y from subset_union_left)
  have hp := noCore_score_nonpos t hno hsa hsb hup (by omega) (by omega)
  have he := coord_extend_value ho A B U X Y t P (fun _ hz => (mem_filter.mp hz).2)
    (fun _ hz => (mem_filter.mp hz).2) hun hxy hax hby
  rw [hz] at he
  change 0 ≤ (∑ z ∈ U, 2 * (if P z then _ else _)) +
    ∑ z ∈ U, ∑ w ∈ U, (if P z ↔ P w then 1 else - 1) * bit (adj G z w)
  omega

open scoped Classical in
theorem zeroCore_max {G : V → V → Prop} {S : Finset V} (t : ℤ)
    (h : WeakCore G S t) :
    ∃ A B : Finset V, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
      t ≤ (A.card : ℤ) ∧ t ≤ (B.card : ℤ) ∧ 1 ≤ (A.card : ℤ) + B.card - 2 * t ∧
      score G A B t = 0 ∧
      ∀ X Y : Finset V, X ⊆ S → Y ⊆ S → Disjoint X Y →
        t ≤ (X.card : ℤ) → t ≤ (Y.card : ℤ) → score G X Y t = 0 →
        (X.card : ℤ) + Y.card ≤ (A.card : ℤ) + B.card := by
  let Q := (S.powerset ×ˢ S.powerset).filter (fun p =>
    Disjoint p.1 p.2 ∧ t ≤ (p.1.card : ℤ) ∧ t ≤ (p.2.card : ℤ) ∧ score G p.1 p.2 t = 0)
  have hmem (A B : Finset V) : (A, B) ∈ Q ↔
      A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧ t ≤ (A.card : ℤ) ∧ t ≤ (B.card : ℤ) ∧
        score G A B t = 0 := by simp [Q, and_assoc]
  obtain ⟨A, B, ha, hb, hd, hta, htb, hR, hz⟩ := h
  have hab : (A, B) ∈ Q := (hmem A B).mpr ⟨ha, hb, hd, hta, htb, hz⟩
  obtain ⟨⟨X, Y⟩, hxy, hmax⟩ :=
    exists_max_image Q (fun p => (p.1.card : ℤ) + p.2.card) ⟨_, hab⟩
  obtain ⟨hx, hy, hdxy, htx, hty, hzxy⟩ := (hmem X Y).mp hxy
  have hsize := hmax (A, B) hab
  refine ⟨X, Y, hx, hy, hdxy, htx, hty, by dsimp at hsize; omega, hzxy, ?_⟩
  intro A' B' ha' hb' hd' hta' htb' hz'
  exact hmax (A', B') ((hmem A' B').mpr ⟨ha', hb', hd', hta', htb', hz'⟩)

open scoped Classical in
theorem score_insert_left {G : V → V → Prop} (ho : oriented G)
    (A B : Finset V) (t : ℤ) (z : V) (hz : z ∉ A) :
    score G (insert z A) B t = score G A B t -
      (deg (adj G) A z - deg (adj G) B z + t) := by
  have he := score_erase_left ho (insert z A) B t z (mem_insert_self z A)
  have hg : deg (adj G) (insert z A) z = deg (adj G) A z := by
    unfold deg
    rw [sum_insert hz]
    simp [bit, (adj_symm0 ho).1 z]
  rw [erase_insert hz, hg] at he
  have hd := coord_deg_compl (adj G) B z
  omega

open scoped Classical in
private theorem zeroCore_insert_strict {G : V → V → Prop} (ho : oriented G)
    {S A B : Finset V} (t : ℤ) (hno : ¬hasCore G S t)
    (hAS : A ⊆ S) (hBS : B ⊆ S) (hd : Disjoint A B)
    (ha : t ≤ (A.card : ℤ)) (hb : t ≤ (B.card : ℤ)) (hz : score G A B t = 0)
    (hmax : ∀ X Y : Finset V, X ⊆ S → Y ⊆ S → Disjoint X Y →
      t ≤ (X.card : ℤ) → t ≤ (Y.card : ℤ) → score G X Y t = 0 →
      (X.card : ℤ) + Y.card ≤ (A.card : ℤ) + B.card)
    (z : V) (hzS : z ∈ S) (hzA : z ∉ A) (hzB : z ∉ B) :
    1 ≤ deg (adj G) A z - deg (adj G) B z + t := by
  have hsub : insert z A ⊆ S := insert_subset hzS hAS
  have hdis : Disjoint (insert z A) B := disjoint_insert_left.mpr ⟨hzB, hd⟩
  have hcard : ((insert z A).card : ℤ) = (A.card : ℤ) + 1 := by
    rw [card_insert_of_notMem hzA, Nat.cast_add, Nat.cast_one]
  have hp := noCore_score_nonpos t hno hsub hBS hdis (by omega) hb
  have hne : score G (insert z A) B t ≠ 0 := by
    intro he
    have hm := hmax (insert z A) B hsub hBS hdis (by omega) hb he
    omega
  have he := score_insert_left ho A B t z hzA
  rw [hz] at he
  omega

open scoped Classical in
theorem zeroCore_delta_strict {G : V → V → Prop} (ho : oriented G)
    {S A B : Finset V} (t : ℤ) (hno : ¬hasCore G S t)
    (hAS : A ⊆ S) (hBS : B ⊆ S) (hd : Disjoint A B)
    (ha : t ≤ (A.card : ℤ)) (hb : t ≤ (B.card : ℤ)) (hz : score G A B t = 0)
    (hmax : ∀ X Y : Finset V, X ⊆ S → Y ⊆ S → Disjoint X Y →
      t ≤ (X.card : ℤ) → t ≤ (Y.card : ℤ) → score G X Y t = 0 →
      (X.card : ℤ) + Y.card ≤ (A.card : ℤ) + B.card)
    (z : V) (hzS : z ∈ S) (hzU : z ∉ A ∪ B) :
    1 ≤ outerDelta (adj G) A B t z := by
  have hzA : z ∉ A := fun h => hzU (mem_union_left B h)
  have hzB : z ∉ B := fun h => hzU (mem_union_right A h)
  unfold outerDelta
  split
  · exact zeroCore_insert_strict ho t hno hAS hBS hd ha hb hz hmax z hzS hzA hzB
  · apply zeroCore_insert_strict ho t hno hBS hAS hd.symm hb ha
      (by rw [score_swap]; exact hz) ?_ z hzS hzB hzA
    intro X Y hx hy hxy htx hty hzero
    have hh := hmax X Y hx hy hxy htx hty hzero
    omega

end FonDerFlaassV2
