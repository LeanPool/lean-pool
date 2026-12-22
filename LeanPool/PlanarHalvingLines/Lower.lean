/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Definitions

/-! # Halving-line counts and their elementary lower bounds -/

@[expose] public section

namespace Halving

theorem halvingLines_card_le (S : Finset Pt) : (halvingLines S).card ≤ S.card.choose 2 := by
  classical
  unfold halvingLines
  calc _ ≤ (S.powersetCard 2).card := Finset.card_filter_le _ _
    _ = S.card.choose 2 := Finset.card_powersetCard _ _

theorem h_set_bddAbove (n : ℕ) :
    BddAbove {k | ∃ S : Finset Pt, S.card = n ∧ NoThreeCollinear S ∧ (halvingLines S).card =
        k} := by
  refine ⟨n.choose 2, ?_⟩
  rintro k ⟨S, hS, -, rfl⟩
  exact hS ▸ halvingLines_card_le S

/-- The para given by `((t : ℝ), (t : ℝ) ^ 2)`. -/
noncomputable def para (t : ℕ) : Pt := ((t : ℝ), (t : ℝ) ^ 2)
theorem para_injective : Function.Injective para := by
  intro a b hab
  have h1 := congrArg Prod.fst hab
  simp only [para] at h1
  exact_mod_cast h1

theorem orient_para (a b r : ℕ) :
    orient (para a) (para b) (para r) =
      ((b : ℝ) - a) * (((r : ℝ) - a) * ((r : ℝ) - b)) := by
  simp only [orient, para]
  ring

/-- The para set given by `(Finset.range n).image para`. -/
noncomputable def paraSet (n : ℕ) : Finset Pt := (Finset.range n).image para
theorem paraSet_card (n : ℕ) : (paraSet n).card = n := by
  unfold paraSet
  rw [Finset.card_image_of_injective _ para_injective, Finset.card_range]

theorem mem_paraSet {n : ℕ} {p : Pt} : p ∈ paraSet n ↔ ∃ t < n, para t = p := by
  simp [paraSet]

theorem paraSet_noThreeCollinear (n : ℕ) : NoThreeCollinear (paraSet n) := by
  intro p hp q hq r hr hpq hpr hqr
  obtain ⟨a, -, rfl⟩ := mem_paraSet.1 hp
  obtain ⟨b, -, rfl⟩ := mem_paraSet.1 hq
  obtain ⟨c, -, rfl⟩ := mem_paraSet.1 hr
  have hab : a ≠ b := fun h => hpq (h ▸ rfl)
  have hac : a ≠ c := fun h => hpr (h ▸ rfl)
  have hbc : b ≠ c := fun h => hqr (h ▸ rfl)
  rw [orient_para]
  have h1 : (b : ℝ) - a ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab.symm)
  have h2 : (c : ℝ) - a ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hac.symm)
  have h3 : (c : ℝ) - b ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hbc.symm)
  exact mul_ne_zero h1 (mul_ne_zero h2 h3)

theorem card_filter_paraSet (n : ℕ) (P : Pt → Prop) [DecidablePred P] :
    ((paraSet n).filter P).card = ((Finset.range n).filter fun t => P (para t)).card := by
  unfold paraSet
  rw [Finset.filter_image, Finset.card_image_of_injective _ para_injective]

theorem card_pos_side {n a b : ℕ} (hab : a < b) (hb : b < n) :
    ((paraSet n).filter fun r => 0 < orient (para a) (para b) r).card = a + (n - (b + 1)) := by
  rw [card_filter_paraSet]
  have hba : (0 : ℝ) < (b : ℝ) - a := sub_pos.2 (by exact_mod_cast hab)
  have key : ((Finset.range n).filter fun t => 0 < orient (para a) (para b) (para t)) =
      Finset.range a ∪ Finset.Ico (b + 1) n := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico,
      orient_para]
    constructor
    · rintro ⟨ht, hpos⟩
      by_contra hcon
      have h1 : a ≤ t := by omega
      have h2 : t ≤ b := by omega
      have h1' : (a : ℝ) ≤ t := by exact_mod_cast h1
      have h2' : (t : ℝ) ≤ b := by exact_mod_cast h2
      have : ((t : ℝ) - a) * ((t : ℝ) - b) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have : ((b : ℝ) - a) * (((t : ℝ) - a) * ((t : ℝ) - b)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hba.le this
      linarith
    · rintro (ht | ⟨ht1, ht2⟩)
      · refine ⟨by omega, mul_pos hba ?_⟩
        have h1 : (t : ℝ) < a := by exact_mod_cast ht
        have h2 : (t : ℝ) < b := by exact_mod_cast (show t < b by omega)
        exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      · refine ⟨ht2, mul_pos hba ?_⟩
        have h1 : (a : ℝ) < t := by exact_mod_cast (show a < t by omega)
        have h2 : (b : ℝ) < t := by exact_mod_cast (show b < t by omega)
        exact mul_pos (by linarith) (by linarith)
  rw [key, Finset.card_union_of_disjoint, Finset.card_range, Nat.card_Ico]
  rw [Finset.disjoint_left]
  intro t ht ht'
  simp only [Finset.mem_range, Finset.mem_Ico] at ht ht'
  omega

theorem card_neg_side {n a b : ℕ} (hab : a < b) (hb : b < n) :
    ((paraSet n).filter fun r => orient (para a) (para b) r < 0).card = b - a - 1 := by
  rw [card_filter_paraSet]
  have hba : (0 : ℝ) < (b : ℝ) - a := sub_pos.2 (by exact_mod_cast hab)
  have key : ((Finset.range n).filter fun t => orient (para a) (para b) (para t) < 0) =
      Finset.Ioo a b := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo, orient_para]
    constructor
    · rintro ⟨ht, hneg⟩
      by_contra hcon
      have : 0 ≤ ((t : ℝ) - a) * ((t : ℝ) - b) := by
        rcases not_and_or.1 hcon with h | h
        · have h1 : (t : ℝ) ≤ a := by exact_mod_cast (not_lt.1 h)
          have h2 : (t : ℝ) ≤ b := by exact_mod_cast (show t ≤ b by omega)
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        · have h1 : (b : ℝ) ≤ t := by exact_mod_cast (not_lt.1 h)
          have h2 : (a : ℝ) ≤ t := by exact_mod_cast (show a ≤ t by omega)
          exact mul_nonneg (by linarith) (by linarith)
      have := mul_nonneg hba.le this
      linarith
    · rintro ⟨ht1, ht2⟩
      refine ⟨by omega, mul_neg_of_pos_of_neg hba ?_⟩
      have h1 : (a : ℝ) < t := by exact_mod_cast ht1
      have h2 : (t : ℝ) < b := by exact_mod_cast ht2
      exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  rw [key, Nat.card_Ioo]

theorem isHalving_paraSet {m i : ℕ} (hi : i < m) :
    IsHalving (paraSet (m + m)) (para i) (para (i + m)) := by
  refine ⟨mem_paraSet.2 ⟨i, by omega, rfl⟩, mem_paraSet.2 ⟨i + m, by omega, rfl⟩,
    fun h => by have := para_injective h; omega, ?_, ?_⟩
  · rw [card_pos_side (by omega) (by omega), paraSet_card]
    omega
  · rw [card_neg_side (by omega) (by omega), paraSet_card]
    omega

theorem paraSet_halvingLines_card (m : ℕ) : m ≤ (halvingLines (paraSet (m + m))).card := by
  classical
  let f : ℕ → Finset Pt := fun i => {para i, para (i + m)}
  have hsub : (Finset.range m).image f ⊆ halvingLines (paraSet (m + m)) := by
    intro T hT
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hT
    rw [Finset.mem_range] at hi
    have hH := isHalving_paraSet hi
    unfold halvingLines
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨?_, Finset.card_pair hH.2.2.1⟩, para i, para (i + m), rfl, hH⟩
    intro p hp
    rw [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hH.1
    · exact hH.2.1
  have hinj : Set.InjOn f (Finset.range m) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have : para i ∈ f j := hij ▸ (Finset.mem_insert_self _ _)
    rw [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h
    · exact para_injective h
    · have := para_injective h; omega
  calc m = ((Finset.range m).image f).card := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    _ ≤ _ := Finset.card_le_card hsub

theorem h_lower (n : ℕ) (hn : Even n) : n / 2 ≤ h n := by
  obtain ⟨m, rfl⟩ := hn
  have hm : (m + m) / 2 = m := by omega
  rw [hm]
  refine le_trans (paraSet_halvingLines_card m) ?_
  exact le_csSup (h_set_bddAbove (m + m))
    ⟨paraSet (m + m), paraSet_card _, paraSet_noThreeCollinear _, rfl⟩

end Halving
