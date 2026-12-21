/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.FerrersBasic

/-! # Ferrers Nesting -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section

namespace Fdf
variable {V : Type}

open scoped Classical in
/-- The completed out-neighbourhood obtained by including the missing shadow edges to `B`. -/
def fFill (G : V → V → Prop) (B : Finset V) (u : V) : Finset V :=
  B.filter fun b => G u b ∨ ¬ adj G u b

open scoped Classical in
/-- The missing shadow edges from `u` to vertices of `B`. -/
def fGap (G : V → V → Prop) (B : Finset V) (u : V) : Finset V :=
  B.filter fun b => ¬ adj G u b

open scoped Classical in
/-- The intermediate vertices of `B` on two-arc paths from `u` to `v`. -/
def fInv (G : V → V → Prop) (B : Finset V) (u v : V) : Finset V :=
  B.filter fun b => G u b ∧ G b v

open scoped Classical in
theorem ferrers_card_filter {p : V → Prop} [DecidablePred p] (B : Finset V) :
    ((B.filter p).card : ℤ) = ∑ b ∈ B, bit (p b) := by
  calc
    _ = ∑ _b ∈ B.filter p, (1 : ℤ) := by simp
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro b _
      by_cases h : p b <;> simp [h, bit]

open scoped Classical in
theorem ferrers_gap_card (G : V → V → Prop) (B : Finset V) (v : V) :
    ((fGap G B v).card : ℤ) = fMiss G B v :=
  by
    unfold fGap fMiss
    exact ferrers_card_filter (p := fun b => ¬adj G v b) B

open scoped Classical in
theorem ferrers_fill_card (G : V → V → Prop) (B : Finset V) (u : V) :
    ((fFill G B u).card : ℤ) = deg G B u + fMiss G B u := by
  unfold fFill
  rw [ferrers_card_filter (p := fun b => G u b ∨ ¬adj G u b) B]
  unfold deg fMiss
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro b _
  by_cases h : G u b
  · simp [bit, adj, h]
  · simp [bit, h]

open scoped Classical in
theorem ferrers_fill_sdiff_gap (G : V → V → Prop) (B : Finset V) (u v : V) :
    oriented G → u ∉ B → v ∉ B → (∀ b ∈ B, ∀ c ∈ B, ¬ adj G b c) →
    ¬ adj G u v → clean G → (fInv G B u v).Nonempty →
    fFill G B v \ fFill G B u ⊆ fGap G B v := by
  intro ho hu hv hB huv hclean ⟨b, hb⟩ c hc
  have hb' := mem_filter.mp hb
  have hcv := mem_filter.mp (mem_sdiff.mp hc).1
  have hcu : ¬ (G u c ∨ ¬ adj G u c) := by
    intro hh
    exact (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨hcv.1, hh⟩)
  have hcu' : G c u := by
    have hj : adj G u c := by
      by_contra h
      exact hcu (Or.inr h)
    exact hj.resolve_left (fun g => hcu (Or.inl g))
  refine mem_filter.mpr ⟨hcv.1, ?_⟩
  rcases hcv.2 with g | g
  · exfalso
    apply hclean
    have hun : u ≠ v := by
      intro e
      subst v
      exact ho.2 _ _ hb'.2.1 hb'.2.2
    have hbc : b ≠ c := by
      intro ee
      subst c
      exact hcu (Or.inl hb'.2.1)
    exact ⟨u, b, v, c,
      fun h => hu (h.symm ▸ hb'.1), hun, fun h => hu (h.symm ▸ hcv.1),
      fun h => hv (h ▸ hb'.1), hbc, fun h => hv (h.symm ▸ hcv.1),
      hb'.2.1, hb'.2.2, g, hcu',
      fun h => huv (Or.inl h), fun h=>huv (Or.inr h),
      fun h=>hB b hb'.1 c hcv.1 (Or.inl h),
      fun h=>hB b hb'.1 c hcv.1 (Or.inr h)⟩
  · exact g

open scoped Classical in
theorem ferrers_inv_le_gap (G : V → V → Prop) (ho : oriented G) (B : Finset V)
    (u v : V) (hu : u ∉ B) (hv : v ∉ B)
    (hB : ∀ b ∈ B, ∀ c ∈ B, ¬ adj G b c)
    (huv : ¬ adj G u v) (hclean : clean G)
    (hle : deg G B u + fMiss G B u ≤ deg G B v + fMiss G B v) :
    ((fInv G B u v).card : ℤ) ≤ fMiss G B v := by
  classical
  by_cases hne : (fInv G B u v).Nonempty
  · have hsu : fInv G B u v ⊆ fFill G B u \ fFill G B v := by
      intro b hb
      obtain ⟨hb, hub, hbv⟩ := mem_filter.mp hb
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hb, Or.inl hub⟩, ?_⟩
      intro h
      rcases (mem_filter.mp h).2 with hh | hh
      · exact ho.2 _ _ hbv hh
      · exact hh (Or.inr hbv)
    have hsv := ferrers_fill_sdiff_gap G B u v ho hu hv hB huv hclean hne
    have h1 := card_le_card hsu
    have h2 := card_le_card hsv
    have h3 : (fFill G B u).card ≤ (fFill G B v).card := by
      exact_mod_cast (show ((fFill G B u).card : ℤ) ≤ (fFill G B v).card from by
        rwa [ferrers_fill_card, ferrers_fill_card])
    have h4 := card_sdiff_add_card_inter (fFill G B u) (fFill G B v)
    have h5 := card_sdiff_add_card_inter (fFill G B v) (fFill G B u)
    rw [inter_comm (fFill G B v) (fFill G B u)] at h5
    rw [←ferrers_gap_card]
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [card_empty, Nat.cast_zero]
    exact sum_nonneg fun _ _ => bit_nonneg _

end Fdf
