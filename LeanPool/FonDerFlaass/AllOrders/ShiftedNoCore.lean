/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.NoCoreBoundary
public import LeanPool.FonDerFlaass.AllOrders.CorePieces
public import LeanPool.FonDerFlaass.AllOrders.ZeroRepair
public import LeanPool.FonDerFlaass.AllOrders.ShiftedShort
public import LeanPool.FonDerFlaass.AllOrders.ShiftedTerminal
public import LeanPool.FonDerFlaass.AllOrders.ZeroComplete

/-! # Shifted No Core -/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section

namespace FonDerFlaassV2

variable {V : Type}

open scoped Classical in
private theorem maxCore_delta {G : V → V → Prop} (ho : oriented G)
    {A B C : Finset V} (t : ℤ) (hno : ¬hasCore G (A ∪ B ∪ C) t)
    (hd : Disjoint A B) (hc : Disjoint (A ∪ B) C)
    (ha : t ≤ (A.card : ℤ)) (hb : t ≤ (B.card : ℤ)) (hz : score G A B t = 0)
    (hmax : ∀ X Y : Finset V, X ⊆ A ∪ B ∪ C → Y ⊆ A ∪ B ∪ C → Disjoint X Y →
      t ≤ (X.card : ℤ) → t ≤ (Y.card : ℤ) → score G X Y t = 0 →
      (X.card : ℤ) + Y.card ≤ (A.card : ℤ) + B.card) :
    ∀ z ∈ C, 1 ≤ outerDelta (adj G) A B t z := by
  intro z hzC
  exact zeroCore_delta_strict ho t hno (subset_union_left.trans subset_union_left)
    (subset_union_right.trans subset_union_left) hd ha hb hz hmax z
    (mem_union_right _ hzC) (fun hu => disjoint_left.mp hc hu hzC)

open scoped Classical in
theorem zeroCore_integral_nonpos {G : V → V → Prop} (ho : oriented G)
    (S : Finset V) (t s : ℤ) (ht : 0 < t) (hs : s = 1 ∨ s = 2)
    (hN : (S.card : ℤ) = 3 * t + 2 * s) (hno : ¬hasCore G S t) (hw : WeakCore G S t) :
    shiftedH3 G S t s ≤ 0 := by
  obtain ⟨A, B, C, α, β, hu, hd, hc, hα, hab, hR, ha, hb, hC, hz, hmax⟩ := zeroCore_pieces t s hN hw
  subst S
  have hβ : 0 ≤ β := by omega
  have hext := zeroCore_extend ho t hno hd hc (by omega) (by omega) hz
  have hE : 0 ≤ shiftedExterior6 (adj G) A B C t α β := by
    rcases hs with rfl | rfl
    · have hdeg (z : V) (hzC : z ∈ C) : deg (adj G) C z ≤ t - 0 := by
        have hh := irreflexive_deg_bound (adj_symm0 ho).1 C z hzC
        omega
      have hh := shiftedExterior_ordinary (adj_symm0 ho) A B C t α β 0 ht hα hβ
        hd ha hb le_rfl hdeg hext
      simpa using hh
    · have hdelta := maxCore_delta ho t hno hd hc (by omega) (by omega) hz hmax
      exact (shiftedExterior_strict (adj_symm0 ho) A B C t α β ht hd ha hb
        hα hab hR (by omega) hdelta hext).1
  exact zeroCore_nonpos ho t s α β ht hno hd hc hα hβ hR ha hb hC hz hE

open scoped Classical in
private theorem zeroCore_boundary_nonpos {G : V → V → Prop} (ho : oriented G)
    {A B C : Finset V} (t s α β : ℤ) (ht : 0 < t) (hno : ¬hasCore G (A ∪ B ∪ C) t)
    (hd : Disjoint A B) (hc : Disjoint (A ∪ B) C)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hR : 1 ≤ α + β)
    (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β)
    (hC : (C.card : ℤ) = t + 2 * s - (α + β)) (hz : score G A B t = 0)
    (hcase : ExteriorTwins G C t ∨
      (α = 1 ∧ β = 4 ∧ 2 ≤ t ∧ (C.card : ℤ) = t + 3)) : shiftedH3 G (A ∪ B ∪ C) t s ≤ 0 := by
  rcases hcase with htwins | hhalf
  · exact zeroCore_ordinary ho t s α β ht hno hd hc hα hβ hR ha hb hC hz
      (exteriorTwins_degree ho t htwins)
  · have hext := zeroCore_extend ho t hno hd hc (by omega) (by omega) hz
    have hE := shiftedExterior_short (adj_symm0 ho) A B C t α β ht hd ha hb
      (Or.inr (Or.inr hhalf)) hext
    exact zeroCore_nonpos ho t s α β ht hno hd hc hα hβ hR ha hb hC hz hE

open scoped Classical in
theorem shifted_noCore_reduction {G : V → V → Prop} (ho : oriented G)
    (S : Finset V) (t s : ℤ) (ht : 0 < t) (hs : s = 1 ∨ s = 2)
    (hN : (S.card : ℤ) = 3 * t + 2 * s) (hno : ¬hasCore G S t) :
    shiftedH3 G S t s ≤ 0 ∧ (shiftedH3 G S t s = 0 → WeakCore G S t) := by
  by_cases hneg : shiftedH3 G S t s < 0
  · exact ⟨hneg.le, fun he => False.elim (by omega)⟩
  rcases no_core_boundary ho S t s ht hs hN hno (by omega) with
    ⟨hzero, hw⟩ | ⟨R, hR, hnoR, hpos, hw⟩ | ⟨d, hdpos, R, hR, hnoR, hpos, A, B, hAS, hBS, hd,
      hAt, hBt, hsize, hz, hcase⟩
  · exact ⟨hzero.le, fun _ => hw⟩
  · have hle := zeroCore_integral_nonpos hR S t s ht hs hN hnoR hw
    omega
  · let _ : DecidableEq (V×ℕ) := Classical.decEq (V×ℕ)
    let C := (S×ˢrange d)\(A ∪ B)
    let α := (A.card : ℤ) - t * d
    let β := (B.card : ℤ) - t * d
    have hu : A ∪ B ∪ C = S×ˢrange d := union_sdiff_of_subset (union_subset hAS hBS)
    have hc : Disjoint (A ∪ B) C := sdiff_disjoint.symm
    have hcard := card_union_of_disjoint hc
    rw [hu, card_union_of_disjoint hd] at hcard
    have hN' : ((S×ˢrange d).card : ℤ) = 3 * (t * d) + 2 * (s * d) := by
      rw [card_product, card_range, Nat.cast_mul, hN]
      ring
    have ht' : 0 < t * (d : ℤ) := mul_pos ht (by exact_mod_cast hdpos)
    have hα : 0 ≤ α := by dsimp [α]; omega
    have hβ : 0 ≤ β := by dsimp [β]; omega
    have hRsize : 1 ≤ α + β := by dsimp [α, β]; omega
    have ha : (A.card : ℤ) = t * d + α := by dsimp [α]; ring
    have hb : (B.card : ℤ) = t * d + β := by dsimp [β]; ring
    have hC : (C.card : ℤ) = t * d + 2 * (s * d) - (α + β) := by omega
    have hno' : ¬hasCore R (A ∪ B ∪ C) (t * d) := by simpa only [hu] using hnoR
    have hcase' : ExteriorTwins R C (t * d) ∨
        (α = 1 ∧ β = 4 ∧ 2 ≤ t * (d : ℤ) ∧ (C.card : ℤ) = t * d + 3) := by
      rcases hcase with htwins | ⟨hd2, hs2, hAc, hBc⟩
      · left
        convert htwins using 1
        ext z
        simp [C]
      · right
        have hdc : (d : ℤ) = 2 := by exact_mod_cast hd2
        simp only [hdc, hs2] at hC ha hb
        refine ⟨by omega, by omega, by omega, ?_⟩
        rw [hdc]
        omega
    have hle := zeroCore_boundary_nonpos hR (t * d) (s * d) α β ht' hno' hd hc
      hα hβ hRsize ha hb hC hz hcase'
    rw [hu] at hle
    omega

open scoped Classical in
theorem zeroCore_integral_deficit {G : V → V → Prop} (ho : oriented G) (hclean : clean G)
    (S : Finset V) (t : ℤ) (ht : 0 < t) (hN : (S.card : ℤ) = 3 * t + 4)
    (hno : ¬hasCore G S t) (hw : WeakCore G S t) (hH : shiftedH3 G S t 2 = 0) :
    2 ≤ deficit G S (t + 2) := by
  obtain ⟨A, B, C, α, β, hu, hd, hc, hα, hab, hR, ha, hb, hC, hz, hmax⟩ :=
    zeroCore_pieces t 2 (by omega) hw
  subst S
  have hβ : 0 ≤ β := by omega
  have hext := zeroCore_extend ho t hno hd hc (by omega) (by omega) hz
  have hdelta := maxCore_delta ho t hno hd hc (by omega) (by omega) hz hmax
  obtain ⟨hE, hstrict⟩ := shiftedExterior_strict (adj_symm0 ho) A B C t α β ht hd ha hb
    hα hab hR (by omega) hdelta hext
  obtain ⟨he, hmix, hm, hZ⟩ := zeroCore_equality ho t 2 α β ht hno hd hc hα hβ hR ha hb hC hz hE hH
  by_cases hC0 : C=∅
  · subst C
    simp only [union_empty] at hno ⊢
    have hR' : α + β = t + 4 := by
      simp only [card_empty, Nat.cast_zero] at hC
      omega
    exact zeroCore_terminal ho hclean hd t α β ht hα hβ ha hb hR' hno hz hm hZ
  · have hp : 0 < (C.card : ℤ) := by
      have hh : C.card ≠ 0 := fun h => hC0 (card_eq_zero.mp h)
      omega
    obtain ⟨hfull, hind⟩ := hstrict he.le
    exact zeroCore_complete ho hclean t α β ht hno hd hc hα hβ hR ha hb (by omega)
      hz hp hmix hm hfull hind

open scoped Classical in
theorem shifted_noCore_bound {G : V → V → Prop} (ho : oriented G) (hclean : clean G)
    (S : Finset V) (t s : ℤ) (ht : 0 < t) (hs : s = 1 ∨ s = 2)
    (hN : (S.card : ℤ) = 3 * t + 2 * s) (hno : ¬hasCore G S t) :
    shiftedH3 G S t s + 3 * s * (s - 1) < 3 * deficit G S (t + s) + 6 := by
  obtain ⟨hle, hweak⟩ := shifted_noCore_reduction ho S t s ht hs hN hno
  have hD := deficit_nonneg G S (t + s)
  rcases hs with rfl | rfl
  · nlinarith only [hle, hD]
  · by_cases hH : shiftedH3 G S t 2 = 0
    · have hD2 := zeroCore_integral_deficit ho hclean S t ht (by omega) hno (hweak hH) hH
      nlinarith only [hH, hD2]
    · have hneg : shiftedH3 G S t 2 < 0 := by omega
      nlinarith only [hneg, hD]

end FonDerFlaassV2
