/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Prop7_1.Defs

/-! # Numerical bounds in the covering argument -/

@[expose] public section

noncomputable section


namespace Halving
namespace Prop71

open Finset

namespace Asm

open Classical in
theorem cover_arith (G Sg : Finset ℕ) (nn B : ℕ) (hGn : ∀ i ∈ G, i < nn)
    (F : ℕ → ℝ) (hF : ∀ i i', i ≤ i' → i' ≤ nn → F i ≤ F i') (hF0 : 0 ≤ F 0)
    {C14 cs K ν Λ g η a : ℝ} (hcs : 0 ≤ cs) (hΛ : 0 ≤ Λ) (hν : 0 ≤ ν) (hK : 0 ≤ K)
    (hSat : ∀ s ∈ Sg, SatEq714 F (fun i => i ∈ G) B C14 cs s)
    (hbad : ((G \ Sg).card : ℝ) ≤ η * K) (hG : g * K ≤ G.card)
    (hcov : ∀ E : Finset ℕ, (∀ p ∈ E, p + B ≤ nn) → (∀ p ∈ E, ∀ p' ∈ E, p < p' → p + B ≤ p') →
      a ≤ E.card * ((B : ℝ) + 4 * Real.logb 2 B) + ν * K +
        Λ * ((G.filter (fun i => ∀ p ∈ E, ¬ (p ≤ i ∧ i < p + B))).card))
    (ha : a ≤ Λ * K) (hνg : cs * g = 8 * ν) (hη : (Λ + cs) * η ≤ ν / 2)
    (hB1 : (B : ℝ) / 2 ≤ B - C14 - 10 * Real.logb 2 B)
    (hB2 : 2 * (Λ + 4 * ν) * (|C14| + cs + Λ + 14 * Real.logb 2 B) ≤ ν * B) (hBpos : 1 ≤ B) :
    a + 4 * ν * K ≤ F nn := by
  have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hBpos
  have hB0 : (0 : ℝ) < B := by linarith
  have hlogB : 0 ≤ Real.logb 2 (B : ℝ) := Real.logb_nonneg one_lt_two hBR
  obtain ⟨E, hES, hElt, hsep, hcv⟩ := prop7_1_greedy Sg B (fun s hs => (hSat s hs).1) nn
  have hEB : ∀ a ∈ E, B ≤ a := fun a ha => (hSat a (hES ha)).1
  have htel := prop7_1_telescope F nn B hF E nn le_rfl
    (fun a ha => ⟨hEB a ha, (hElt a ha).le⟩) hsep
  have hinc : ∀ a ∈ E, ((B : ℝ) - C14 - 10 * Real.logb 2 B) +
      cs * (((Ico (a - B) a).filter (fun i => i ∈ G)).card : ℝ) ≤ F a - F (a - B) :=
    fun a ha => (hSat a (hES ha)).2
  have hsum := Finset.sum_le_sum hinc
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  set T : ℝ := ∑ a ∈ E, (((Ico (a - B) a).filter (fun i => i ∈ G)).card : ℝ) with hT
  set U := G.filter (fun i => ∀ a ∈ E, ¬ (a - B ≤ i ∧ i < a)) with hUdef
  have hGU : (G.card : ℝ) ≤ U.card + T := by
    have hsub : G ⊆ U ∪ E.biUnion (fun a => (Ico (a - B) a).filter (fun i => i ∈ G)) := by
      intro i hi
      by_cases h : ∀ a ∈ E, ¬ (a - B ≤ i ∧ i < a)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hi, h⟩)
      · push Not at h
        obtain ⟨a, ha, h1, h2⟩ := h
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨a, ha, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1, h2⟩, hi⟩⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_biUnion_le (s := E)
      (t := fun a => (Ico (a - B) a).filter (fun i => i ∈ G))
    have h3 : G.card ≤ U.card + ∑ a ∈ E, ((Ico (a - B) a).filter (fun i => i ∈ G)).card :=
      h1.trans (Nat.add_le_add_left h2 _)
    have h4 : (G.card : ℝ) ≤ (U.card : ℝ) +
        ((∑ a ∈ E, ((Ico (a - B) a).filter (fun i => i ∈ G)).card : ℕ) : ℝ) := by
      exact_mod_cast h3
    rw [hT]
    push_cast at h4
    exact h4
  have hUc : (U.card : ℝ) ≤ η * K + E.card := by
    have hsub : U ⊆ (G \ Sg) ∪ E := by
      intro i hi
      rw [hUdef, Finset.mem_filter] at hi
      by_cases hs : i ∈ Sg
      · rcases hcv i hs (hGn i hi.1) with h | ⟨a, ha, h1, h2⟩
        · exact Finset.mem_union_right _ h
        · exact absurd ⟨h1, h2⟩ (hi.2 a ha)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hi.1, hs⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : (U.card : ℝ) ≤ ((G \ Sg).card : ℝ) + E.card := by exact_mod_cast h1
    linarith
  have hinj : Set.InjOn (fun a => a - B) (E : Set ℕ) := by
    intro a ha b hb h
    have := hEB a ha
    have := hEB b hb
    simp only at h
    omega
  have hcov2 := hcov (E.image (fun a => a - B))
    (by
      intro p hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      have := hEB a ha
      have := hElt a ha
      omega)
    (by
      intro p hp p' hp' hlt
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hp'
      have := hEB a ha
      have := hEB b hb
      have hab : a < b := by omega
      have := hsep a ha b hb hab
      omega)
  have hcardE : ((E.image (fun a => a - B)).card : ℝ) = E.card := by
    rw [Finset.card_image_of_injOn hinj]
  have hUeq : G.filter (fun i => ∀ p ∈ E.image (fun a => a - B), ¬ (p ≤ i ∧ i < p + B)) = U := by
    rw [hUdef]
    apply Finset.filter_congr
    intro i _
    constructor
    · intro h a ha hh
      exact h (a - B) (Finset.mem_image_of_mem _ ha) ⟨hh.1, by have := hEB a ha; omega⟩
    · intro h p hp hh
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      exact h a ha ⟨hh.1, by have := hEB a ha; omega⟩
  rw [hcardE, hUeq] at hcov2
  have hFn : (E.card : ℝ) * ((B : ℝ) - C14 - 10 * Real.logb 2 B) + cs * T ≤ F nn := by
    linarith
  by_cases hbig : (Λ + 4 * ν) * K ≤ F nn
  · linarith
  push Not at hbig
  have hJ0 : (0 : ℝ) ≤ E.card := Nat.cast_nonneg _
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hJB : (E.card : ℝ) * B ≤ 2 * ((Λ + 4 * ν) * K) := by
    have h1 : (E.card : ℝ) * ((B : ℝ) / 2) ≤ (E.card : ℝ) * ((B : ℝ) - C14 - 10 * Real.logb 2 B) :=
      mul_le_mul_of_nonneg_left hB1 hJ0
    have h2 : 0 ≤ cs * T := mul_nonneg hcs hT0
    linarith
  have hM0 : 0 ≤ |C14| + cs + Λ + 14 * Real.logb 2 B := by
    have := abs_nonneg C14
    linarith
  have hJM : (E.card : ℝ) * (|C14| + cs + Λ + 14 * Real.logb 2 B) ≤ ν * K := by
    have h1 : (E.card : ℝ) * B * (|C14| + cs + Λ + 14 * Real.logb 2 B) ≤
        2 * ((Λ + 4 * ν) * K) * (|C14| + cs + Λ + 14 * Real.logb 2 B) :=
      mul_le_mul_of_nonneg_right hJB hM0
    have h2 : 2 * (Λ + 4 * ν) * (|C14| + cs + Λ + 14 * Real.logb 2 B) * K ≤ ν * B * K :=
      mul_le_mul_of_nonneg_right hB2 hK
    have h3 : (E.card : ℝ) * (|C14| + cs + Λ + 14 * Real.logb 2 B) * B ≤ ν * K * B := by
      linarith
    exact le_of_mul_le_mul_right h3 hB0
  have e1 : cs * ((G.card : ℝ) - U.card) ≤ cs * T :=
    mul_le_mul_of_nonneg_left (by linarith) hcs
  have e2 : cs * (g * K) ≤ cs * G.card := mul_le_mul_of_nonneg_left hG hcs
  have e3 : cs * (g * K) = 8 * ν * K := by rw [← mul_assoc, hνg]
  have e4 : (cs + Λ) * (U.card : ℝ) ≤ (cs + Λ) * (η * K + E.card) :=
    mul_le_mul_of_nonneg_left hUc (by linarith)
  have e5 : (E.card : ℝ) * C14 ≤ (E.card : ℝ) * |C14| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hJ0
  have e6 : (Λ + cs) * η * K ≤ ν / 2 * K := mul_le_mul_of_nonneg_right hη hK
  have e7 : 0 ≤ ν * K := mul_nonneg hν hK
  linarith [hFn, hcov2, hJM, e1, e2, e3, e4, e5, e6, e7]

end Asm

end Prop71
end Halving
