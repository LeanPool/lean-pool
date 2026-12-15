/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Boxes
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Api
import LeanPool.FPPFluctuations.Curvature.Marks.Glue.LocalChange
import LeanPool.FPPFluctuations.Curvature.Found.Change.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Positivity

/-! Compatible combinations of candidate changes with disjoint support and local input
dependence, as required by PF-3 for `planar.tex`, lines 4499–4501. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory Set
open scoped NNReal ENNReal BigOperators

/-- Each compatible choice has at most two boxes per short interval. -/
theorem vmain_choice_card_le {t w R W D : ℝ} {L ℓ K : ℕ} {i₀ y₀ : ℤ}
    {A : Finset (ℕ × ℤ × Fin 2)} (hA : IsChannelChoice t L i₀ y₀ ℓ K w R W D A) :
    A.card ≤ 2 * K := by
  have hm : ∀ a ∈ A, a.1 ∈ Finset.range K :=
    fun a ha => (Finset.mem_product.mp (hA.1 ha)).1
  simpa only [Finset.card_range] using Finset.card_le_mul_card_image_of_maps_to hm 2
    (fun j _ => hA.2.2 j)

/-- Glue one list member, enlarging the support to all edges of the union of its boxes. -/
theorem vmain_glue_member (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {t w R W D : ℝ} {L ℓ K : ℕ} {i₀ y₀ : ℤ} {A : Finset (ℕ × ℤ × Fin 2)}
    (hA : IsChannelChoice t L i₀ y₀ ℓ K w R W D A)
    (ρ : (ℕ × ℤ × Fin 2) → ℝ≥0∞)
    (T : ∀ a, LocalChange (fun _ : Edge 1 => F)
      (edgesWithin L (candidateBox t L i₀ y₀ ℓ K a.1 a.2.1 w R)) (ρ a))
    (hr : ∀ a ∈ A, (T a).ReadsOutside (edgesWithin L (candidateBox t L i₀ y₀ ℓ K a.1 a.2.1 w R))ᶜ)
    (hd : ∀ a ∈ A, (T a).IsDecreasing)
    {B C : ℝ≥0∞} (hB : 1 ≤ B) (hρ : ∀ a ∈ A, ρ a ≤ B) (hC : B ^ (2 * K) ≤ C) :
    let V := ⋃ a ∈ A, candidateBox t L i₀ y₀ ℓ K a.1 a.2.1 w R
    ∃ G : LocalChange (fun _ : Edge 1 => F) (edgesWithin L V) C,
      G.IsDecreasing ∧ G.ReadsOutside (edgesWithin L V)ᶜ ∧
      ∀ (ω : Config 1) (u : Fresh), G.toFun (ω, u) =
        gluedField t L i₀ y₀ ℓ K w R ω
          (fun a => (T a).toFun (ω, freshSlice (Encodable.encode a) u)) A := by
  classical
  let V := ⋃ a ∈ A, candidateBox t L i₀ y₀ ℓ K a.1 a.2.1 w R
  let S (a : ℕ × ℤ × Fin 2) := edgesWithin L (candidateBox t L i₀ y₀ ℓ K a.1 a.2.1 w R)
  let U := ⋃ a ∈ A, S a
  obtain ⟨G, hG, hread, hdec⟩ :=
    exists_localChange_glue A S ρ T hA.2.1 hr
  have hsub : U ⊆ edgesWithin L V := by
    intro e he
    obtain ⟨a, ha, he'⟩ := mem_iUnion₂.mp he
    exact ⟨he'.1, fun z hz => mem_iUnion₂.mpr ⟨a, ha, he'.2 z hz⟩⟩
  let G' := G.mono hsub
  have hbound : ∏ c ∈ A, ρ c ≤ C := calc
    _ ≤ ∏ _ ∈ A, B := Finset.prod_le_prod hρ
    _ = B ^ A.card := Finset.prod_const _
    _ ≤ B ^ (2 * K) := pow_le_pow_right' hB (vmain_choice_card_le hA)
    _ ≤ C := hC
  let G'' : LocalChange (fun _ : Edge 1 => F) (edgesWithin L V) C :=
    { toFun := G'.toFun
      measurable_toFun := G'.measurable_toFun
      apply_of_notMem := G'.apply_of_notMem
      cond_map_le := fun x => (G'.cond_map_le x).trans <| Measure.le_iff.mpr fun M _ => by
        simp only [smul_apply, smul_eq_mul]
        exact mul_le_mul' hbound le_rfl }
  refine ⟨G'', hdec hd, ?_, ?_⟩
  · intro q q' hu hx e he
    change G.toFun q e = G.toFun q' e
    by_cases h : e ∈ U
    · exact hread q q' hu (fun j hj => hx j (fun hj' => hj' (hsub (not_not.mp hj)))) e h
    · rw [G.apply_of_notMem q e h, G.apply_of_notMem q' e h]
      exact hx e (not_not_intro he)
  · intro ω u
    funext e
    change G.toFun (ω, u) e = _
    by_cases h : e ∈ U
    · obtain ⟨a, ha, he⟩ := mem_iUnion₂.mp h
      rw [hG _ a ha e he, gluedField_apply_of_mem _ _ _ _ _ _ _ _ _ _ _ hA.2.1 ha he]
    · rw [G.apply_of_notMem _ e h, gluedField_apply_of_notMem]
      exact fun a ha he => h (mem_iUnion₂.mpr ⟨a, ha, he⟩)

/-- The list of compatible choices has cardinality bounded by the powerset of the candidates. -/
theorem vmain_choice_enumeration {t w R W D : ℝ} {L ℓ K : ℕ} {i₀ y₀ : ℤ} :
    ∃ (N : ℕ) (_e : Fin N ≃ {A : Finset (ℕ × ℤ × Fin 2) //
      IsChannelChoice t L i₀ y₀ ℓ K w R W D A}), N ≤ 2 ^ (channelCands K w W D).card := by
  classical
  let Ch : Set (Finset (ℕ × ℤ × Fin 2)) := {A | IsChannelChoice t L i₀ y₀ ℓ K w R W D A}
  let Cands := channelCands K w W D
  let F := Cands.powerset.filter fun A => A ∈ Ch
  have hF (A) : A ∈ F ↔ A ∈ Ch := by
    simp only [F, Finset.mem_filter, Finset.mem_powerset]
    exact and_iff_right_of_imp fun h => h.1
  let : Fintype Ch := Fintype.ofFinset F hF
  refine ⟨Fintype.card Ch, (Fintype.equivFin Ch).symm, ?_⟩
  rw [Fintype.card_ofFinset F hF, ← Finset.card_powerset]
  exact Finset.card_filter_le _ _

end FPPCurvature
