/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Sequences
public import LeanPool.TopologyByExample.Operators.OpenExtension
public import LeanPool.TopologyByExample.Theorems.CompactHausdorffProperties
public import LeanPool.TopologyByExample.Theorems.PolishSpacesProperties

/-!
# Sharpenings and Counterexamples from Open-Problem Triage Batch 5

This module formalizes four knock-out results surfaced in Batch 5:

1. `not_separable_countableDenseHomogeneous`: every non-separable space is vacuously countable
   dense homogeneous (knocking out four `homeomorphism-groups` CDH frontier pairs).
2. `separable_cdh_t0Space`: every separable countable dense homogeneous space is `T₀`.
3. `openExtension_hereditarilyParacompactSpace`: if `X` is hereditarily paracompact, then so is
   `OpenExtension X`.
4. `openExtension_frechetUrysohn_reflects`: if `OpenExtension X` is Fréchet–Urysohn, then so is
   `X` (together with `3`, knocking out `compact, hereditarily-paracompact => frechet-urysohn`
   without `T₂` via `open-extension(arens-fort)`).

This file was written by Antigravity (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample

/-! ## 1. Non-separable spaces are vacuously countable dense homogeneous -/

/-- Every non-separable space is vacuously countable dense homogeneous. -/
theorem not_separable_countableDenseHomogeneous {X : Type*} [TopologicalSpace X]
    (h : ¬ SeparableSpace X) : CountableDenseHomogeneousSpace X where
  out D₁ _ hD₁c hD₁d _ _ := (h ⟨⟨D₁, hD₁c, hD₁d⟩⟩).elim

/-! ## 2. Separable countable dense homogeneous spaces are `T₀` -/

/-- Every separable countable dense homogeneous space is `T₀`. -/
theorem separable_cdh_t0Space {X : Type*} [TopologicalSpace X]
    [SeparableSpace X] [CountableDenseHomogeneousSpace X] : T0Space X := by
  classical
  refine ⟨fun x y hxy ↦ ?_⟩
  by_contra hne
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense X
  -- Choose one representative from each `Inseparable`-class meeting `D`.
  let cls (z : X) : Set X := {w : X | Inseparable w z}
  let reps : Set (Set X) := (fun d : D ↦ cls d.val) '' univ
  have hrep_ne : ∀ C ∈ reps, (C ∩ D).Nonempty := by
    rintro C ⟨d, -, rfl⟩
    exact ⟨d.val, Inseparable.refl d.val, d.property⟩
  let pick : ∀ C : Set X, C ∈ reps → X := fun C hC ↦ (hrep_ne C hC).choose
  let D₁ : Set X := {z : X | ∃ (C : Set X) (hC : C ∈ reps), z = pick C hC}
  have hD₁_sub : D₁ ⊆ D := by
    rintro z ⟨C, hC, rfl⟩
    exact (hrep_ne C hC).choose_spec.2
  have hD₁c : D₁.Countable := hDc.mono hD₁_sub
  have hD₁d : Dense D₁ := by
    rw [dense_iff_inter_open]
    intro U hUo hUne
    obtain ⟨d, hdU, hdD⟩ := dense_iff_inter_open.mp hDd U hUo hUne
    have hmem : cls d ∈ reps := ⟨⟨d, hdD⟩, trivial, rfl⟩
    let p := pick (cls d) hmem
    have hp_insep : Inseparable p d := (hrep_ne (cls d) hmem).choose_spec.1
    have hpU : p ∈ U := (hp_insep.mem_open_iff hUo).mpr hdU
    exact ⟨p, hpU, cls d, hmem, rfl⟩
  have hD₁_uniq : ∀ a ∈ D₁, ∀ b ∈ D₁, Inseparable a b → a = b := by
    rintro a ⟨C₁, hC₁, rfl⟩ b ⟨C₂, hC₂, rfl⟩
    obtain ⟨d₁, -, rfl⟩ := hC₁
    obtain ⟨d₂, -, rfl⟩ := hC₂
    intro hab
    have ha : Inseparable (pick (cls d₁.val) ⟨d₁, trivial, rfl⟩) d₁.val :=
      (hrep_ne (cls d₁.val) ⟨d₁, trivial, rfl⟩).choose_spec.1
    have hb : Inseparable (pick (cls d₂.val) ⟨d₂, trivial, rfl⟩) d₂.val :=
      (hrep_ne (cls d₂.val) ⟨d₂, trivial, rfl⟩).choose_spec.1
    have hcls : cls d₁.val = cls d₂.val := by
      ext w
      exact ⟨fun hw ↦ hw.trans (ha.symm.trans (Inseparable.trans hab hb)),
             fun hw ↦ hw.trans (hb.symm.trans (Inseparable.trans hab.symm ha))⟩
    simp only [hcls]
  let D₂ : Set X := D₁ ∪ {x, y}
  have hD₂c : D₂.Countable := hD₁c.union (Set.toFinite {x, y}).countable
  have hD₂d : Dense D₂ := hD₁d.mono subset_union_left
  obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out D₁ D₂ hD₁c hD₁d hD₂c hD₂d
  have hxD₂ : x ∈ D₂ := Or.inr (Or.inl rfl)
  have hyD₂ : y ∈ D₂ := Or.inr (Or.inr rfl)
  rw [← hh] at hxD₂ hyD₂
  obtain ⟨a, haD₁, hax⟩ := hxD₂
  obtain ⟨b, hbD₁, hby⟩ := hyD₂
  have hab_insep : Inseparable a b := by
    have h1 : Inseparable (h.symm x) (h.symm y) := hxy.map h.symm.continuous
    simpa [← hax, ← hby] using h1
  have hab_eq : a = b := hD₁_uniq a haD₁ b hbD₁ hab_insep
  exact hne (by rw [← hax, ← hby, hab_eq])

/-! ## 3–4. `OpenExtension` preserves hereditary paracompactness and reflects Fréchet–Urysohn -/

/-- If `X` is hereditarily paracompact, then so is its open extension `OpenExtension X`. -/
theorem openExtension_hereditarilyParacompactSpace {X : Type*} [TopologicalSpace X]
    (h : HereditarilyParacompactSpace X) : HereditarilyParacompactSpace (OpenExtension X) where
  out S := by
    by_cases hp : OpenExtension.point ∈ S
    · have : CompactSpace S := by
        rw [← isCompact_univ_iff, isCompact_iff_finite_subcover]
        intro ι U hUo hcov
        have hmem : (⟨OpenExtension.point, hp⟩ : S) ∈ ⋃ i, U i := hcov trivial
        obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
        obtain ⟨V, hVo, hVU⟩ := isOpen_induced_iff.mp (hUo i)
        have hpV : OpenExtension.point ∈ V := by
          have : (⟨OpenExtension.point, hp⟩ : S) ∈ Subtype.val ⁻¹' V := hVU.symm ▸ hi
          exact this
        have hVuniv : V = univ := (OpenExtension.isOpen_iff.mp hVo).2 hpV
        refine ⟨{i}, fun z _ ↦ ?_⟩
        simp only [Finset.mem_singleton, iUnion_iUnion_eq_left]
        rw [← hVU, hVuniv]
        trivial
      infer_instance
    · let T : Set X := OpenExtension.some ⁻¹' S
      have : ParacompactSpace T := h.out T
      have hsub : S ⊆ range (OpenExtension.some (X := X)) := by
        intro z hz
        cases z with
        | point => exact (hp hz).elim
        | coe x => exact ⟨x, rfl⟩
      let e : T ≃ₜ S :=
        { toFun := fun x ↦ ⟨OpenExtension.some x.val, x.property⟩
          invFun := fun z ↦ ⟨(hsub z.property).choose, by
            have h := (hsub z.property).choose_spec
            change OpenExtension.some (hsub z.property).choose ∈ S
            rw [h]
            exact z.property⟩
          left_inv := fun x ↦ Subtype.ext (OpenExtension.some_injective
            (hsub (show OpenExtension.some x.val ∈ S from x.property)).choose_spec)
          right_inv := fun z ↦ Subtype.ext (hsub z.property).choose_spec
          continuous_toFun :=
            (OpenExtension.isOpenEmbedding_some.continuous.comp continuous_subtype_val).subtype_mk _
          continuous_invFun := by
            refine Continuous.subtype_mk ?_ _
            rw [OpenExtension.isOpenEmbedding_some.isEmbedding.continuous_iff]
            have hcomp : OpenExtension.some ∘ (fun z : S ↦ (hsub z.property).choose) =
                (Subtype.val : S → OpenExtension X) := by
              funext z
              exact (hsub z.property).choose_spec
            rw [hcomp]
            exact continuous_subtype_val }
      exact (Homeomorph.paracompactSpace_iff e).mp inferInstance

/-- If `OpenExtension X` is Fréchet–Urysohn, then so is `X`. -/
theorem openExtension_frechetUrysohn_reflects {X : Type*} [TopologicalSpace X]
    (h : FrechetUrysohnSpace (OpenExtension X)) : FrechetUrysohnSpace X where
  closure_subset_seqClosure A x hx := by
    have hcl : OpenExtension.some x ∈ closure (OpenExtension.some '' A) := by
      have h1 : OpenExtension.some x ∈ OpenExtension.some '' closure A := ⟨x, hx, rfl⟩
      exact image_closure_subset_closure_image OpenExtension.isOpenEmbedding_some.continuous h1
    obtain ⟨u, huA, huTend⟩ := h.closure_subset_seqClosure
      (OpenExtension.some '' A) hcl
    have hv : ∀ n, ∃ a ∈ A, OpenExtension.some a = u n := fun n ↦ huA n
    choose v hvA hveq using hv
    refine ⟨v, hvA, ?_⟩
    rw [OpenExtension.isOpenEmbedding_some.isEmbedding.tendsto_nhds_iff]
    simpa [Function.comp_def, hveq] using huTend

end TopologyByExample
