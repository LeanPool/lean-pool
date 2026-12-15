/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.ConnectednessExtremes
public import LeanPool.TopologyByExample.Theorems.Metacompactness

/-!
# Shrinking point-finite covers and compactness of ultraconnected metacompact spaces

Every point-finite open cover of a normal space (with no `T₁` assumption) admits an open shrinking
whose closures refine the cover, and hence a closed shrinking. As a consequence, every nonempty
ultraconnected metacompact space has a focal point (a point whose only open neighbourhood is the
whole space), and every ultraconnected metacompact space is compact.

This file was written by Gemini (Google's AI model) working under the direction of David R. MacIver,
who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample

section Shrinking

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

private structure PartialShrinking (U : ι → Set X) where
  dom : Set ι
  val : ι → Set X
  isOpen_val : ∀ i, IsOpen (val i)
  closure_subset : ∀ i ∈ dom, closure (val i) ⊆ U i
  eq_of_notMem : ∀ i, i ∉ dom → val i = U i
  iUnion_eq : ⋃ i, val i = univ

private instance (U : ι → Set X) : PartialOrder (PartialShrinking U) where
  le p q := p.dom ⊆ q.dom ∧ ∀ i ∈ p.dom, q.val i = p.val i
  le_refl p := ⟨Subset.rfl, fun _ _ ↦ rfl⟩
  le_trans p q r hpq hqr := ⟨hpq.1.trans hqr.1, fun i hi ↦ (hqr.2 i (hpq.1 hi)).trans (hpq.2 i hi)⟩
  le_antisymm p q hpq hqp := by
    have hdom : p.dom = q.dom := hpq.1.antisymm hqp.1
    have hval : p.val = q.val := by
      funext i
      by_cases hi : i ∈ p.dom
      · exact (hpq.2 i hi).symm
      · rw [p.eq_of_notMem i hi, q.eq_of_notMem i (hdom ▸ hi)]
    cases p; cases q
    simp only [PartialShrinking.mk.injEq]
    exact ⟨hdom, hval⟩

/-- Every point-finite open cover of a normal space admits an open shrinking whose closures refine
the cover. -/
theorem exists_open_shrinking_of_pointFinite [NormalSpace X]
    (U : ι → Set X) (hUo : ∀ i, IsOpen (U i)) (hU : ⋃ i, U i = univ)
    (hUf : ∀ x, {i | x ∈ U i}.Finite) :
    ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, closure (V i) ⊆ U i) ∧ ⋃ i, V i = univ := by
  classical
  have hchain : ∀ c : Set (PartialShrinking U), IsChain (· ≤ ·) c → BddAbove c := by
    intro c hc
    rcases c.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
    · exact ⟨⟨∅, U, hUo, fun _ h ↦ h.elim, fun _ _ ↦ rfl, hU⟩, by simp⟩
    · let D : Set ι := ⋃ p ∈ c, p.dom
      let f : ι → Set X := fun i ↦ if h : ∃ p ∈ c, i ∈ p.dom then h.choose.val i else U i
      have hf_eq : ∀ p ∈ c, ∀ i ∈ p.dom, f i = p.val i := by
        intro p hp i hi
        have hex : ∃ q ∈ c, i ∈ q.dom := ⟨p, hp, hi⟩
        simp only [f, hex, ↓reduceDIte]
        rcases hc.total hex.choose_spec.1 hp with hle | hle
        · exact (hle.2 i hex.choose_spec.2).symm
        · exact hle.2 i hi
      let hbound : PartialShrinking U := {
        dom := D
        val := f
        isOpen_val := fun i ↦ by
          by_cases h : ∃ p ∈ c, i ∈ p.dom
          · simp only [f, h, ↓reduceDIte]
            exact h.choose.isOpen_val i
          · simp only [f, h, ↓reduceDIte]
            exact hUo i
        closure_subset := fun i hi ↦ by
          obtain ⟨p, hp, hip⟩ := mem_iUnion₂.mp hi
          rw [hf_eq p hp i hip]
          exact p.closure_subset i hip
        eq_of_notMem := fun i hi ↦ by
          have h : ¬ ∃ p ∈ c, i ∈ p.dom := fun ⟨p, hp, hip⟩ ↦ hi (mem_iUnion₂.mpr ⟨p, hp, hip⟩)
          simp only [f, h, ↓reduceDIte]
        iUnion_eq := by
          refine eq_univ_of_forall fun x ↦ ?_
          by_cases hnot : ∃ i, i ∉ D ∧ x ∈ U i
          · obtain ⟨i, hiD, hxi⟩ := hnot
            refine mem_iUnion.mpr ⟨i, ?_⟩
            have h : ¬ ∃ p ∈ c, i ∈ p.dom := fun ⟨p, hp, hip⟩ ↦ hiD (mem_iUnion₂.mpr ⟨p, hp, hip⟩)
            simpa only [f, h, ↓reduceDIte] using hxi
          · push Not at hnot
            have hsub : ∀ s : Finset ι, (∀ i ∈ s, i ∈ D) → ∃ p ∈ c, ∀ i ∈ s, i ∈ p.dom := by
              intro s
              induction s using Finset.induction with
              | empty => intro _; exact ⟨p₀, hp₀, by simp⟩
              | @insert a s ha ih =>
                intro hs
                obtain ⟨p, hp, hps⟩ := ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
                obtain ⟨q, hq, haq⟩ := mem_iUnion₂.mp (hs a (Finset.mem_insert_self a s))
                rcases hc.total hp hq with hle | hle
                · refine ⟨q, hq, fun i hi ↦ ?_⟩
                  rcases Finset.mem_insert.mp hi with rfl | his
                  · exact haq
                  · exact hle.1 (hps i his)
                · refine ⟨p, hp, fun i hi ↦ ?_⟩
                  rcases Finset.mem_insert.mp hi with rfl | his
                  · exact hle.1 haq
                  · exact hps i his
            obtain ⟨p, hp, hpx⟩ := hsub (hUf x).toFinset fun i hi ↦
              by_contra fun hiD ↦ hnot i hiD ((hUf x).mem_toFinset.mp hi)
            obtain ⟨i, hxi⟩ := mem_iUnion.mp (p.iUnion_eq.symm ▸ mem_univ x : x ∈ ⋃ i, p.val i)
            have hip : i ∈ p.dom := by
              by_contra hi'
              have hxU : x ∈ U i := (p.eq_of_notMem i hi') ▸ hxi
              exact hi' (hpx i ((hUf x).mem_toFinset.mpr hxU))
            exact mem_iUnion.mpr ⟨i, (hf_eq p hp i hip).symm ▸ hxi⟩
      }
      exact ⟨hbound, fun p hp ↦
        ⟨fun i hi ↦ mem_iUnion₂.mpr ⟨p, hp, hi⟩, fun i hi ↦ hf_eq p hp i hi⟩⟩
  obtain ⟨m, hm⟩ := zorn_le hchain
  have hdom : ∀ j, j ∈ m.dom := by
    intro j
    by_contra hj
    let W : Set X := ⋃ (i : ι) (_ : i ≠ j), m.val i
    have hWo : IsOpen W := isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ m.isOpen_val i
    have hWsub : Wᶜ ⊆ U j := by
      intro x hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (m.iUnion_eq.symm ▸ mem_univ x : x ∈ ⋃ i, m.val i)
      by_cases hij : i = j
      · subst hij
        exact (m.eq_of_notMem i hj) ▸ hxi
      · exact (hx (mem_iUnion₂.mpr ⟨i, hij, hxi⟩)).elim
    obtain ⟨V, hVo, hWV, hVcl⟩ := normal_exists_closure_subset hWo.isClosed_compl (hUo j) hWsub
    let m' : PartialShrinking U := {
      dom := insert j m.dom
      val := Function.update m.val j V
      isOpen_val := fun i ↦ by
        by_cases hij : i = j
        · subst hij; simpa using hVo
        · simpa [Function.update, hij] using m.isOpen_val i
      closure_subset := fun i hi ↦ by
        rcases mem_insert_iff.mp hi with rfl | him
        · simpa using hVcl
        · have hij : i ≠ j := fun h ↦ hj (h ▸ him)
          simpa [Function.update, hij] using m.closure_subset i him
      eq_of_notMem := fun i hi ↦ by
        have hij : i ≠ j := fun h ↦ hi (h ▸ mem_insert j m.dom)
        have him : i ∉ m.dom := fun h ↦ hi (mem_insert_of_mem j h)
        simpa [Function.update, hij] using m.eq_of_notMem i him
      iUnion_eq := by
        refine eq_univ_of_forall fun x ↦ ?_
        by_cases hxW : x ∈ W
        · obtain ⟨i, hij, hxi⟩ := mem_iUnion₂.mp hxW
          exact mem_iUnion.mpr ⟨i, by simpa [Function.update, hij] using hxi⟩
        · exact mem_iUnion.mpr ⟨j, by simpa using hWV hxW⟩
    }
    have hle : m ≤ m' := ⟨subset_insert j m.dom, fun i hi ↦ by
      have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp [m', Function.update, hij]⟩
    have hge : m' ≤ m := hm hle
    exact hj (hge.1 (mem_insert j m.dom))
  exact ⟨m.val, m.isOpen_val, fun i ↦ m.closure_subset i (hdom i), m.iUnion_eq⟩

/-- Every point-finite open cover of a normal space admits a closed shrinking. -/
theorem exists_closed_shrinking_of_pointFinite [NormalSpace X]
    (U : ι → Set X) (hUo : ∀ i, IsOpen (U i)) (hU : ⋃ i, U i = univ)
    (hUf : ∀ x, {i | x ∈ U i}.Finite) :
    ∃ F : ι → Set X, (∀ i, IsClosed (F i)) ∧ (∀ i, F i ⊆ U i) ∧ ⋃ i, F i = univ := by
  obtain ⟨V, -, hVcl, hVcov⟩ := exists_open_shrinking_of_pointFinite U hUo hU hUf
  refine ⟨fun i ↦ closure (V i), fun _ ↦ isClosed_closure, hVcl, ?_⟩
  exact eq_univ_of_subset (iUnion_mono fun i ↦ subset_closure) hVcov

end Shrinking

section UltraconnectedMetacompact

variable {X : Type*} [TopologicalSpace X]

/-- Every nonempty ultraconnected metacompact space has a focal point, i.e. a point whose only open
neighbourhood is the whole space. -/
theorem exists_focalPoint_of_ultraconnectedSpace_of_metacompactSpace
    [UltraconnectedSpace X] [MetacompactSpace X] [Nonempty X] :
    ∃ p : X, ∀ U : Set X, IsOpen U → p ∈ U → U = univ := by
  classical
  by_contra h
  push Not at h
  choose U hUo hxU hUne using h
  have hUcov : ⋃₀ range U = univ := by
    refine eq_univ_of_forall fun x ↦ mem_sUnion.mpr ⟨U x, mem_range_self x, hxU x⟩
  obtain ⟨V, hVo, hVcov, hVf, hVU⟩ :=
    MetacompactSpace.pointFinite_refinement (range U) (forall_mem_range.mpr hUo) hUcov
  obtain ⟨F, hFc, hFV, hFcov⟩ := exists_closed_shrinking_of_pointFinite
    (fun v : V ↦ (v : Set X)) (fun v ↦ hVo v v.property) (by rwa [← sUnion_eq_iUnion]) hVf
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨v, hx₀v⟩ := mem_iUnion.mp (hFcov.symm ▸ mem_univ x₀ : x₀ ∈ ⋃ v : V, F v)
  have hvne : (v : Set X) ≠ univ := by
    obtain ⟨_, ⟨x, rfl⟩, hvx⟩ := hVU v v.property
    intro hveq
    exact hUne x (eq_univ_of_subset hvx hveq)
  have ⟨y, hyv⟩ : ∃ y, y ∉ (v : Set X) := by
    by_contra! hall
    exact hvne (eq_univ_of_forall hall)
  obtain ⟨z, hzx₀, hzy⟩ := UltraconnectedSpace.closure_inter_closure_nonempty x₀ y
  have hzF : z ∈ F v := closure_minimal (singleton_subset_iff.mpr hx₀v) (hFc v) hzx₀
  have hzv : z ∉ (v : Set X) :=
    closure_minimal (singleton_subset_iff.mpr hyv) (hVo v v.property).isClosed_compl hzy
  exact hzv (hFV v hzF)

/-- Every ultraconnected metacompact space is compact. -/
theorem compactSpace_of_ultraconnectedSpace_of_metacompactSpace
    [UltraconnectedSpace X] [MetacompactSpace X] : CompactSpace X := by
  rcases isEmpty_or_nonempty X with hX | hX
  · infer_instance
  · obtain ⟨p, hp⟩ := exists_focalPoint_of_ultraconnectedSpace_of_metacompactSpace (X := X)
    refine ⟨isCompact_iff_finite_subcover.mpr fun {ι} U hUo hU ↦ ?_⟩
    obtain ⟨i, hpi⟩ := mem_iUnion.mp (hU (mem_univ p))
    refine ⟨{i}, fun x _ ↦ mem_iUnion₂.mpr ⟨i, Finset.mem_singleton_self i, ?_⟩⟩
    rw [hp (U i) (hUo i) hpi]
    exact mem_univ x

end UltraconnectedMetacompact

end TopologyByExample
