/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.DeLaVega.Pseudobase
public import LeanPool.TopologyByExample.Theorems.Sapirovskii.Basic

/-!
# Density at most `𝔠` by a closing-off argument

Let `X` be a nonempty compact Hausdorff space of countable tightness in which every point lies in a
closed `G_δ` set contained in the closure of a countable set. Then `X` has a dense subset of at most
`𝔠` points. This is the closing-off argument of Arhangel'skii, van Mill and Ridderbos (their
Theorem 3.5, for `κ = ω`), which replaces de la Vega's elementary submodel.

## Construction

By recursion on `α < ω₁` we build sets `E α` of at most `𝔠` points: `E α` contains a fixed point
`x₀`, the earlier sets `E β`, and, for every finite subfamily `𝒰` of the earlier pseudobase
families `pseudo (closure (E β))` (`β < α`) whose union misses a point, a point outside `⋃ 𝒰`. By
`exists_pseudobase`, `pseudo (closure (E α))` is a family of at most `𝔠` open sets which is a
pseudobase at every point of `closure (E α)`.

The union `Y` of the sets `closure (E α)` is closed by countable tightness and regularity of `ω₁`.
If some `x ∉ Y`, cover the compact set `Y` by finitely many members of the pseudobase families that
miss `x`; they all come from stages before some `γ`, and the point added for them at stage `γ` lies
in `Y` but outside their union, a contradiction. So `Y = X` and `⋃ α, E α` is dense.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public noncomputable section

open Set Filter Function Topology
open Cardinal hiding univ

namespace TopologyByExample.OpenProblems.Solutions.TbeOp0080

/-- `ω₁` has `ℵ₁` elements. -/
theorem mk_omegaOne : #OmegaOne = aleph 1 := by
  change #(Ordinal.omega 1).ToType = _
  rw [mk_toType, Ordinal.card_omega]

variable {X : Type} [TopologicalSpace X]

open Classical in
/-- A family of at most `𝔠` open sets forming a pseudobase at every point of `Y`, if there is one
(and `∅` otherwise). -/
def pseudo (Y : Set X) : Set (Set X) :=
  if h : ∃ 𝓑 : Set (Set X), #𝓑 ≤ 𝔠 ∧ (∀ P ∈ 𝓑, IsOpen P) ∧ ∀ y ∈ Y, IsPseudobaseAt 𝓑 y then
    h.choose
  else ∅

/-- The chosen pseudobase families have at most `𝔠` members. -/
theorem mk_pseudo_le (Y : Set X) : #(pseudo Y) ≤ 𝔠 := by
  unfold pseudo
  split_ifs with h
  · exact h.choose_spec.1
  · simp

/-- The chosen pseudobase families consist of open sets. -/
theorem isOpen_of_mem_pseudo {Y P : Set X} (hP : P ∈ pseudo Y) : IsOpen P := by
  unfold pseudo at hP
  split_ifs at hP with h
  · exact h.choose_spec.2.1 P hP
  · exact absurd hP (notMem_empty P)

/-- The chosen family is a pseudobase at the points of `Y` whenever such a family exists. -/
theorem isPseudobaseAt_pseudo {Y : Set X}
    (h : ∃ 𝓑 : Set (Set X), #𝓑 ≤ 𝔠 ∧ (∀ P ∈ 𝓑, IsOpen P) ∧ ∀ y ∈ Y, IsPseudobaseAt 𝓑 y)
    {y : X} (hy : y ∈ Y) : IsPseudobaseAt (pseudo Y) y := by
  simp only [pseudo, h, ↓reduceDIte]
  exact h.choose_spec.2.2 y hy

open Classical in
/-- A point outside `⋃₀ 𝒰` if there is one, and `x₀` otherwise. -/
def outside (x₀ : X) (𝒰 : Set (Set X)) : X :=
  if h : (⋃₀ 𝒰)ᶜ.Nonempty then h.some else x₀

omit [TopologicalSpace X] in
/-- The chosen point lies outside `⋃₀ 𝒰` whenever possible. -/
theorem outside_notMem {x₀ : X} {𝒰 : Set (Set X)} (h : (⋃₀ 𝒰)ᶜ.Nonempty) :
    outside x₀ 𝒰 ∉ ⋃₀ 𝒰 := by
  simp only [outside, h, ↓reduceDIte]
  exact h.some_mem

/-- The sets of `X` listed by a finite family of elements of `𝓕`. -/
def finFam {𝓕 : Set (Set X)} (𝒰 : Finset 𝓕) : Set (Set X) := {P | ∃ Q ∈ 𝒰, Q.val = P}

/-- The stages `E α` of the closing-off construction. -/
def stage (x₀ : X) : OmegaOne → Set X :=
  wellFounded_lt.fix fun a rec ↦
    insert x₀ ((⋃ b : Iio a, rec b.val b.prop) ∪
      range fun 𝒰 : Finset ↥(⋃ b : Iio a, pseudo (closure (rec b.val b.prop))) ↦
        outside x₀ (finFam 𝒰))

/-- The pseudobase families of the earlier stages. -/
def pastFamily (x₀ : X) (a : OmegaOne) : Set (Set X) :=
  ⋃ b : Iio a, pseudo (closure (stage x₀ b.val))

/-- The recursion equation for the stages. -/
theorem stage_eq (x₀ : X) (a : OmegaOne) :
    stage x₀ a = insert x₀ ((⋃ b : Iio a, stage x₀ b.val) ∪
      range fun 𝒰 : Finset (pastFamily x₀ a) ↦ outside x₀ (finFam 𝒰)) := by
  rw [stage, wellFounded_lt.fix_eq]
  rfl

/-- The stages increase. -/
theorem stage_mono (x₀ : X) {a b : OmegaOne} (h : b ≤ a) : stage x₀ b ⊆ stage x₀ a := by
  rcases h.lt_or_eq with h | rfl
  · rw [stage_eq x₀ a]
    exact (subset_iUnion (fun c : Iio a ↦ stage x₀ c.val) ⟨b, h⟩).trans
      (subset_union_left.trans (subset_insert _ _))
  · exact Subset.rfl

/-- The witness added at stage `a` for a finite subfamily of the earlier pseudobase families. -/
theorem outside_mem_stage (x₀ : X) (a : OmegaOne) (𝒰 : Finset (pastFamily x₀ a)) :
    outside x₀ (finFam 𝒰) ∈ stage x₀ a := by
  rw [stage_eq]
  exact mem_insert_of_mem _ (Or.inr ⟨𝒰, rfl⟩)

/-- Each stage has at most `𝔠` points. -/
theorem mk_stage_le (x₀ : X) (a : OmegaOne) : #(stage x₀ a) ≤ 𝔠 := by
  induction a using WellFoundedLT.induction with
  | _ a ih =>
  have hIio : #(Iio a) ≤ 𝔠 :=
    (mk_le_aleph0_iff.2 (OmegaOne.countable_Iio a).to_subtype).trans aleph0_le_continuum
  have h1 : #(⋃ b : Iio a, stage x₀ b.val) ≤ 𝔠 :=
    (TbeOp0521.mk_iUnion_le_of_le _ fun b ↦ ih b.val b.prop).trans
      ((mul_le_mul' hIio le_rfl).trans_eq continuum_mul_self)
  have h2 : #(pastFamily x₀ a) ≤ 𝔠 :=
    (TbeOp0521.mk_iUnion_le_of_le _ fun b ↦ mk_pseudo_le _).trans
      ((mul_le_mul' hIio le_rfl).trans_eq continuum_mul_self)
  have h3 : #(range fun 𝒰 : Finset (pastFamily x₀ a) ↦
      outside x₀ (finFam 𝒰)) ≤ 𝔠 :=
    mk_range_le.trans (mk_finset_le_continuum h2)
  rw [stage_eq]
  refine (mk_insert_le).trans ?_
  calc #↑((⋃ b : Iio a, stage x₀ b.val) ∪ range fun 𝒰 : Finset (pastFamily x₀ a) ↦
        outside x₀ (finFam 𝒰)) + 1 ≤ (𝔠 + 𝔠) + 𝔠 :=
        add_le_add ((mk_union_le _ _).trans (add_le_add h1 h3))
          (one_le_aleph0.trans aleph0_le_continuum)
    _ = 𝔠 := by rw [continuum_add_self, continuum_add_self]

variable [CompactSpace X] [T2Space X] [CountablyTightSpace X]

/-- **Density at most `𝔠`** (Arhangel'skii–van Mill–Ridderbos, Theorem 3.5, for `κ = ω`). A
nonempty compact Hausdorff space of countable tightness in which every point lies in a closed `G_δ`
set contained in the closure of a countable set has a dense subset of at most `𝔠` points. -/
theorem exists_dense_mk_le_continuum (x₀ : X)
    (hG : ∀ z : X, ∃ H : Set X, IsClosed H ∧ IsGδ H ∧ z ∈ H ∧ ∃ S : Set X, S.Countable ∧
      H ⊆ closure S) :
    ∃ D : Set X, #D ≤ 𝔠 ∧ Dense D := by
  classical
  let E := stage x₀
  have hps : ∀ a : OmegaOne, ∀ y ∈ closure (E a), IsPseudobaseAt (pseudo (closure (E a))) y :=
    fun a y hy ↦ isPseudobaseAt_pseudo
      (exists_pseudobase hG isClosed_closure Subset.rfl (mk_stage_le x₀ a)) hy
  let Y : Set X := ⋃ a, closure (E a)
  -- `Y` is closed
  have hYc : IsClosed Y := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    obtain ⟨C, hCY, hCc, hxC⟩ := CountablyTightSpace.out _ x hx
    have hidx : ∀ c : C, ∃ a, c.val ∈ closure (E a) := fun c ↦ mem_iUnion.1 (hCY c.property)
    choose idx hidx using hidx
    have : Countable C := hCc.to_subtype
    obtain ⟨m, hm⟩ := OmegaOne.bddAbove_of_countable (countable_range idx)
    have hCE : C ⊆ closure (E m) := fun c hc ↦
      closure_mono (stage_mono x₀ (hm ⟨⟨c, hc⟩, rfl⟩)) (hidx ⟨c, hc⟩)
    exact mem_iUnion.2 ⟨m, closure_minimal hCE isClosed_closure hxC⟩
  -- `Y` is everything
  have hYu : Y = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    by_contra hxY
    have hloc : ∀ y : Y, ∃ a : OmegaOne, ∃ P ∈ pseudo (closure (E a)), y.val ∈ P ∧ x ∉ P := by
      intro y
      obtain ⟨a, ha⟩ := mem_iUnion.1 y.property
      obtain ⟨P, hP, hyP, hxP⟩ := hps a y.val ha x fun h ↦ hxY (h ▸ y.property)
      exact ⟨a, P, hP, hyP, hxP⟩
    choose a P hP hyP hxP using hloc
    obtain ⟨t, ht⟩ := hYc.isCompact.elim_finite_subcover (fun y : Y ↦ P y)
      (fun y ↦ isOpen_of_mem_pseudo (hP y)) fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, hyP ⟨y, hy⟩⟩
    obtain ⟨γ, hγ⟩ := Sapirovskii.isRegularIndex_omegaOne.exists_gt_finset (t.image a)
    let f : t → pastFamily x₀ γ := fun y ↦
      ⟨P y.val, mem_iUnion.2 ⟨⟨a y.val, hγ _ (Finset.mem_image_of_mem _ y.property)⟩, hP _⟩⟩
    let 𝒰 : Finset (pastFamily x₀ γ) := t.attach.image f
    have hxU : x ∉ ⋃₀ finFam 𝒰 := by
      rintro ⟨_, ⟨Q, hQ, rfl⟩, hxQ⟩
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hQ
      exact hxP _ hxQ
    have hw := outside_notMem (x₀ := x₀) ⟨x, hxU⟩
    have hwY : outside x₀ (finFam 𝒰) ∈ Y :=
      mem_iUnion.2 ⟨γ, subset_closure (outside_mem_stage x₀ γ 𝒰)⟩
    obtain ⟨y, hyt, hwy⟩ := mem_iUnion₂.1 (ht hwY)
    exact hw ⟨P y, ⟨f ⟨y, hyt⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), rfl⟩, hwy⟩
  refine ⟨⋃ a, E a, ?_, ?_⟩
  · refine (TbeOp0521.mk_iUnion_le_of_le _ fun a ↦ mk_stage_le x₀ a).trans ?_
    rw [mk_omegaOne]
    exact (mul_le_mul' aleph_one_le_continuum le_rfl).trans_eq continuum_mul_self
  · rw [dense_iff_closure_eq, eq_univ_iff_forall]
    intro x
    have hx : x ∈ Y := hYu ▸ mem_univ x
    obtain ⟨a, ha⟩ := mem_iUnion.1 hx
    exact closure_mono (subset_iUnion E a) ha

end TopologyByExample.OpenProblems.Solutions.TbeOp0080
