/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.Sapirovskii.Basic

/-!
# Šapirovskii's splitting theorem: dyadic systems from large `π`-character

Let `ι` be a regular index (a well order whose order type is a regular uncountable cardinal
`κ = #ι`, see `IsRegularIndex`). This file proves that a nonempty compact Hausdorff space in which
no point has a local `π`-base of fewer than `κ` sets carries a dyadic system indexed by `ι`, that
is, `κ` independent pairs of disjoint closed sets. Combined with `Sapirovskii/Dyadic.lean` this
gives Šapirovskii's theorem that such a space maps onto the Tychonoff cube `[0,1]^κ`.

The proof is a direct construction for regular `κ`, not Šapirovskii's passage through finite-adic
and `n`-adic systems (which also covers singular cardinals of uncountable cofinality):

* by recursion on `α ∈ ι`, using the failure of every small local `π`-base and compactness, choose a
  finite open cover `U α 0, …, U α (n_α - 1)` of `X` with open partners `W α i`, `cl U α i` disjoint
  from `cl W α i`, such that every `W α i` meets every nonempty finite Boolean combination of the
  earlier sets (`stage_sequence`);
* by regularity some `n` equals `n_α` for cofinally many `α`; an induction on the number of indices
  `i < n` still in play, splitting into a "blocked" case (pass to a smaller nonempty piece) and an
  "unblocked" case, finds a nonempty open `V₀` and a fixed `i` for which the pairs `(U α i, W α i)`
  restricted to `V₀` can be thinned out to an independent family of length `κ`
  (`build_independent_sel`, `dyadic_of_unblocked`).

The construction is not taken from a published source: it generalizes, from `κ = 𝔠⁺` to an
arbitrary regular index, the argument proved in
`TopologyByExample.Theorems.CompactHausdorffBatch4ZfcTheorems` (where it serves to show that a
compact Hausdorff space not containing `βℕ` has a point of `π`-character at most `𝔠`). The lemmas
there are private and stated for `Stage 𝔠` only, so the argument is re-proved here rather than
imported; `exists_finite_cover_of_forall_not_subset`, `stage_sequence`, `build_independent_sel`
and `dyadic_of_unblocked` are the counterparts of `shapirovskii_finite_cover_step`,
`shapirovskii_stage_sequence`, `shapirovskii_build_independent_sel` and
`shapirovskii_independent_of_unblocked` in that file.

## Main results

* `exists_finite_cover_of_forall_not_subset`: the single step of the recursion.
* `exists_isDyadicSystem_of_forall_not_subset`: the splitting theorem.

## References

* B. E. Šapirovskii, *Maps onto Tikhonov cubes*, Russian Math. Surveys 35:3 (1980), 145–156.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public noncomputable section

open Set Filter Topology Cardinal Function

namespace TopologyByExample.Sapirovskii

universe u

section Splitting

variable {X : Type u} [TopologicalSpace X]

/-- Single step of Šapirovskii's construction: if no point of a compact Hausdorff space `X` has
`𝒱` as a local `π`-base, then `X` has a finite open cover `U i` with open partners `W i` such that
`cl (U i)` and `cl (W i)` are disjoint and each `W i` meets every member of `𝒱`. -/
theorem exists_finite_cover_of_forall_not_subset [CompactSpace X] [T2Space X]
    {𝒱 : Set (Set X)}
    (hno : ∀ x : X, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ ∀ V ∈ 𝒱, ¬ V ⊆ O) :
    ∃ (n : ℕ) (U W : Fin n → Set X),
      (∀ i, IsOpen (U i)) ∧ (∀ i, IsOpen (W i)) ∧
      (∀ i, Disjoint (closure (U i)) (closure (W i))) ∧
      (⋃ i : Fin n, U i = Set.univ) ∧
      (∀ V ∈ 𝒱, ∀ i : Fin n, (V ∩ W i).Nonempty) := by
  classical
  have hpoint : ∀ x : X, ∃ U W : Set X, IsOpen U ∧ IsOpen W ∧ x ∈ U ∧
      Disjoint (closure U) (closure W) ∧ ∀ V ∈ 𝒱, (V ∩ W).Nonempty := by
    intro x
    obtain ⟨O, hOo, hxO, hOmiss⟩ := hno x
    obtain ⟨K₁, hK₁nhds, hK₁c, hK₁O⟩ := exists_mem_nhds_isClosed_subset (hOo.mem_nhds hxO)
    obtain ⟨G, hGK₁, hGo, hxG⟩ := mem_nhds_iff.1 hK₁nhds
    have hclG : closure G ⊆ O := (closure_minimal hGK₁ hK₁c).trans hK₁O
    obtain ⟨K₂, hK₂nhds, hK₂c, hK₂G⟩ := exists_mem_nhds_isClosed_subset (hGo.mem_nhds hxG)
    obtain ⟨U, hUK₂, hUo, hxU⟩ := mem_nhds_iff.1 hK₂nhds
    have hclU : closure U ⊆ G := (closure_minimal hUK₂ hK₂c).trans hK₂G
    let W : Set X := (closure G)ᶜ
    have hWo : IsOpen W := isClosed_closure.isOpen_compl
    have hclW : closure W ⊆ Gᶜ :=
      closure_minimal (fun y hy hyG ↦ hy (subset_closure hyG)) hGo.isClosed_compl
    refine ⟨U, W, hUo, hWo, hxU, disjoint_left.2 fun y hyU hyW ↦ hclW hyW (hclU hyU),
      fun V hV𝒱 ↦ ?_⟩
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hVsub : V ⊆ O := fun y hyV ↦ by
      apply hclG
      by_contra hnot
      have : y ∈ V ∩ W := ⟨hyV, hnot⟩
      rw [hemp] at this
      exact this
    exact hOmiss V hV𝒱 hVsub
  choose Ux Wx hUxo hWxo hxUx hUWdisj hWxmeet using hpoint
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover Ux hUxo (fun x _ ↦ mem_iUnion.2 ⟨x, hxUx x⟩)
  let e : Fin t.card ≃ t := (t.equivFin).symm
  refine ⟨t.card, fun i ↦ Ux (e i).val, fun i ↦ Wx (e i).val,
    fun i ↦ hUxo _, fun i ↦ hWxo _, fun i ↦ hUWdisj _, ?_, fun V hV i ↦ hWxmeet _ V hV⟩
  ext y
  simp only [mem_iUnion, mem_univ, iff_true]
  rcases mem_iUnion₂.1 (ht (mem_univ y)) with ⟨x, hxt, hyx⟩
  refine ⟨e.symm ⟨x, hxt⟩, ?_⟩
  simpa only [Equiv.apply_symm_apply] using hyx

variable {ι : Type u} [LinearOrder ι] [WellFoundedLT ι]

/-- Auxiliary recursion for Šapirovskii's splitting theorem: builds a `ι`-indexed sequence of
finite open covers `(UOf α, WOf α)` whose `WOf α i` meet every finite intersection of earlier
sets. -/
private theorem stage_sequence [CompactSpace X] [T2Space X] (hι : IsRegularIndex ι)
    (hno_all : ∀ (x : X) (ℬ : Set (Set X)), #ℬ < #ι → (∀ P ∈ ℬ, IsOpen P ∧ P.Nonempty) →
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ P ∈ ℬ, ¬ P ⊆ U) :
    ∃ (nOf : ι → ℕ)
      (UOf : (α : ι) → Fin (nOf α) → Set X)
      (WOf : (α : ι) → Fin (nOf α) → Set X),
      ∀ α : ι,
        (∀ i : Fin (nOf α), IsOpen (UOf α i)) ∧
        (∀ i : Fin (nOf α), IsOpen (WOf α i)) ∧
        (∀ i : Fin (nOf α), Disjoint (closure (UOf α i)) (closure (WOf α i))) ∧
        (⋃ i : Fin (nOf α), UOf α i = Set.univ) ∧
        ∀ (F : Finset (Σ β : Iio α, ULift.{u} (Fin (nOf β.val) × Bool))),
          let V := ⋂ a ∈ F, if a.2.down.2 then UOf a.1.val a.2.down.1 else WOf a.1.val a.2.down.1
          V.Nonempty → ∀ i : Fin (nOf α), (V ∩ WOf α i).Nonempty := by
  classical
  let Idx := ι
  let RecData := Σ n : ℕ, (Fin n → Set X) × (Fin n → Set X)
  let AtomOf : (α : Idx) → (∀ β < α, RecData) → Type u := fun α prev ↦
    Σ β : Iio α, ULift.{u} (Fin (prev β.val β.property).1 × Bool)
  let evalAtomOf {α : Idx} (prev : ∀ β < α, RecData) (a : AtomOf α prev) : Set X :=
    if a.2.down.2 then (prev a.1.val a.1.property).2.1 a.2.down.1
    else (prev a.1.val a.1.property).2.2 a.2.down.1
  let stepRec : (α : Idx) → (∀ β < α, RecData) → RecData := fun α prev ↦
    let 𝒱 : Set (Set X) :=
      {V : Set X | V.Nonempty ∧ ∃ F : Finset (AtomOf α prev), V = ⋂ a ∈ F, evalAtomOf prev a}
    if h : #𝒱 < #ι ∧ ∀ V ∈ 𝒱, IsOpen V ∧ V.Nonempty then
      let hex := exists_finite_cover_of_forall_not_subset (X := X) (𝒱 := 𝒱)
        (fun x ↦ hno_all x 𝒱 h.1 h.2)
      let n := Classical.choose hex
      let h1 := Classical.choose_spec hex
      let U := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let W := Classical.choose h2
      ⟨n, U, W⟩
    else ⟨0, Fin.elim0, Fin.elim0⟩
  let recArr : Idx → RecData := wellFounded_lt.fix stepRec
  let nOf : Idx → ℕ := fun α ↦ (recArr α).1
  let UOf : (α : Idx) → Fin (nOf α) → Set X := fun α ↦ (recArr α).2.1
  let WOf : (α : Idx) → Fin (nOf α) → Set X := fun α ↦ (recArr α).2.2
  let Atom (α : Idx) : Type u := Σ β : Iio α, ULift.{u} (Fin (nOf β.val) × Bool)
  let evalAtom {α : Idx} (a : Atom α) : Set X :=
    if a.2.down.2 then UOf a.1.val a.2.down.1 else WOf a.1.val a.2.down.1
  let 𝒱 (α : Idx) : Set (Set X) :=
    {V : Set X | V.Nonempty ∧ ∃ F : Finset (Atom α), V = ⋂ a ∈ F, evalAtom a}
  refine ⟨nOf, UOf, WOf, fun α ↦ ?_⟩
  have hrec_props : ∀ α : Idx,
      (∀ i : Fin (nOf α), IsOpen (UOf α i)) ∧
      (∀ i : Fin (nOf α), IsOpen (WOf α i)) ∧
      (∀ i : Fin (nOf α), Disjoint (closure (UOf α i)) (closure (WOf α i))) ∧
      (⋃ i : Fin (nOf α), UOf α i = Set.univ) ∧
      (∀ V ∈ 𝒱 α, ∀ i : Fin (nOf α), (V ∩ WOf α i).Nonempty) := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      have hAtomCard : #(Atom α) < #ι := by
        calc
          #(Atom α) = Cardinal.sum (fun β : Iio α ↦
              #(ULift.{u} (Fin (nOf β.val) × Bool))) := Cardinal.mk_sigma _
          _ ≤ Cardinal.sum (fun _ : Iio α ↦ (ℵ₀ : Cardinal.{u})) := by
            refine Cardinal.sum_le_sum _ _ fun β ↦ ?_
            rw [Cardinal.mk_uLift]
            have hfin : #(Fin (nOf β.val) × Bool) ≤ (ℵ₀ : Cardinal.{0}) := Cardinal.mk_le_aleph0
            simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.{u, 0}.2 hfin
          _ = #(Iio α) * ℵ₀ := by simp
          _ < #ι := Cardinal.mul_lt_of_lt hι.aleph0_lt.le (hι.mk_Iio_lt α) hι.aleph0_lt
      have h𝒱card : #(𝒱 α) < #ι := by
        let fF : Finset (Atom α) → Set X := fun F ↦ ⋂ a ∈ F, evalAtom a
        have hsub : 𝒱 α ⊆ range fF := fun V ⟨_, F, hF⟩ ↦ ⟨F, hF.symm⟩
        exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt
          (Cardinal.mk_range_le.trans_lt (hι.mk_finset_lt hAtomCard))
      have h𝒱open : ∀ V ∈ 𝒱 α, IsOpen V ∧ V.Nonempty := by
        rintro V ⟨hVne, F, rfl⟩
        refine ⟨isOpen_biInter_finset fun a _ ↦ ?_, hVne⟩
        dsimp only [evalAtom]
        split_ifs
        · exact (ih a.1.val a.1.property).1 a.2.down.1
        · exact (ih a.1.val a.1.property).2.1 a.2.down.1
      have hrec_eq : recArr α = stepRec α (fun β _ ↦ recArr β) := by
        dsimp only [recArr]; rw [WellFounded.fix_eq]
      have hcond : #(𝒱 α) < #ι ∧ ∀ V ∈ 𝒱 α, IsOpen V ∧ V.Nonempty := ⟨h𝒱card, h𝒱open⟩
      have hex := exists_finite_cover_of_forall_not_subset (X := X) (𝒱 := 𝒱 α)
        (fun x ↦ hno_all x (𝒱 α) hcond.1 hcond.2)
      have hstep_eq : stepRec α (fun β _ ↦ recArr β) =
          ⟨Classical.choose hex, Classical.choose (Classical.choose_spec hex),
            Classical.choose (Classical.choose_spec (Classical.choose_spec hex))⟩ := by
        dsimp only [stepRec]
        exact dite_eq_left_of_eq_true (eq_true hcond)
      have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
      have hAll : recArr α =
          ⟨Classical.choose hex, Classical.choose (Classical.choose_spec hex),
            Classical.choose (Classical.choose_spec (Classical.choose_spec hex))⟩ :=
        hrec_eq.trans hstep_eq
      dsimp only [nOf, UOf, WOf]
      rw [hAll]
      exact hspec
  have hα := hrec_props α
  exact ⟨hα.1, hα.2.1, hα.2.2.1, hα.2.2.2.1, fun F hVne i ↦ hα.2.2.2.2 _ ⟨hVne, F, rfl⟩ i⟩

omit [TopologicalSpace X] in
/-- Given a cofinal subset `J ⊆ ι` and an unblocked pair `(U', W')` over `V₀`, transfinitely
select a strictly increasing independent subfamily indexed by `ι`. -/
private theorem build_independent_sel (hι : IsRegularIndex ι)
    {J : Set (ι)}
    (hJcof : ∀ α : ι, ∃ β ∈ J, α < β)
    {V₀ : Set X} (hV₀ne : V₀.Nonempty)
    {U' W' : ι → Set X}
    (hnext : ∀ (F G : Finset (ι)),
      Disjoint F G → (∀ β ∈ F, β ∈ J) → (∀ β ∈ G, β ∈ J) →
      (V₀ ∩ (⋂ β ∈ F, U' β) ∩ (⋂ β ∈ G, W' β)).Nonempty →
      ∃ γ : ι, ∀ β ∈ J, γ < β →
        ((V₀ ∩ (⋂ β ∈ F, U' β) ∩ (⋂ β ∈ G, W' β)) ∩ U' β).Nonempty ∧
        ((V₀ ∩ (⋂ β ∈ F, U' β) ∩ (⋂ β ∈ G, W' β)) ∩ W' β).Nonempty) :
    ∃ sel : ι → {β : ι // β ∈ J},
      ∀ ξ : ι,
        (∀ η < ξ, (sel η).val < (sel ξ).val) ∧
        ∀ (F G : Finset (Iio ξ)), Disjoint F G →
          ((V₀ ∩ (⋂ β ∈ F.image fun η ↦ (sel η.val).val, U' β) ∩
              (⋂ β ∈ G.image fun η ↦ (sel η.val).val, W' β)) ∩ U' (sel ξ).val).Nonempty ∧
          ((V₀ ∩ (⋂ β ∈ F.image fun η ↦ (sel η.val).val, U' β) ∩
              (⋂ β ∈ G.image fun η ↦ (sel η.val).val, W' β)) ∩ W' (sel ξ).val).Nonempty := by
  classical
  let Idx := ι
  obtain ⟨α₀⟩ := hι.nonempty
  let Piece (F G : Finset Idx) : Set X := V₀ ∩ (⋂ β ∈ F, U' β) ∩ (⋂ β ∈ G, W' β)
  let PickData := {β : Idx // β ∈ J}
  let stepPick : (ξ : Idx) → (∀ η < ξ, PickData) → PickData := fun ξ prev ↦
    let Pair := {p : Finset (Iio ξ) × Finset (Iio ξ) // Disjoint p.1 p.2}
    let boundOf : Pair → Idx := fun p ↦
      let F := p.val.1.image fun η ↦ (prev η.val η.property).val
      let G := p.val.2.image fun η ↦ (prev η.val η.property).val
      if h : Disjoint F G ∧ (∀ β ∈ F, β ∈ J) ∧ (∀ β ∈ G, β ∈ J) ∧ (Piece F G).Nonempty then
        Classical.choose (hnext F G h.1 h.2.1 h.2.2.1 h.2.2.2)
      else α₀
    let sumIdx : Sum (Iio ξ) Pair → Idx := fun s ↦
      match s with
      | Sum.inl η => (prev η.val η.property).val
      | Sum.inr p => boundOf p
    if hbd : ∃ b : Idx, ∀ s, sumIdx s < b then
      let b := Classical.choose hbd
      let hJ := hJcof b
      ⟨Classical.choose hJ, (Classical.choose_spec hJ).1⟩
    else
      let hJ := hJcof α₀
      ⟨Classical.choose hJ, (Classical.choose_spec hJ).1⟩
  let sel : Idx → PickData := wellFounded_lt.fix stepPick
  refine ⟨sel, fun ξ ↦ ?_⟩
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    have hsel_mono_prev : ∀ {η₁ η₂ : Iio ξ}, η₁ < η₂ → (sel η₁.val).val < (sel η₂.val).val :=
      fun {η₁ η₂} hlt ↦ (ih η₂.val η₂.property).1 η₁.val hlt
    have hsel_inj_prev : Injective (fun η : Iio ξ ↦ (sel η.val).val) := by
      intro η₁ η₂ hEq
      dsimp only at hEq
      rcases lt_trichotomy η₁ η₂ with hlt | rfl | hgt
      · exact False.elim ((lt_irrefl _) (hEq ▸ hsel_mono_prev hlt))
      · rfl
      · exact False.elim ((lt_irrefl _) (hEq ▸ hsel_mono_prev hgt))
    have hprev_ne : ∀ (F G : Finset (Iio ξ)), Disjoint F G →
        (Piece (F.image fun η ↦ (sel η.val).val) (G.image fun η ↦ (sel η.val).val)).Nonempty := by
      intro F G
      generalize hm : (F ∪ G).card = m
      induction m generalizing F G with
      | zero =>
        intro _
        have hFe : F = ∅ := Finset.subset_empty.1
          (Finset.subset_union_left.trans (Finset.card_eq_zero.1 hm).subset)
        have hGe : G = ∅ := Finset.subset_empty.1
          (Finset.subset_union_right.trans (Finset.card_eq_zero.1 hm).subset)
        subst hFe; subst hGe
        simpa only [Piece, Finset.image_empty, Finset.notMem_empty, iInter_of_empty,
          iInter_univ, inter_univ] using hV₀ne
      | succ m _ =>
        intro hFG
        have hne : (F ∪ G).Nonempty := Finset.card_pos.1 (by omega)
        let top : Iio ξ := (F ∪ G).max' hne
        have htop_mem : top ∈ F ∪ G := Finset.max'_mem (F ∪ G) hne
        let F' : Finset (Iio top.val) :=
          (F.erase top).attach.image fun (η : (F.erase top : Finset (Iio ξ))) ↦
            have hle : (η.val : Iio ξ) ≤ top := Finset.le_max' (F ∪ G) η.val
              (Finset.mem_union_left _ (Finset.mem_of_mem_erase η.property))
            have hlt : (η.val : Iio ξ) < top := lt_of_le_of_ne hle (Finset.mem_erase.1 η.property).1
            ⟨η.val.val, hlt⟩
        let G' : Finset (Iio top.val) :=
          (G.erase top).attach.image fun (η : (G.erase top : Finset (Iio ξ))) ↦
            have hle : (η.val : Iio ξ) ≤ top := Finset.le_max' (F ∪ G) η.val
              (Finset.mem_union_right _ (Finset.mem_of_mem_erase η.property))
            have hlt : (η.val : Iio ξ) < top := lt_of_le_of_ne hle (Finset.mem_erase.1 η.property).1
            ⟨η.val.val, hlt⟩
        have hF'G' : Disjoint F' G' := Finset.disjoint_left.2 fun a haF haG ↦ by
          rcases Finset.mem_image.1 haF with ⟨⟨η₁, hη₁⟩, _, h1⟩
          rcases Finset.mem_image.1 haG with ⟨⟨η₂, hη₂⟩, _, h2⟩
          have hEq : η₁ = η₂ :=
            Subtype.ext (congrArg (Subtype.val : Iio top.val → Idx) (h1.trans h2.symm))
          exact Finset.disjoint_left.1 hFG (Finset.mem_of_mem_erase hη₁)
            (hEq ▸ Finset.mem_of_mem_erase hη₂)
        have hF'img : F'.image (fun η ↦ (sel η.val).val) =
            (F.erase top).image (fun η ↦ (sel η.val).val) := by
          ext β; simp only [Finset.mem_image]
          constructor
          · rintro ⟨a, haF', rfl⟩
            rcases Finset.mem_image.1 haF' with ⟨⟨η, hη⟩, _, rfl⟩
            exact ⟨η, hη, rfl⟩
          · rintro ⟨η, hη, rfl⟩
            have hlt : η < top := lt_of_le_of_ne
              (Finset.le_max' (F ∪ G) η
                (Finset.mem_union_left _ (Finset.mem_of_mem_erase hη)))
              (Finset.mem_erase.1 hη).1
            exact ⟨⟨η.val, hlt⟩, Finset.mem_image.2 ⟨⟨η, hη⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
        have hG'img : G'.image (fun η ↦ (sel η.val).val) =
            (G.erase top).image (fun η ↦ (sel η.val).val) := by
          ext β; simp only [Finset.mem_image]
          constructor
          · rintro ⟨a, haG', rfl⟩
            rcases Finset.mem_image.1 haG' with ⟨⟨η, hη⟩, _, rfl⟩
            exact ⟨η, hη, rfl⟩
          · rintro ⟨η, hη, rfl⟩
            have hlt : η < top := lt_of_le_of_ne
              (Finset.le_max' (F ∪ G) η
                (Finset.mem_union_right _ (Finset.mem_of_mem_erase hη)))
              (Finset.mem_erase.1 hη).1
            exact ⟨⟨η.val, hlt⟩, Finset.mem_image.2 ⟨⟨η, hη⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
        have htop_step := (ih top.val top.property).2 F' G' hF'G'
        rw [hF'img, hG'img] at htop_step
        rcases Finset.mem_union.1 htop_mem with htopF | htopG
        · rw [Finset.erase_eq_of_notMem (Finset.disjoint_left.1 hFG htopF)] at htop_step
          obtain ⟨x, hx⟩ := htop_step.1
          refine ⟨x, ⟨hx.1.1.1, mem_iInter₂.2 fun β hβ ↦ ?_⟩, hx.1.2⟩
          rcases Finset.mem_image.1 hβ with ⟨η, hηF, rfl⟩
          by_cases hη : η = top
          · exact hη ▸ hx.2
          · exact mem_iInter₂.1 hx.1.1.2 _
              (Finset.mem_image.2 ⟨η, Finset.mem_erase.2 ⟨hη, hηF⟩, rfl⟩)
        · rw [Finset.erase_eq_of_notMem (Finset.disjoint_right.1 hFG htopG)] at htop_step
          obtain ⟨x, hx⟩ := htop_step.2
          refine ⟨x, hx.1.1, mem_iInter₂.2 fun β hβ ↦ ?_⟩
          rcases Finset.mem_image.1 hβ with ⟨η, hηG, rfl⟩
          by_cases hη : η = top
          · exact hη ▸ hx.2
          · exact mem_iInter₂.1 hx.1.2 _
              (Finset.mem_image.2 ⟨η, Finset.mem_erase.2 ⟨hη, hηG⟩, rfl⟩)
    let Pair := {p : Finset (Iio ξ) × Finset (Iio ξ) // Disjoint p.1 p.2}
    let boundOf : Pair → Idx := fun p ↦
      let F := p.val.1.image fun η ↦ (sel η.val).val
      let G := p.val.2.image fun η ↦ (sel η.val).val
      if h : Disjoint F G ∧ (∀ β ∈ F, β ∈ J) ∧ (∀ β ∈ G, β ∈ J) ∧ (Piece F G).Nonempty then
        Classical.choose (hnext F G h.1 h.2.1 h.2.2.1 h.2.2.2)
      else α₀
    let sumIdx : Sum (Iio ξ) Pair → Idx := fun s ↦
      match s with
      | Sum.inl η => (sel η.val).val
      | Sum.inr p => boundOf p
    have hIio_c : #(Iio ξ) < #ι := hι.mk_Iio_lt ξ
    have hPair_c : #Pair < #ι := by
      calc
        #Pair ≤ #(Finset (Iio ξ) × Finset (Iio ξ)) := Cardinal.mk_subtype_le _
        _ = #(Finset (Iio ξ)) * #(Finset (Iio ξ)) := by simp [Cardinal.mk_prod]
        _ < #ι := Cardinal.mul_lt_of_lt hι.aleph0_lt.le (hι.mk_finset_lt hIio_c)
          (hι.mk_finset_lt hIio_c)
    have hSum_c : #(Sum (Iio ξ) Pair) < #ι := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt hι.aleph0_lt.le hIio_c hPair_c
    have hbd : ∃ b : Idx, ∀ s, sumIdx s < b := hι.exists_gt_range hSum_c sumIdx
    have hsel_eq : sel ξ =
        ⟨Classical.choose (hJcof (Classical.choose hbd)),
          (Classical.choose_spec (hJcof (Classical.choose hbd))).1⟩ := by
      have hfix : sel ξ = stepPick ξ (fun η _ ↦ sel η) := by
        dsimp only [sel]; rw [WellFounded.fix_eq]
      rw [hfix]; dsimp only [stepPick]; exact dite_eq_left_of_eq_true (eq_true hbd)
    have hsel_gt : Classical.choose hbd < (sel ξ).val := by
      rw [hsel_eq]; exact (Classical.choose_spec (hJcof (Classical.choose hbd))).2
    have hbd_spec : ∀ s, sumIdx s < Classical.choose hbd := Classical.choose_spec hbd
    refine ⟨fun η hη ↦ (hbd_spec (Sum.inl ⟨η, hη⟩)).trans hsel_gt, fun F G hFG ↦ ?_⟩
    let p : Pair := ⟨(F, G), hFG⟩
    let Fimg := F.image fun η ↦ (sel η.val).val
    let Gimg := G.image fun η ↦ (sel η.val).val
    have hFGimg : Disjoint Fimg Gimg := Finset.disjoint_left.2 fun β hβF hβG ↦ by
      rcases Finset.mem_image.1 hβF with ⟨η₁, hη₁, rfl⟩
      rcases Finset.mem_image.1 hβG with ⟨η₂, hη₂, hEq⟩
      exact Finset.disjoint_left.1 hFG hη₁ ((hsel_inj_prev hEq.symm) ▸ hη₂)
    have hFJimg : ∀ β ∈ Fimg, β ∈ J := fun β hβ ↦ by
      rcases Finset.mem_image.1 hβ with ⟨η, _, rfl⟩; exact (sel η.val).property
    have hGJimg : ∀ β ∈ Gimg, β ∈ J := fun β hβ ↦ by
      rcases Finset.mem_image.1 hβ with ⟨η, _, rfl⟩; exact (sel η.val).property
    have hPimg : (Piece Fimg Gimg).Nonempty := hprev_ne F G hFG
    have hok : Disjoint Fimg Gimg ∧ (∀ β ∈ Fimg, β ∈ J) ∧ (∀ β ∈ Gimg, β ∈ J) ∧
        (Piece Fimg Gimg).Nonempty := ⟨hFGimg, hFJimg, hGJimg, hPimg⟩
    have hbound_eq : boundOf p =
        Classical.choose (hnext Fimg Gimg hFGimg hFJimg hGJimg hPimg) := by
      dsimp only [boundOf]; exact dite_eq_left_of_eq_true (eq_true hok)
    have hlt : Classical.choose (hnext Fimg Gimg hFGimg hFJimg hGJimg hPimg) < (sel ξ).val := by
      rw [← hbound_eq]; exact (hbd_spec (Sum.inr p)).trans hsel_gt
    exact (Classical.choose_spec (hnext Fimg Gimg hFGimg hFJimg hGJimg hPimg))
      (sel ξ).val (sel ξ).property hlt

/-- An unblocked cofinal family of open pairs with disjoint closures, over a nonempty set `V₀`,
yields a dyadic system indexed by `ι`. -/
private theorem dyadic_of_unblocked (hι : IsRegularIndex ι)
    {J : Set ι} (hJcof : ∀ α : ι, ∃ β ∈ J, α < β)
    {V₀ : Set X} (hV₀ne : V₀.Nonempty) {U' W' : ι → Set X}
    (hdisj : ∀ β ∈ J, Disjoint (closure (U' β)) (closure (W' β)))
    (hnext : ∀ (F G : Finset ι),
      Disjoint F G → (∀ β ∈ F, β ∈ J) → (∀ β ∈ G, β ∈ J) →
      (V₀ ∩ (⋂ β ∈ F, U' β) ∩ (⋂ β ∈ G, W' β)).Nonempty →
      ∃ γ : ι, ∀ β ∈ J, γ < β →
        ((V₀ ∩ (⋂ β ∈ F, U' β) ∩ (⋂ β ∈ G, W' β)) ∩ U' β).Nonempty ∧
        ((V₀ ∩ (⋂ β ∈ F, U' β) ∩ (⋂ β ∈ G, W' β)) ∩ W' β).Nonempty) :
    ∃ A B : ι → Set X, IsDyadicSystem A B := by
  classical
  obtain ⟨sel, hsel_props⟩ := build_independent_sel hι hJcof hV₀ne hnext
  refine ⟨fun ξ ↦ closure (U' (sel ξ).val), fun ξ ↦ closure (W' (sel ξ).val),
    ⟨fun _ ↦ isClosed_closure, fun _ ↦ isClosed_closure,
      fun ξ ↦ hdisj (sel ξ).val (sel ξ).property, fun F G hFG ↦ ?_⟩⟩
  obtain ⟨top, htop⟩ := hι.exists_gt_finset (F ∪ G)
  let F' : Finset (Iio top) := F.attach.image fun ξ ↦
    ⟨ξ.val, htop _ (Finset.mem_union_left _ ξ.property)⟩
  let G' : Finset (Iio top) := G.attach.image fun ξ ↦
    ⟨ξ.val, htop _ (Finset.mem_union_right _ ξ.property)⟩
  have hF'G' : Disjoint F' G' := Finset.disjoint_left.2 fun a haF haG ↦ by
    rcases Finset.mem_image.1 haF with ⟨⟨ξ₁, hξ₁⟩, _, h1⟩
    rcases Finset.mem_image.1 haG with ⟨⟨ξ₂, hξ₂⟩, _, h2⟩
    have hEq : ξ₁ = ξ₂ := congrArg Subtype.val (h1.trans h2.symm)
    exact Finset.disjoint_left.1 hFG hξ₁ (hEq ▸ hξ₂)
  obtain ⟨x, hx⟩ := ((hsel_props top).2 F' G' hF'G').1
  refine ⟨x, mem_iInter₂.2 fun ξ hξ ↦ ?_, mem_iInter₂.2 fun ξ hξ ↦ ?_⟩
  · apply subset_closure
    have hmem : (⟨ξ, htop _ (Finset.mem_union_left _ hξ)⟩ : Iio top) ∈ F' :=
      Finset.mem_image.2 ⟨⟨ξ, hξ⟩, Finset.mem_attach _ _, rfl⟩
    exact mem_iInter₂.1 hx.1.1.2 _ (Finset.mem_image.2 ⟨_, hmem, rfl⟩)
  · apply subset_closure
    have hmem : (⟨ξ, htop _ (Finset.mem_union_right _ hξ)⟩ : Iio top) ∈ G' :=
      Finset.mem_image.2 ⟨⟨ξ, hξ⟩, Finset.mem_attach _ _, rfl⟩
    exact mem_iInter₂.1 hx.1.2 _ (Finset.mem_image.2 ⟨_, hmem, rfl⟩)

/-- **Šapirovskii's splitting theorem, regular case.** Let `ι` be a regular index. If at no point
of a nonempty compact Hausdorff space `X` is a family of fewer than `#ι` nonempty open sets a local
`π`-base, then `X` has a dyadic system indexed by `ι`. -/
theorem exists_isDyadicSystem_of_forall_not_subset [CompactSpace X] [T2Space X] [Nonempty X]
    (hι : IsRegularIndex ι)
    (hno_all : ∀ (x : X) (ℬ : Set (Set X)), #ℬ < #ι → (∀ P ∈ ℬ, IsOpen P ∧ P.Nonempty) →
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ P ∈ ℬ, ¬ P ⊆ U) :
    ∃ A B : ι → Set X, IsDyadicSystem A B := by
  classical
  let Idx := ι
  obtain ⟨nOf, UOf, WOf, hrec_props⟩ := stage_sequence (X := X) hι hno_all
  let Atom (α : Idx) : Type u := Σ β : Iio α, ULift.{u} (Fin (nOf β.val) × Bool)
  let evalAtom {α : Idx} (a : Atom α) : Set X :=
    if a.2.down.2 then UOf a.1.val a.2.down.1 else WOf a.1.val a.2.down.1
  let 𝒱 (α : Idx) : Set (Set X) :=
    {V : Set X | V.Nonempty ∧ ∃ F : Finset (Atom α), V = ⋂ a ∈ F, evalAtom a}
  have hcof_n : ∃ n : ℕ, ∀ α : Idx, ∃ β : Idx, α < β ∧ nOf β = n := by
    by_contra hnone
    push Not at hnone
    choose b hb using hnone
    obtain ⟨m, hm⟩ := hι.exists_gt_range hι.mk_ulift_nat_lt (fun k : ULift.{u} ℕ ↦ b k.down)
    exact hb (nOf m) m (hm (ULift.up (nOf m))) rfl
  obtain ⟨n, hn_cof⟩ := hcof_n
  let Ueq (β : Idx) (i : Fin n) : Set X :=
    if h : nOf β = n then UOf β (i.cast h.symm) else ∅
  let Weq (β : Idx) (i : Fin n) : Set X :=
    if h : nOf β = n then WOf β (i.cast h.symm) else ∅
  have h𝒱_mono : ∀ {α₁ α₂ : Idx}, α₁ ≤ α₂ → 𝒱 α₁ ⊆ 𝒱 α₂ := by
    intro α₁ α₂ hle
    rintro V ⟨hVne, F, rfl⟩
    let emb : Atom α₁ → Atom α₂ := fun a ↦ ⟨⟨a.1.val, lt_of_lt_of_le a.1.property hle⟩, a.2⟩
    refine ⟨hVne, F.image emb, ?_⟩
    ext x
    simp only [mem_iInter, Finset.mem_image]
    exact ⟨by rintro h _ ⟨a, haF, rfl⟩; exact h a haF, fun h a haF ↦ h (emb a) ⟨a, haF, rfl⟩⟩
  have h𝒱_piece : ∀ {α₀ γ : Idx} {V₀ : Set X} (hV₀ : V₀ ∈ 𝒱 α₀) (hα₀γ : α₀ ≤ γ)
      {i₀ : Fin n} {F G : Finset Idx} (hFG : Disjoint F G)
      (hFn : ∀ β ∈ F, nOf β = n) (hGn : ∀ β ∈ G, nOf β = n)
      (hFγ : ∀ β ∈ F, β < γ) (hGγ : ∀ β ∈ G, β < γ),
      (V₀ ∩ (⋂ β ∈ F, Ueq β i₀) ∩ (⋂ β ∈ G, Weq β i₀)).Nonempty →
      V₀ ∩ (⋂ β ∈ F, Ueq β i₀) ∩ (⋂ β ∈ G, Weq β i₀) ∈ 𝒱 γ := by
    intro α₀ γ V₀ hV₀ hα₀γ i₀ F G hFG hFn hGn hFγ hGγ hPne
    rcases h𝒱_mono hα₀γ hV₀ with ⟨_, F₀, hF₀⟩
    let FU : Finset (Atom γ) := F.attach.image fun β ↦
      ⟨⟨β.val, hFγ β.val β.property⟩, ULift.up (i₀.cast (hFn β.val β.property).symm, true)⟩
    let GW : Finset (Atom γ) := G.attach.image fun β ↦
      ⟨⟨β.val, hGγ β.val β.property⟩, ULift.up (i₀.cast (hGn β.val β.property).symm, false)⟩
    refine ⟨hPne, F₀ ∪ (FU ∪ GW), ?_⟩
    ext x
    simp only [hF₀, FU, GW, mem_inter_iff, mem_iInter, Finset.mem_union, Finset.mem_image,
      Finset.mem_attach, true_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩ a (ha₀ | ⟨β, rfl⟩ | ⟨β, rfl⟩)
      · exact h1 a ha₀
      · have hmem := h2 β.val β.property
        simpa only [evalAtom, Ueq, ↓reduceIte,
          dite_eq_left_of_eq_true (eq_true (hFn β.val β.property))] using hmem
      · have hmem := h3 β.val β.property
        simpa only [evalAtom, Weq, Bool.false_eq_true, ↓reduceIte,
          dite_eq_left_of_eq_true (eq_true (hGn β.val β.property))] using hmem
    · intro h
      refine ⟨⟨fun a ha ↦ h a (Or.inl ha), fun β hβ ↦ ?_⟩, fun β hβ ↦ ?_⟩
      · have hmem := h _ (Or.inr (Or.inl ⟨⟨β, hβ⟩, rfl⟩))
        simpa only [evalAtom, Ueq, ↓reduceIte,
          dite_eq_left_of_eq_true (eq_true (hFn β hβ))] using hmem
      · have hmem := h _ (Or.inr (Or.inr ⟨⟨β, hβ⟩, rfl⟩))
        simpa only [evalAtom, Weq, Bool.false_eq_true, ↓reduceIte,
          dite_eq_left_of_eq_true (eq_true (hGn β hβ))] using hmem
  have hMain : ∀ (k : ℕ) (E : Finset (Fin n)), E.card = k →
      ∀ (α₀ : Idx) (V₀ : Set X), V₀ ∈ 𝒱 α₀ →
      ∀ (J : Set Idx), (∀ β ∈ J, nOf β = n) →
        (∀ α : Idx, ∃ β ∈ J, α < β) →
        (∀ β ∈ J, α₀ < β ∧ V₀ ⊆ ⋃ i ∈ E, Ueq β i) →
          ∃ A B : ι → Set X, IsDyadicSystem A B := by
    intro k
    induction k with
    | zero =>
      intro E hE α₀ V₀ hV₀ J _ hJcof hJcov
      obtain ⟨β, hβJ, _⟩ := hJcof α₀
      obtain ⟨x, hxV₀⟩ := hV₀.1
      have hmem := (hJcov β hβJ).2 hxV₀
      rw [Finset.card_eq_zero.1 hE] at hmem
      simp at hmem
    | succ k ih =>
      intro E hE α₀ V₀ hV₀ J hJn hJcof hJcov
      obtain ⟨i₀, hi₀E⟩ := Finset.card_pos.1 (show 0 < E.card by omega)
      let U' : Idx → Set X := fun β ↦ Ueq β i₀
      let W' : Idx → Set X := fun β ↦ Weq β i₀
      let Piece (F G : Finset Idx) : Set X := V₀ ∩ (⋂ β ∈ F, U' β) ∩ (⋂ β ∈ G, W' β)
      by_cases hblock : ∃ (F G : Finset Idx),
          Disjoint F G ∧ (∀ β ∈ F, β ∈ J) ∧ (∀ β ∈ G, β ∈ J) ∧ (Piece F G).Nonempty ∧
          ∀ α : Idx, ∃ β ∈ J, α < β ∧ Piece F G ∩ U' β = ∅
      · rcases hblock with ⟨F, G, hFG, hFJ, hGJ, hPne, hPcof⟩
        obtain ⟨α₁', hα₁'⟩ := hι.exists_gt_finset (F ∪ G)
        obtain ⟨α₁, hα₁⟩ := hι.exists_lt (max α₀ α₁')
        have hα₀_lt : α₀ < α₁ := lt_of_le_of_lt (le_max_left _ _) hα₁
        have hS_lt : ∀ β ∈ F ∪ G, β < α₁ := fun β hβ ↦
          lt_of_lt_of_le (hα₁' β hβ) ((le_max_right _ _).trans hα₁.le)
        have hP_in_𝒱 : Piece F G ∈ 𝒱 α₁ :=
          h𝒱_piece hV₀ hα₀_lt.le hFG (fun β hβ ↦ hJn β (hFJ β hβ)) (fun β hβ ↦ hJn β (hGJ β hβ))
            (fun β hβ ↦ hS_lt β (Finset.mem_union_left _ hβ))
            (fun β hβ ↦ hS_lt β (Finset.mem_union_right _ hβ)) hPne
        let J₁ : Set Idx := {β ∈ J | α₁ < β ∧ Piece F G ∩ U' β = ∅}
        have hJ₁cof : ∀ α : Idx, ∃ β ∈ J₁, α < β := fun α ↦ by
          obtain ⟨β, hβJ, hβgt, hβdisj⟩ := hPcof (max α α₁)
          exact ⟨β, ⟨hβJ, lt_of_le_of_lt (le_max_right _ _) hβgt, hβdisj⟩,
            lt_of_le_of_lt (le_max_left _ _) hβgt⟩
        have hJ₁cov : ∀ β ∈ J₁, α₁ < β ∧ Piece F G ⊆ ⋃ i ∈ E.erase i₀, Ueq β i := by
          intro β ⟨hβJ, hβgt, hβdisj⟩
          refine ⟨hβgt, fun x hxP ↦ ?_⟩
          rcases mem_iUnion₂.1 ((hJcov β hβJ).2 hxP.1.1) with ⟨i, hiE, hxi⟩
          have hine : i ≠ i₀ := by
            rintro rfl
            have : x ∈ Piece F G ∩ U' β := ⟨hxP, hxi⟩
            rw [hβdisj] at this; exact this
          exact mem_iUnion₂.2 ⟨i, Finset.mem_erase.2 ⟨hine, hiE⟩, hxi⟩
        exact ih (E.erase i₀) (by rw [Finset.card_erase_of_mem hi₀E, hE]; omega)
          α₁ (Piece F G) hP_in_𝒱 J₁ (fun β hβ ↦ hJn β hβ.1) hJ₁cof hJ₁cov
      · push Not at hblock
        have hdisjJ : ∀ β ∈ J, Disjoint (closure (U' β)) (closure (W' β)) := fun β hβ ↦ by
          have hβn := hJn β hβ
          simpa only [U', W', Ueq, Weq, dite_eq_left_of_eq_true (eq_true hβn)] using
            (hrec_props β).2.2.1 (i₀.cast hβn.symm)
        have hnext : ∀ (F G : Finset Idx), Disjoint F G → (∀ β ∈ F, β ∈ J) → (∀ β ∈ G, β ∈ J) →
            (Piece F G).Nonempty →
            ∃ γ : Idx, ∀ β ∈ J, γ < β →
              (Piece F G ∩ U' β).Nonempty ∧ (Piece F G ∩ W' β).Nonempty := by
          intro F G hFG hFJ hGJ hPne
          obtain ⟨γ₀, hγ₀⟩ := hblock F G hFG hFJ hGJ hPne
          obtain ⟨γ₁, hγ₁⟩ := hι.exists_gt_finset (F ∪ G)
          obtain ⟨γ, hγ⟩ := hι.exists_lt (max (max α₀ γ₀) γ₁)
          have hα₀γ : α₀ < γ := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hγ
          have hγ₀γ : γ₀ < γ := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hγ
          have hSγ : ∀ β ∈ F ∪ G, β < γ := fun β hβ ↦
            lt_of_lt_of_le (hγ₁ β hβ) ((le_max_right _ _).trans hγ.le)
          refine ⟨γ, fun β hβJ hγβ ↦ ⟨hγ₀ β hβJ (hγ₀γ.trans hγβ), ?_⟩⟩
          have hP_in := h𝒱_piece hV₀ (hα₀γ.trans hγβ).le hFG
            (fun δ hδ ↦ hJn δ (hFJ δ hδ)) (fun δ hδ ↦ hJn δ (hGJ δ hδ))
            (fun δ hδ ↦ (hSγ δ (Finset.mem_union_left _ hδ)).trans hγβ)
            (fun δ hδ ↦ (hSγ δ (Finset.mem_union_right _ hδ)).trans hγβ) hPne
          rcases hP_in with ⟨hPne', Fatom, hFatom⟩
          have hβn := hJn β hβJ
          have hW : (Piece F G ∩ WOf β (i₀.cast hβn.symm)).Nonempty := by
            dsimp only [Piece, U', W']
            rw [hFatom]
            exact (hrec_props β).2.2.2.2 Fatom (hFatom ▸ hPne') (i₀.cast hβn.symm)
          simpa only [W', Weq, dite_eq_left_of_eq_true (eq_true hβn)] using hW
        exact dyadic_of_unblocked hι hJcof hV₀.1 hdisjJ hnext
  obtain ⟨α₀⟩ := hι.nonempty
  have huniv_in : (Set.univ : Set X) ∈ 𝒱 α₀ := ⟨univ_nonempty, ∅, by simp⟩
  let J₀ : Set Idx := {β | α₀ < β ∧ nOf β = n}
  have hJ₀cof : ∀ α : Idx, ∃ β ∈ J₀, α < β := fun α ↦ by
    obtain ⟨β, hβgt, hβn⟩ := hn_cof (max α α₀)
    exact ⟨β, ⟨lt_of_le_of_lt (le_max_right _ _) hβgt, hβn⟩,
      lt_of_le_of_lt (le_max_left _ _) hβgt⟩
  have hJ₀cov : ∀ β ∈ J₀, α₀ < β ∧
      (Set.univ : Set X) ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin n)), Ueq β i := by
    intro β ⟨hβgt, hβn⟩
    refine ⟨hβgt, fun x _ ↦ ?_⟩
    have hx : x ∈ ⋃ i : Fin (nOf β), UOf β i := (hrec_props β).2.2.2.1.symm ▸ mem_univ x
    rcases mem_iUnion.1 hx with ⟨i, hi⟩
    refine mem_iUnion₂.2 ⟨i.cast hβn, Finset.mem_univ _, ?_⟩
    have hcast : (i.cast hβn).cast hβn.symm = i := Fin.ext rfl
    simpa only [Ueq, dite_eq_left_of_eq_true (eq_true hβn), hcast] using hi
  exact hMain n Finset.univ (Finset.card_fin n) α₀ Set.univ huniv_in J₀
    (fun _ hβ ↦ hβ.2) hJ₀cof hJ₀cov

end Splitting

end TopologyByExample.Sapirovskii
