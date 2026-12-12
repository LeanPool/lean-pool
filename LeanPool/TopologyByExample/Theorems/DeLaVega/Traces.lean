/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.DeLaVega.GdeltaDensity
public import LeanPool.TopologyByExample.Theorems.CompactTightPiWeight

/-!
# Closed subspaces of density at most `𝔠` in countably tight compacta

Let `X` be a compact Hausdorff space of countable tightness and `Y ⊆ X` a closed set with a dense
subset `D` of at most `𝔠` points. Then there is a family `𝒪` of at most `𝔠` open sets of `X` such
that every compact `T ⊆ Y` and open `G ⊇ T` admit `O ∈ 𝒪` with `T ⊆ O` and `O ∩ Y ⊆ G`. (This is
the content of `w(Y) ≤ 𝔠`, through the equality of weight and network weight for compacta.)
Consequently the traces `H ∩ Y` of closed `G_δ` sets `H` of `X` number at most `𝔠`.

## Proof

For each pair of countable sets `C₁, C₂ ⊆ D` with disjoint closures fix disjoint open sets
`U ⊇ closure C₁` and `V ⊇ closure C₂`. Distinct points of `Y` are separated by some such pair (by
regularity and countable tightness), so by compactness of `Y \ G` each point of `G ∩ Y` has a finite
intersection of the `U`'s as a neighbourhood whose trace on `Y` lies in `G`; by compactness of `T`,
finitely many of these cover `T`. The family `𝒪` of finite unions of finite intersections of these
sets has at most `𝔠` members.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public noncomputable section

open Set Filter Function Topology
open Cardinal hiding univ

namespace TopologyByExample.OpenProblems.Solutions.TbeOp0080

section Cardinal

/-- Finite subsets of a type of size at most `𝔠` number at most `𝔠`. -/
theorem mk_finset_le_continuum {α : Type} (h : #α ≤ 𝔠) : #(Finset α) ≤ 𝔠 := by
  classical
  exact calc #(Finset α) ≤ #(List α) := mk_le_of_surjective List.toFinset_surjective
    _ ≤ max ℵ₀ #α := mk_list_le_max α
    _ ≤ 𝔠 := max_le aleph0_le_continuum h

/-- Sequences in a type of size at most `𝔠` number at most `𝔠`. -/
theorem mk_nat_arrow_le_continuum {α : Type} (h : #α ≤ 𝔠) : #(ℕ → α) ≤ 𝔠 := by
  rw [mk_arrow, lift_id, mk_nat, lift_aleph0]
  exact (power_le_power_right h).trans_eq continuum_power_aleph0

/-- Countable subsets of a set of size at most `𝔠` number at most `𝔠`. -/
theorem mk_countable_subsets_le {X : Type} {D : Set X} (hD : #D ≤ 𝔠) :
    #{C : Set X // C ⊆ D ∧ C.Countable} ≤ 𝔠 := by
  have h := TbeOp0521.mk_smallSubsets_le (κ := ℵ₀) le_rfl (S := D)
    (by rwa [two_power_aleph0])
  rw [two_power_aleph0] at h
  refine le_trans ?_ h
  refine mk_le_of_injective (f := fun C ↦ ⟨C.val, C.property.1,
    le_aleph0_iff_set_countable.2 C.property.2⟩) ?_
  intro C C' hCC'
  have h' := congrArg Subtype.val hCC'
  exact Subtype.ext h'

end Cardinal

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- Pairs of countable subsets of `D` with disjoint closures. -/
def SepPair (D : Set X) : Type :=
  {p : Set X × Set X // p.1 ⊆ D ∧ p.1.Countable ∧ p.2 ⊆ D ∧ p.2.Countable ∧
    Disjoint (closure p.1) (closure p.2)}

omit [CompactSpace X] [T2Space X] in
/-- There are at most `𝔠` separating pairs. -/
theorem mk_sepPair_le {D : Set X} (hD : #D ≤ 𝔠) : #(SepPair D) ≤ 𝔠 := by
  let g : SepPair D → {C : Set X // C ⊆ D ∧ C.Countable} × {C : Set X // C ⊆ D ∧ C.Countable} :=
    fun p ↦ (⟨p.val.1, p.property.1, p.property.2.1⟩, ⟨p.val.2, p.property.2.2.1,
      p.property.2.2.2.1⟩)
  have hg : Injective g := by
    intro p p' h
    simp only [g, Prod.mk.injEq, Subtype.mk.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  calc #(SepPair D) ≤ #({C : Set X // C ⊆ D ∧ C.Countable} ×
        {C : Set X // C ⊆ D ∧ C.Countable}) := mk_le_of_injective hg
    _ = #{C : Set X // C ⊆ D ∧ C.Countable} * #{C : Set X // C ⊆ D ∧ C.Countable} := by
        simp only [mk_prod, lift_id]
    _ ≤ 𝔠 * 𝔠 := mul_le_mul' (mk_countable_subsets_le hD) (mk_countable_subsets_le hD)
    _ = 𝔠 := continuum_mul_self

/-- Disjoint open sets around the closures of a separating pair. -/
theorem exists_sepOpen {D : Set X} (p : SepPair D) :
    ∃ UV : Set X × Set X, IsOpen UV.1 ∧ IsOpen UV.2 ∧ closure p.val.1 ⊆ UV.1 ∧
      closure p.val.2 ⊆ UV.2 ∧ Disjoint UV.1 UV.2 := by
  obtain ⟨U, V, hU, hV, hpU, hpV, hUV⟩ :=
    normal_separation isClosed_closure isClosed_closure p.property.2.2.2.2
  exact ⟨(U, V), hU, hV, hpU, hpV, hUV⟩

/-- The chosen separating open sets. -/
def sepOpen {D : Set X} (p : SepPair D) : Set X × Set X := (exists_sepOpen p).choose

/-- The basic open sets: `inl p` gives the first separating open set of `p`, `inr p` the second. -/
def sepSet {D : Set X} : SepPair D ⊕ SepPair D → Set X
  | Sum.inl p => (sepOpen p).1
  | Sum.inr p => (sepOpen p).2

/-- The basic sets are open. -/
theorem isOpen_sepSet {D : Set X} (i : SepPair D ⊕ SepPair D) : IsOpen (sepSet i) := by
  rcases i with p | p
  · exact (exists_sepOpen p).choose_spec.1
  · exact (exists_sepOpen p).choose_spec.2.1

/-- Two distinct points of `Y` are separated by a separating pair. -/
theorem exists_sepPair [CountablyTightSpace X]
    {Y D : Set X} (hYD : Y ⊆ closure D) {x y : X} (hx : x ∈ Y) (hy : y ∈ Y)
    (hxy : x ≠ y) : ∃ p : SepPair D, x ∈ (sepOpen p).1 ∧ y ∈ (sepOpen p).2 := by
  obtain ⟨A', B', hA', hB', hxA', hyB', hAB'⟩ := t2_separation hxy
  obtain ⟨t, ht, htc, htA⟩ := exists_mem_nhds_isClosed_subset (hA'.mem_nhds hxA')
  obtain ⟨s, hs, hsc, hsB⟩ := exists_mem_nhds_isClosed_subset (hB'.mem_nhds hyB')
  have hxD : x ∈ closure (interior t ∩ D) :=
    isOpen_interior.inter_closure ⟨mem_interior_iff_mem_nhds.2 ht, hYD hx⟩
  have hyD : y ∈ closure (interior s ∩ D) :=
    isOpen_interior.inter_closure ⟨mem_interior_iff_mem_nhds.2 hs, hYD hy⟩
  obtain ⟨C₁, hC₁, hC₁c, hxC₁⟩ := CountablyTightSpace.out _ x hxD
  obtain ⟨C₂, hC₂, hC₂c, hyC₂⟩ := CountablyTightSpace.out _ y hyD
  have h1 : closure C₁ ⊆ A' :=
    (closure_minimal (hC₁.trans (inter_subset_left.trans interior_subset)) htc).trans htA
  have h2 : closure C₂ ⊆ B' :=
    (closure_minimal (hC₂.trans (inter_subset_left.trans interior_subset)) hsc).trans hsB
  let p : SepPair D := ⟨(C₁, C₂), hC₁.trans inter_subset_right, hC₁c,
    hC₂.trans inter_subset_right, hC₂c, hAB'.mono h1 h2⟩
  have hspec := (exists_sepOpen p).choose_spec
  exact ⟨p, hspec.2.2.1 hxC₁, hspec.2.2.2.1 hyC₂⟩

/-- A point of `Y ∩ G` has a finite intersection of basic open sets as a neighbourhood whose
trace on `Y` lies in `G`. -/
theorem exists_finset_inter [CountablyTightSpace X]
    {Y D : Set X} (hY : IsClosed Y) (hYD : Y ⊆ closure D) {G : Set X}
    (hG : IsOpen G) {x : X} (hxY : x ∈ Y) (hxG : x ∈ G) :
    ∃ f : Finset (SepPair D ⊕ SepPair D), x ∈ (⋂ i ∈ f, sepSet i) ∧
      (⋂ i ∈ f, sepSet i) ∩ Y ⊆ G := by
  classical
  have hK : IsCompact (Y \ G) := (hY.inter hG.isClosed_compl).isCompact
  have hsep : ∀ y : ↥(Y \ G), ∃ p : SepPair D, x ∈ (sepOpen p).1 ∧ y.val ∈ (sepOpen p).2 :=
    fun y ↦ exists_sepPair hYD hxY y.property.1 fun h ↦ y.property.2 (h ▸ hxG)
  choose p hp using hsep
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun y ↦ (sepOpen (p y)).2)
    (fun y ↦ isOpen_sepSet (Sum.inr (p y))) fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, (hp ⟨y, hy⟩).2⟩
  refine ⟨t.image fun y ↦ Sum.inl (p y), ?_, ?_⟩
  · simp only [Finset.mem_image, iInter_exists, biInter_and', iInter_iInter_eq_right]
    exact mem_iInter₂.2 fun y _ ↦ (hp y).1
  · rintro z ⟨hz, hzY⟩
    by_contra hzG
    obtain ⟨y, hyt, hzy⟩ := mem_iUnion₂.1 (ht ⟨hzY, hzG⟩)
    have hzU : z ∈ (sepOpen (p y)).1 :=
      mem_iInter₂.1 hz (Sum.inl (p y)) (Finset.mem_image_of_mem _ hyt)
    exact disjoint_left.1 (exists_sepOpen (p y)).choose_spec.2.2.2.2 hzU hzy

/-- The family of finite unions of finite intersections of basic open sets. -/
def basicFamily (D : Set X) : Set (Set X) :=
  range fun F : Finset (Finset (SepPair D ⊕ SepPair D)) ↦ ⋃ f ∈ F, ⋂ i ∈ f, sepSet i

/-- The basic family has at most `𝔠` members. -/
theorem mk_basicFamily_le {D : Set X} (hD : #D ≤ 𝔠) : #(basicFamily D) ≤ 𝔠 := by
  have h1 : #(SepPair D ⊕ SepPair D) ≤ 𝔠 := by
    simp only [mk_sum, lift_id]
    exact (add_le_add (mk_sepPair_le hD) (mk_sepPair_le hD)).trans_eq continuum_add_self
  exact mk_range_le.trans (mk_finset_le_continuum (mk_finset_le_continuum h1))

/-- Members of the basic family are open. -/
theorem isOpen_of_mem_basicFamily {D : Set X} {O : Set X} (hO : O ∈ basicFamily D) : IsOpen O := by
  obtain ⟨F, rfl⟩ := hO
  exact isOpen_biUnion fun f _ ↦ isOpen_biInter_finset fun i _ ↦ isOpen_sepSet i

/-- **The approximation property.** A compact subset `T` of `Y` inside an open set `G` lies in a
member `O` of the basic family whose trace on `Y` lies in `G`. -/
theorem exists_mem_basicFamily [CountablyTightSpace X]
    {Y D : Set X} (hY : IsClosed Y) (hYD : Y ⊆ closure D) {T G : Set X}
    (hT : IsCompact T) (hTY : T ⊆ Y) (hG : IsOpen G) (hTG : T ⊆ G) :
    ∃ O ∈ basicFamily D, T ⊆ O ∧ O ∩ Y ⊆ G := by
  classical
  have hloc : ∀ x : T, ∃ f : Finset (SepPair D ⊕ SepPair D), x.val ∈ (⋂ i ∈ f, sepSet i) ∧
      (⋂ i ∈ f, sepSet i) ∩ Y ⊆ G := fun x ↦
    exists_finset_inter hY hYD hG (hTY x.property) (hTG x.property)
  choose f hf using hloc
  obtain ⟨t, ht⟩ := hT.elim_finite_subcover (fun x ↦ ⋂ i ∈ f x, sepSet i)
    (fun x ↦ isOpen_biInter_finset fun i _ ↦ isOpen_sepSet i)
    fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, (hf ⟨x, hx⟩).1⟩
  refine ⟨_, ⟨t.image f, rfl⟩, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (ht hz)
    exact mem_iUnion₂.2 ⟨f x, Finset.mem_image_of_mem _ hxt, hzx⟩
  · rintro z ⟨hz, hzY⟩
    obtain ⟨g, hg, hzg⟩ := mem_iUnion₂.1 hz
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hg
    exact (hf x).2 ⟨hzg, hzY⟩

/-- **Counting traces.** If `Y` is closed with a dense subset of at most `𝔠` points, then the
traces on `Y` of any family of closed `G_δ` sets number at most `𝔠`. -/
theorem mk_range_inter_le [CountablyTightSpace X]
    {Y D : Set X} (hY : IsClosed Y) (hYD : Y ⊆ closure D) (hD : #D ≤ 𝔠)
    {ι : Type} (H : ι → Set X) (hH : ∀ i, IsClosed (H i) ∧ IsGδ (H i)) :
    #(range fun i ↦ H i ∩ Y) ≤ 𝔠 := by
  have hsub : (range fun i ↦ H i ∩ Y) ⊆
      range fun c : ℕ → basicFamily D ↦ (⋂ n, (c n).val) ∩ Y := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨G, hGo, hGe⟩ := isGδ_iff_eq_iInter_nat.1 (hH i).2
    have hT : IsCompact (H i ∩ Y) := ((hH i).1.inter hY).isCompact
    have hO : ∀ n, ∃ O ∈ basicFamily D, H i ∩ Y ⊆ O ∧ O ∩ Y ⊆ G n := fun n ↦
      exists_mem_basicFamily hY hYD hT inter_subset_right (hGo n)
        (inter_subset_left.trans (hGe ▸ iInter_subset _ n))
    choose O hOm hOT hOG using hO
    refine ⟨fun n ↦ ⟨O n, hOm n⟩, ?_⟩
    apply Subset.antisymm
    · rintro z ⟨hz, hzY⟩
      refine ⟨?_, hzY⟩
      rw [hGe]
      exact mem_iInter.2 fun n ↦ hOG n ⟨mem_iInter.1 hz n, hzY⟩
    · intro z hz
      exact ⟨mem_iInter.2 fun n ↦ hOT n hz, hz.2⟩
  exact (mk_le_mk_of_subset hsub).trans
    (mk_range_le.trans (mk_nat_arrow_le_continuum (mk_basicFamily_le hD)))

/-- If `X` has a dense subset of at most `𝔠` points, then `X` has at most `𝔠` closed `G_δ`
subsets. -/
theorem mk_closedGδ_le [CountablyTightSpace X] {D : Set X} (hD : #D ≤ 𝔠) (hdense : Dense D) :
    #{H : Set X // IsClosed H ∧ IsGδ H} ≤ 𝔠 := by
  have h := mk_range_inter_le (Y := univ) isClosed_univ (fun x _ ↦ hdense x) hD
    (fun H : {H : Set X // IsClosed H ∧ IsGδ H} ↦ H.val) fun H ↦ H.property
  refine le_trans (mk_le_of_injective (f := fun H ↦ ⟨H.val ∩ univ, H, rfl⟩) ?_) h
  intro H H' hHH'
  have := congrArg Subtype.val hHH'
  simp only [inter_univ] at this
  exact Subtype.ext this

end TopologyByExample.OpenProblems.Solutions.TbeOp0080
