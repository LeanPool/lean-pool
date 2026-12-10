/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Topology.ClopenBox
public import Mathlib.Topology.MetricSpace.Perfect
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Perfect
public import LeanPool.TopologyByExample.Theorems.ClopenCorrespondence
public import LeanPool.TopologyByExample.Theorems.ClopenHomeomorphism
public import LeanPool.TopologyByExample.Theorems.MillerComposants
public import LeanPool.TopologyByExample.Theorems.MillerFreshPoints

/-!
# Complete metric biconnected space theorems (part 1)

Consolidated module combining the following components:
- `CompleteBiconnectedCantorCenters`: Actual disjoint dense families of regular Cantor
  coordinates
- `CompleteBiconnectedCantorHomeomorphTools`: Finite clopen splitting for relative Cantor
  homeomorphisms
- `CompleteBiconnectedCantorHomeomorphAtoms`: Splitting matched finite clopen atoms with a
  prescribed compact graph
- `CompleteBiconnectedCantorHomeomorphClopens`: Extending finite clopen correspondences relative
  to a compact matching
- `CompleteBiconnectedCantorHomeomorphState`: Finite relative homeomorphism states and point
  extensions
- `CompleteBiconnectedCantorHomeomorphBackAndForth`: Countable relative back-and-forth for
  Cantor spaces
- `CompleteBiconnectedCantorHomeomorph`: Relative countable-dense homogeneity of Cantor spaces
- `CompleteBiconnectedCantorRelations`: Closed relations and compact countable saturation
- `CompleteBiconnectedCantorFusionTools`: Finite steps for relative Cantor fusion
- `CompleteBiconnectedCantorFusionStep`: A complete finite stage of relative Cantor fusion
- `CompleteBiconnectedCantorFusionLimit`: The limit of relative Cantor fusion

This file was written by Codex (OpenAI's AI model) and Gemini (Google's AI model) working under
the direction of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

/-! ## Actual disjoint dense families of regular Cantor coordinates -/

noncomputable section
open Set Topology TopologicalSpace Cardinal

namespace TopologyByExample.Conj5CantorCenters

open MillerPlane

/-- A countable forbidden set cannot cover any nonempty open Cantor window. -/
theorem exists_cantor_point_avoiding_countable {F U : Set cantorSet}
    (hF : F.Countable) (hU : IsOpen U) (hUn : U.Nonempty) : ∃ x ∈ U, x ∉ F := by
  by_contra h
  push Not at h
  have hc : U.Countable := hF.mono h
  have hb : #U ≤ ℵ₀ := mk_le_aleph0_iff.mpr hc.to_subtype
  rw [cardinal_open_cantor hU hUn] at hb
  exact aleph0_lt_continuum.not_ge hb

/-- There are pairwise disjoint dense rows of coordinates with two-sided Cantor accumulation. -/
theorem exists_centerFamily :
    ∃ b : ℕ × ℕ → cantorSet, Function.Injective b ∧
      (∀ row, DenseRange (fun n ↦ b (row, n))) ∧
      ∀ p, b p ∉ exceptionalCoordinates := by
  let : Nonempty cantorSet := ⟨cantorSetHomeomorphNatToBool.symm (fun _ ↦ false)⟩
  obtain ⟨U, hU, _, _⟩ := (isBasis_countableBasis cantorSet).exists_nonempty_subset
    (Set.univ_nonempty : (univ : Set cantorSet).Nonempty) isOpen_univ
  let : Nonempty (countableBasis cantorSet) := ⟨⟨U, hU⟩⟩
  obtain ⟨basis, hbasis⟩ := exists_surjective_nat (countableBasis cantorSet)
  have step (n : ℕ) (old : ∀ m, m < n → cantorSet) :
      ∃ p ∈ (basis (Nat.unpair n).2).val, p ∉ exceptionalCoordinates ∧
        ∀ m (hm : m < n), p ≠ old m hm := by
    obtain ⟨p, hp, hpF⟩ := exists_cantor_point_avoiding_countable
      (countable_exceptionalCoordinates.union
        (countable_range (fun m : Iio n ↦ old m.val m.property)))
      (isOpen_of_mem_countableBasis (basis (Nat.unpair n).2).property)
      (nonempty_of_mem_countableBasis (basis (Nat.unpair n).2).property)
    refine ⟨p, hp, fun h ↦ hpF (Or.inl h), ?_⟩
    intro m hm he
    exact hpF (Or.inr ⟨⟨m, hm⟩, he.symm⟩)
  let f : ℕ → cantorSet := Nat.lt_wfRel.wf.fix fun n old ↦ (step n old).choose
  have hf (n : ℕ) : f n ∈ (basis (Nat.unpair n).2).val ∧
      f n ∉ exceptionalCoordinates ∧ ∀ m < n, f n ≠ f m := by
    have he : f n = (step n (fun m _ ↦ f m)).choose := WellFounded.fix_eq _ _ n
    rw [he]
    exact (step n (fun m _ ↦ f m)).choose_spec
  have hfi : Function.Injective f := by
    intro m n he
    rcases lt_trichotomy m n with hlt | heq | hlt
    · exact ((hf n).2.2 m hlt he.symm).elim
    · exact heq
    · exact ((hf m).2.2 n hlt he).elim
  let b (p : ℕ × ℕ) := f (Nat.pair p.1 p.2)
  refine ⟨b, ?_, ?_, fun p ↦ (hf _).2.1⟩
  · intro p q he
    have hpq := congrArg Nat.unpair (hfi he)
    simpa using hpq
  · intro row
    apply (isBasis_countableBasis cantorSet).dense_iff.mpr
    intro V hV _
    obtain ⟨n, hn⟩ := hbasis ⟨V, hV⟩
    refine ⟨b (row, n), ?_, mem_range_self n⟩
    simpa [b, hn] using (hf (Nat.pair row n)).1

/-- The chosen two-dimensional family of strip coordinates. -/
def centerFamily : ℕ × ℕ → cantorSet := exists_centerFamily.choose

/-- No two entries of the coordinate family coincide. -/
theorem centerFamily_injective : Function.Injective centerFamily :=
  exists_centerFamily.choose_spec.1

/-- Every row of the chosen family is dense in the Cantor set. -/
theorem centerFamily_dense_row (row : ℕ) : DenseRange (fun n ↦ centerFamily (row, n)) :=
  exists_centerFamily.choose_spec.2.1 row

/-- Every chosen coordinate accumulates from both sides within Cantor space. -/
theorem centerFamily_regular (p : ℕ × ℕ) : centerFamily p ∉ exceptionalCoordinates :=
  exists_centerFamily.choose_spec.2.2 p

/-- A bijective enumeration of rational row heights as real numbers. -/
def rowHeight (n : ℕ) : ℝ := ((Denumerable.eqv ℚ).symm n : ℚ)

/-- The rational row heights are distinct. -/
theorem rowHeight_injective : Function.Injective rowHeight :=
  Rat.cast_injective.comp (Denumerable.eqv ℚ).symm.injective

/-- The chosen heights enumerate exactly the rational points of the real line. -/
theorem range_rowHeight : range rowHeight = range ((↑) : ℚ → ℝ) := by
  ext x
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨(Denumerable.eqv ℚ).symm n, rfl⟩
  · rintro ⟨q, rfl⟩
    exact ⟨Denumerable.eqv ℚ q, by simp [rowHeight]⟩

/-- The row heights are dense in the real line. -/
theorem rowHeight_dense : DenseRange rowHeight := by
  change Dense (range rowHeight)
  rw [range_rowHeight]
  exact Rat.denseRange_cast

end TopologyByExample.Conj5CantorCenters
end

/-! ## Finite clopen splitting for relative Cantor homeomorphisms -/

noncomputable section
open Set Topology TopologicalSpace

namespace TopologyByExample.Conj5CantorHomeomorph

variable {X : Type*} [TopologicalSpace X] [ZeroDimensionalSpace X]

/-- A compact set can be enclosed in a clopen set avoiding a disjoint closed set. -/
theorem exists_clopen_superset_avoiding {L N : Set X} (hL : IsCompact L)
    (hN : IsClosed N) (hLN : Disjoint L N) :
    ∃ V : Clopens X, L ⊆ V ∧ Disjoint (V : Set X) N := by
  classical
  have hp (x : L) : ∃ V : Clopens X, x.val ∈ V ∧ (V : Set X) ⊆ Nᶜ := by
    obtain ⟨V, hV, hxV, hVN⟩ := exists_isClopen_mem_of_isOpen hN.isOpen_compl
      (disjoint_left.mp hLN x.property)
    exact ⟨⟨V, hV⟩, hxV, hVN⟩
  choose V hxV hVN using hp
  obtain ⟨A, hA⟩ := hL.elim_finite_subcover (fun x : L ↦ (V x : Set X))
    (fun x ↦ (V x).isOpen) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  let W : Set X := ⋃ x ∈ A, (V x : Set X)
  have hW : IsClopen W := isClopen_biUnion_finset fun x _ ↦ (V x).isClopen
  refine ⟨⟨W, hW⟩, hA, disjoint_left.mpr ?_⟩
  intro x hx hxN
  obtain ⟨a, _, hxa⟩ := mem_iUnion₂.mp hx
  exact hVN a hxa hxN

omit [ZeroDimensionalSpace X] in
/-- A nonempty open set in a perfect space has two distinct points. -/
theorem exists_two_points_open [PerfectSpace X] {U : Set X}
    (hU : IsOpen U) (hUn : U.Nonempty) :
    ∃ a ∈ U, ∃ b ∈ U, a ≠ b := by
  obtain ⟨a, ha⟩ := hUn
  obtain ⟨b, hb, hba⟩ := (preperfect_iff_nhds.mp (PerfectSpace.univ_preperfect (α := X)))
    a (mem_univ a) U (hU.mem_nhds ha)
  exact ⟨a, ha, b, hb.1, hba.symm⟩

/-- Prescriptions inside a thin closed set extend to a nontrivial split of a clopen atom. -/
theorem exists_clopen_split [T2Space X] [PerfectSpace X]
    {C : Clopens X} {F L N : Set X} (hCn : (C : Set X).Nonempty)
    (hFc : IsClosed F) (hF : IsNowhereDense F)
    (hLc : IsCompact L) (hNc : IsCompact N) (hLC : L ⊆ C)
    (hLF : L ⊆ F) (hNF : N ⊆ F) (hLN : Disjoint L N) :
    ∃ V : Clopens X, (V : Set X) ⊆ C ∧ L ⊆ V ∧ Disjoint (V : Set X) N ∧
      (V : Set X).Nonempty ∧ ((C : Set X) ∩ (V : Set X)ᶜ).Nonempty := by
  have hd : Dense Fᶜ := (isClosed_isNowhereDense_iff_compl.mp ⟨hFc, hF⟩).2
  have hne : ((C : Set X) ∩ Fᶜ).Nonempty := hd.inter_open_nonempty C C.isOpen hCn
  obtain ⟨a, ha, b, hb, hab⟩ := exists_two_points_open (C.isOpen.inter hFc.isOpen_compl) hne
  have hdis : Disjoint (L ∪ {a}) (N ∪ {b}) := by
    refine disjoint_left.mpr ?_
    rintro x (hx | hx) (hy | hy)
    · exact disjoint_left.mp hLN hx hy
    · exact hb.2 (mem_singleton_iff.mp hy ▸ hLF hx)
    · exact ha.2 (mem_singleton_iff.mp hx ▸ hNF hy)
    · exact hab ((mem_singleton_iff.mp hx).symm.trans (mem_singleton_iff.mp hy))
  obtain ⟨V, hLV, hVN⟩ := exists_clopen_superset_avoiding
    (hLc.union isCompact_singleton) (hNc.isClosed.union isClosed_singleton) hdis
  refine ⟨V ⊓ C, inter_subset_right, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨hLV (Or.inl hx), hLC hx⟩
  · exact hVN.mono inter_subset_left subset_union_left
  · exact ⟨a, hLV (Or.inr rfl), ha.1⟩
  · refine ⟨b, hb.1, ?_⟩
    intro hbV
    exact disjoint_left.mp hVN hbV.1 (Or.inr rfl)

omit [ZeroDimensionalSpace X] in
/-- A signature fibre of a finite clopen family is itself clopen. -/
theorem isClopen_fibre_finite {ι : Type*} [Finite ι] (A : ι → Clopens X) (t : ι → Bool) :
    IsClopen (ClopenPatterns.fibre A t) := by
  rw [ClopenPatterns.fibre_eq_iInter]
  exact isClopen_iInter_of_finite fun i ↦ (ClopenPatterns.literal A (i, t i)).isClopen

end TopologyByExample.Conj5CantorHomeomorph
end

/-! ## Splitting matched finite clopen atoms with a prescribed compact graph -/

noncomputable section
open Set Topology TopologicalSpace
open TopologyByExample.ClopenPatterns

namespace TopologyByExample.Conj5CantorHomeomorph

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [CompactSpace X] [CompactSpace Y] [T2Space Y]
  [ZeroDimensionalSpace Y] [PerfectSpace Y] [Finite ι]

omit [T2Space Y] [ZeroDimensionalSpace Y] [PerfectSpace Y] [Finite ι] in
/-- Matched compact clopen families have exactly the same inhabited complete atoms. -/
theorem fibre_nonempty_iff {A : ι → Clopens X} {B : ι → Clopens Y}
    (h : SamePatterns A B) (t : ι → Bool) :
    (fibre A t).Nonempty ↔ (fibre B t).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := h.exists_signature x
    exact ⟨y, hy.trans hx⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := h.symm.exists_signature y
    exact ⟨x, hx.trans hy⟩

/-- One atom can be split while respecting a compact prescribed partial matching. -/
theorem exists_atom_split {A : ι → Clopens X} {B : ι → Clopens Y}
    (h : SamePatterns A B) {K : Set (X × Y)} (hKc : IsCompact K)
    (hKi : Set.InjOn Prod.snd K) (hKn : IsNowhereDense (Prod.snd '' K))
    (hKs : ∀ p ∈ K, signature A p.1 = signature B p.2)
    (U : Clopens X) (t : ι → Bool) :
    ∃ V : Clopens Y, (V : Set Y) ⊆ fibre B t ∧
      ((V : Set Y).Nonempty ↔ (fibre A t ∩ (U : Set X)).Nonempty) ∧
      ((fibre B t ∩ (V : Set Y)ᶜ).Nonempty ↔ (fibre A t ∩ (U : Set X)ᶜ).Nonempty) ∧
      ∀ p ∈ K, signature A p.1 = t → (p.1 ∈ U ↔ p.2 ∈ V) := by
  classical
  have hAC := isClopen_fibre_finite A t
  have hBC := isClopen_fibre_finite B t
  by_cases hp : (fibre A t ∩ (U : Set X)).Nonempty
  swap
  · refine ⟨⊥, empty_subset _, ?_, ?_, ?_⟩
    · simpa using hp
    · constructor
      · intro hn
        obtain ⟨x, hx⟩ := (fibre_nonempty_iff h t).mpr (by simpa using hn)
        exact ⟨x, hx, fun hxU ↦ hp ⟨x, hx, hxU⟩⟩
      · rintro ⟨x, hx, _⟩
        simpa using (fibre_nonempty_iff h t).mp ⟨x, hx⟩
    · intro p hpK hpt
      constructor
      · intro hpU
        exact (hp ⟨p.1, hpt, hpU⟩).elim
      · exact False.elim
  by_cases hn : (fibre A t ∩ (U : Set X)ᶜ).Nonempty
  swap
  · refine ⟨⟨fibre B t, hBC⟩, subset_rfl, ?_, ?_, ?_⟩
    · exact iff_of_true ((fibre_nonempty_iff h t).mp (hp.mono inter_subset_left)) hp
    · simpa using hn
    · intro p hpK hpt
      refine ⟨fun _ ↦ (hKs p hpK).symm.trans hpt, fun _ ↦ ?_⟩
      by_contra hpU
      exact hn ⟨p.1, hpt, hpU⟩
  let L := Prod.snd '' (K ∩ Prod.fst ⁻¹' (fibre A t ∩ (U : Set X)))
  let N := Prod.snd '' (K ∩ Prod.fst ⁻¹' (fibre A t ∩ (U : Set X)ᶜ))
  have hLc : IsCompact L := (hKc.inter_right
    ((hAC.inter U.isClopen).isClosed.preimage continuous_fst)).image continuous_snd
  have hNc : IsCompact N := (hKc.inter_right
    ((hAC.inter U.isClopen.compl).isClosed.preimage continuous_fst)).image continuous_snd
  have hLF : L ⊆ Prod.snd '' K := image_mono inter_subset_left
  have hNF : N ⊆ Prod.snd '' K := image_mono inter_subset_left
  have hLC : L ⊆ fibre B t := by
    rintro y ⟨p, ⟨hpK, hpt, _⟩, rfl⟩
    exact (hKs p hpK).symm.trans hpt
  have hLN : Disjoint L N := by
    refine disjoint_left.mpr ?_
    rintro y ⟨p, ⟨hpK, _, hpU⟩, hpy⟩ ⟨q, ⟨hqK, _, hqU⟩, hqy⟩
    have hpq := hKi hpK hqK (hpy.trans hqy.symm)
    exact hqU (hpq ▸ hpU)
  obtain ⟨V, hVB, hLV, hVN, hVn, hBVn⟩ := exists_clopen_split
    (C := ⟨fibre B t, hBC⟩) ((fibre_nonempty_iff h t).mp (hp.mono inter_subset_left))
    (hKc.image continuous_snd).isClosed hKn hLc hNc hLC hLF hNF hLN
  refine ⟨V, hVB, iff_of_true hVn hp, iff_of_true hBVn hn, ?_⟩
  intro p hpK hpt
  constructor
  · intro hpU
    exact hLV ⟨p, ⟨hpK, hpt, hpU⟩, rfl⟩
  · intro hpV
    by_contra hpU
    exact disjoint_left.mp hVN hpV ⟨p, ⟨hpK, hpt, hpU⟩, rfl⟩

end TopologyByExample.Conj5CantorHomeomorph
end

/-! ## Extending finite clopen correspondences relative to a compact matching -/

noncomputable section
open Set Topology TopologicalSpace
open TopologyByExample.ClopenPatterns

namespace TopologyByExample.Conj5CantorHomeomorph

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [CompactSpace X] [CompactSpace Y] [T2Space Y]
  [ZeroDimensionalSpace Y] [PerfectSpace Y]

/-- A prescribed clopen cut extends a finite pattern equivalence and its compact partial map. -/
theorem exists_matching_clopen_relative [Finite ι]
    {A : ι → Clopens X} {B : ι → Clopens Y} (h : SamePatterns A B)
    {K : Set (X × Y)} (hKc : IsCompact K) (hKi : Set.InjOn Prod.snd K)
    (hKn : IsNowhereDense (Prod.snd '' K))
    (hKs : ∀ p ∈ K, signature A p.1 = signature B p.2) (U : Clopens X) :
    ∃ V : Clopens Y,
      (∀ s : Finset (ι × Bool),
        ((cell A s ∩ (U : Set X)).Nonempty ↔ (cell B s ∩ (V : Set Y)).Nonempty) ∧
        ((cell A s ∩ (U : Set X)ᶜ).Nonempty ↔ (cell B s ∩ (V : Set Y)ᶜ).Nonempty)) ∧
      ∀ p ∈ K, p.1 ∈ U ↔ p.2 ∈ V := by
  classical
  choose V hVB hVp hVn hVK using exists_atom_split h hKc hKi hKn hKs U
  let W : Clopens Y := ⟨⋃ t, (V t : Set Y), isClopen_iUnion_of_finite fun t ↦ (V t).isClopen⟩
  have hWV (y : Y) : y ∈ W ↔ y ∈ V (signature B y) := by
    constructor
    · intro hy
      obtain ⟨t, ht⟩ := mem_iUnion.mp hy
      have he : signature B y = t := hVB t ht
      exact he.symm ▸ ht
    · intro hy
      exact mem_iUnion.mpr ⟨signature B y, hy⟩
  refine ⟨W, ?_, ?_⟩
  · intro s
    constructor
    · constructor
      · rintro ⟨x, hx, hxU⟩
        obtain ⟨y, hy⟩ := (hVp (signature A x)).mpr ⟨x, rfl, hxU⟩
        have hsig : signature A x = signature B y := (hVB _ hy).symm
        exact ⟨y, (mem_cell_of_signature_eq hsig s).mp hx,
          mem_iUnion.mpr ⟨signature A x, hy⟩⟩
      · rintro ⟨y, hy, hyW⟩
        obtain ⟨x, hxt, hxU⟩ := (hVp (signature B y)).mp ⟨y, (hWV y).mp hyW⟩
        exact ⟨x, (mem_cell_of_signature_eq hxt s).mpr hy, hxU⟩
    · constructor
      · rintro ⟨x, hx, hxU⟩
        obtain ⟨y, hyt, hyV⟩ := (hVn (signature A x)).mpr ⟨x, rfl, hxU⟩
        refine ⟨y, (mem_cell_of_signature_eq hyt.symm s).mp hx, ?_⟩
        intro hyW
        exact hyV (hyt ▸ (hWV y).mp hyW)
      · rintro ⟨y, hy, hyW⟩
        have hyV : y ∉ V (signature B y) := fun h ↦ hyW ((hWV y).mpr h)
        obtain ⟨x, hxt, hxU⟩ := (hVn (signature B y)).mp ⟨y, rfl, hyV⟩
        exact ⟨x, (mem_cell_of_signature_eq hxt s).mpr hy, hxU⟩
  · intro p hp
    rw [hWV, ← hKs p hp]
    exact hVK (signature A p.1) p hp rfl

/-- Every paired clopen agrees at every pair of a prescribed partial matching. -/
def Respects (R : Set (Clopens X × Clopens Y)) (K : Set (X × Y)) : Prop :=
  ∀ C ∈ R, ∀ p ∈ K, p.1 ∈ C.1 ↔ p.2 ∈ C.2

omit [CompactSpace X] [CompactSpace Y] [T2Space Y]
  [ZeroDimensionalSpace Y] [PerfectSpace Y] in
/-- Agreement on paired clopens gives agreement on their complete signatures. -/
theorem Respects.signature {R : Set (Clopens X × Clopens Y)} {K : Set (X × Y)}
    (h : Respects R K) {p : X × Y} (hp : p ∈ K) :
    signature (fun i : R ↦ i.val.1) p.1 = signature (fun i : R ↦ i.val.2) p.2 := by
  classical
  funext i
  exact decide_eq_decide.mpr (h i.val i.property p hp)

/-- A finite clopen correspondence extends on the left while retaining its compact partial map. -/
theorem extend_left_relative {R : Set (Clopens X × Clopens Y)}
    (hR : Corresponds R) (hRf : R.Finite) {K : Set (X × Y)}
    (hKc : IsCompact K) (hKi : Set.InjOn Prod.snd K)
    (hKn : IsNowhereDense (Prod.snd '' K)) (hRK : Respects R K) (U : Clopens X) :
    ∃ V : Clopens Y, Corresponds (insert (U, V) R) ∧ Respects (insert (U, V) R) K := by
  let : Finite R := hRf.to_subtype
  obtain ⟨V, hV, hVK⟩ := exists_matching_clopen_relative hR.samePatterns hKc hKi hKn
    (fun _ hp ↦ hRK.signature hp) U
  refine ⟨V, hR.insert_of_matching hV, ?_⟩
  intro C hC p hp
  rcases mem_insert_iff.mp hC with rfl | hC
  · exact hVK p hp
  · exact hRK C hC p hp

end TopologyByExample.Conj5CantorHomeomorph
end

/-! ## Finite relative homeomorphism states and point extensions -/

noncomputable section
open Set Topology TopologicalSpace
open TopologyByExample.ClopenPatterns

namespace TopologyByExample.Conj5CantorHomeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A compact partial point matching together with a finite compatible clopen correspondence. -/
structure MatchingState (D : Set X) (E : Set Y) where
  /-- The compact graph of the partial matching. -/
  graph : Set (X × Y)
  /-- The graph is compact. -/
  compact_graph : IsCompact graph
  /-- No source point is assigned two values. -/
  fst_inj : Set.InjOn Prod.fst graph
  /-- No target point is assigned two antecedents. -/
  snd_inj : Set.InjOn Prod.snd graph
  /-- The prescribed source set is nowhere dense. -/
  fst_thin : IsNowhereDense (Prod.fst '' graph)
  /-- The prescribed target set is nowhere dense. -/
  snd_thin : IsNowhereDense (Prod.snd '' graph)
  /-- Membership of the prescribed dense sets agrees on the graph. -/
  dense_agree : ∀ p ∈ graph, p.1 ∈ D ↔ p.2 ∈ E
  /-- The paired clopens. -/
  pairs : Set (Clopens X × Clopens Y)
  /-- Only finitely many pairs have been chosen. -/
  finite_pairs : pairs.Finite
  /-- Every finite Boolean pattern is preserved. -/
  corresponds : Corresponds pairs
  /-- The clopens agree at every prescribed point pair. -/
  respects : Respects pairs graph

namespace MatchingState

variable {D : Set X} {E : Set Y}

/-- Reverse a matching state and its two clopen families. -/
def swap (s : MatchingState D E) : MatchingState E D where
  graph := Prod.swap '' s.graph
  compact_graph := s.compact_graph.image continuous_swap
  fst_inj := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
    exact congrArg Prod.swap (s.snd_inj hp hq hpq)
  snd_inj := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
    exact congrArg Prod.swap (s.fst_inj hp hq hpq)
  fst_thin := by simpa [image_image, Function.comp_def] using s.snd_thin
  snd_thin := by simpa [image_image, Function.comp_def] using s.fst_thin
  dense_agree := by
    rintro _ ⟨p, hp, rfl⟩
    exact (s.dense_agree p hp).symm
  pairs := Prod.swap '' s.pairs
  finite_pairs := s.finite_pairs.image _
  corresponds := s.corresponds.swap
  respects := by
    rintro _ ⟨C, hC, rfl⟩ _ ⟨p, hp, rfl⟩
    exact (s.respects C hC p hp).symm

variable [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
  [ZeroDimensionalSpace X] [ZeroDimensionalSpace Y] [PerfectSpace X] [PerfectSpace Y]

omit [T2Space X] [ZeroDimensionalSpace X] [PerfectSpace X] in
/-- Add a prescribed source clopen without changing the point matching. -/
theorem extend_left_clopen (s : MatchingState D E) (U : Clopens X) :
    ∃ t : MatchingState D E, s.pairs ⊆ t.pairs ∧ t.graph = s.graph ∧
      ∃ V, (U, V) ∈ t.pairs := by
  obtain ⟨V, hV, hVK⟩ := extend_left_relative s.corresponds s.finite_pairs
    s.compact_graph s.snd_inj s.snd_thin s.respects U
  let t : MatchingState D E := { s with
    pairs := insert (U, V) s.pairs
    finite_pairs := s.finite_pairs.insert _
    corresponds := hV
    respects := hVK }
  exact ⟨t, subset_insert _ _, rfl, V, mem_insert _ _⟩

omit [T2Space Y] [ZeroDimensionalSpace Y] [PerfectSpace Y] in
/-- Add a prescribed target clopen without changing the point matching. -/
theorem extend_right_clopen (s : MatchingState D E) (V : Clopens Y) :
    ∃ t : MatchingState D E, s.pairs ⊆ t.pairs ∧ t.graph = s.graph ∧
      ∃ U, (U, V) ∈ t.pairs := by
  obtain ⟨t, ht, hgraph, U, hU⟩ := s.swap.extend_left_clopen V
  refine ⟨t.swap, ?_, ?_, U, ?_⟩
  · intro C hC
    exact ⟨C.swap, ht ⟨C, hC, rfl⟩, Prod.swap_swap C⟩
  · change Prod.swap '' t.graph = s.graph
    rw [hgraph]
    simp [swap, image_image]
  · exact ⟨(V, U), hU, rfl⟩

omit [CompactSpace X] [ZeroDimensionalSpace X] [ZeroDimensionalSpace Y] in
/-- Add a source dense-set point, choosing its partner in the correct unused target atom. -/
theorem extend_left_point (hE : Dense E) (s : MatchingState D E) {x : X} (hx : x ∈ D) :
    ∃ t : MatchingState D E, t.pairs = s.pairs ∧ s.graph ⊆ t.graph ∧
      x ∈ Prod.fst '' t.graph := by
  classical
  by_cases hxK : x ∈ Prod.fst '' s.graph
  · exact ⟨s, rfl, subset_rfl, hxK⟩
  let : Finite s.pairs := s.finite_pairs.to_subtype
  let A (i : s.pairs) := i.val.1
  let B (i : s.pairs) := i.val.2
  let H := fibre B (signature A x)
  have hHo : IsOpen H := (isClopen_fibre_finite B (signature A x)).isOpen
  have hHn : H.Nonempty := s.corresponds.samePatterns.exists_signature x
  have hFc := (s.compact_graph.image continuous_snd).isClosed
  have hd := (isClosed_isNowhereDense_iff_compl.mp ⟨hFc, s.snd_thin⟩).2
  have hne := hd.inter_open_nonempty H hHo hHn
  obtain ⟨y, hyE, hyH, hyK⟩ := hE.exists_mem_open (hHo.inter hFc.isOpen_compl) hne
  have hnot : (x, y) ∉ s.graph := fun h ↦ hxK ⟨(x, y), h, rfl⟩
  have hxThin : IsNowhereDense ({x} : Set X) :=
    (isClosed_isNowhereDense_iff_compl.mpr ⟨isOpen_compl_singleton, dense_compl_singleton x⟩).2
  have hyThin : IsNowhereDense ({y} : Set Y) :=
    (isClosed_isNowhereDense_iff_compl.mpr ⟨isOpen_compl_singleton, dense_compl_singleton y⟩).2
  have hres : Respects s.pairs (insert (x, y) s.graph) := by
    intro C hC p hp
    rcases mem_insert_iff.mp hp with rfl | hp
    · exact decide_eq_decide.mp (congrFun hyH.symm ⟨C, hC⟩)
    · exact s.respects C hC p hp
  let t : MatchingState D E := {
    graph := insert (x, y) s.graph
    compact_graph := s.compact_graph.insert _
    fst_inj := (injOn_insert hnot).mpr ⟨s.fst_inj, hxK⟩
    snd_inj := (injOn_insert hnot).mpr ⟨s.snd_inj, hyK⟩
    fst_thin := by simpa [image_insert_eq, union_singleton] using s.fst_thin.union hxThin
    snd_thin := by simpa [image_insert_eq, union_singleton] using s.snd_thin.union hyThin
    dense_agree := by
      intro p hp
      rcases mem_insert_iff.mp hp with rfl | hp
      · exact iff_of_true hx hyE
      · exact s.dense_agree p hp
    pairs := s.pairs
    finite_pairs := s.finite_pairs
    corresponds := s.corresponds
    respects := hres }
  exact ⟨t, rfl, subset_insert _ _, (x, y), mem_insert _ _, rfl⟩

omit [CompactSpace Y] [ZeroDimensionalSpace X] [ZeroDimensionalSpace Y] in
/-- Add a target dense-set point using the reversed construction. -/
theorem extend_right_point (hD : Dense D) (s : MatchingState D E) {y : Y} (hy : y ∈ E) :
    ∃ t : MatchingState D E, t.pairs = s.pairs ∧ s.graph ⊆ t.graph ∧
      y ∈ Prod.snd '' t.graph := by
  obtain ⟨t, ht, hgraph, p, hp, hpy⟩ := s.swap.extend_left_point hD hy
  refine ⟨t.swap, ?_, ?_, p.swap, ⟨p, hp, rfl⟩, hpy⟩
  · change Prod.swap '' t.pairs = s.pairs
    rw [ht]
    simp [swap, image_image]
  · intro p hp
    exact ⟨p.swap, hgraph ⟨p, hp, rfl⟩, Prod.swap_swap p⟩

end MatchingState
end TopologyByExample.Conj5CantorHomeomorph
end

/-! ## Countable relative back-and-forth for Cantor spaces -/

noncomputable section
open Set Topology TopologicalSpace
open TopologyByExample.ClopenPatterns

namespace TopologyByExample.Conj5CantorHomeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
  [ZeroDimensionalSpace X] [ZeroDimensionalSpace Y] [PerfectSpace X] [PerfectSpace Y]

namespace MatchingState

/-- One stage satisfies one clopen and one dense-set-point requirement on each side. -/
theorem exists_extend {D : Set X} {E : Set Y} (hD : Dense D) (hE : Dense E)
    (s : MatchingState D E) (U : Clopens X) (V : Clopens Y)
    {x : X} (hx : x ∈ D) {y : Y} (hy : y ∈ E) :
    ∃ t : MatchingState D E, s.pairs ⊆ t.pairs ∧ s.graph ⊆ t.graph ∧
      (∃ W, (U, W) ∈ t.pairs) ∧ (∃ W, (W, V) ∈ t.pairs) ∧
      x ∈ Prod.fst '' t.graph ∧ y ∈ Prod.snd '' t.graph := by
  obtain ⟨a, hsa, hag, Wa, hWa⟩ := s.extend_left_clopen U
  obtain ⟨b, hab, hbg, Wb, hWb⟩ := a.extend_right_clopen V
  obtain ⟨c, hcp, hbc, hxc⟩ := b.extend_left_point hE hx
  obtain ⟨d, hdp, hcd, hyd⟩ := c.extend_right_point hD hy
  refine ⟨d, ?_, ?_, ?_, ?_, image_mono hcd hxc, hyd⟩
  · rw [hdp, hcp]
    exact hsa.trans hab
  · rw [← hag, ← hbg]
    exact hbc.trans hcd
  · refine ⟨Wa, ?_⟩
    rw [hdp, hcp]
    exact hab hWa
  · exact ⟨Wb, by simpa [hdp, hcp] using hWb⟩

end MatchingState

/-- Extend a compact partial matching to a homeomorphism matching the countable dense sets. -/
theorem exists_homeomorph_of_matchingState [Nonempty X] [Nonempty Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    {D : Set X} {E : Set Y} (hD : Dense D) (hDc : D.Countable)
    (hE : Dense E) (hEc : E.Countable) (initial : MatchingState D E) :
    ∃ e : X ≃ₜ Y, (∀ p ∈ initial.graph, e p.1 = p.2) ∧ e '' D = E := by
  classical
  let : Countable (Clopens X) := Clopens.countable_iff_secondCountable.mpr inferInstance
  let : Countable (Clopens Y) := Clopens.countable_iff_secondCountable.mpr inferInstance
  let : Countable D := hDc.to_subtype
  let : Countable E := hEc.to_subtype
  let : Nonempty D := hD.nonempty.to_subtype
  let : Nonempty E := hE.nonempty.to_subtype
  obtain ⟨U, hU⟩ := exists_surjective_nat (Clopens X)
  obtain ⟨V, hV⟩ := exists_surjective_nat (Clopens Y)
  obtain ⟨d, hd⟩ := exists_surjective_nat D
  obtain ⟨e, he⟩ := exists_surjective_nat E
  have hex (n : ℕ) (s : MatchingState D E) :=
    s.exists_extend hD hE (U n) (V n) (d n).property (e n).property
  let next (n : ℕ) (s : MatchingState D E) := (hex n s).choose
  let s : ℕ → MatchingState D E := Nat.rec initial next
  have hs (n : ℕ) := (hex n (s n)).choose_spec
  have hpmono : Monotone (fun n ↦ (s n).pairs) :=
    monotone_nat_of_le_succ fun n ↦ (hs n).1
  have hgmono : Monotone (fun n ↦ (s n).graph) :=
    monotone_nat_of_le_succ fun n ↦ (hs n).2.1
  let R : Set (Clopens X × Clopens Y) := ⋃ n, (s n).pairs
  have hR : Corresponds R := Corresponds.iUnion (fun n ↦ (s n).corresponds) hpmono.directed_le
  let A (i : R) := i.val.1
  let B (i : R) := i.val.2
  have hA : Function.Surjective A := by
    intro C
    obtain ⟨n, rfl⟩ := hU C
    obtain ⟨W, hW⟩ := (hs n).2.2.1
    exact ⟨⟨(U n, W), mem_iUnion.mpr ⟨n + 1, hW⟩⟩, rfl⟩
  have hB : Function.Surjective B := by
    intro C
    obtain ⟨n, rfl⟩ := hV C
    obtain ⟨W, hW⟩ := (hs n).2.2.2.1
    exact ⟨⟨(W, V n), mem_iUnion.mpr ⟨n + 1, hW⟩⟩, rfl⟩
  obtain ⟨f, hf⟩ := hR.samePatterns.exists_homeomorph_signature hA hB
  have hpins (n : ℕ) (p : X × Y) (hp : p ∈ (s n).graph) : f p.1 = p.2 := by
    apply signature_injective hB
    rw [hf]
    funext i
    obtain ⟨m, hm⟩ := mem_iUnion.mp i.property
    exact decide_eq_decide.mpr ((s (max n m)).respects i.val
      (hpmono (le_max_right n m) hm) p (hgmono (le_max_left n m) hp))
  refine ⟨f, hpins 0, ?_⟩
  apply Subset.antisymm
  · rintro z ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := hd ⟨x, hx⟩
    have hxn := (hs n).2.2.2.2.1
    obtain ⟨p, hp, hpx⟩ := hxn
    have hpx' : p.1 = x := hpx.trans (congrArg Subtype.val hn)
    have hpy : p.2 ∈ E := ((s (n + 1)).dense_agree p hp).mp (hpx' ▸ hx)
    simpa [← hpx', hpins (n + 1) p hp] using hpy
  · intro y hy
    obtain ⟨n, hn⟩ := he ⟨y, hy⟩
    obtain ⟨p, hp, hpy⟩ := (hs n).2.2.2.2.2
    have hpy' : p.2 = y := hpy.trans (congrArg Subtype.val hn)
    have hpx : p.1 ∈ D := ((s (n + 1)).dense_agree p hp).mpr (hpy' ▸ hy)
    exact ⟨p.1, hpx, (hpins (n + 1) p hp).trans hpy'⟩

end TopologyByExample.Conj5CantorHomeomorph
end

/-! ## Relative countable-dense homogeneity of Cantor spaces -/

noncomputable section
open Set Topology TopologicalSpace
open TopologyByExample.ClopenPatterns

namespace TopologyByExample.Conj5CantorHomeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
  [ZeroDimensionalSpace X] [ZeroDimensionalSpace Y] [PerfectSpace X] [PerfectSpace Y]
  [Nonempty X] [Nonempty Y] [SecondCountableTopology X] [SecondCountableTopology Y]

/-- Extend a closed nowhere-dense homeomorphism while matching the two countable dense subsets. -/
theorem exists_relative_homeomorph {D : Set X} {E : Set Y}
    (hD : Dense D) (hDc : D.Countable) (hE : Dense E) (hEc : E.Countable)
    {A : Set X} {B : Set Y} (hAc : IsClosed A)
    (hA : IsNowhereDense A) (hB : IsNowhereDense B)
    (h0 : A ≃ₜ B) (h0D : ∀ a : A, a.val ∈ D ↔ (h0 a).val ∈ E) :
    ∃ e : X ≃ₜ Y, (∀ a : A, e a.val = (h0 a).val) ∧ e '' D = E := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hAc.isCompact
  let g (a : A) : X × Y := (a.val, (h0 a).val)
  let K := range g
  have hKc : IsCompact K := isCompact_range
    (continuous_subtype_val.prodMk (continuous_subtype_val.comp h0.continuous))
  have hfst : Prod.fst '' K = A := by
    ext x
    constructor
    · rintro ⟨p, ⟨a, rfl⟩, rfl⟩
      exact a.property
    · intro hx
      exact ⟨g ⟨x, hx⟩, mem_range_self _, rfl⟩
  have hsnd : Prod.snd '' K = B := by
    ext y
    constructor
    · rintro ⟨p, ⟨a, rfl⟩, rfl⟩
      exact (h0 a).property
    · intro hy
      obtain ⟨a, ha⟩ := h0.surjective ⟨y, hy⟩
      exact ⟨g a, mem_range_self _, congrArg Subtype.val ha⟩
  let initial : MatchingState D E := {
    graph := K
    compact_graph := hKc
    fst_inj := by
      rintro p ⟨a, rfl⟩ q ⟨b, rfl⟩ hab
      exact congrArg g (Subtype.ext hab)
    snd_inj := by
      rintro p ⟨a, rfl⟩ q ⟨b, rfl⟩ hab
      exact congrArg g (h0.injective (Subtype.ext hab))
    fst_thin := hfst.symm ▸ hA
    snd_thin := hsnd.symm ▸ hB
    dense_agree := by
      rintro p ⟨a, rfl⟩
      exact h0D a
    pairs := ∅
    finite_pairs := finite_empty
    corresponds := corresponds_empty
    respects := fun _ h ↦ h.elim }
  obtain ⟨e, he, hDE⟩ := exists_homeomorph_of_matchingState hD hDc hE hEc initial
  exact ⟨e, fun a ↦ he (g a) (mem_range_self a), hDE⟩

/-- A homeomorphism between Cantor spaces can match prescribed countable dense sets. -/
theorem exists_homeomorph_dense {D : Set X} {E : Set Y}
    (hD : Dense D) (hDc : D.Countable) (hE : Dense E) (hEc : E.Countable) :
    ∃ e : X ≃ₜ Y, e '' D = E := by
  let initial : MatchingState D E := {
    graph := ∅
    compact_graph := isCompact_empty
    fst_inj := by simp
    snd_inj := by simp
    fst_thin := by simp
    snd_thin := by simp
    dense_agree := fun _ h ↦ h.elim
    pairs := ∅
    finite_pairs := finite_empty
    corresponds := corresponds_empty
    respects := fun _ h ↦ h.elim }
  obtain ⟨e, _, h⟩ := exists_homeomorph_of_matchingState hD hDc hE hEc initial
  exact ⟨e, h⟩

end TopologyByExample.Conj5CantorHomeomorph
end

/-! ## Closed relations and compact countable saturation -/

noncomputable section
open Set Topology TopologicalSpace

namespace TopologyByExample.Conj5Cantor

variable {X : Type*}

/-- The image of a set under a relation. -/
def relationImage (R : Set (X × X)) (S : Set X) : Set X :=
  {y | ∃ x ∈ S, (x, y) ∈ R}

/-- A relational image is the union of the sections at its points. -/
theorem relationImage_eq_biUnion (R : Set (X × X)) (S : Set X) :
    relationImage R S = ⋃ x ∈ S, {y | (x, y) ∈ R} := by
  ext y
  simp [relationImage]

/-- Relational images are monotone in the input set. -/
theorem relationImage_mono (R : Set (X × X)) {S T : Set X} (hST : S ⊆ T) :
    relationImage R S ⊆ relationImage R T := by
  rintro y ⟨x, hx, hxy⟩
  exact ⟨x, hST hx, hxy⟩

variable [TopologicalSpace X]

/-- The image of a compact set under a closed relation on a compact space is compact. -/
theorem isCompact_relationImage [CompactSpace X] {R : Set (X × X)} (hR : IsClosed R)
    {S : Set X} (hS : IsCompact S) : IsCompact (relationImage R S) := by
  have he : relationImage R S = Prod.snd '' ((S ×ˢ univ) ∩ R) := by
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨(x, y), ⟨⟨hx, trivial⟩, hxy⟩, rfl⟩
    · rintro ⟨⟨x, z⟩, ⟨⟨hx, _⟩, hxz⟩, rfl⟩
      exact ⟨x, hx, hxz⟩
  rw [he]
  exact ((hS.prod isCompact_univ).inter_right hR).image continuous_snd

/-- Countably many nowhere-dense sections have meager relational image. -/
theorem isMeagre_relationImage_of_countable {R : Set (X × X)}
    (hR : ∀ x, IsNowhereDense {y | (x, y) ∈ R}) {S : Set X} (hS : S.Countable) :
    IsMeagre (relationImage R S) := by
  rw [relationImage_eq_biUnion]
  exact isMeagre_biUnion hS fun x _ ↦ (hR x).isMeagre

/-- A compact countable set has nowhere-dense image under a closed relation with thin sections. -/
theorem isNowhereDense_relationImage_of_countable [CompactSpace X] [T2Space X]
    {R : Set (X × X)} (hRc : IsClosed R) (hR : ∀ x, IsNowhereDense {y | (x, y) ∈ R})
    {S : Set X} (hSc : IsCompact S) (hS : S.Countable) :
    IsNowhereDense (relationImage R S) := by
  apply (isCompact_relationImage hRc hSc).isClosed.isNowhereDense_iff.mpr
  exact interior_eq_empty_iff_dense_compl.mpr
    (dense_of_mem_residual (isMeagre_relationImage_of_countable hR hS))

/-- A closed relation missing the square of a compact set misses a neighborhood square. -/
theorem exists_open_square_avoiding {Q : Set (X × X)} (hQ : IsClosed Q)
    {S : Set X} (hS : IsCompact S) (hSQ : Disjoint (S ×ˢ S) Q) :
    ∃ V : Set X, IsOpen V ∧ S ⊆ V ∧ Disjoint (V ×ˢ V) Q := by
  obtain ⟨U, V, hU, hV, hSU, hSV, hUV⟩ := generalized_tube_lemma hS hS
    hQ.isOpen_compl (disjoint_left.mp hSQ)
  refine ⟨U ∩ V, hU.inter hV, subset_inter hSU hSV, disjoint_left.mpr ?_⟩
  intro p hp hpQ
  exact hUV ⟨hp.1.1, hp.2.2⟩ hpQ

/-- Two points are related when they lie in one component of the specified closed set. -/
def componentRelation (F : Set X) : Set (X × X) :=
  {p | p.2 ∈ connectedComponentIn F p.1}

/-- The component relation of a compact closed set is closed in the ambient square. -/
theorem isClosed_componentRelation [CompactSpace X] [T2Space X]
    {F : Set X} (hF : IsClosed F) : IsClosed (componentRelation F) := by
  let : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  let Q : Set (F × F) :=
    {p | ConnectedComponents.mk p.1 = ConnectedComponents.mk p.2}
  have hQ : IsClosed Q := isClosed_eq
    (ConnectedComponents.continuous_coe.comp continuous_fst)
    (ConnectedComponents.continuous_coe.comp continuous_snd)
  have he : componentRelation F = (fun p : F × F ↦ ((p.1 : X), (p.2 : X))) '' Q := by
    ext p
    constructor
    · intro hp
      have hx : p.1 ∈ F := by
        by_contra hx
        simp [componentRelation, connectedComponentIn_eq_empty hx] at hp
      have hy : p.2 ∈ F := connectedComponentIn_subset F p.1 hp
      refine ⟨(⟨p.1, hx⟩, ⟨p.2, hy⟩), ?_, rfl⟩
      apply ConnectedComponents.coe_eq_coe'.mpr
      have hp' : (⟨p.2, hy⟩ : F) ∈ connectedComponent ⟨p.1, hx⟩ := by
        rw [componentRelation, mem_ofPred_eq, connectedComponentIn_eq_image hx] at hp
        obtain ⟨z, hz, he⟩ := hp
        have hz' : z = ⟨p.2, hy⟩ := Subtype.ext he
        exact hz' ▸ hz
      rw [← connectedComponent_eq hp']
      exact mem_connectedComponent
    · rintro ⟨⟨x, y⟩, hp, rfl⟩
      change (y : X) ∈ connectedComponentIn F x
      rw [connectedComponentIn_eq_image x.property]
      refine ⟨y, ?_, rfl⟩
      change y ∈ connectedComponent x
      rw [ConnectedComponents.coe_eq_coe.mp hp]
      exact mem_connectedComponent
  rw [he]
  exact (hQ.isCompact.image (continuous_subtype_val.comp continuous_fst |>.prodMk
    (continuous_subtype_val.comp continuous_snd))).isClosed

/-- The closed component relation is symmetric. -/
theorem componentRelation_symm {F : Set X} {x y : X}
    (h : (x, y) ∈ componentRelation F) : (y, x) ∈ componentRelation F := by
  have hy : y ∈ F := connectedComponentIn_subset F x h
  have he : connectedComponentIn F x = connectedComponentIn F y :=
    connectedComponentIn_eq h
  rw [componentRelation, mem_ofPred_eq, ← he]
  have hx : x ∈ F := by
    by_contra hx
    simp [componentRelation, connectedComponentIn_eq_empty hx] at h
  exact mem_connectedComponentIn hx

variable [CompactSpace X] [T2Space X] [SecondCountableTopology X]

/-- The composant relation is the union of the closed component relations of basis complements. -/
theorem composantRelation_eq_iUnion :
    {p : X × X | p.2 ∈ composant p.1} =
      ⋃ U : countableBasis X, componentRelation (U.val)ᶜ := by
  ext p
  simp only [mem_ofPred_eq, composant_eq_iUnion, mem_iUnion, componentRelation, composantPiece]

/-- Every section of a basis-complement relation is nowhere dense in an indecomposable continuum. -/
theorem isNowhereDense_componentRelation [PreconnectedSpace X]
    (hX : IndecomposableSpace X) (U : countableBasis X) (x : X) :
    IsNowhereDense {y | (x, y) ∈ componentRelation U.valᶜ} :=
  hX.isNowhereDense (isCompact_composantPiece x U) isPreconnected_connectedComponentIn
    (composantPiece_ne_univ x U)

/-- Each compact countable set has nowhere-dense saturation at every closed composant stage. -/
theorem isNowhereDense_composantPieceImage [PreconnectedSpace X]
    (hX : IndecomposableSpace X) (U : countableBasis X) {S : Set X}
    (hSc : IsCompact S) (hS : S.Countable) :
    IsNowhereDense (relationImage (componentRelation U.valᶜ) S) :=
  isNowhereDense_relationImage_of_countable
    (isClosed_componentRelation (isOpen_of_mem_countableBasis U.property).isClosed_compl)
    (isNowhereDense_componentRelation hX U) hSc hS

end TopologyByExample.Conj5Cantor
end

/-! ## Finite steps for relative Cantor fusion -/

noncomputable section
open Set Topology TopologicalSpace Metric

namespace TopologyByExample.Conj5Cantor

variable {X : Type*} [MetricSpace X]

/-- A compact countable subset of a perfect compact metric space is nowhere dense. -/
theorem isNowhereDense_of_isCompact_countable [CompactSpace X] [PerfectSpace X]
    {S : Set X} (hSc : IsCompact S) (hS : S.Countable) : IsNowhereDense S := by
  have hs (x : X) : IsNowhereDense ({x} : Set X) :=
    (isClosed_isNowhereDense_iff_compl.mpr ⟨isOpen_compl_singleton, dense_compl_singleton x⟩).2
  have hm : IsMeagre S := by
    simpa using isMeagre_biUnion hS (fun x _ ↦ (hs x).isMeagre)
  exact hSc.isClosed.isNowhereDense_iff.mpr
    (interior_eq_empty_iff_dense_compl.mpr (dense_of_mem_residual hm))

/-- Removing a closed nowhere-dense set preserves density within any open window. -/
theorem exists_dense_point_avoiding {D F U : Set X} (hD : Dense D)
    (hFc : IsClosed F) (hF : IsNowhereDense F) (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ x ∈ D ∩ U, x ∉ F := by
  have hd : Dense Fᶜ :=
    (isClosed_isNowhereDense_iff_compl.mp ⟨hFc, hF⟩).2
  have hn : (U ∩ Fᶜ).Nonempty := hd.inter_open_nonempty U hU hUne
  obtain ⟨x, hx, hxD⟩ := hD.inter_open_nonempty (U ∩ Fᶜ) (hU.inter hFc.isOpen_compl) hn
  exact ⟨x, ⟨hxD, hx.1⟩, hx.2⟩

/-- A compact set has a finite approximation drawn from a dense set and avoiding a thin set. -/
theorem exists_finite_fresh_approximation [CompactSpace X] [PerfectSpace X]
    {D S U F : Set X} (hD : Dense D) (hSc : IsCompact S) (hS : S.Countable)
    (hU : IsOpen U) (hSU : S ⊆ U) (hFc : IsClosed F) (hF : IsNowhereDense F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Finset X, (↑A : Set X) ⊆ (D ∩ U) ∩ (S ∪ F)ᶜ ∧
      ∀ x ∈ S, ∃ a ∈ A, dist x a < ε := by
  classical
  let G : Set X := (D ∩ U) ∩ (S ∪ F)ᶜ
  have hc : S ⊆ ⋃ a ∈ G, ball a ε := by
    intro x hx
    obtain ⟨a, ⟨haD, haU⟩, haF⟩ := exists_dense_point_avoiding hD
      (hSc.isClosed.union hFc) ((isNowhereDense_of_isCompact_countable hSc hS).union hF)
      (hU.inter isOpen_ball) ⟨x, hSU hx, mem_ball_self hε⟩
    exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨⟨⟨haD, haU.1⟩, haF⟩,
      by simpa [dist_comm] using haU.2⟩⟩
  obtain ⟨A, hAG, hAf, hAc⟩ := hSc.elim_finite_subcover_image
    (fun _ (_ : _ ∈ G) ↦ isOpen_ball) hc
  refine ⟨hAf.toFinset, ?_, ?_⟩
  · intro a ha
    exact hAG (hAf.mem_toFinset.mp ha)
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hAc hx)
    exact ⟨a, hAf.mem_toFinset.mpr ha, hxa⟩

/-- Localizing an obstacle to an allowed closed set leaves an open neighborhood of the reserve. -/
theorem exists_open_localization {S A B : Set X} (hB : IsClosed B)
    (hSB : S ∩ B ⊆ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set X, IsOpen V ∧ S ⊆ V ∧ V ∩ B ⊆ thickening ε A := by
  refine ⟨thickening ε A ∪ Bᶜ, isOpen_thickening.union hB.isOpen_compl, ?_, ?_⟩
  · intro x hx
    by_cases hxB : x ∈ B
    · exact Or.inl (self_subset_thickening hε A (hSB ⟨hx, hxB⟩))
    · exact Or.inr hxB
  · rintro x ⟨hx | hx, hxB⟩
    · exact hx
    · exact (hx hxB).elim

/-- A countable compact reserve admits a permanent open gap for a closed thin relation. -/
theorem exists_relation_gap [CompactSpace X]
    {R : Set (X × X)} (hRc : IsClosed R)
    (hRs : ∀ x y, (x, y) ∈ R → (y, x) ∈ R)
    (hR : ∀ x, IsNowhereDense {y | (x, y) ∈ R})
    {S V : Set X} (hSc : IsCompact S) (hS : S.Countable)
    (hV : IsOpen V) (hVn : V.Nonempty) :
    ∃ W O : Set X, IsOpen W ∧ W.Nonempty ∧ closure W ⊆ V ∧ IsOpen O ∧
      S ⊆ O ∧ Disjoint (relationImage R (closure W)) O := by
  have hi := isNowhereDense_relationImage_of_countable hRc hR hSc hS
  have hc := (isCompact_relationImage hRc hSc).isClosed
  have hd := (isClosed_isNowhereDense_iff_compl.mp ⟨hc, hi⟩).2
  obtain ⟨x, hxV, hxS⟩ := hd.inter_open_nonempty V hV hVn
  obtain ⟨W, hW, hxW, hWV⟩ := isCompact_singleton.exists_isOpen_closure_subset
    ((hV.inter hc.isOpen_compl).mem_nhdsSet.mpr (singleton_subset_iff.mpr ⟨hxV, hxS⟩))
  let O := (relationImage R (closure W))ᶜ
  have hOc : IsOpen O :=
    (isCompact_relationImage hRc isClosed_closure.isCompact).isClosed.isOpen_compl
  refine ⟨W, O, hW, ⟨x, hxW (mem_singleton x)⟩,
    hWV.trans inter_subset_left, hOc, ?_, disjoint_compl_right⟩
  intro s hs hso
  obtain ⟨w, hw, hws⟩ := hso
  exact (hWV hw).2 ⟨s, hs, hRs w s hws⟩

end TopologyByExample.Conj5Cantor
end

/-! ## A complete finite stage of relative Cantor fusion -/

noncomputable section
open Set Topology TopologicalSpace Metric

namespace TopologyByExample.Conj5Cantor

variable {X : Type*} [MetricSpace X]

/-- The finite information retained after registering the first `n` obstacles. -/
structure FusionState (D T : Set X) (B : ℕ → Set X) (n : ℕ) where
  /-- All markers chosen so far. -/
  marker : Finset X
  /-- The markers frozen when each earlier obstacle was registered. -/
  allowed : Fin n → Finset X
  /-- An open neighborhood containing the reserved set. -/
  region : Set X
  /-- The region is open. -/
  isOpen_region : IsOpen region
  /-- Every marker belongs to the prescribed dense set. -/
  marker_subset : (↑marker : Set X) ⊆ D
  /-- All reserved points belong to the current region. -/
  reserve_subset : T ∪ (↑marker : Set X) ⊆ region
  /-- Later markers avoid every earlier obstacle. -/
  avoids : ∀ i : Fin n, (T ∪ (↑marker : Set X)) ∩ B i ⊆ T ∪ (↑(allowed i) : Set X)

/-- The invariants supplied by one complete fusion extension. -/
structure FusionStep (D T : Set X) (R : ℕ → Set (X × X))
    (obstacle : ℕ → Set X) (target : ℕ → ℕ) (window : ℕ → Set X) (n : ℕ)
    (s : FusionState D T obstacle n) (t : FusionState D T obstacle (n + 1)) : Prop where
  /-- Old markers remain present. -/
  marker_mono : s.marker ⊆ t.marker
  /-- Old frozen exceptions remain unchanged. -/
  allowed_old : ∀ i : Fin n, t.allowed i.castSucc = s.allowed i
  /-- The next obstacle freezes the old marker set. -/
  allowed_new : t.allowed (Fin.last n) = s.marker
  /-- The next closed region remains inside the current open one. -/
  region_subset : closure t.region ⊆ s.region
  /-- Every old reserved point is approximated by a new marker. -/
  approximates : ∀ x ∈ T ∪ (↑s.marker : Set X),
    ∃ a ∈ t.marker, a ∉ T ∪ (↑s.marker : Set X) ∧ dist x a < 1 / (n + 1 : ℝ)
  /-- The first relations are avoided away from the diagonal. -/
  square : ∀ i ≤ n, Disjoint (closure t.region ×ˢ closure t.region)
    (R i ∩ {p | 1 / (n + 1 : ℝ) ≤ dist p.1 p.2})
  /-- Old obstacles remain near their frozen exceptions. -/
  localizes : ∀ i : Fin (n + 1), closure t.region ∩ obstacle i ⊆
    thickening (1 / (n + 1 : ℝ)) (T ∪ (↑(t.allowed i) : Set X))
  /-- The designated relation has a gap in the designated window. -/
  gap : ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧ closure W ⊆ window n ∧
    Disjoint (relationImage (R (target n)) (closure W)) (closure t.region)

/-- Every finite fusion state admits the next stage, including all preservation requirements. -/
theorem exists_fusionStep [CompactSpace X] [PerfectSpace X]
    {D T : Set X} {obstacle : ℕ → Set X} {relations : ℕ → Set (X × X)}
    (hD : Dense D) (hTc : IsCompact T) (hT : T.Countable)
    (hBc : ∀ i, IsClosed (obstacle i)) (hB : ∀ i, IsNowhereDense (obstacle i))
    (hRc : ∀ i, IsClosed (relations i))
    (hRs : ∀ i x y, (x, y) ∈ relations i → (y, x) ∈ relations i)
    (hR : ∀ i x, IsNowhereDense {y | (x, y) ∈ relations i})
    (hInd : ∀ i, ∀ x ∈ D ∪ T, ∀ y ∈ D ∪ T, (x, y) ∈ relations i → x = y)
    (target : ℕ → ℕ) (window : ℕ → Set X)
    (hWo : ∀ n, IsOpen (window n)) (hWn : ∀ n, (window n).Nonempty)
    (n : ℕ) (s : FusionState D T obstacle n) :
    ∃ t : FusionState D T obstacle (n + 1),
      FusionStep D T relations obstacle target window n s t := by
  classical
  let S := T ∪ (↑s.marker : Set X)
  have hSc : IsCompact S := hTc.union s.marker.finite_toSet.isCompact
  have hS : S.Countable := hT.union s.marker.countable_toSet
  let F := ⋃ i : Fin (n + 1), obstacle i
  have hFc : IsClosed F := isClosed_iUnion_of_finite fun i ↦ hBc i
  have hF : IsNowhereDense F := IsNowhereDense.iUnion fun i ↦ hB i
  have hε : 0 < 1 / (n + 1 : ℝ) := by positivity
  obtain ⟨fresh, hfresh, happrox⟩ := exists_finite_fresh_approximation hD hSc hS
    s.isOpen_region s.reserve_subset hFc hF hε
  let A := s.marker ∪ fresh
  let allowed : Fin (n + 1) → Finset X := Fin.lastCases s.marker s.allowed
  let S' := T ∪ (↑A : Set X)
  have hAD : (↑A : Set X) ⊆ D := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact s.marker_subset hx
    · exact (hfresh hx).1.1
  have hAU : S' ⊆ s.region := by
    rintro x (hx | hx)
    · exact s.reserve_subset (Or.inl hx)
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact s.reserve_subset (Or.inr hx)
      · exact (hfresh hx).1.2
  have hfreshB (i : Fin (n + 1)) {x : X} (hx : x ∈ fresh) : x ∉ obstacle i := by
    intro hxi
    exact (hfresh hx).2 (Or.inr (mem_iUnion.mpr ⟨i, hxi⟩))
  have havoids (i : Fin (n + 1)) : S' ∩ obstacle i ⊆ T ∪ (↑(allowed i) : Set X) := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · rintro x ⟨hx | hx, hxB⟩
      · exact Or.inl hx
      · rcases Finset.mem_union.mp hx with hx | hx
        · simpa [allowed] using (Or.inr hx : x ∈ T ∪ (↑s.marker : Set X))
        · exact (hfreshB (Fin.last n) hx hxB).elim
    · rintro x ⟨hx | hx, hxB⟩
      · exact Or.inl hx
      · rcases Finset.mem_union.mp hx with hx | hx
        · simpa [allowed] using s.avoids i ⟨Or.inr hx, hxB⟩
        · exact (hfreshB i.castSucc hx hxB).elim
  have hSc' : IsCompact S' := hTc.union A.finite_toSet.isCompact
  have hS' : S'.Countable := hT.union A.countable_toSet
  let Q := ⋃ i : Fin (n + 1), relations i ∩ {p : X × X | 1 / (n + 1 : ℝ) ≤ dist p.1 p.2}
  have hQc : IsClosed Q := isClosed_iUnion_of_finite fun i ↦
    (hRc i).inter (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have hSQ : Disjoint (S' ×ˢ S') Q := by
    refine disjoint_left.mpr ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩ hxy
    obtain ⟨i, hRi, hd⟩ := mem_iUnion.mp hxy
    have hx' : x ∈ D ∪ T := hx.elim Or.inr (fun h ↦ Or.inl (hAD h))
    have hy' : y ∈ D ∪ T := hy.elim Or.inr (fun h ↦ Or.inl (hAD h))
    have he := hInd i x hx' y hy' hRi
    change 1 / (n + 1 : ℝ) ≤ dist x y at hd
    rw [he, dist_self] at hd
    exact (not_le.mpr hε) hd
  obtain ⟨V, hVo, hSV, hVQ⟩ := exists_open_square_avoiding hQc hSc' hSQ
  obtain ⟨W, O, hWo', hWn', hWV, hOo, hSO, hOW⟩ := exists_relation_gap
    (hRc (target n)) (hRs (target n)) (hR (target n)) hSc' hS' (hWo n) (hWn n)
  have hloc (i : Fin (n + 1)) := exists_open_localization (hBc i) (havoids i) hε
  choose L hLo hSL hLB using hloc
  let U := s.region ∩ V ∩ O ∩ ⋂ i, L i
  have hUo : IsOpen U := ((s.isOpen_region.inter hVo).inter hOo).inter
    (isOpen_iInter_of_finite hLo)
  have hSU : S' ⊆ U := by
    intro x hx
    exact ⟨⟨⟨hAU hx, hSV hx⟩, hSO hx⟩, mem_iInter.mpr fun i ↦ hSL i hx⟩
  obtain ⟨N, hNo, hSN, hNU⟩ := hSc'.exists_isOpen_closure_subset (hUo.mem_nhdsSet.mpr hSU)
  let t : FusionState D T obstacle (n + 1) :=
    ⟨A, allowed, N, hNo, hAD, hSN, havoids⟩
  refine ⟨t, ?_⟩
  refine ⟨Finset.subset_union_left, (by simp [t, allowed]), (by simp [t, allowed]),
    fun _ hx ↦ (hNU hx).1.1.1,
    ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := happrox x hx
    exact ⟨a, Finset.mem_union_right _ ha, fun h ↦ (hfresh ha).2 (Or.inl h), hxa⟩
  · intro i hi
    refine disjoint_left.mpr ?_
    intro p hp hpR
    exact disjoint_left.mp hVQ ⟨(hNU hp.1).1.1.2, (hNU hp.2).1.1.2⟩
      (mem_iUnion.mpr ⟨⟨i, by omega⟩, hpR⟩)
  · intro i x hx
    exact hLB i ⟨mem_iInter.mp (hNU hx.1).2 i, hx.2⟩
  · exact ⟨W, hWo', hWn', hWV,
      hOW.mono_right (fun _ hx ↦ (hNU hx).1.2)⟩

end TopologyByExample.Conj5Cantor
end

/-! ## The limit of relative Cantor fusion -/

noncomputable section
open Set Topology TopologicalSpace Metric

namespace TopologyByExample.Conj5Cantor

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- All requirements survive in the closure of the markers of a fusion trajectory. -/
theorem exists_fusionLimit {D T : Set X} {obstacle : ℕ → Set X}
    {relations : ℕ → Set (X × X)} {target : ℕ → ℕ} {window : ℕ → Set X}
    (hTc : IsCompact T) (hTB : ∀ i, T ∩ obstacle i ⊆ D)
    (s : ∀ n, FusionState D T obstacle n)
    (hs : ∀ n, FusionStep D T relations obstacle target window n (s n) (s (n + 1))) :
    ∃ P : Set X, IsCompact P ∧ Perfect P ∧ T ⊆ P ∧ P ⊆ (s 0).region ∧
      P ⊆ closure (D ∩ P) ∧
      (∀ i, ∀ x ∈ P, ∀ y ∈ P, (x, y) ∈ relations i → x = y) ∧
      (∀ i, P ∩ obstacle i ⊆ D) ∧
      ∀ n, ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧ closure W ⊆ window n ∧
        Disjoint (relationImage (relations (target n)) (closure W)) P := by
  let Q : Set X := ⋃ n, (↑(s n).marker : Set X)
  let P := closure Q
  have hmono : Monotone (fun n ↦ (s n).marker) :=
    monotone_nat_of_le_succ fun n ↦ (hs n).marker_mono
  have hanti : Antitone (fun n ↦ (s n).region) :=
    antitone_nat_of_succ_le fun n ↦ subset_closure.trans (hs n).region_subset
  have hQP (n : ℕ) : (↑(s n).marker : Set X) ⊆ P := by
    intro x hx
    exact subset_closure (mem_iUnion.mpr ⟨n, hx⟩)
  have hQU (n : ℕ) : Q ⊆ (s n).region := by
    intro x hx
    obtain ⟨m, hm⟩ := mem_iUnion.mp hx
    rcases le_total m n with hmn | hnm
    · exact (s n).reserve_subset (Or.inr (hmono hmn hm))
    · exact hanti hnm ((s m).reserve_subset (Or.inr hm))
  have hPU (n : ℕ) : P ⊆ closure (s n).region := closure_mono (hQU n)
  have hdecay {n m : ℕ} (h : n ≤ m) :
      1 / (m + 1 : ℝ) ≤ 1 / (n + 1 : ℝ) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right h 1
  have hTP : T ⊆ P := by
    intro x hx
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨a, ha, _, hxa⟩ := (hs n).approximates x (Or.inl hx)
    exact ⟨a, mem_iUnion.mpr ⟨n + 1, ha⟩, hxa.trans hn⟩
  have hQperfect : Preperfect Q := by
    apply preperfect_iff_nhds.mpr
    intro x hx U hU
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    let n := max N k
    have hxn : x ∈ T ∪ (↑(s n).marker : Set X) :=
      Or.inr (hmono (le_max_right N k) hk)
    obtain ⟨a, ha, hafresh, hxa⟩ := (hs n).approximates x hxn
    refine ⟨a, ⟨hball ?_, mem_iUnion.mpr ⟨n + 1, ha⟩⟩, ?_⟩
    · rw [mem_ball, dist_comm]
      exact hxa.trans_le (hdecay (le_max_left N k)) |>.trans hN
    · intro he
      exact hafresh (he ▸ hxn)
  have hPperfect : Perfect P := hQperfect.perfect_closure
  have hPD : P ⊆ closure (D ∩ P) := by
    apply closure_mono
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact ⟨(s n).marker_subset hn, hQP n hn⟩
  have hallowed : ∀ n, ∀ i : Fin n, (s n).allowed i = (s i).marker := by
    intro n
    induction n with
    | zero => exact fun i ↦ Fin.elim0 i
    | succ n ih =>
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · exact (hs n).allowed_new
      · exact ((hs n).allowed_old j).trans (ih j)
  refine ⟨P, hPperfect.closed.isCompact, hPperfect, hTP,
    (hPU 1).trans (hs 0).region_subset, hPD, ?_, ?_, ?_⟩
  · intro i x hx y hy hxy
    by_contra hne
    have hd : 0 < dist x y := dist_pos.mpr hne
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hd
    let n := max i N
    exact disjoint_left.mp ((hs n).square i (le_max_left i N))
      ⟨hPU (n + 1) hx, hPU (n + 1) hy⟩
      ⟨hxy, ((hdecay (le_max_right i N)).trans_lt hN).le⟩
  · intro i x hx
    have hc : x ∈ closure (T ∪ (↑(s i).marker : Set X)) := by
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      let n := max i N
      let j : Fin (n + 1) := ⟨i, by dsimp [n]; omega⟩
      have hm := (hs n).localizes j ⟨hPU (n + 1) hx.1, hx.2⟩
      rw [hallowed] at hm
      obtain ⟨a, ha, hxa⟩ := mem_thickening_iff.mp hm
      exact ⟨a, ha, hxa.trans_le (hdecay (le_max_right i N)) |>.trans hN⟩
    rw [(hTc.isClosed.union (s i).marker.finite_toSet.isClosed).closure_eq] at hc
    exact hc.elim (fun ht ↦ hTB i ⟨ht, hx.2⟩) (fun h ↦ (s i).marker_subset h)
  · intro n
    obtain ⟨W, hWo, hWn, hWV, hWP⟩ := (hs n).gap
    exact ⟨W, hWo, hWn, hWV, hWP.mono_right (hPU (n + 1))⟩

end TopologyByExample.Conj5Cantor
end
