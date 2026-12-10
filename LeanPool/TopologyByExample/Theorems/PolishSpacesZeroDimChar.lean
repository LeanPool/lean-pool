/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Order.OrderIsoNat
public import LeanPool.TopologyByExample.Theorems.PolishSpacesCore
public import LeanPool.TopologyByExample.Theorems.PolishSpacesExamples

/-!
# Zero-dimensional Polish space characterizations and CDH

This file proves the classical topological characterizations of the Cantor set `ℕ → Bool`, the
locally compact non-compact zero-dimensional Polish space `ℕ × (ℕ → Bool)`, and the Baire space
`ℕ → ℕ`, together with countable dense homogeneity (CDH) and structural corollaries:

* `nonempty_homeomorph_cantorSet_of_compact_zeroDimensional_noIsolatedPoint`: Brouwer's 1910
  characterization of the Cantor set.
* `cantorSet_countableDenseHomogeneous`: the Cantor set `ℕ → Bool` is countable dense homogeneous.
* `compact_zeroDimensional_secondCountable_t1_noIsolatedPoint_admitsTopologicalGroupStructure`,
  `compact_zeroDimensional_secondCountable_t1_noIsolatedPoint_countableDenseHomogeneous`,
  `compact_zeroDimensional_secondCountable_t1_noIsolatedPoint_not_rigid`: Brouwer corollaries.
* `nonempty_homeomorph_nat_prod_cantorSet_of_locallyCompact_not_compact`: characterization of
  locally compact, non-compact, zero-dimensional, second-countable, `T₁` spaces with no isolated
  points as `ℕ × (ℕ → Bool)`, with group-structure, CDH, and non-rigidity corollaries.
* `nonempty_homeomorph_baireSpace_of_nowhereLocallyCompact_zeroDimensional_polish`: the 1928
  Alexandroff–Urysohn characterization of the Baire space `ℕ → ℕ`.
* `baireSpace_countableDenseHomogeneous`: the Baire space `ℕ → ℕ` is countable dense homogeneous.
* `nowhereLocallyCompact_zeroDimensional_polish_admitsTopologicalGroupStructure`,
  `nowhereLocallyCompact_zeroDimensional_polish_countableDenseHomogeneous`,
  `nowhereLocallyCompact_zeroDimensional_polish_not_rigid`: Alexandroff–Urysohn corollaries.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function

namespace TopologyByExample.PolishSpaces

universe u

/-! ### Elementary clopen and prefix helpers -/

section Helpers

variable {X : Type u} [TopologicalSpace X]

/-- Every zero-dimensional `T₁` space is Hausdorff. -/
private theorem t2Space_of_zeroDimensional_t1 [ZeroDimensionalSpace X] [T1Space X] : T2Space X := by
  refine ⟨fun x y hxy ↦ ?_⟩
  have hbas := (zeroDimensionalSpace_iff_isTopologicalBasis_isClopen (X := X)).1 inferInstance
  obtain ⟨C, hCcl, hxC, hCsub⟩ :=
    hbas.exists_subset_of_mem_open (show x ∈ ({y}ᶜ : Set X) from hxy)
      isClosed_singleton.isOpen_compl
  exact ⟨C, Cᶜ, hCcl.isOpen, hCcl.isClosed.isOpen_compl, hxC, fun hyC ↦ hCsub hyC rfl,
    disjoint_compl_right⟩

/-- Every zero-dimensional second-countable space admits a `ℕ`-indexed basis of clopen sets. -/
private theorem exists_nat_clopen_basis [ZeroDimensionalSpace X] [SecondCountableTopology X] :
    ∃ B : ℕ → Set X, (∀ n, IsClopen (B n)) ∧
      ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U → ∃ n, x ∈ B n ∧ B n ⊆ U := by
  classical
  have hclbas := (zeroDimensionalSpace_iff_isTopologicalBasis_isClopen (X := X)).1 inferInstance
  obtain ⟨B₀, hB₀c, -, hB₀bas⟩ := TopologicalSpace.exists_countable_basis X
  let P : Set (Set X × Set X) :=
    {p | p.1 ∈ B₀ ∧ p.2 ∈ B₀ ∧ ∃ C, IsClopen C ∧ p.1 ⊆ C ∧ C ⊆ p.2}
  have hPc : P.Countable :=
    (hB₀c.prod hB₀c).mono (show P ⊆ B₀ ×ˢ B₀ from fun _ hp ↦ ⟨hp.1, hp.2.1⟩)
  have _ : Countable P := hPc.to_subtype
  let chooseC : P → Set X := fun p ↦ p.property.2.2.choose
  have hchooseC : ∀ p : P, IsClopen (chooseC p) ∧ p.val.1 ⊆ chooseC p ∧ chooseC p ⊆ p.val.2 :=
    fun p ↦ p.property.2.2.choose_spec
  let S : Set (Set X) := insert univ (range chooseC)
  have hSc : S.Countable := (countable_range chooseC).insert univ
  obtain ⟨B, hBrange⟩ := hSc.exists_eq_range ⟨univ, mem_insert univ _⟩
  refine ⟨B, fun n ↦ ?_, fun x U hUo hxU ↦ ?_⟩
  · have hBnS : B n ∈ S := hBrange.symm ▸ mem_range_self n
    rcases hBnS with hEq | ⟨p, hEq⟩
    · rw [hEq]
      exact isClopen_univ
    · rw [← hEq]
      exact (hchooseC p).1
  · obtain ⟨V, hVB₀, hxV, hVU⟩ := hB₀bas.exists_subset_of_mem_open hxU hUo
    obtain ⟨C₀, hC₀cl, hxC₀, hC₀V⟩ :=
      hclbas.exists_subset_of_mem_open hxV (hB₀bas.isOpen hVB₀)
    obtain ⟨W, hWB₀, hxW, hWC₀⟩ := hB₀bas.exists_subset_of_mem_open hxC₀ hC₀cl.isOpen
    let p : P := ⟨(W, V), hWB₀, hVB₀, C₀, hC₀cl, hWC₀, hC₀V⟩
    have hmemS : chooseC p ∈ S := mem_insert_of_mem univ (mem_range_self p)
    rw [hBrange] at hmemS
    obtain ⟨n, hn⟩ := hmemS
    refine ⟨n, ?_, ?_⟩
    · rw [hn]
      exact (hchooseC p).2.1 hxW
    · rw [hn]
      exact (hchooseC p).2.2.trans hVU

/-- In a zero-dimensional `T₁` space with no isolated points, every nonempty clopen set splits
into two disjoint nonempty clopen subsets. -/
private theorem exists_clopen_split_two [ZeroDimensionalSpace X] [T1Space X]
    (hnoiso : ¬HasIsolatedPoint X) {C : Set X} (hCcl : IsClopen C) (hCne : C.Nonempty) :
    ∃ C₁ C₂ : Set X, IsClopen C₁ ∧ IsClopen C₂ ∧ C₁.Nonempty ∧ C₂.Nonempty ∧
      Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = C := by
  obtain ⟨x, hxC⟩ := hCne
  have hnot_open_x : ¬IsOpen ({x} : Set X) := fun h ↦ hnoiso ⟨x, h⟩
  have hex_y : ∃ y ∈ C, y ≠ x := by
    by_contra hall
    push Not at hall
    have heq : ({x} : Set X) = C :=
      Subset.antisymm (singleton_subset_iff.2 hxC) fun y hy ↦ hall y hy
    exact hnot_open_x (heq ▸ hCcl.isOpen)
  obtain ⟨y, hyC, hyx⟩ := hex_y
  have hbas := (zeroDimensionalSpace_iff_isTopologicalBasis_isClopen (X := X)).1 inferInstance
  obtain ⟨U, hUcl, hxU, hUsub⟩ :=
    hbas.exists_subset_of_mem_open (show x ∈ ({y}ᶜ : Set X) from hyx.symm)
      isClosed_singleton.isOpen_compl
  have hyU : y ∉ U := fun h ↦ hUsub h rfl
  refine ⟨C ∩ U, C \ U, hCcl.inter hUcl, hCcl.diff hUcl, ⟨x, hxC, hxU⟩, ⟨y, hyC, hyU⟩,
    Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.2, ?_⟩
  ext z
  simp only [mem_union, mem_inter_iff, Set.mem_sdiff]
  by_cases hzU : z ∈ U <;> tauto

/-- Standard disjointification of a sequence of clopen sets. -/
private theorem disjointify_clopen {K : ℕ → Set X} (hK : ∀ n, IsClopen (K n)) :
    let D : ℕ → Set X := fun n ↦ K n \ ⋃ j < n, K j
    (∀ n, IsClopen (D n)) ∧ Pairwise (Disjoint on D) ∧ (⋃ n, D n) = ⋃ n, K n := by
  classical
  intro D
  refine ⟨fun n ↦ ?_, fun n₁ n₂ hne ↦ ?_, ?_⟩
  · have hfin : IsClopen (⋃ j ∈ Finset.range n, K j) :=
      ⟨isClosed_biUnion_finset fun j _ ↦ (hK j).isClosed,
       isOpen_biUnion fun j _ ↦ (hK j).isOpen⟩
    have heq : (⋃ j < n, K j) = ⋃ j ∈ Finset.range n, K j := by
      ext x; simp [Finset.mem_range]
    dsimp [D]
    rw [heq]
    exact (hK n).diff hfin
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Set.disjoint_left.2 fun x hx₁ hx₂ ↦
        hx₂.2 (mem_iUnion.2 ⟨n₁, mem_iUnion.2 ⟨hlt, hx₁.1⟩⟩)
    · exact Set.disjoint_left.2 fun x hx₁ hx₂ ↦
        hx₁.2 (mem_iUnion.2 ⟨n₂, mem_iUnion.2 ⟨hgt, hx₂.1⟩⟩)
  · ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩; exact ⟨n, hn.1⟩
    · intro hx
      let n := Nat.find hx
      refine ⟨n, Nat.find_spec hx, fun hlt ↦ ?_⟩
      obtain ⟨j, hjlt, hxj⟩ := mem_iUnion₂.1 hlt
      exact Nat.find_min hx hjlt hxj

/-- Reversed length-`n` prefix of a sequence `f : ℕ → α`, satisfying
`revPref f (n + 1) = f n :: revPref f n`. -/
private def revPref {α : Type*} (f : ℕ → α) : ℕ → List α
  | 0 => []
  | n + 1 => f n :: revPref f n

private theorem revPref_length {α : Type*} (f : ℕ → α) (n : ℕ) : (revPref f n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [revPref, ih]

private theorem revPref_eq_of_forall_lt {α : Type*} {f g : ℕ → α} {n : ℕ}
    (h : ∀ i < n, f i = g i) : revPref f n = revPref g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [revPref]
    rw [h n (Nat.lt_succ_self n), ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)]

private theorem eq_of_revPref_eq {α : Type*} {f g : ℕ → α} {n : ℕ}
    (h : revPref f n = revPref g n) : ∀ i < n, f i = g i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [revPref, List.cons.injEq] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
    · exact ih h.2 i hlt
    · exact h.1

end Helpers

/-! ### Brouwer's characterization of the Cantor set (1910) -/

section Brouwer

variable {X : Type u} [TopologicalSpace X]

/-- Construct a binary splitting tree of nonempty clopen subsets deciding every member of a
countable clopen basis. -/
private theorem exists_brouwer_tree [ZeroDimensionalSpace X] [SecondCountableTopology X]
    [T1Space X] [Nonempty X] (hnoiso : ¬HasIsolatedPoint X) :
    ∃ (B : ℕ → Set X) (T : List Bool → Set X),
      (∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U → ∃ n, x ∈ B n ∧ B n ⊆ U) ∧
      T [] = univ ∧
      (∀ s, IsClopen (T s) ∧ (T s).Nonempty) ∧
      (∀ s, Disjoint (T (false :: s)) (T (true :: s)) ∧
        T (false :: s) ∪ T (true :: s) = T s) ∧
      (∀ s b, T (b :: s) ⊆ B s.length ∨ Disjoint (T (b :: s)) (B s.length)) := by
  classical
  obtain ⟨B, hBcl, hBbas⟩ := exists_nat_clopen_basis (X := X)
  let step : ℕ → Set X → Set X × Set X := fun n C ↦
    if h : IsClopen C ∧ C.Nonempty then
      if (C ∩ B n).Nonempty ∧ (C \ B n).Nonempty then
        (C ∩ B n, C \ B n)
      else
        let hsp := exists_clopen_split_two hnoiso h.1 h.2
        (hsp.choose, hsp.choose_spec.choose)
    else
      (∅, ∅)
  let T : List Bool → Set X := fun s ↦ List.rec univ (fun b t prev ↦
    if b then (step t.length prev).2 else (step t.length prev).1) s
  have hT_nil : T [] = univ := rfl
  have hT_cons_f : ∀ s, T (false :: s) = (step s.length (T s)).1 := fun _ ↦ rfl
  have hT_cons_t : ∀ s, T (true :: s) = (step s.length (T s)).2 := fun _ ↦ rfl
  have hstep_props : ∀ (n : ℕ) {C : Set X}, IsClopen C → C.Nonempty →
      let p := step n C
      IsClopen p.1 ∧ IsClopen p.2 ∧ p.1.Nonempty ∧ p.2.Nonempty ∧
      Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = C ∧
      (p.1 ⊆ B n ∨ Disjoint p.1 (B n)) ∧ (p.2 ⊆ B n ∨ Disjoint p.2 (B n)) := by
    intro n C hCcl hCne
    by_cases hboth : (C ∩ B n).Nonempty ∧ (C \ B n).Nonempty
    · have hp : step n C = (C ∩ B n, C \ B n) := by simp [step, hCcl, hCne, hboth]
      rw [hp]
      refine ⟨hCcl.inter (hBcl n), hCcl.diff (hBcl n), hboth.1, hboth.2,
        Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.2, ?_,
        Or.inl inter_subset_right, Or.inr (Set.disjoint_left.2 fun _ h1 h2 ↦ h1.2 h2)⟩
      ext z
      simp only [mem_union, mem_inter_iff, Set.mem_sdiff]
      by_cases hzB : z ∈ B n <;> tauto
    · have hp : step n C =
          ((exists_clopen_split_two hnoiso hCcl hCne).choose,
           (exists_clopen_split_two hnoiso hCcl hCne).choose_spec.choose) := by
        simp [step, hCcl, hCne, hboth]
      rw [hp]
      obtain ⟨h1cl, h2cl, h1ne, h2ne, hdisj, hunion⟩ :=
        (exists_clopen_split_two hnoiso hCcl hCne).choose_spec.choose_spec
      have h1sub : (exists_clopen_split_two hnoiso hCcl hCne).choose ⊆ C :=
        fun z hz ↦ hunion ▸ Or.inl hz
      have h2sub : (exists_clopen_split_two hnoiso hCcl hCne).choose_spec.choose ⊆ C :=
        fun z hz ↦ hunion ▸ Or.inr hz
      have hCdec : C ⊆ B n ∨ Disjoint C (B n) := by
        by_cases h1 : (C ∩ B n).Nonempty
        · left
          have h2 : ¬(C \ B n).Nonempty := fun h2 ↦ hboth ⟨h1, h2⟩
          rw [not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h2
          exact h2
        · right
          rw [not_nonempty_iff_eq_empty] at h1
          exact Set.disjoint_iff_inter_eq_empty.2 h1
      refine ⟨h1cl, h2cl, h1ne, h2ne, hdisj, hunion, ?_, ?_⟩
      · rcases hCdec with hsub | hdisjC
        · exact Or.inl (h1sub.trans hsub)
        · exact Or.inr (hdisjC.mono_left h1sub)
      · rcases hCdec with hsub | hdisjC
        · exact Or.inl (h2sub.trans hsub)
        · exact Or.inr (hdisjC.mono_left h2sub)
  have hT_ok : ∀ s, IsClopen (T s) ∧ (T s).Nonempty := by
    intro s
    induction s with
    | nil => exact ⟨isClopen_univ, univ_nonempty⟩
    | cons b s ih =>
      have hp := hstep_props s.length ih.1 ih.2
      cases b
      · rw [hT_cons_f]; exact ⟨hp.1, hp.2.2.1⟩
      · rw [hT_cons_t]; exact ⟨hp.2.1, hp.2.2.2.1⟩
  refine ⟨B, T, hBbas, hT_nil, hT_ok, fun s ↦ ?_, fun s b ↦ ?_⟩
  · have hp := hstep_props s.length (hT_ok s).1 (hT_ok s).2
    rw [hT_cons_f, hT_cons_t]
    exact ⟨hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩
  · have hp := hstep_props s.length (hT_ok s).1 (hT_ok s).2
    cases b
    · rw [hT_cons_f]; exact hp.2.2.2.2.2.2.1
    · rw [hT_cons_t]; exact hp.2.2.2.2.2.2.2

/-- **Brouwer's characterization of the Cantor set (1910)**: every nonempty compact,
zero-dimensional, second-countable, `T₁` space with no isolated points is homeomorphic to
`ℕ → Bool`. -/
theorem nonempty_homeomorph_cantorSet_of_compact_zeroDimensional_noIsolatedPoint
    [CompactSpace X] [ZeroDimensionalSpace X] [SecondCountableTopology X] [T1Space X]
    [Nonempty X] (hnoiso : ¬HasIsolatedPoint X) :
    Nonempty (X ≃ₜ (ℕ → Bool)) := by
  classical
  have _ : T2Space X := t2Space_of_zeroDimensional_t1
  obtain ⟨B, T, hBbas, hT_nil, hT_ok, hT_split, hT_dec⟩ := exists_brouwer_tree (X := X) hnoiso
  have hT_sub : ∀ s b, T (b :: s) ⊆ T s := fun s b ↦ by
    cases b
    · exact (hT_split s).2 ▸ subset_union_left
    · exact (hT_split s).2 ▸ subset_union_right
  have hne : ∀ α : ℕ → Bool, (⋂ n, T (revPref α n)).Nonempty := fun α ↦
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ T (revPref α n))
      (fun n ↦ hT_sub (revPref α n) (α n))
      (fun n ↦ (hT_ok _).2)
      ((hT_ok _).1.isClosed.isCompact)
      (fun n ↦ (hT_ok _).1.isClosed)
  have hsub : ∀ α : ℕ → Bool, (⋂ n, T (revPref α n)).Subsingleton := by
    intro α x hx y hy
    by_contra hxy
    obtain ⟨k, hxBk, hBksub⟩ := hBbas x {y}ᶜ isClosed_singleton.isOpen_compl hxy
    have hyBk : y ∉ B k := fun h ↦ hBksub h rfl
    have hxk : x ∈ T (α k :: revPref α k) := mem_iInter.1 hx (k + 1)
    have hyk : y ∈ T (α k :: revPref α k) := mem_iInter.1 hy (k + 1)
    rcases hT_dec (revPref α k) (α k) with hsubB | hdisjB
    · rw [revPref_length] at hsubB
      exact hyBk (hsubB hyk)
    · rw [revPref_length] at hdisjB
      exact Set.disjoint_left.1 hdisjB hxk hxBk
  let f : (ℕ → Bool) → X := fun α ↦ (hne α).choose
  have hf_mem : ∀ α n, f α ∈ T (revPref α n) := fun α n ↦ mem_iInter.1 (hne α).choose_spec n
  have hf_inj : Injective f := by
    intro α β hαβ
    by_contra hne_ab
    have hex : ∃ n, α n ≠ β n := by
      by_contra hall
      push Not at hall
      exact hne_ab (funext hall)
    let k := Nat.find hex
    have hk_ne : α k ≠ β k := Nat.find_spec hex
    have hpref_eq : revPref α k = revPref β k :=
      revPref_eq_of_forall_lt fun i hi ↦ not_not.1 (Nat.find_min hex hi)
    have h1 : f α ∈ T (α k :: revPref α k) := hf_mem α (k + 1)
    have h2 : f α ∈ T (β k :: revPref α k) := hαβ ▸ hpref_eq ▸ hf_mem β (k + 1)
    cases hαk : α k <;> cases hβk : β k
    · exact hk_ne (hαk.trans hβk.symm)
    · rw [hαk] at h1; rw [hβk] at h2
      exact Set.disjoint_left.1 (hT_split _).1 h1 h2
    · rw [hαk] at h1; rw [hβk] at h2
      exact Set.disjoint_left.1 (hT_split _).1 h2 h1
    · exact hk_ne (hαk.trans hβk.symm)
  have hf_surj : Surjective f := by
    intro x
    let seq : ℕ → List Bool := Nat.rec [] fun _ prev ↦
      (if x ∈ T (false :: prev) then false else true) :: prev
    let α : ℕ → Bool := fun n ↦ if x ∈ T (false :: seq n) then false else true
    have hseq_eq : ∀ n, seq n = revPref α n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        change α n :: seq n = α n :: revPref α n
        rw [ih]
    have hx_mem : ∀ n, x ∈ T (seq n) := by
      intro n
      induction n with
      | zero => rw [show seq 0 = [] from rfl, hT_nil]; trivial
      | succ n ih =>
        change x ∈ T ((if x ∈ T (false :: seq n) then false else true) :: seq n)
        by_cases hxf : x ∈ T (false :: seq n)
        · simp [hxf]
        · simp only [hxf, ↓reduceIte]
          have hu : x ∈ T (false :: seq n) ∪ T (true :: seq n) := (hT_split (seq n)).2 ▸ ih
          exact hu.resolve_left hxf
    refine ⟨α, hsub α (hne α).choose_spec (mem_iInter.2 fun n ↦ hseq_eq n ▸ hx_mem n)⟩
  have hf_cont : Continuous f := by
    rw [continuous_def]
    intro U hUo
    rw [isOpen_iff_forall_mem_open]
    intro α hαU
    obtain ⟨k, hfk, hBkU⟩ := hBbas (f α) U hUo hαU
    have hTsub : T (revPref α (k + 1)) ⊆ B k := by
      rcases hT_dec (revPref α k) (α k) with hsubB | hdisjB
      · rwa [revPref_length] at hsubB
      · rw [revPref_length] at hdisjB
        exact False.elim (Set.disjoint_left.1 hdisjB (hf_mem α (k + 1)) hfk)
    let cyl : Set (ℕ → Bool) := ⋂ i : Fin (k + 1), (fun β : ℕ → Bool ↦ β i.val) ⁻¹' {α i.val}
    refine ⟨cyl, fun β hβ ↦ hBkU (hTsub ?_),
      isOpen_iInter_of_finite fun i ↦ (isOpen_discrete _).preimage (continuous_apply i.val),
      mem_iInter.2 fun _ ↦ rfl⟩
    have heq : revPref β (k + 1) = revPref α (k + 1) :=
      revPref_eq_of_forall_lt fun i hi ↦ mem_iInter.1 hβ ⟨i, hi⟩
    exact heq ▸ hf_mem β (k + 1)
  exact ⟨(hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)).symm⟩

end Brouwer

/-! ### Unified countable dense homogeneity (CDH) engine for `ℕ → α` -/

section PiNatCDH

/-- A matched pair of clopen sets `(U, V)` with designated matched dense points `(a, b)`. -/
private structure MatchPiece (X : Type*) where
  U : Set X
  V : Set X
  a : X
  b : X

/-- Swap the two sides of a `MatchPiece`. -/
private def MatchPiece.swap {X : Type*} (p : MatchPiece X) : MatchPiece X :=
  ⟨p.V, p.U, p.b, p.a⟩

private theorem MatchPiece.swap_swap {X : Type*} (p : MatchPiece X) : p.swap.swap = p := rfl

/-- A set of `MatchPiece`s forming matched clopen partitions of `X` with designated points in
`D₁` and `D₂`. -/
private structure ValidMatch {X : Type*} [TopologicalSpace X] (D₁ D₂ : Set X)
    (S : Set (MatchPiece X)) : Prop where
  piece_ok : ∀ p ∈ S, IsClopen p.U ∧ IsClopen p.V ∧ p.a ∈ p.U ∩ D₁ ∧ p.b ∈ p.V ∩ D₂
  disjU : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint p.U q.U
  disjV : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint p.V q.V
  covU : (⋃ p ∈ S, p.U) = univ
  covV : (⋃ p ∈ S, p.V) = univ

/-- `S'` refines `S` while preserving every designated matched pair `(p.a, p.b)`. -/
private def Refines {X : Type*} (S' S : Set (MatchPiece X)) : Prop :=
  ∀ q ∈ S', ∃ p ∈ S, q.U ⊆ p.U ∧ q.V ⊆ p.V ∧
    (p.a ∈ q.U → q.a = p.a ∧ q.b = p.b) ∧ (p.b ∈ q.V → q.a = p.a ∧ q.b = p.b)

/-- Every `U`-piece in `S` fixes the first `k` coordinates. -/
private def MeshLeft {α : Type*} (k : ℕ) (S : Set (MatchPiece (ℕ → α))) : Prop :=
  ∀ p ∈ S, ∀ x ∈ p.U, ∀ y ∈ p.U, ∀ i < k, x i = y i

/-- Every `V`-piece in `S` fixes the first `k` coordinates. -/
private def MeshRight {α : Type*} (k : ℕ) (S : Set (MatchPiece (ℕ → α))) : Prop :=
  ∀ p ∈ S, ∀ x ∈ p.V, ∀ y ∈ p.V, ∀ i < k, x i = y i

private theorem ValidMatch.swap {X : Type*} [TopologicalSpace X] {D₁ D₂ : Set X}
    {S : Set (MatchPiece X)} (h : ValidMatch D₁ D₂ S) :
    ValidMatch D₂ D₁ (MatchPiece.swap '' S) where
  piece_ok := by
    rintro _ ⟨p, hp, rfl⟩
    have hok := h.piece_ok p hp
    exact ⟨hok.2.1, hok.1, hok.2.2.2, hok.2.2.1⟩
  disjU := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
    exact h.disjV p hp q hq fun hpq ↦ hne (hpq ▸ rfl)
  disjV := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
    exact h.disjU p hp q hq fun hpq ↦ hne (hpq ▸ rfl)
  covU := by
    ext y
    simp only [mem_iUnion, mem_image, mem_univ, iff_true]
    have hy : y ∈ ⋃ p ∈ S, p.V := h.covV ▸ trivial
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hy
    exact ⟨p.swap, ⟨p, hp, rfl⟩, hyp⟩
  covV := by
    ext x
    simp only [mem_iUnion, mem_image, mem_univ, iff_true]
    have hx : x ∈ ⋃ p ∈ S, p.U := h.covU ▸ trivial
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
    exact ⟨p.swap, ⟨p, hp, rfl⟩, hxp⟩

private theorem Refines.swap {X : Type*} {S' S : Set (MatchPiece X)} (h : Refines S' S) :
    Refines (MatchPiece.swap '' S') (MatchPiece.swap '' S) := by
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨p, hp, hU, hV, ha, hb⟩ := h q hq
  exact ⟨p.swap, ⟨p, hp, rfl⟩, hV, hU,
    fun h1 ↦ (hb h1).symm, fun h1 ↦ (ha h1).symm⟩

private theorem Refines.trans {X : Type*} {S₂ S₁ S₀ : Set (MatchPiece X)}
    (h₂₁ : Refines S₂ S₁) (h₁₀ : Refines S₁ S₀) : Refines S₂ S₀ := by
  intro r hr
  obtain ⟨q, hq, hrqU, hrqV, hqa, hqb⟩ := h₂₁ r hr
  obtain ⟨p, hp, hqpU, hqpV, hpa, hpb⟩ := h₁₀ q hq
  refine ⟨p, hp, hrqU.trans hqpU, hrqV.trans hqpV, fun h1 ↦ ?_, fun h1 ↦ ?_⟩
  · have hq1 := hpa (hrqU h1)
    have hr1 := hqa (hq1.1.symm ▸ h1)
    exact ⟨hr1.1.trans hq1.1, hr1.2.trans hq1.2⟩
  · have hq1 := hpb (hrqV h1)
    have hr1 := hqb (hq1.2.symm ▸ h1)
    exact ⟨hr1.1.trans hq1.1, hr1.2.trans hq1.2⟩

private theorem piNat_exists_cyl_subset {α : Type*} [TopologicalSpace α]
    {V : Set (ℕ → α)} (hVo : IsOpen V) {b : ℕ → α} (hb : b ∈ V) :
    ∃ I : Finset ℕ, {z : ℕ → α | ∀ i ∈ I, z i = b i} ⊆ V := by
  obtain ⟨I, u, hu, hIsub⟩ := isOpen_pi_iff.1 hVo b hb
  exact ⟨I, fun z hz ↦ hIsub fun i hi ↦ by rw [hz i hi]; exact (hu i hi).2⟩

private theorem piNat_split_two_at {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {U : Set (ℕ → α)} (hUcl : IsClopen U) {a x : ℕ → α} (ha : a ∈ U) (hx : x ∈ U) (hax : a ≠ x) :
    ∃ U₁ U₂ : Set (ℕ → α), IsClopen U₁ ∧ IsClopen U₂ ∧ a ∈ U₁ ∧ x ∈ U₂ ∧
      Disjoint U₁ U₂ ∧ U₁ ∪ U₂ = U := by
  have hex : ∃ m, a m ≠ x m := by
    by_contra hall
    push Not at hall
    exact hax (funext hall)
  obtain ⟨m, hm⟩ := hex
  let H : Set (ℕ → α) := (fun z : ℕ → α ↦ z m) ⁻¹' {a m}
  have hHcl : IsClopen H := (isClopen_discrete {a m}).preimage (continuous_apply m)
  refine ⟨U ∩ H, U \ H, hUcl.inter hHcl, hUcl.diff hHcl, ⟨ha, rfl⟩,
    ⟨hx, fun h ↦ hm h.symm⟩, Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.2, ?_⟩
  ext z
  simp only [mem_union, mem_inter_iff, Set.mem_sdiff]
  by_cases hz : z ∈ H <;> tauto

private theorem piNat_split_two_nonempty {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    [Nontrivial α] {V : Set (ℕ → α)} (hVcl : IsClopen V) {b : ℕ → α} (hb : b ∈ V) :
    ∃ V₁ V₂ : Set (ℕ → α), IsClopen V₁ ∧ IsClopen V₂ ∧ b ∈ V₁ ∧ V₂.Nonempty ∧
      Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = V := by
  classical
  obtain ⟨I, hIsub⟩ := piNat_exists_cyl_subset hVcl.isOpen hb
  let m : ℕ := I.sup id + 1
  have hmI : m ∉ I := fun hm ↦ by
    have hle : m ≤ I.sup id := Finset.le_sup (f := id) hm
    omega
  obtain ⟨c, hcb⟩ := exists_ne (b m)
  let z₀ : ℕ → α := Function.update b m c
  have hz₀V : z₀ ∈ V := hIsub fun i hi ↦ Function.update_of_ne (fun (h : i = m) ↦ hmI (h ▸ hi)) c b
  have hbz₀ : b ≠ z₀ := fun h ↦ hcb (by simpa [z₀] using congrFun h.symm m)
  obtain ⟨V₁, V₂, h1, h2, hb1, hz2, hdisj, hu⟩ := piNat_split_two_at hVcl hb hz₀V hbz₀
  exact ⟨V₁, V₂, h1, h2, hb1, ⟨z₀, hz2⟩, hdisj, hu⟩

/-- Single back-and-forth step ensuring a point `x ∈ D₁` appears as a designated left point. -/
private theorem matchLeft_step {α : Type*} [TopologicalSpace α] [DiscreteTopology α] [Nontrivial α]
    {D₁ D₂ : Set (ℕ → α)} (hD₂d : Dense D₂) {S : Set (MatchPiece (ℕ → α))}
    (hS : ValidMatch D₁ D₂ S) {x : ℕ → α} (hxD₁ : x ∈ D₁) :
    ∃ S', ValidMatch D₁ D₂ S' ∧ Refines S' S ∧ ∃ p ∈ S', p.a = x := by
  classical
  have hxU : x ∈ ⋃ p ∈ S, p.U := hS.covU ▸ trivial
  obtain ⟨p₀, hp₀, hxp₀⟩ := mem_iUnion₂.1 hxU
  by_cases hxa : p₀.a = x
  · exact ⟨S, hS, fun q hq ↦ ⟨q, hq, Subset.rfl, Subset.rfl, fun _ ↦ ⟨rfl, rfl⟩,
      fun _ ↦ ⟨rfl, rfl⟩⟩, p₀, hp₀, hxa⟩
  · have hok := hS.piece_ok p₀ hp₀
    obtain ⟨U₁, U₂, hU₁cl, hU₂cl, haU₁, hxU₂, hUdisj, hUu⟩ :=
      piNat_split_two_at hok.1 hok.2.2.1.1 hxp₀ hxa
    obtain ⟨V₁, V₂, hV₁cl, hV₂cl, hbV₁, hV₂ne, hVdisj, hVu⟩ :=
      piNat_split_two_nonempty hok.2.1 hok.2.2.2.1
    obtain ⟨y, hyV₂, hyD₂⟩ := hD₂d.inter_open_nonempty V₂ hV₂cl.isOpen hV₂ne
    let p₁ : MatchPiece (ℕ → α) := ⟨U₁, V₁, p₀.a, p₀.b⟩
    let p₂ : MatchPiece (ℕ → α) := ⟨U₂, V₂, x, y⟩
    let S' : Set (MatchPiece (ℕ → α)) := (S \ {p₀}) ∪ {p₁, p₂}
    have hU₁sub : U₁ ⊆ p₀.U := hUu ▸ subset_union_left
    have hU₂sub : U₂ ⊆ p₀.U := hUu ▸ subset_union_right
    have hV₁sub : V₁ ⊆ p₀.V := hVu ▸ subset_union_left
    have hV₂sub : V₂ ⊆ p₀.V := hVu ▸ subset_union_right
    have hp₁p₂ : p₁ ≠ p₂ := fun h ↦ by
      have : p₀.a = x := congrArg MatchPiece.a h
      exact hxa this
    refine ⟨S', ?_, ?_, p₂, Or.inr (Or.inr rfl), rfl⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rintro q (⟨hqS, _⟩ | rfl | rfl)
        · exact hS.piece_ok q hqS
        · exact ⟨hU₁cl, hV₁cl, ⟨haU₁, hok.2.2.1.2⟩, ⟨hbV₁, hok.2.2.2.2⟩⟩
        · exact ⟨hU₂cl, hV₂cl, ⟨hxU₂, hxD₁⟩, ⟨hyV₂, hyD₂⟩⟩
      · rintro q (⟨hqS, hqp₀⟩ | rfl | rfl) r (⟨hrS, hrp₀⟩ | rfl | rfl) hqr
        · exact hS.disjU q hqS r hrS hqr
        · exact (hS.disjU q hqS p₀ hp₀ hqp₀).mono_right hU₁sub
        · exact (hS.disjU q hqS p₀ hp₀ hqp₀).mono_right hU₂sub
        · exact (hS.disjU p₀ hp₀ r hrS (Ne.symm hrp₀)).mono_left hU₁sub
        · exact False.elim (hqr rfl)
        · exact hUdisj
        · exact (hS.disjU p₀ hp₀ r hrS (Ne.symm hrp₀)).mono_left hU₂sub
        · exact hUdisj.symm
        · exact False.elim (hqr rfl)
      · rintro q (⟨hqS, hqp₀⟩ | rfl | rfl) r (⟨hrS, hrp₀⟩ | rfl | rfl) hqr
        · exact hS.disjV q hqS r hrS hqr
        · exact (hS.disjV q hqS p₀ hp₀ hqp₀).mono_right hV₁sub
        · exact (hS.disjV q hqS p₀ hp₀ hqp₀).mono_right hV₂sub
        · exact (hS.disjV p₀ hp₀ r hrS (Ne.symm hrp₀)).mono_left hV₁sub
        · exact False.elim (hqr rfl)
        · exact hVdisj
        · exact (hS.disjV p₀ hp₀ r hrS (Ne.symm hrp₀)).mono_left hV₂sub
        · exact hVdisj.symm
        · exact False.elim (hqr rfl)
      · ext z
        simp only [mem_iUnion, mem_univ, iff_true]
        have hz : z ∈ ⋃ p ∈ S, p.U := hS.covU ▸ trivial
        obtain ⟨q, hqS, hzq⟩ := mem_iUnion₂.1 hz
        by_cases hqp₀ : q = p₀
        · subst hqp₀
          rcases (hUu.symm ▸ hzq : z ∈ U₁ ∪ U₂) with hz1 | hz2
          · exact ⟨p₁, Or.inr (Or.inl rfl), hz1⟩
          · exact ⟨p₂, Or.inr (Or.inr rfl), hz2⟩
        · exact ⟨q, Or.inl ⟨hqS, hqp₀⟩, hzq⟩
      · ext z
        simp only [mem_iUnion, mem_univ, iff_true]
        have hz : z ∈ ⋃ p ∈ S, p.V := hS.covV ▸ trivial
        obtain ⟨q, hqS, hzq⟩ := mem_iUnion₂.1 hz
        by_cases hqp₀ : q = p₀
        · subst hqp₀
          rcases (hVu.symm ▸ hzq : z ∈ V₁ ∪ V₂) with hz1 | hz2
          · exact ⟨p₁, Or.inr (Or.inl rfl), hz1⟩
          · exact ⟨p₂, Or.inr (Or.inr rfl), hz2⟩
        · exact ⟨q, Or.inl ⟨hqS, hqp₀⟩, hzq⟩
    · rintro q (⟨hqS, _⟩ | rfl | rfl)
      · exact ⟨q, hqS, Subset.rfl, Subset.rfl, fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl⟩⟩
      · exact ⟨p₀, hp₀, hU₁sub, hV₁sub, fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl⟩⟩
      · exact ⟨p₀, hp₀, hU₂sub, hV₂sub,
          fun ha2 ↦ False.elim (Set.disjoint_left.1 hUdisj haU₁ ha2),
          fun hb2 ↦ False.elim (Set.disjoint_left.1 hVdisj hbV₁ hb2)⟩

/-- Hypothesis enabling clopen splitting of any nonempty clopen set `V ⊆ ℕ → α` into pieces
indexed by any nonempty subset `W ⊆ Fin k → α`. -/
private def ClopenSplitProp (α : Type) [TopologicalSpace α] : Prop :=
  ∀ (k : ℕ) (V : Set (ℕ → α)), IsClopen V → ∀ b ∈ V,
    ∀ (W : Set (Fin k → α)) (w₀ : Fin k → α) (hw₀ : w₀ ∈ W),
      ∃ f : W → Set (ℕ → α),
        (∀ w, IsClopen (f w) ∧ (f w).Nonempty) ∧
        Pairwise (Disjoint on f) ∧
        (⋃ w, f w) = V ∧
        b ∈ f ⟨w₀, hw₀⟩

/-- Single back-and-forth step refining the left partition to fix the first `k` coordinates. -/
private theorem refineLeft_step {α : Type} [TopologicalSpace α] [DiscreteTopology α]
    (hsplit : ClopenSplitProp α) {D₁ D₂ : Set (ℕ → α)} (hD₁d : Dense D₁) (hD₂d : Dense D₂)
    {S : Set (MatchPiece (ℕ → α))} (hS : ValidMatch D₁ D₂ S) (k : ℕ) :
    ∃ S', ValidMatch D₁ D₂ S' ∧ Refines S' S ∧ MeshLeft k S' := by
  classical
  let cyl : (Fin k → α) → Set (ℕ → α) := fun w ↦ {z : ℕ → α | ∀ i : Fin k, z i.val = w i}
  have hcyl_cl : ∀ w, IsClopen (cyl w) := fun w ↦ by
    have heq : cyl w = ⋂ i : Fin k, (fun z : ℕ → α ↦ z i.val) ⁻¹' {w i} := by
      ext z; simp [cyl]
    rw [heq]
    exact isClopen_iInter_of_finite fun i ↦ (isClopen_discrete _).preimage (continuous_apply i.val)
  have hcyl_disj : Pairwise (Disjoint on cyl) := fun w₁ w₂ hne ↦
    Set.disjoint_left.2 fun z hz1 hz2 ↦ hne (funext fun i ↦ (hz1 i).symm.trans (hz2 i))
  let W : MatchPiece (ℕ → α) → Set (Fin k → α) := fun p ↦ {w | (p.U ∩ cyl w).Nonempty}
  let w₀ : MatchPiece (ℕ → α) → (Fin k → α) := fun p i ↦ p.a i.val
  have hw₀ : ∀ p ∈ S, w₀ p ∈ W p := fun p hp ↦
    ⟨p.a, (hS.piece_ok p hp).2.2.1.1, fun _ ↦ rfl⟩
  let refinePiece : (p : MatchPiece (ℕ → α)) → p ∈ S → Set (MatchPiece (ℕ → α)) := fun p hp ↦
    let hok := hS.piece_ok p hp
    let hVsp := hsplit k p.V hok.2.1 p.b hok.2.2.2.1 (W p) (w₀ p) (hw₀ p hp)
    let fV : W p → Set (ℕ → α) := hVsp.choose
    let hfV := hVsp.choose_spec
    range fun w : W p ↦
      let Uw := p.U ∩ cyl w.val
      let Vw := fV w
      let aw : ℕ → α :=
        if w.val = w₀ p then p.a
        else (hD₁d.inter_open_nonempty Uw (hok.1.inter (hcyl_cl w.val)).isOpen w.property).choose
      let bw : ℕ → α :=
        if w.val = w₀ p then p.b
        else (hD₂d.inter_open_nonempty Vw (hfV.1 w).1.isOpen (hfV.1 w).2).choose
      ⟨Uw, Vw, aw, bw⟩
  let S' : Set (MatchPiece (ℕ → α)) := ⋃ p ∈ S, ⋃ (hp : p ∈ S), refinePiece p hp
  have hmem_S' : ∀ q, q ∈ S' ↔ ∃ p, ∃ hp : p ∈ S, q ∈ refinePiece p hp := by
    intro q
    simp [S']
  refine ⟨S', ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro q hq
      obtain ⟨p, hp, w, rfl⟩ := (hmem_S' q).1 hq
      have hok := hS.piece_ok p hp
      have hfV := (hsplit k p.V hok.2.1 p.b hok.2.2.2.1 (W p) (w₀ p) (hw₀ p hp)).choose_spec
      have hUwcl : IsClopen (p.U ∩ cyl w.val) := hok.1.inter (hcyl_cl w.val)
      refine ⟨hUwcl, (hfV.1 w).1, ?_, ?_⟩
      · by_cases hw : w.val = w₀ p
        · simp only [hw, ↓reduceIte]
          exact ⟨⟨hok.2.2.1.1, fun _ ↦ rfl⟩, hok.2.2.1.2⟩
        · simp only [hw, ↓reduceIte]
          exact (hD₁d.inter_open_nonempty _ hUwcl.isOpen w.property).choose_spec
      · by_cases hw : w.val = w₀ p
        · simp only [hw, ↓reduceIte]
          have hweq : w = ⟨w₀ p, hw₀ p hp⟩ := Subtype.ext hw
          exact ⟨hweq ▸ hfV.2.2.2, hok.2.2.2.2⟩
        · simp only [hw, ↓reduceIte]
          exact (hD₂d.inter_open_nonempty _ (hfV.1 w).1.isOpen (hfV.1 w).2).choose_spec
    · intro q₁ hq₁ q₂ hq₂ hne
      obtain ⟨p₁, hp₁, w₁, rfl⟩ := (hmem_S' q₁).1 hq₁
      obtain ⟨p₂, hp₂, w₂, rfl⟩ := (hmem_S' q₂).1 hq₂
      by_cases hp : p₁ = p₂
      · subst hp
        have hw : w₁.val ≠ w₂.val := fun h ↦ hne (by congr 1; exact Subtype.ext h)
        exact (hcyl_disj hw).mono inter_subset_right inter_subset_right
      · exact (hS.disjU p₁ hp₁ p₂ hp₂ hp).mono inter_subset_left inter_subset_left
    · intro q₁ hq₁ q₂ hq₂ hne
      obtain ⟨p₁, hp₁, w₁, rfl⟩ := (hmem_S' q₁).1 hq₁
      obtain ⟨p₂, hp₂, w₂, rfl⟩ := (hmem_S' q₂).1 hq₂
      have hfV₁ := (hsplit k p₁.V (hS.piece_ok p₁ hp₁).2.1 p₁.b
        (hS.piece_ok p₁ hp₁).2.2.2.1 (W p₁) (w₀ p₁) (hw₀ p₁ hp₁)).choose_spec
      have hfV₂ := (hsplit k p₂.V (hS.piece_ok p₂ hp₂).2.1 p₂.b
        (hS.piece_ok p₂ hp₂).2.2.2.1 (W p₂) (w₀ p₂) (hw₀ p₂ hp₂)).choose_spec
      by_cases hp : p₁ = p₂
      · subst hp
        have hw : w₁ ≠ w₂ := fun h ↦ hne (by subst h; rfl)
        exact hfV₁.2.1 hw
      · exact (hS.disjV p₁ hp₁ p₂ hp₂ hp).mono
          (fun z hz ↦ hfV₁.2.2.1 ▸ mem_iUnion.2 ⟨w₁, hz⟩)
          (fun z hz ↦ hfV₂.2.2.1 ▸ mem_iUnion.2 ⟨w₂, hz⟩)
    · ext z
      simp only [mem_iUnion, mem_univ, iff_true]
      obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 (hS.covU ▸ mem_univ z)
      let wz : W p := ⟨fun i ↦ z i.val, ⟨z, hzp, fun _ ↦ rfl⟩⟩
      refine ⟨_, (hmem_S' _).2 ⟨p, hp, wz, rfl⟩, hzp, fun _ ↦ rfl⟩
    · ext z
      simp only [mem_iUnion, mem_univ, iff_true]
      obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 (hS.covV ▸ mem_univ z)
      have hfV := (hsplit k p.V (hS.piece_ok p hp).2.1 p.b
        (hS.piece_ok p hp).2.2.2.1 (W p) (w₀ p) (hw₀ p hp)).choose_spec
      have hzV : z ∈ ⋃ w : W p,
          (hsplit k p.V (hS.piece_ok p hp).2.1 p.b
            (hS.piece_ok p hp).2.2.2.1 (W p) (w₀ p) (hw₀ p hp)).choose w :=
        hfV.2.2.1.symm ▸ hzp
      obtain ⟨w, hzw⟩ := mem_iUnion.1 hzV
      exact ⟨_, (hmem_S' _).2 ⟨p, hp, w, rfl⟩, hzw⟩
  · intro q hq
    obtain ⟨p, hp, w, rfl⟩ := (hmem_S' q).1 hq
    have hfV := (hsplit k p.V (hS.piece_ok p hp).2.1 p.b
      (hS.piece_ok p hp).2.2.2.1 (W p) (w₀ p) (hw₀ p hp)).choose_spec
    refine ⟨p, hp, inter_subset_left, fun z hz ↦ hfV.2.2.1 ▸ mem_iUnion.2 ⟨w, hz⟩, ?_, ?_⟩
    · intro ha
      have hw : w.val = w₀ p := funext fun i ↦ (ha.2 i).symm
      simp [hw]
    · intro hb
      have hweq : w = ⟨w₀ p, hw₀ p hp⟩ := by
        by_contra hne
        exact Set.disjoint_left.1 (hfV.2.1 hne) hb hfV.2.2.2
      have hw : w.val = w₀ p := congrArg Subtype.val hweq
      simp [hw]
  · intro q hq x hx y hy i hi
    obtain ⟨p, hp, w, rfl⟩ := (hmem_S' q).1 hq
    exact (hx.2 ⟨i, hi⟩).trans (hy.2 ⟨i, hi⟩).symm

/-- Combined single stage of the back-and-forth construction: match `x ∈ D₁` on the left, match
`y ∈ D₂` on the right, and refine both sides to coordinate depth `k`. -/
private theorem cdh_stage {α : Type} [TopologicalSpace α] [DiscreteTopology α] [Nontrivial α]
    (hsplit : ClopenSplitProp α) {D₁ D₂ : Set (ℕ → α)} (hD₁d : Dense D₁) (hD₂d : Dense D₂)
    {S : Set (MatchPiece (ℕ → α))} (hS : ValidMatch D₁ D₂ S)
    {x y : ℕ → α} (hx : x ∈ D₁) (hy : y ∈ D₂) (k : ℕ) :
    ∃ S', ValidMatch D₁ D₂ S' ∧ Refines S' S ∧ MeshLeft k S' ∧ MeshRight k S' ∧
      (∃ p ∈ S', p.a = x) ∧ (∃ p ∈ S', p.b = y) := by
  obtain ⟨S₁, hS₁, h10, p₁, hp₁, hpa₁⟩ := matchLeft_step hD₂d hS hx
  obtain ⟨S₂', hS₂', h21', p₂', hp₂', hpb₂'⟩ := matchLeft_step hD₁d hS₁.swap hy
  let S₂ := MatchPiece.swap '' S₂'
  have hswap_inv : ∀ T : Set (MatchPiece (ℕ → α)), MatchPiece.swap '' (MatchPiece.swap '' T) = T :=
    fun T ↦ by ext p; simp [MatchPiece.swap_swap]
  have hS₂ : ValidMatch D₁ D₂ S₂ := hS₂'.swap
  have h21 : Refines S₂ S₁ := by simpa [S₂, hswap_inv] using h21'.swap
  obtain ⟨S₃, hS₃, h32, hmL₃⟩ := refineLeft_step hsplit hD₁d hD₂d hS₂ k
  obtain ⟨S₄', hS₄', h43', hmL₄'⟩ := refineLeft_step hsplit hD₂d hD₁d hS₃.swap k
  let S₄ := MatchPiece.swap '' S₄'
  have hS₄ : ValidMatch D₁ D₂ S₄ := hS₄'.swap
  have h43 : Refines S₄ S₃ := by simpa [S₄, hswap_inv] using h43'.swap
  have h40 : Refines S₄ S := ((h43.trans h32).trans h21).trans h10
  have h41 : Refines S₄ S₁ := (h43.trans h32).trans h21
  have h42 : Refines S₄ S₂ := h43.trans h32
  have hmL₄ : MeshLeft k S₄ := fun q hq a ha b hb i hi ↦ by
    obtain ⟨p, hp, hqU, _, _, _⟩ := h43 q hq
    exact hmL₃ p hp a (hqU ha) b (hqU hb) i hi
  have hmR₄ : MeshRight k S₄ := by
    rintro _ ⟨q, hq, rfl⟩ a ha b hb i hi
    exact hmL₄' q hq a ha b hb i hi
  have hex_x : ∃ p ∈ S₄, p.a = x := by
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (hS₄.covU ▸ mem_univ x)
    obtain ⟨p, hp, hqU, _, hpa, _⟩ := h41 q hq
    have hpeq : p = p₁ := by
      by_contra hne
      exact Set.disjoint_left.1 (hS₁.disjU p hp p₁ hp₁ hne) (hqU hxq)
        (hpa₁ ▸ (hS₁.piece_ok p₁ hp₁).2.2.1.1)
    subst hpeq
    exact ⟨q, hq, (hpa (hpa₁.symm ▸ hxq)).1.trans hpa₁⟩
  have hex_y : ∃ p ∈ S₄, p.b = y := by
    obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 (hS₄.covV ▸ mem_univ y)
    obtain ⟨p, hp, _, hqV, _, hpb⟩ := h42 q hq
    have hp₂ : p₂'.swap ∈ S₂ := ⟨p₂', hp₂', rfl⟩
    have hpeq : p = p₂'.swap := by
      by_contra hne
      exact Set.disjoint_left.1 (hS₂.disjV p hp p₂'.swap hp₂ hne) (hqV hyq)
        (hpb₂' ▸ (hS₂.piece_ok p₂'.swap hp₂).2.2.2.1)
    subst hpeq
    have hyq' : p₂'.swap.b ∈ q.V := by
      change p₂'.a ∈ q.V
      rwa [hpb₂']
    exact ⟨q, hq, (hpb hyq').2.trans hpb₂'⟩
  exact ⟨S₄, hS₄, h40, hmL₄, hmR₄, hex_x, hex_y⟩

/-- Helper extracting the unique piece in `S` containing `x` on the left. -/
private theorem ValidMatch.existsUnique_left {X : Type*} [TopologicalSpace X] {D₁ D₂ : Set X}
    {S : Set (MatchPiece X)} (hS : ValidMatch D₁ D₂ S) (x : X) :
    ∃! p, p ∈ S ∧ x ∈ p.U := by
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hS.covU ▸ mem_univ x)
  refine ⟨p, ⟨hp, hxp⟩, fun q ⟨hq, hxq⟩ ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.1 (hS.disjU q hq p hp hne) hxq hxp

/-- Any discrete nontrivial space `α` satisfying `ClopenSplitProp α` has `ℕ → α` countable dense
homogeneous. -/
private theorem piNat_countableDenseHomogeneous {α : Type} [TopologicalSpace α]
    [DiscreteTopology α] [Nontrivial α] (hsplit : ClopenSplitProp α) :
    CountableDenseHomogeneousSpace (ℕ → α) := by
  classical
  refine ⟨fun D₁ D₂ hD₁c hD₁d hD₂c hD₂d ↦ ?_⟩
  obtain ⟨d₁₀, hd₁₀⟩ := hD₁d.nonempty_iff.2 ⟨fun _ ↦ (exists_pair_ne α).choose⟩
  obtain ⟨d₂₀, hd₂₀⟩ := hD₂d.nonempty_iff.2 ⟨fun _ ↦ (exists_pair_ne α).choose⟩
  obtain ⟨e₁, he₁⟩ := hD₁c.exists_eq_range ⟨d₁₀, hd₁₀⟩
  obtain ⟨e₂, he₂⟩ := hD₂c.exists_eq_range ⟨d₂₀, hd₂₀⟩
  have he₁_mem : ∀ n, e₁ n ∈ D₁ := fun n ↦ he₁ ▸ mem_range_self n
  have he₂_mem : ∀ n, e₂ n ∈ D₂ := fun n ↦ he₂ ▸ mem_range_self n
  let S₀ : Set (MatchPiece (ℕ → α)) := {⟨univ, univ, e₁ 0, e₂ 0⟩}
  have hS₀ : ValidMatch D₁ D₂ S₀ :=
    ⟨by rintro _ rfl; exact ⟨isClopen_univ, isClopen_univ, ⟨trivial, he₁_mem 0⟩,
        ⟨trivial, he₂_mem 0⟩⟩,
     by rintro _ rfl _ rfl h; exact False.elim (h rfl),
     by rintro _ rfl _ rfl h; exact False.elim (h rfl),
     by simp [S₀], by simp [S₀]⟩
  let build : ℕ → {S : Set (MatchPiece (ℕ → α)) // ValidMatch D₁ D₂ S} :=
    Nat.rec ⟨S₀, hS₀⟩ fun n prev ↦
      let h := cdh_stage hsplit hD₁d hD₂d prev.property (he₁_mem n) (he₂_mem n) (n + 1)
      ⟨h.choose, h.choose_spec.1⟩
  let S : ℕ → Set (MatchPiece (ℕ → α)) := fun n ↦ (build n).val
  have hS : ∀ n, ValidMatch D₁ D₂ (S n) := fun n ↦ (build n).property
  have hstep : ∀ n, Refines (S (n + 1)) (S n) ∧ MeshLeft (n + 1) (S (n + 1)) ∧
      MeshRight (n + 1) (S (n + 1)) ∧ (∃ p ∈ S (n + 1), p.a = e₁ n) ∧
      (∃ p ∈ S (n + 1), p.b = e₂ n) := fun n ↦
    (cdh_stage hsplit hD₁d hD₂d (build n).property (he₁_mem n) (he₂_mem n) (n + 1)).choose_spec.2
  have href_le : ∀ {n m}, n ≤ m → Refines (S m) (S n) := by
    intro n m hnm
    induction hnm with
    | refl =>
      exact fun q hq ↦ ⟨q, hq, Subset.rfl, Subset.rfl, fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl⟩⟩
    | step hle ih => exact (hstep _).1.trans ih
  let pL : ℕ → (ℕ → α) → MatchPiece (ℕ → α) := fun n x ↦ ((hS n).existsUnique_left x).choose
  have hpL : ∀ n x, pL n x ∈ S n ∧ x ∈ (pL n x).U := fun n x ↦
    ((hS n).existsUnique_left x).choose_spec.1
  have hpL_uniq : ∀ n x q, q ∈ S n → x ∈ q.U → q = pL n x := fun n x q hq hxq ↦
    ((hS n).existsUnique_left x).choose_spec.2 q ⟨hq, hxq⟩
  let pR : ℕ → (ℕ → α) → MatchPiece (ℕ → α) := fun n y ↦
    (((hS n).swap.existsUnique_left y).choose).swap
  have hpR : ∀ n y, pR n y ∈ S n ∧ y ∈ (pR n y).V := fun n y ↦ by
    have h := ((hS n).swap.existsUnique_left y).choose_spec.1
    rcases h.1 with ⟨p, hp, hpeq⟩
    have hswap : pR n y = p := by
      change ((hS n).swap.existsUnique_left y).choose.swap = p
      rw [← hpeq]
      rfl
    rw [hswap]
    have hyV : y ∈ p.V := by
      have h2 := h.2
      rw [← hpeq] at h2
      exact h2
    exact ⟨hp, hyV⟩
  have hpR_uniq : ∀ n y q, q ∈ S n → y ∈ q.V → q = pR n y := fun n y q hq hyq ↦ by
    have h := ((hS n).swap.existsUnique_left y).choose_spec.2 q.swap ⟨⟨q, hq, rfl⟩, hyq⟩
    simpa [pR, MatchPiece.swap_swap] using congrArg MatchPiece.swap h
  have hpL_mono : ∀ {n m} x, n ≤ m → (pL m x).U ⊆ (pL n x).U ∧ (pL m x).V ⊆ (pL n x).V := by
    intro n m x hnm
    obtain ⟨p, hp, hU, hV, _, _⟩ := href_le hnm (pL m x) (hpL m x).1
    have hpeq : p = pL n x := hpL_uniq n x p hp (hU (hpL m x).2)
    exact hpeq ▸ ⟨hU, hV⟩
  have hpR_mono : ∀ {n m} y, n ≤ m → (pR m y).U ⊆ (pR n y).U ∧ (pR m y).V ⊆ (pR n y).V := by
    intro n m y hnm
    obtain ⟨p, hp, hU, hV, _, _⟩ := href_le hnm (pR m y) (hpR m y).1
    have hpeq : p = pR n y := hpR_uniq n y p hp (hV (hpR m y).2)
    exact hpeq ▸ ⟨hU, hV⟩
  let h : (ℕ → α) → (ℕ → α) := fun x k ↦ (pL (k + 1) x).b k
  let g : (ℕ → α) → (ℕ → α) := fun y k ↦ (pR (k + 1) y).a k
  have hh_tendsto : ∀ x, Tendsto (fun m ↦ (pL m x).b) atTop (𝓝 (h x)) := by
    intro x
    rw [tendsto_pi_nhds]
    intro k
    refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun m hm ↦ ?_
    have hbm : (pL m x).b ∈ (pL (k + 1) x).V :=
      (hpL_mono x hm).2 ((hS m).piece_ok _ (hpL m x).1).2.2.2.1
    have hbk : (pL (k + 1) x).b ∈ (pL (k + 1) x).V :=
      ((hS (k + 1)).piece_ok _ (hpL (k + 1) x).1).2.2.2.1
    exact (hstep k).2.2.1 _ (hpL (k + 1) x).1 _ hbm _ hbk k (Nat.lt_succ_self k)
  have hg_tendsto : ∀ y, Tendsto (fun m ↦ (pR m y).a) atTop (𝓝 (g y)) := by
    intro y
    rw [tendsto_pi_nhds]
    intro k
    refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun m hm ↦ ?_
    have ham : (pR m y).a ∈ (pR (k + 1) y).U :=
      (hpR_mono y hm).1 ((hS m).piece_ok _ (hpR m y).1).2.2.1.1
    have hak : (pR (k + 1) y).a ∈ (pR (k + 1) y).U :=
      ((hS (k + 1)).piece_ok _ (hpR (k + 1) y).1).2.2.1.1
    exact (hstep k).2.1 _ (hpR (k + 1) y).1 _ ham _ hak k (Nat.lt_succ_self k)
  have hh_mem : ∀ n x, h x ∈ (pL n x).V := fun n x ↦
    ((hS n).piece_ok _ (hpL n x).1).2.1.isClosed.mem_of_tendsto (hh_tendsto x)
      (eventually_atTop.2 ⟨n, fun m hm ↦
        (hpL_mono x hm).2 ((hS m).piece_ok _ (hpL m x).1).2.2.2.1⟩)
  have hg_mem : ∀ n y, g y ∈ (pR n y).U := fun n y ↦
    ((hS n).piece_ok _ (hpR n y).1).1.isClosed.mem_of_tendsto (hg_tendsto y)
      (eventually_atTop.2 ⟨n, fun m hm ↦
        (hpR_mono y hm).1 ((hS m).piece_ok _ (hpR m y).1).2.2.1.1⟩)
  have hgh : ∀ x, g (h x) = x := fun x ↦ funext fun k ↦ by
    have hpeq : pL (k + 1) x = pR (k + 1) (h x) :=
      hpR_uniq (k + 1) (h x) (pL (k + 1) x) (hpL (k + 1) x).1 (hh_mem (k + 1) x)
    have h1 : g (h x) ∈ (pL (k + 1) x).U := hpeq ▸ hg_mem (k + 1) (h x)
    exact (hstep k).2.1 _ (hpL (k + 1) x).1 _ h1 _ (hpL (k + 1) x).2 k (Nat.lt_succ_self k)
  have hhg : ∀ y, h (g y) = y := fun y ↦ funext fun k ↦ by
    have hpeq : pR (k + 1) y = pL (k + 1) (g y) :=
      hpL_uniq (k + 1) (g y) (pR (k + 1) y) (hpR (k + 1) y).1 (hg_mem (k + 1) y)
    have h1 : h (g y) ∈ (pR (k + 1) y).V := hpeq ▸ hh_mem (k + 1) (g y)
    exact (hstep k).2.2.1 _ (hpR (k + 1) y).1 _ h1 _ (hpR (k + 1) y).2 k (Nat.lt_succ_self k)
  have hh_cont : Continuous h := by
    rw [continuous_pi_iff]
    intro k
    rw [continuous_iff_continuousAt]
    intro x
    refine ContinuousAt.congr (f := fun _ ↦ h x k) continuousAt_const ?_
    filter_upwards [((hS (k + 1)).piece_ok _ (hpL (k + 1) x).1).1.isOpen.mem_nhds
      (hpL (k + 1) x).2] with x' hx'
    have hpeq : pL (k + 1) x' = pL (k + 1) x :=
      (hpL_uniq (k + 1) x' (pL (k + 1) x) (hpL (k + 1) x).1 hx').symm
    simp [h, hpeq]
  have hg_cont : Continuous g := by
    rw [continuous_pi_iff]
    intro k
    rw [continuous_iff_continuousAt]
    intro y
    refine ContinuousAt.congr (f := fun _ ↦ g y k) continuousAt_const ?_
    filter_upwards [((hS (k + 1)).piece_ok _ (hpR (k + 1) y).1).2.1.isOpen.mem_nhds
      (hpR (k + 1) y).2] with y' hy'
    have hpeq : pR (k + 1) y' = pR (k + 1) y :=
      (hpR_uniq (k + 1) y' (pR (k + 1) y) (hpR (k + 1) y).1 hy').symm
    simp [g, hpeq]
  have hh_D₁ : ∀ x ∈ D₁, h x ∈ D₂ := by
    intro x hx
    rw [he₁] at hx
    obtain ⟨m, rfl⟩ := hx
    obtain ⟨p₀, hp₀, hp₀a⟩ := (hstep m).2.2.2.1
    have hp₀_eq : pL (m + 1) (e₁ m) = p₀ :=
      (hpL_uniq (m + 1) (e₁ m) p₀ hp₀ (hp₀a ▸ ((hS (m + 1)).piece_ok p₀ hp₀).2.2.1.1)).symm
    have hev : ∀ n ≥ m + 1, (pL n (e₁ m)).b = p₀.b := by
      intro n hn
      obtain ⟨p, hp, hU, _, hpa, _⟩ := href_le hn (pL n (e₁ m)) (hpL n (e₁ m)).1
      have hpeq : p = p₀ := by
        rw [← hp₀_eq]
        exact hpL_uniq (m + 1) (e₁ m) p hp (hU (hpL n (e₁ m)).2)
      subst hpeq
      exact (hpa (hp₀a.symm ▸ (hpL n (e₁ m)).2)).2
    have hlim : Tendsto (fun n ↦ (pL n (e₁ m)).b) atTop (𝓝 p₀.b) :=
      tendsto_atTop_of_eventually_const hev
    rw [tendsto_nhds_unique (hh_tendsto (e₁ m)) hlim]
    exact ((hS (m + 1)).piece_ok p₀ hp₀).2.2.2.2
  have hg_D₂ : ∀ y ∈ D₂, g y ∈ D₁ := by
    intro y hy
    rw [he₂] at hy
    obtain ⟨m, rfl⟩ := hy
    obtain ⟨p₀, hp₀, hp₀b⟩ := (hstep m).2.2.2.2
    have hp₀_eq : pR (m + 1) (e₂ m) = p₀ :=
      (hpR_uniq (m + 1) (e₂ m) p₀ hp₀ (hp₀b ▸ ((hS (m + 1)).piece_ok p₀ hp₀).2.2.2.1)).symm
    have hev : ∀ n ≥ m + 1, (pR n (e₂ m)).a = p₀.a := by
      intro n hn
      obtain ⟨p, hp, _, hV, _, hpb⟩ := href_le hn (pR n (e₂ m)) (hpR n (e₂ m)).1
      have hpeq : p = p₀ := by
        rw [← hp₀_eq]
        exact hpR_uniq (m + 1) (e₂ m) p hp (hV (hpR n (e₂ m)).2)
      subst hpeq
      exact (hpb (hp₀b.symm ▸ (hpR n (e₂ m)).2)).1
    have hlim : Tendsto (fun n ↦ (pR n (e₂ m)).a) atTop (𝓝 p₀.a) :=
      tendsto_atTop_of_eventually_const hev
    rw [tendsto_nhds_unique (hg_tendsto (e₂ m)) hlim]
    exact ((hS (m + 1)).piece_ok p₀ hp₀).2.2.1.2
  refine ⟨⟨⟨h, g, hgh, hhg⟩, hh_cont, hg_cont⟩, ?_⟩
  ext y
  change y ∈ h '' D₁ ↔ y ∈ D₂
  simp only [mem_image]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hh_D₁ x hx, fun hy ↦ ⟨g y, hg_D₂ y hy, hhg y⟩⟩

/-- The Cantor set `ℕ → Bool` is countable dense homogeneous. -/
theorem cantorSet_countableDenseHomogeneous : CountableDenseHomogeneousSpace (ℕ → Bool) := by
  classical
  refine piNat_countableDenseHomogeneous fun k V hVcl b hb W w₀ hw₀ ↦ ?_
  obtain ⟨I, hIsub⟩ := piNat_exists_cyl_subset hVcl.isOpen hb
  let M : ℕ := I.sup id + 1
  have hI_lt : ∀ i ∈ I, i < M := fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  let shift : (ℕ → Bool) → (Fin k → Bool) :=
    fun z j ↦ xor (z (M + j.val)) (xor (b (M + j.val)) (w₀ j))
  let ret : (Fin k → Bool) → W := fun u ↦ if h : u ∈ W then ⟨u, h⟩ else ⟨w₀, hw₀⟩
  let φ : (ℕ → Bool) → W := ret ∘ shift
  have hshift_cont : Continuous shift := continuous_pi fun j ↦
    (continuous_of_discreteTopology (f := fun c : Bool ↦ xor c (xor (b (M + j.val)) (w₀ j)))).comp
      (continuous_apply (M + j.val))
  have hφ_cont : Continuous φ := continuous_of_discreteTopology.comp hshift_cont
  have hshift_b : shift b = w₀ := funext fun j ↦ by
    change xor (b (M + j.val)) (xor (b (M + j.val)) (w₀ j)) = w₀ j
    cases b (M + j.val) <;> cases w₀ j <;> rfl
  refine ⟨fun w ↦ V ∩ φ ⁻¹' {w}, fun w ↦ ?_, fun w₁ w₂ hne ↦ ?_, ?_, ?_⟩
  · refine ⟨hVcl.inter ((isClopen_discrete {w}).preimage hφ_cont), ?_⟩
    let z : ℕ → Bool := fun n ↦
      if h : M ≤ n ∧ n - M < k then
        xor (w.val ⟨n - M, h.2⟩) (xor (b n) (w₀ ⟨n - M, h.2⟩))
      else b n
    refine ⟨z, hIsub fun i hi ↦ ?_, ?_⟩
    · have hlt : i < M := hI_lt i hi
      have hnot : ¬(M ≤ i ∧ i - M < k) := fun h ↦ by omega
      simp [z, hnot]
    · change ret (shift z) = w
      have hsz : shift z = w.val := funext fun j ↦ by
        have hcond : M ≤ M + j.val ∧ M + j.val - M < k := ⟨Nat.le_add_right M j.val, by omega⟩
        have hsub : M + j.val - M = j.val := Nat.add_sub_cancel_left M j.val
        have hzj : z (M + j.val) = xor (w.val ⟨M + j.val - M, hcond.2⟩)
            (xor (b (M + j.val)) (w₀ ⟨M + j.val - M, hcond.2⟩)) :=
          dite_eq_left hcond
        change xor (z (M + j.val)) (xor (b (M + j.val)) (w₀ j)) = w.val j
        rw [hzj]
        have hfin : (⟨M + j.val - M, hcond.2⟩ : Fin k) = j := Fin.ext hsub
        rw [hfin]
        cases w.val j <;> cases b (M + j.val) <;> cases w₀ j <;> rfl
      rw [hsz]
      simp [ret, w.property]
  · exact Set.disjoint_left.2 fun z h1 h2 ↦ hne (h1.2.symm.trans h2.2)
  · ext z
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun ⟨_, hzV, _⟩ ↦ hzV, fun hzV ↦ ⟨φ z, hzV, rfl⟩⟩
  · refine ⟨hb, ?_⟩
    change ret (shift b) = ⟨w₀, hw₀⟩
    rw [hshift_b]
    simp [ret, hw₀]

/-- The Baire space `ℕ → ℕ` is countable dense homogeneous. -/
theorem baireSpace_countableDenseHomogeneous : CountableDenseHomogeneousSpace (ℕ → ℕ) := by
  classical
  refine piNat_countableDenseHomogeneous fun k V hVcl b hb W w₀ hw₀ ↦ ?_
  obtain ⟨I, hIsub⟩ := piNat_exists_cyl_subset hVcl.isOpen hb
  let m : ℕ := I.sup id + 1
  have hmI : m ∉ I := fun hm ↦ by
    have hle : m ≤ I.sup id := Finset.le_sup (f := id) hm
    omega
  have _ : Countable W := inferInstance
  have _ : Nonempty W := ⟨⟨w₀, hw₀⟩⟩
  obtain ⟨g, hg_surj⟩ := exists_surjective_nat W
  obtain ⟨r₀, hr₀⟩ := hg_surj ⟨w₀, hw₀⟩
  let f : ℕ → W := g ∘ Equiv.swap (b m) r₀
  have hf_surj : Surjective f := hg_surj.comp (Equiv.swap (b m) r₀).surjective
  have hf_bm : f (b m) = ⟨w₀, hw₀⟩ := by simp [f, hr₀]
  have hφ_cont : Continuous (fun z : ℕ → ℕ ↦ f (z m)) :=
    (continuous_of_discreteTopology (f := f)).comp (continuous_apply m)
  refine ⟨fun w ↦ V ∩ (fun z : ℕ → ℕ ↦ f (z m)) ⁻¹' {w}, fun w ↦ ?_,
    fun w₁ w₂ hne ↦ Set.disjoint_left.2 fun z h1 h2 ↦ hne (h1.2.symm.trans h2.2), ?_, ?_⟩
  · refine ⟨hVcl.inter ((isClopen_discrete {w}).preimage hφ_cont), ?_⟩
    obtain ⟨r, hr⟩ := hf_surj w
    let z : ℕ → ℕ := Function.update b m r
    refine ⟨z, hIsub fun i hi ↦ Function.update_of_ne (fun (h : i = m) ↦ hmI (h ▸ hi)) r b, ?_⟩
    change f (z m) = w
    simp [z, hr]
  · ext z
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun ⟨_, hzV, _⟩ ↦ hzV, fun hzV ↦ ⟨f (z m), hzV, rfl⟩⟩
  · exact ⟨hb, hf_bm⟩

end PiNatCDH

/-! ### Corollaries of Brouwer's characterization -/

section BrouwerCorollaries

variable {X : Type u} [TopologicalSpace X]

/-- Every nonempty compact, zero-dimensional, second-countable, `T₁` space with no isolated points
admits a compatible topological group structure. -/
theorem compact_zeroDimensional_secondCountable_t1_noIsolatedPoint_admitsTopologicalGroupStructure
    [CompactSpace X] [ZeroDimensionalSpace X] [SecondCountableTopology X] [T1Space X]
    [Nonempty X] (hnoiso : ¬HasIsolatedPoint X) :
    AdmitsTopologicalGroupStructure X := by
  obtain ⟨e⟩ := nonempty_homeomorph_cantorSet_of_compact_zeroDimensional_noIsolatedPoint
    (X := X) hnoiso
  exact (Homeomorph.admitsTopologicalGroupStructure_iff e).2
    cantorSet_admitsTopologicalGroupStructure

/-- Every nonempty compact, zero-dimensional, second-countable, `T₁` space with no isolated points
is countable dense homogeneous. -/
theorem compact_zeroDimensional_secondCountable_t1_noIsolatedPoint_countableDenseHomogeneous
    [CompactSpace X] [ZeroDimensionalSpace X] [SecondCountableTopology X] [T1Space X]
    [Nonempty X] (hnoiso : ¬HasIsolatedPoint X) :
    CountableDenseHomogeneousSpace X := by
  obtain ⟨e⟩ := nonempty_homeomorph_cantorSet_of_compact_zeroDimensional_noIsolatedPoint
    (X := X) hnoiso
  exact (Homeomorph.countableDenseHomogeneousSpace_iff e).2 cantorSet_countableDenseHomogeneous

/-- No nonempty compact, zero-dimensional, second-countable, `T₁` space with no isolated points
is rigid. -/
theorem compact_zeroDimensional_secondCountable_t1_noIsolatedPoint_not_rigid
    [CompactSpace X] [ZeroDimensionalSpace X] [SecondCountableTopology X] [T1Space X]
    [Nonempty X] (hnoiso : ¬HasIsolatedPoint X) :
    ¬RigidSpace X := by
  intro _
  obtain ⟨e⟩ := nonempty_homeomorph_cantorSet_of_compact_zeroDimensional_noIsolatedPoint
    (X := X) hnoiso
  have _ : RigidSpace (ℕ → Bool) := (Homeomorph.rigidSpace_iff e).1 inferInstance
  have _ : AdmitsTopologicalGroupStructure (ℕ → Bool) := cantorSet_admitsTopologicalGroupStructure
  have _ : BihomogeneousSpace (ℕ → Bool) := admitsTopologicalGroupStructure_bihomogeneous
  have _ : HomogeneousSpace (ℕ → Bool) := bihomogeneous_homogeneous
  have hsub : Subsingleton (ℕ → Bool) := homogeneous_rigid_subsingleton
  exact Bool.false_ne_true (congrFun (hsub.elim (fun _ ↦ false) (fun _ ↦ true)) 0)

end BrouwerCorollaries

/-! ### Locally compact non-compact Brouwer characterization (`ℕ × (ℕ → Bool)`) -/

section LocallyCompactBrouwer

variable {X : Type u} [TopologicalSpace X]

/-- **Locally compact non-compact Brouwer characterization**: every locally compact, non-compact,
zero-dimensional, second-countable, `T₁` space with no isolated points is homeomorphic to
`ℕ × (ℕ → Bool)`. -/
theorem nonempty_homeomorph_nat_prod_cantorSet_of_locallyCompact_not_compact
    [LocallyCompactSpace X] [ZeroDimensionalSpace X] [SecondCountableTopology X] [T1Space X]
    (hnc : ¬CompactSpace X) (hnoiso : ¬HasIsolatedPoint X) :
    Nonempty (X ≃ₜ ℕ × (ℕ → Bool)) := by
  classical
  have _ : Nonempty X := by
    by_contra hne
    have _ : IsEmpty X := not_nonempty_iff.1 hne
    exact hnc inferInstance
  have hbas := (zeroDimensionalSpace_iff_isTopologicalBasis_isClopen (X := X)).1 inferInstance
  have hcov_pt : ∀ x : X, ∃ C : Set X, IsClopen C ∧ IsCompact C ∧ x ∈ C := by
    intro x
    obtain ⟨K, hKcmp, hKnhds⟩ := exists_compact_mem_nhds x
    obtain ⟨C, hCcl, hxC, hCK⟩ :=
      hbas.exists_subset_of_mem_open (mem_interior_iff_mem_nhds.2 hKnhds) isOpen_interior
    exact ⟨C, hCcl, hKcmp.of_isClosed_subset hCcl.isClosed (hCK.trans interior_subset), hxC⟩
  choose C hCcl hCcmp hxC using hcov_pt
  obtain ⟨T, hTc, hTcov⟩ := LindelofSpace.isLindelof_univ.elim_countable_subcover C
    (fun x ↦ (hCcl x).isOpen) (fun x _ ↦ mem_iUnion.2 ⟨x, hxC x⟩)
  have hTne : T.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨t, ht, _⟩ := mem_iUnion₂.1 (hTcov (mem_univ x₀))
    exact ⟨t, ht⟩
  obtain ⟨g, hg⟩ := hTc.exists_eq_range hTne
  let K : ℕ → Set X := fun n ↦ C (g n)
  have hKcl : ∀ n, IsClopen (K n) := fun n ↦ hCcl (g n)
  have hKcmp : ∀ n, IsCompact (K n) := fun n ↦ hCcmp (g n)
  have hKcov : (⋃ n, K n) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 (hTcov (mem_univ x))
    rw [hg] at ht
    obtain ⟨n, rfl⟩ := ht
    exact ⟨n, hxt⟩
  let D : ℕ → Set X := fun n ↦ K n \ ⋃ j < n, K j
  obtain ⟨hDcl, hDdisj, hDu⟩ := disjointify_clopen hKcl
  have hDcov : (⋃ n, D n) = univ := hDu.trans hKcov
  have hDcmp : ∀ n, IsCompact (D n) := fun n ↦
    (hKcmp n).of_isClosed_subset (hDcl n).isClosed sdiff_subset
  let S : Set ℕ := {n | (D n).Nonempty}
  have hSinf : S.Infinite := by
    intro hSfin
    apply hnc
    refine ⟨?_⟩
    have huniv : (univ : Set X) = ⋃ n ∈ S, D n := by
      rw [← hDcov]
      ext x
      simp only [mem_iUnion]
      refine ⟨fun ⟨n, hxn⟩ ↦ ⟨n, ⟨x, hxn⟩, hxn⟩, fun ⟨n, _, hxn⟩ ↦ ⟨n, hxn⟩⟩
    rw [huniv]
    exact hSfin.isCompact_biUnion fun n _ ↦ hDcmp n
  have _ : Infinite S := hSinf.to_subtype
  let eS : ℕ ≃o S := Nat.Subtype.orderIsoOfNat S
  let E : ℕ → Set X := fun k ↦ D (eS k).val
  have hEcl : ∀ k, IsClopen (E k) := fun k ↦ hDcl (eS k).val
  have hEne : ∀ k, (E k).Nonempty := fun k ↦ (eS k).property
  have hEcmp : ∀ k, IsCompact (E k) := fun k ↦ hDcmp (eS k).val
  have hEdisj : Pairwise (Disjoint on E) := fun k₁ k₂ hne ↦
    hDdisj fun heq ↦ hne (eS.injective (Subtype.ext heq))
  have hEcov : ∀ x : X, ∃ k, x ∈ E k := fun x ↦ by
    obtain ⟨n, hxn⟩ := mem_iUnion.1 (hDcov ▸ mem_univ x)
    exact ⟨eS.symm ⟨n, ⟨x, hxn⟩⟩, by simpa [E] using hxn⟩
  have hφ : ∀ k, Nonempty (E k ≃ₜ (ℕ → Bool)) := fun k ↦ by
    have _ : CompactSpace (E k) := isCompact_iff_compactSpace.1 (hEcmp k)
    have _ : Nonempty (E k) := (hEne k).to_subtype
    have hnoiso_k : ¬HasIsolatedPoint (E k) := fun ⟨⟨x, hx⟩, hopen⟩ ↦ by
      have himg : (Subtype.val : E k → X) '' ({⟨x, hx⟩} : Set (E k)) = {x} := image_singleton
      exact hnoiso ⟨x, himg ▸ (hEcl k).isOpen.isOpenMap_subtype_val _ hopen⟩
    exact nonempty_homeomorph_cantorSet_of_compact_zeroDimensional_noIsolatedPoint hnoiso_k
  let φ : ∀ k, E k ≃ₜ (ℕ → Bool) := fun k ↦ Classical.choice (hφ k)
  let idx : X → ℕ := fun x ↦ (hEcov x).choose
  have hidx_mem : ∀ x, x ∈ E (idx x) := fun x ↦ (hEcov x).choose_spec
  have hidx_eq : ∀ {x k}, x ∈ E k → idx x = k := fun {x k} hxk ↦ by
    by_contra hne
    exact Set.disjoint_left.1 (hEdisj hne) (hidx_mem x) hxk
  have hphi_eq : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (x : X) (hx₁ : x ∈ E k₁) (hx₂ : x ∈ E k₂),
      φ k₁ ⟨x, hx₁⟩ = φ k₂ ⟨x, hx₂⟩ := by
    rintro k₁ _ rfl x hx₁ hx₂
    rfl
  let toFun : X → ℕ × (ℕ → Bool) := fun x ↦ (idx x, φ (idx x) ⟨x, hidx_mem x⟩)
  let invFun : ℕ × (ℕ → Bool) → X := fun p ↦ ((φ p.1).symm p.2).val
  have hleft : LeftInverse invFun toFun := fun x ↦ by simp [toFun, invFun]
  have hright : RightInverse invFun toFun := by
    rintro ⟨k, α⟩
    have hmem : ((φ k).symm α).val ∈ E k := ((φ k).symm α).property
    have hk : idx ((φ k).symm α).val = k := hidx_eq hmem
    apply Prod.ext
    · exact hk
    · change φ (idx ((φ k).symm α).val) ⟨((φ k).symm α).val, hidx_mem _⟩ = α
      rw [hphi_eq hk _ _ hmem]
      exact (φ k).apply_symm_apply α
  have hcont_to : Continuous toFun := by
    rw [continuous_iff_continuousAt]
    intro x
    let k := idx x
    have hmem_nhds : E k ∈ 𝓝 x := (hEcl k).isOpen.mem_nhds (hidx_mem x)
    let fk : E k → ℕ × (ℕ → Bool) := fun y ↦ (k, φ k y)
    have hfk_cont : Continuous fk := continuous_const.prodMk (φ k).continuous
    rw [ContinuousAt, tendsto_iff_forall_eventually_mem]
    intro U hU
    have hpre : fk ⁻¹' U ∈ 𝓝 (⟨x, hidx_mem x⟩ : E k) :=
      hfk_cont.continuousAt.preimage_mem_nhds (by simpa [fk, toFun, k] using hU)
    rw [nhds_subtype_eq_comap, mem_comap] at hpre
    obtain ⟨W, hWnhds, hWsub⟩ := hpre
    filter_upwards [inter_mem hmem_nhds hWnhds] with y ⟨hyE, hyW⟩
    have hyk : idx y = k := hidx_eq hyE
    have h1 : fk ⟨y, hyE⟩ ∈ U := hWsub hyW
    have h2 : toFun y = fk ⟨y, hyE⟩ := Prod.ext hyk (hphi_eq hyk y (hidx_mem y) hyE)
    rwa [h2]
  have hcont_inv : Continuous invFun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨k, α⟩
    refine ContinuousAt.congr (f := fun p : ℕ × (ℕ → Bool) ↦ ((φ k).symm p.2).val) ?_ ?_
    · exact ((continuous_subtype_val.comp (φ k).symm.continuous).comp continuous_snd).continuousAt
    · have hopen : IsOpen (({k} : Set ℕ) ×ˢ (univ : Set (ℕ → Bool))) :=
        (isOpen_discrete {k}).prod isOpen_univ
      filter_upwards [hopen.mem_nhds ⟨rfl, trivial⟩] with ⟨k', β⟩ ⟨hk', _⟩
      have hk'' : k' = k := hk'
      subst hk''
      rfl
  exact ⟨⟨⟨toFun, invFun, hleft, hright⟩, hcont_to, hcont_inv⟩⟩

/-- `ℕ × (ℕ → Bool)` admits a compatible topological group structure. -/
private theorem nat_prod_cantorSet_admitsTopologicalGroupStructure :
    AdmitsTopologicalGroupStructure (ℕ × (ℕ → Bool)) := by
  obtain ⟨g₁, hg₁⟩ := nat_admitsTopologicalGroupStructure.out
  obtain ⟨g₂, hg₂⟩ := cantorSet_admitsTopologicalGroupStructure.out
  let _ : Group ℕ := g₁
  have _ : IsTopologicalGroup ℕ := hg₁
  let _ : Group (ℕ → Bool) := g₂
  have _ : IsTopologicalGroup (ℕ → Bool) := hg₂
  exact ⟨inferInstance, inferInstance⟩

/-- `ℕ × (ℕ → Bool)` is countable dense homogeneous. -/
private theorem nat_prod_cantorSet_countableDenseHomogeneous :
    CountableDenseHomogeneousSpace (ℕ × (ℕ → Bool)) := by
  classical
  refine ⟨fun D₁ D₂ hD₁c hD₁d hD₂c hD₂d ↦ ?_⟩
  let slice : Set (ℕ × (ℕ → Bool)) → ℕ → Set (ℕ → Bool) := fun D n ↦ {α | (n, α) ∈ D}
  have hslice_c : ∀ {D : Set (ℕ × (ℕ → Bool))}, D.Countable → ∀ n, (slice D n).Countable :=
    fun hDc n ↦ hDc.preimage (fun _ _ h ↦ (Prod.mk.inj h).2)
  have hslice_d : ∀ {D : Set (ℕ × (ℕ → Bool))}, Dense D → ∀ n, Dense (slice D n) := by
    intro D hDd n
    rw [dense_iff_inter_open]
    intro U hUo ⟨α₀, hα₀⟩
    obtain ⟨⟨m, α⟩, ⟨hm, hαU⟩, hD⟩ := hDd.inter_open_nonempty
      (({n} : Set ℕ) ×ˢ U) ((isOpen_discrete {n}).prod hUo) ⟨(n, α₀), rfl, hα₀⟩
    have hmn : m = n := hm
    subst hmn
    exact ⟨α, hαU, hD⟩
  have hex : ∀ n : ℕ, ∃ h : (ℕ → Bool) ≃ₜ (ℕ → Bool), h '' slice D₁ n = slice D₂ n := fun n ↦
    cantorSet_countableDenseHomogeneous.out _ _ (hslice_c hD₁c n) (hslice_d hD₁d n)
      (hslice_c hD₂c n) (hslice_d hD₂d n)
  choose hn hneq using hex
  let toFun : ℕ × (ℕ → Bool) → ℕ × (ℕ → Bool) := fun p ↦ (p.1, hn p.1 p.2)
  let invFun : ℕ × (ℕ → Bool) → ℕ × (ℕ → Bool) := fun p ↦ (p.1, (hn p.1).symm p.2)
  have hcont_to : Continuous toFun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨n, α⟩
    refine ContinuousAt.congr (f := fun p : ℕ × (ℕ → Bool) ↦ (n, hn n p.2))
      (continuous_const.prodMk ((hn n).continuous.comp continuous_snd)).continuousAt ?_
    filter_upwards [((isOpen_discrete ({n} : Set ℕ)).prod isOpen_univ).mem_nhds ⟨rfl, trivial⟩]
      with ⟨m, β⟩ ⟨hm, _⟩
    have hmn : m = n := hm
    subst hmn
    rfl
  have hcont_inv : Continuous invFun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨n, α⟩
    refine ContinuousAt.congr (f := fun p : ℕ × (ℕ → Bool) ↦ (n, (hn n).symm p.2))
      (continuous_const.prodMk ((hn n).symm.continuous.comp continuous_snd)).continuousAt ?_
    filter_upwards [((isOpen_discrete ({n} : Set ℕ)).prod isOpen_univ).mem_nhds ⟨rfl, trivial⟩]
      with ⟨m, β⟩ ⟨hm, _⟩
    have hmn : m = n := hm
    subst hmn
    rfl
  refine ⟨⟨⟨toFun, invFun, fun ⟨n, α⟩ ↦ by simp [toFun, invFun],
    fun ⟨n, α⟩ ↦ by simp [toFun, invFun]⟩, hcont_to, hcont_inv⟩, ?_⟩
  ext ⟨n, β⟩
  change (n, β) ∈ toFun '' D₁ ↔ (n, β) ∈ D₂
  simp only [mem_image, Prod.exists]
  constructor
  · rintro ⟨m, α, hα, hEq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    change hn m α ∈ slice D₂ m
    rw [← hneq m]
    exact ⟨α, hα, rfl⟩
  · intro hβ
    have hβ' : β ∈ hn n '' slice D₁ n := (hneq n).symm ▸ hβ
    obtain ⟨α, hα, rfl⟩ := hβ'
    exact ⟨n, α, hα, rfl⟩

/-- Every locally compact, non-compact, zero-dimensional, second-countable, `T₁` space with no
isolated points admits a compatible topological group structure. -/
theorem admitsTopologicalGroupStructure_of_locallyCompact_not_compact
    [LocallyCompactSpace X] [ZeroDimensionalSpace X] [SecondCountableTopology X] [T1Space X]
    (hnc : ¬CompactSpace X) (hnoiso : ¬HasIsolatedPoint X) :
    AdmitsTopologicalGroupStructure X := by
  obtain ⟨e⟩ := nonempty_homeomorph_nat_prod_cantorSet_of_locallyCompact_not_compact
    (X := X) hnc hnoiso
  exact (Homeomorph.admitsTopologicalGroupStructure_iff e).2
    nat_prod_cantorSet_admitsTopologicalGroupStructure

/-- Every locally compact, non-compact, zero-dimensional, second-countable, `T₁` space with no
isolated points is countable dense homogeneous. -/
theorem countableDenseHomogeneous_of_locallyCompact_not_compact
    [LocallyCompactSpace X] [ZeroDimensionalSpace X] [SecondCountableTopology X] [T1Space X]
    (hnc : ¬CompactSpace X) (hnoiso : ¬HasIsolatedPoint X) :
    CountableDenseHomogeneousSpace X := by
  obtain ⟨e⟩ := nonempty_homeomorph_nat_prod_cantorSet_of_locallyCompact_not_compact
    (X := X) hnc hnoiso
  exact (Homeomorph.countableDenseHomogeneousSpace_iff e).2
    nat_prod_cantorSet_countableDenseHomogeneous

/-- No locally compact, non-compact, zero-dimensional, second-countable, `T₁` space with no
isolated points is rigid. -/
theorem locallyCompact_not_compact_zeroDimensional_secondCountable_t1_noIsolatedPoint_not_rigid
    [LocallyCompactSpace X] [ZeroDimensionalSpace X] [SecondCountableTopology X] [T1Space X]
    (hnc : ¬CompactSpace X) (hnoiso : ¬HasIsolatedPoint X) :
    ¬RigidSpace X := by
  intro _
  obtain ⟨e⟩ := nonempty_homeomorph_nat_prod_cantorSet_of_locallyCompact_not_compact
    (X := X) hnc hnoiso
  have _ : RigidSpace (ℕ × (ℕ → Bool)) := (Homeomorph.rigidSpace_iff e).1 inferInstance
  have _ : AdmitsTopologicalGroupStructure (ℕ × (ℕ → Bool)) :=
    nat_prod_cantorSet_admitsTopologicalGroupStructure
  have _ : BihomogeneousSpace (ℕ × (ℕ → Bool)) := admitsTopologicalGroupStructure_bihomogeneous
  have _ : HomogeneousSpace (ℕ × (ℕ → Bool)) := bihomogeneous_homogeneous
  have hsub : Subsingleton (ℕ × (ℕ → Bool)) := homogeneous_rigid_subsingleton
  exact Nat.zero_ne_one (congrArg Prod.fst (hsub.elim (0, fun _ ↦ false) (1, fun _ ↦ false)))

end LocallyCompactBrouwer

/-! ### Alexandroff–Urysohn characterization of the Baire space (1928) -/

section AlexandroffUrysohn

variable {X : Type u}

/-- In a separable, zero-dimensional, nowhere locally compact metric space, every nonempty clopen
subset partitions into countably infinitely many nonempty clopen subsets of diameter `< ε`. -/
private theorem exists_nat_clopen_partition_of_diam [MetricSpace X] [SeparableSpace X]
    [ZeroDimensionalSpace X] [NowhereLocallyCompactSpace X]
    {C : Set X} (hCcl : IsClopen C) (hCne : C.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : ℕ → Set X, (∀ k, IsClopen (F k) ∧ (F k).Nonempty) ∧ Pairwise (Disjoint on F) ∧
      (⋃ k, F k) = C ∧ ∀ k, ∀ x ∈ F k, ∀ y ∈ F k, dist x y < ε := by
  classical
  have hnot_cmp : ¬IsCompact C := fun hCcmp ↦ by
    have hint : interior C = C := hCcl.isOpen.interior_eq
    have hempty : interior C = ∅ := NowhereLocallyCompactSpace.out C hCcmp
    exact hCne.ne_empty (hint.symm.trans hempty)
  rw [isCompact_iff_finite_subcover] at hnot_cmp
  push Not at hnot_cmp
  obtain ⟨ι, W, hWo, hWcov, hWno⟩ := hnot_cmp
  have hbas := (zeroDimensionalSpace_iff_isTopologicalBasis_isClopen (X := X)).1 inferInstance
  have hpt : ∀ x : C, ∃ i : ι, ∃ U : Set X,
      IsClopen U ∧ x.val ∈ U ∧ U ⊆ W i ∧ U ⊆ C ∧ U ⊆ Metric.ball x.val (ε / 2) := by
    intro x
    obtain ⟨i, hxi⟩ := mem_iUnion.1 (hWcov x.property)
    have hopen : IsOpen (W i ∩ C ∩ Metric.ball x.val (ε / 2)) :=
      ((hWo i).inter hCcl.isOpen).inter Metric.isOpen_ball
    have hxmem : x.val ∈ W i ∩ C ∩ Metric.ball x.val (ε / 2) :=
      ⟨⟨hxi, x.property⟩, Metric.mem_ball_self (half_pos hε)⟩
    obtain ⟨U, hUcl, hxU, hUsub⟩ := hbas.exists_subset_of_mem_open hxmem hopen
    exact ⟨i, U, hUcl, hxU, fun z hz ↦ (hUsub hz).1.1, fun z hz ↦ (hUsub hz).1.2,
      fun z hz ↦ (hUsub hz).2⟩
  choose idx U hUcl hxU hUW hUC hUball using hpt
  have _ : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have hClind : IsLindelof C := hCcl.isClosed.isLindelof
  obtain ⟨T, hTc, hTcov⟩ := hClind.elim_countable_subcover U
    (fun x ↦ (hUcl x).isOpen) (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  have hTne : T.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hCne
    obtain ⟨t, ht, _⟩ := mem_iUnion₂.1 (hTcov hx₀)
    exact ⟨t, ht⟩
  obtain ⟨g, hg⟩ := hTc.exists_eq_range hTne
  let V : ℕ → Set X := fun n ↦ U (g n)
  have hVcl : ∀ n, IsClopen (V n) := fun n ↦ hUcl (g n)
  have hVu : (⋃ n, V n) = C := by
    apply Subset.antisymm (iUnion_subset fun n ↦ hUC (g n))
    intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 (hTcov hx)
    rw [hg] at ht
    obtain ⟨n, rfl⟩ := ht
    exact mem_iUnion.2 ⟨n, hxt⟩
  let D : ℕ → Set X := fun n ↦ V n \ ⋃ j < n, V j
  obtain ⟨hDcl, hDdisj, hDu⟩ := disjointify_clopen hVcl
  have hDC : (⋃ n, D n) = C := hDu.trans hVu
  let S : Set ℕ := {n | (D n).Nonempty}
  have hSinf : S.Infinite := by
    intro hSfin
    let t : Finset ℕ := hSfin.toFinset
    refine hWno (t.image fun n ↦ idx (g n)) fun x hxC ↦ ?_
    obtain ⟨n, hxn⟩ := mem_iUnion.1 (hDC.symm ▸ hxC)
    have hnt : n ∈ t := hSfin.mem_toFinset.2 ⟨x, hxn⟩
    exact mem_iUnion₂.2 ⟨idx (g n), Finset.mem_image_of_mem _ hnt, hUW (g n) hxn.1⟩
  have _ : Infinite S := hSinf.to_subtype
  let eS : ℕ ≃o S := Nat.Subtype.orderIsoOfNat S
  let F : ℕ → Set X := fun k ↦ D (eS k).val
  refine ⟨F, fun k ↦ ⟨hDcl (eS k).val, (eS k).property⟩,
    fun k₁ k₂ hne ↦ hDdisj fun heq ↦ hne (eS.injective (Subtype.ext heq)), ?_, ?_⟩
  · rw [← hDC]
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨k, hxk⟩; exact ⟨(eS k).val, hxk⟩
    · rintro ⟨n, hxn⟩; exact ⟨eS.symm ⟨n, ⟨x, hxn⟩⟩, by simpa [F] using hxn⟩
  · intro k x hx y hy
    have hxB : dist x (g (eS k).val).val < ε / 2 := Metric.mem_ball.1 (hUball (g (eS k).val) hx.1)
    have hyB : dist y (g (eS k).val).val < ε / 2 := Metric.mem_ball.1 (hUball (g (eS k).val) hy.1)
    calc dist x y ≤ dist x (g (eS k).val).val + dist (g (eS k).val).val y := dist_triangle _ _ _
      _ = dist x (g (eS k).val).val + dist y (g (eS k).val).val := by rw [dist_comm _ y]
      _ < ε / 2 + ε / 2 := add_lt_add hxB hyB
      _ = ε := add_halves ε

/-- Construct a `ℕ`-branching tree of nonempty clopen subsets of shrinking diameter
`< 1 / (n + 1)`. -/
private theorem exists_baire_tree [MetricSpace X] [SeparableSpace X]
    [ZeroDimensionalSpace X] [NowhereLocallyCompactSpace X] [Nonempty X] :
    ∃ T : List ℕ → Set X,
      T [] = univ ∧
      (∀ s, IsClopen (T s) ∧ (T s).Nonempty) ∧
      (∀ s, Pairwise (Disjoint on fun k ↦ T (k :: s)) ∧ (⋃ k, T (k :: s)) = T s) ∧
      (∀ s k, ∀ x ∈ T (k :: s), ∀ y ∈ T (k :: s), dist x y < 1 / (s.length + 1 : ℝ)) := by
  classical
  let step : ℕ → Set X → ℕ → Set X := fun n C ↦
    if h : IsClopen C ∧ C.Nonempty then
      (exists_nat_clopen_partition_of_diam h.1 h.2
        (show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity)).choose
    else
      fun _ ↦ ∅
  have hstep_ok : ∀ (n : ℕ) {C : Set X} (hCcl : IsClopen C) (hCne : C.Nonempty),
      (∀ k, IsClopen (step n C k) ∧ (step n C k).Nonempty) ∧
      Pairwise (Disjoint on step n C) ∧
      (⋃ k, step n C k) = C ∧
      ∀ k, ∀ x ∈ step n C k, ∀ y ∈ step n C k, dist x y < 1 / (n + 1 : ℝ) := by
    intro n C hCcl hCne
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    have heq : step n C = (exists_nat_clopen_partition_of_diam hCcl hCne hpos).choose := by
      simp [step, hCcl, hCne]
    rw [heq]
    exact (exists_nat_clopen_partition_of_diam hCcl hCne hpos).choose_spec
  let T : List ℕ → Set X := fun s ↦ List.rec univ (fun k t prev ↦ step t.length prev k) s
  have hT_nil : T [] = univ := rfl
  have hT_cons : ∀ k s, T (k :: s) = step s.length (T s) k := fun _ _ ↦ rfl
  have hT_ok : ∀ s, IsClopen (T s) ∧ (T s).Nonempty := by
    intro s
    induction s with
    | nil => exact ⟨isClopen_univ, univ_nonempty⟩
    | cons k s ih =>
      rw [hT_cons]
      exact (hstep_ok s.length ih.1 ih.2).1 k
  refine ⟨T, hT_nil, hT_ok, fun s ↦ ?_, fun s k x hx y hy ↦ ?_⟩
  · have hok := hT_ok s
    exact ⟨(hstep_ok s.length hok.1 hok.2).2.1, (hstep_ok s.length hok.1 hok.2).2.2.1⟩
  · have hok := hT_ok s
    exact (hstep_ok s.length hok.1 hok.2).2.2.2 k x hx y hy

/-- **Alexandroff–Urysohn characterization of the Baire space (1928)**: every nonempty,
nowhere locally compact, zero-dimensional Polish space is homeomorphic to `ℕ → ℕ`. -/
theorem nonempty_homeomorph_baireSpace_of_nowhereLocallyCompact_zeroDimensional_polish
    [TopologicalSpace X] [IsCompletelyMetrizableSpace X] [SeparableSpace X]
    [ZeroDimensionalSpace X] [NowhereLocallyCompactSpace X] [Nonempty X] :
    Nonempty (X ≃ₜ (ℕ → ℕ)) := by
  classical
  let _ := upgradeIsCompletelyMetrizable X
  obtain ⟨T, hT_nil, hT_ok, hT_split, hT_diam⟩ := exists_baire_tree (X := X)
  have hT_sub : ∀ s k, T (k :: s) ⊆ T s := fun s k ↦
    (hT_split s).2 ▸ subset_iUnion (fun j ↦ T (j :: s)) k
  have hT_anti : ∀ (α : ℕ → ℕ) {n m}, n ≤ m → T (revPref α m) ⊆ T (revPref α n) := by
    intro α n m hnm
    induction hnm with
    | refl => exact Subset.rfl
    | step _ ih => exact (hT_sub _ _).trans ih
  have hT_disj_len : ∀ n (s₁ s₂ : List ℕ), s₁.length = n → s₂.length = n → s₁ ≠ s₂ →
      Disjoint (T s₁) (T s₂) := by
    intro n
    induction n with
    | zero =>
      intro s₁ s₂ h1 h2 hne
      exact False.elim (hne ((List.eq_nil_of_length_eq_zero h1).trans
        (List.eq_nil_of_length_eq_zero h2).symm))
    | succ n ih =>
      intro s₁ s₂ h1 h2 hne
      cases s₁ with
      | nil => simp at h1
      | cons k₁ t₁ =>
        cases s₂ with
        | nil => simp at h2
        | cons k₂ t₂ =>
          simp only [List.length_cons, Nat.succ.injEq] at h1 h2
          by_cases ht : t₁ = t₂
          · subst ht
            have hk : k₁ ≠ k₂ := fun h ↦ hne (by subst h; rfl)
            exact (hT_split t₁).1 hk
          · exact (ih t₁ t₂ h1 h2 ht).mono (hT_sub t₁ k₁) (hT_sub t₂ k₂)
  have hex_lim : ∀ α : ℕ → ℕ, ∃ x : X, ∀ n, x ∈ T (revPref α n) := by
    intro α
    let p : ℕ → X := fun n ↦ (hT_ok (revPref α n)).2.choose
    have hp : ∀ n, p n ∈ T (revPref α n) := fun n ↦ (hT_ok (revPref α n)).2.choose_spec
    have hcauchy : CauchySeq p := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N + 1, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
      have h1 : p m₁ ∈ T (α N :: revPref α N) := hT_anti α hm₁ (hp m₁)
      have h2 : p m₂ ∈ T (α N :: revPref α N) := hT_anti α hm₂ (hp m₂)
      have hlt := hT_diam (revPref α N) (α N) (p m₁) h1 (p m₂) h2
      rw [revPref_length] at hlt
      exact hlt.trans hN
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨x, fun n ↦ (hT_ok (revPref α n)).1.isClosed.mem_of_tendsto hx ?_⟩
    exact eventually_atTop.2 ⟨n, fun m hm ↦ hT_anti α hm (hp m)⟩
  have huniq : ∀ α x y, (∀ n, x ∈ T (revPref α n)) → (∀ n, y ∈ T (revPref α n)) → x = y := by
    intro α x y hx hy
    apply eq_of_dist_eq_zero
    apply le_antisymm _ dist_nonneg
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    have hlt := hT_diam (revPref α N) (α N) x (hx (N + 1)) y (hy (N + 1))
    rw [revPref_length] at hlt
    linarith
  let f : (ℕ → ℕ) → X := fun α ↦ (hex_lim α).choose
  have hf_mem : ∀ α n, f α ∈ T (revPref α n) := fun α ↦ (hex_lim α).choose_spec
  have hf_inj : Injective f := by
    intro α β hαβ
    by_contra hne
    have hex : ∃ n, α n ≠ β n := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    let k := Nat.find hex
    have hpref : revPref α (k + 1) ≠ revPref β (k + 1) := fun h ↦
      Nat.find_spec hex (eq_of_revPref_eq h k (Nat.lt_succ_self k))
    have hdisj := hT_disj_len (k + 1) _ _ (revPref_length α (k + 1))
      (revPref_length β (k + 1)) hpref
    exact Set.disjoint_left.1 hdisj (hf_mem α (k + 1)) (hαβ ▸ hf_mem β (k + 1))
  have hf_surj : Surjective f := by
    intro x
    let stepX : (s : List ℕ) → x ∈ T s → ℕ := fun s hxs ↦
      (mem_iUnion.1 ((hT_split s).2.symm ▸ hxs)).choose
    let seq : ℕ → {s : List ℕ // x ∈ T s} := Nat.rec ⟨[], hT_nil ▸ trivial⟩ fun _ prev ↦
      let k := stepX prev.val prev.property
      ⟨k :: prev.val, (mem_iUnion.1 ((hT_split prev.val).2.symm ▸ prev.property)).choose_spec⟩
    let α : ℕ → ℕ := fun n ↦ stepX (seq n).val (seq n).property
    have hseq_eq : ∀ n, (seq n).val = revPref α n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        exact congrArg (α n :: ·) ih
    exact ⟨α, huniq α (f α) x (hf_mem α) fun n ↦ hseq_eq n ▸ (seq n).property⟩
  let e : (ℕ → ℕ) ≃ X := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hf_cont : Continuous e := by
    rw [continuous_iff_continuousAt]
    intro α
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    let cyl : Set (ℕ → ℕ) := ⋂ i : Fin (N + 1), (fun β : ℕ → ℕ ↦ β i.val) ⁻¹' {α i.val}
    have hcyl_open : IsOpen cyl :=
      isOpen_iInter_of_finite fun (i : Fin (N + 1)) ↦
        (isOpen_discrete {α i.val}).preimage (continuous_apply i.val)
    have hcyl_nhds : cyl ∈ 𝓝 α := hcyl_open.mem_nhds (mem_iInter.2 fun _ ↦ rfl)
    filter_upwards [hcyl_nhds] with β hβ
    have hpref : revPref β (N + 1) = revPref α (N + 1) :=
      revPref_eq_of_forall_lt fun i hi ↦ mem_iInter.1 hβ ⟨i, hi⟩
    have hβmem : f β ∈ T (α N :: revPref α N) := by
      change f β ∈ T (revPref α (N + 1))
      rw [← hpref]
      exact hf_mem β (N + 1)
    have hlt := hT_diam (revPref α N) (α N) (f β) hβmem (f α) (hf_mem α (N + 1))
    rw [revPref_length] at hlt
    exact hlt.trans hN
  have hg_cont : Continuous e.symm := by
    rw [continuous_pi_iff]
    intro k
    rw [continuous_iff_continuousAt]
    intro x
    refine ContinuousAt.congr (f := fun _ ↦ e.symm x k) continuousAt_const ?_
    have he_apply : ∀ z : X, f (e.symm z) = z := fun z ↦ e.apply_symm_apply z
    have hxmem : x ∈ T (revPref (e.symm x) (k + 1)) := by
      have h := hf_mem (e.symm x) (k + 1)
      rwa [he_apply x] at h
    filter_upwards [(hT_ok _).1.isOpen.mem_nhds hxmem] with y hy
    have hymem : y ∈ T (revPref (e.symm y) (k + 1)) := by
      have h := hf_mem (e.symm y) (k + 1)
      rwa [he_apply y] at h
    have hpref : revPref (e.symm y) (k + 1) = revPref (e.symm x) (k + 1) := by
      by_contra hne
      exact Set.disjoint_left.1 (hT_disj_len (k + 1) _ _ (revPref_length _ _)
        (revPref_length _ _) hne) hymem hy
    exact (eq_of_revPref_eq hpref k (Nat.lt_succ_self k)).symm
  exact ⟨(Homeomorph.mk e hf_cont hg_cont).symm⟩

/-- Every nonempty, nowhere locally compact, zero-dimensional Polish space admits a compatible
topological group structure. -/
theorem nowhereLocallyCompact_zeroDimensional_polish_admitsTopologicalGroupStructure
    [TopologicalSpace X] [IsCompletelyMetrizableSpace X] [SeparableSpace X]
    [ZeroDimensionalSpace X] [NowhereLocallyCompactSpace X] [Nonempty X] :
    AdmitsTopologicalGroupStructure X := by
  obtain ⟨e⟩ := nonempty_homeomorph_baireSpace_of_nowhereLocallyCompact_zeroDimensional_polish
    (X := X)
  exact (Homeomorph.admitsTopologicalGroupStructure_iff e).2
    baireSpace_admitsTopologicalGroupStructure

/-- Every nonempty, nowhere locally compact, zero-dimensional Polish space is countable dense
homogeneous. -/
theorem nowhereLocallyCompact_zeroDimensional_polish_countableDenseHomogeneous
    [TopologicalSpace X] [IsCompletelyMetrizableSpace X] [SeparableSpace X]
    [ZeroDimensionalSpace X] [NowhereLocallyCompactSpace X] [Nonempty X] :
    CountableDenseHomogeneousSpace X := by
  obtain ⟨e⟩ := nonempty_homeomorph_baireSpace_of_nowhereLocallyCompact_zeroDimensional_polish
    (X := X)
  exact (Homeomorph.countableDenseHomogeneousSpace_iff e).2 baireSpace_countableDenseHomogeneous

/-- No nonempty, nowhere locally compact, zero-dimensional Polish space is rigid. -/
theorem nowhereLocallyCompact_zeroDimensional_polish_not_rigid
    [TopologicalSpace X] [IsCompletelyMetrizableSpace X] [SeparableSpace X]
    [ZeroDimensionalSpace X] [NowhereLocallyCompactSpace X] [Nonempty X] :
    ¬RigidSpace X := by
  intro _
  obtain ⟨e⟩ := nonempty_homeomorph_baireSpace_of_nowhereLocallyCompact_zeroDimensional_polish
    (X := X)
  have _ : RigidSpace (ℕ → ℕ) := (Homeomorph.rigidSpace_iff e).1 inferInstance
  have _ : AdmitsTopologicalGroupStructure (ℕ → ℕ) := baireSpace_admitsTopologicalGroupStructure
  have _ : BihomogeneousSpace (ℕ → ℕ) := admitsTopologicalGroupStructure_bihomogeneous
  have _ : HomogeneousSpace (ℕ → ℕ) := bihomogeneous_homogeneous
  have hsub : Subsingleton (ℕ → ℕ) := homogeneous_rigid_subsingleton
  exact Nat.zero_ne_one (congrFun (hsub.elim (fun _ ↦ 0) (fun _ ↦ 1)) 0)

end AlexandroffUrysohn

end TopologyByExample.PolishSpaces
