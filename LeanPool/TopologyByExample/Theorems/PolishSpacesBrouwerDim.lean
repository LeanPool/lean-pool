/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import LeanPool.TopologyByExample.Theorems.PolishSpacesProperties
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Card

/-!
# Brouwer's fixed-point theorem, covering dimension of cubes, and strong infinite-dimensionality

Using a combinatorial proof of Kuhn's cubical Sperner lemma on the Kuhn triangulation of the
discrete cube `{0, ..., m + 1}^n`, this file proves:

* Closed-subspace inheritance of covering dimension (`CoveringDimLe`, `DimAtMostOneSpace`,
  `FiniteDimensionalSpace`), Alexandroff weak infinite-dimensionality
  (`WeaklyInfiniteDimensionalSpace`), and subspace inheritance of countable-dimensionality
  (`CountableDimensionalSpace`).
* Brouwer's fixed-point theorem for all finite cubes `Fin n → unitInterval` and for the Hilbert
  cube `ℕ → unitInterval`.
* The Lebesgue covering dimension lower bound `¬CoveringDimLe (Fin (n + 1) → unitInterval) n`,
  with corollaries `¬DimAtMostOneSpace` for `unitInterval × unitInterval`, `ℝ × ℝ`,
  `Circle × Circle`, `ℝ × Set.Ico (0 : ℝ) 1`, the `2`-sphere
  `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`, the Hilbert cube `ℕ → unitInterval`, and
  `ℕ → ℝ`, as well as `¬FiniteDimensionalSpace` for the Hilbert cube and `ℕ → ℝ`.
* Alexandroff's essentiality theorem for partitions between opposite faces of `[0, 1]^n`
  (`cube_partition_nonempty_iInter`), yielding strong infinite-dimensionality
  (`¬WeaklyInfiniteDimensionalSpace`) of the Hilbert cube `ℕ → unitInterval` and `ℕ → ℝ`.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function

namespace TopologyByExample.PolishSpaces

universe u v

/-! ### Subspace inheritance of dimension properties -/

section SubspaceInheritance

variable {X : Type u} [TopologicalSpace X]

/-- `CoveringDimLe` is inherited by closed subspaces. -/
theorem coveringDimLe_of_isClosedEmbedding {Y : Type v} [TopologicalSpace Y] {f : Y → X}
    (hf : Topology.IsClosedEmbedding f) {n : ℕ} (h : CoveringDimLe X n) :
    CoveringDimLe Y n := by
  intro m U hUo hUcov
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨U, hUo, fun _ ↦ Subset.rfl, hUcov, fun y ↦ ?_⟩
    have hy : y ∈ (∅ : Set Y) := by simpa [← hUcov] using mem_univ y
    exact hy.elim
  · have hW : ∀ i : Fin m, ∃ W : Set X, IsOpen W ∧ f ⁻¹' W = U i := fun i ↦
      hf.isInducing.isOpen_iff.1 (hUo i)
    choose W hWo hWf using hW
    let W' : Fin m → Set X := fun i ↦ W i ∪ (range f)ᶜ
    have hW'o : ∀ i, IsOpen (W' i) := fun i ↦ (hWo i).union hf.isClosed_range.isOpen_compl
    have hW'cov : (⋃ i, W' i) = univ := by
      ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      by_cases hx : x ∈ range f
      · rcases hx with ⟨y, rfl⟩
        have hy : y ∈ ⋃ i, U i := hUcov ▸ mem_univ y
        rcases mem_iUnion.1 hy with ⟨i, hi⟩
        exact ⟨i, Or.inl (show y ∈ f ⁻¹' W i by rw [hWf i]; exact hi)⟩
      · exact ⟨⟨0, hm⟩, Or.inr hx⟩
    obtain ⟨V', hV'o, hV'W', hV'cov, hV'ord⟩ := h m W' hW'o hW'cov
    refine ⟨fun i ↦ f ⁻¹' V' i, fun i ↦ (hV'o i).preimage hf.continuous, ?_, ?_, ?_⟩
    · intro i y hy
      rcases hV'W' i hy with hWiy | hnot
      · show y ∈ U i
        rw [← hWf i]
        exact hWiy
      · exact (hnot ⟨y, rfl⟩).elim
    · rw [← preimage_iUnion, hV'cov, preimage_univ]
    · intro y
      exact hV'ord (f y)

/-- `DimAtMostOneSpace` is inherited by closed subspaces. -/
theorem dimAtMostOneSpace_of_isClosedEmbedding {Y : Type v} [TopologicalSpace Y] {f : Y → X}
    (hf : Topology.IsClosedEmbedding f) [DimAtMostOneSpace X] : DimAtMostOneSpace Y :=
  ⟨coveringDimLe_of_isClosedEmbedding hf DimAtMostOneSpace.out⟩

/-- `FiniteDimensionalSpace` is inherited by closed subspaces. -/
theorem finiteDimensionalSpace_of_isClosedEmbedding {Y : Type v} [TopologicalSpace Y] {f : Y → X}
    (hf : Topology.IsClosedEmbedding f) [FiniteDimensionalSpace X] : FiniteDimensionalSpace Y := by
  obtain ⟨n, hn⟩ := FiniteDimensionalSpace.out (X := X)
  exact ⟨n, coveringDimLe_of_isClosedEmbedding hf hn⟩

/-- `WeaklyInfiniteDimensionalSpace` is inherited by closed subspaces. -/
theorem weaklyInfiniteDimensionalSpace_of_isClosedEmbedding {Y : Type v} [TopologicalSpace Y]
    {f : Y → X} (hf : Topology.IsClosedEmbedding f) [WeaklyInfiniteDimensionalSpace X] :
    WeaklyInfiniteDimensionalSpace Y := by
  refine ⟨fun A B hAB ↦ ?_⟩
  have hAB' : ∀ n, IsClosed (f '' A n) ∧ IsClosed (f '' B n) ∧ Disjoint (f '' A n) (f '' B n) :=
    fun n ↦
      ⟨hf.isClosedMap _ (hAB n).1, hf.isClosedMap _ (hAB n).2.1,
       disjoint_image_of_injective hf.injective (hAB n).2.2⟩
  obtain ⟨L', hL'part, hL'empty⟩ := WeaklyInfiniteDimensionalSpace.out _ _ hAB'
  refine ⟨fun n ↦ f ⁻¹' L' n, fun n ↦ ?_, ?_⟩
  · obtain ⟨hL'c, U', V', hU'o, hV'o, hU'V', hAU', hBV', hU'V'L'⟩ := hL'part n
    refine ⟨hL'c.preimage hf.continuous, f ⁻¹' U', f ⁻¹' V',
      hU'o.preimage hf.continuous, hV'o.preimage hf.continuous, hU'V'.preimage f, ?_, ?_, ?_⟩
    · intro y hy
      exact hAU' ⟨y, hy, rfl⟩
    · intro y hy
      exact hBV' ⟨y, hy, rfl⟩
    · rw [← preimage_union, hU'V'L', preimage_compl]
  · rw [← preimage_iInter, hL'empty, preimage_empty]

/-- Any space admitting an inducing map into a zero-dimensional space is zero-dimensional. -/
private theorem zeroDimensionalSpace_of_isInducing {Y : Type v} [TopologicalSpace Y] {g : Y → X}
    (hg : Topology.IsInducing g) [ZeroDimensionalSpace X] : ZeroDimensionalSpace Y := by
  rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hC ↦ hC.isOpen) ?_
  intro y U hyU hUo
  obtain ⟨W, hWo, rfl⟩ := hg.isOpen_iff.1 hUo
  have hbas := (zeroDimensionalSpace_iff_isTopologicalBasis_isClopen (X := X)).1 inferInstance
  obtain ⟨C, hCcl, hgyC, hCW⟩ := hbas.exists_subset_of_mem_open hyU hWo
  exact ⟨g ⁻¹' C, hCcl.preimage hg.continuous, hgyC, preimage_mono hCW⟩

/-- `CountableDimensionalSpace` is inherited by arbitrary subspaces. -/
theorem countableDimensionalSpace_of_isEmbedding {Y : Type v} [TopologicalSpace Y] {f : Y → X}
    (hf : Topology.IsEmbedding f) [CountableDimensionalSpace X] : CountableDimensionalSpace Y := by
  obtain ⟨A, hAcov, hAzd⟩ := CountableDimensionalSpace.out (X := X)
  refine ⟨fun n ↦ f ⁻¹' A n, ?_, fun n ↦ ?_⟩
  · rw [← preimage_iUnion, hAcov, preimage_univ]
  · have _ : ZeroDimensionalSpace (A n) := hAzd n
    let g : f ⁻¹' A n → A n := fun y ↦ ⟨f y.val, y.property⟩
    have hg : Topology.IsInducing g := by
      have hcomp : Topology.IsInducing (Subtype.val ∘ g) :=
        hf.isInducing.comp Topology.IsInducing.subtypeVal
      exact Topology.IsInducing.of_comp (g := Subtype.val)
        (hf.continuous.comp continuous_subtype_val |>.subtype_mk _) continuous_subtype_val hcomp
    exact zeroDimensionalSpace_of_isInducing hg

end SubspaceInheritance

/-! ### Kuhn's cubical Sperner lemma -/

section CubicalSperner

/-- A finite set carrying a fixed-point-free involution has even cardinality. -/
private theorem even_card_of_fixedPointFree_invol {α : Type*}
    (s : Finset α) (f : α → α)
    (hmem : ∀ x ∈ s, f x ∈ s) (hinvol : ∀ x ∈ s, f (f x) = x) (hne : ∀ x ∈ s, f x ≠ x) :
    Even s.card := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · rw [← hn]; exact ⟨0, rfl⟩
    · have hfa : f a ∈ s := hmem a ha
      have hne_a : f a ≠ a := hne a ha
      let s' : Finset α := (s.erase a).erase (f a)
      have hmem' : ∀ x ∈ s', f x ∈ s' := by
        intro x hx
        have hx1 : x ≠ f a := (Finset.mem_erase.1 hx).1
        have hx2 : x ∈ s.erase a := (Finset.mem_erase.1 hx).2
        have hx3 : x ≠ a := (Finset.mem_erase.1 hx2).1
        have hxs : x ∈ s := (Finset.mem_erase.1 hx2).2
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, hmem x hxs⟩⟩
        · intro hfx
          exact hx3 (by simpa [hinvol x hxs, hinvol a ha] using congrArg f hfx)
        · intro hfx
          exact hx1 (by simpa [hinvol x hxs] using congrArg f hfx)
      have hsub : s' ⊆ s := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hfa_er : f a ∈ s.erase a := Finset.mem_erase.2 ⟨hne_a, hfa⟩
      have hcard' : s'.card + 2 = s.card := by
        have h1 : s'.card + 1 = (s.erase a).card := Finset.card_erase_add_one hfa_er
        have h2 : (s.erase a).card + 1 = s.card := Finset.card_erase_add_one ha
        omega
      have heven' : Even s'.card := ih s'.card (by omega) s' hmem'
        (fun x hx ↦ hinvol x (hsub hx)) (fun x hx ↦ hne x (hsub hx)) rfl
      rcases heven' with ⟨r, hr⟩
      exact ⟨r + 1, by omega⟩

/-- A Kuhn `n`-simplex of the discrete cube `{0, ..., m + 1}^n` is indexed by its base cube
`b : Fin n → Fin (m + 1)` and a coordinate-order permutation `π : Equiv.Perm (Fin n)`. -/
private abbrev KuhnSimplex (n m : ℕ) := (Fin n → Fin (m + 1)) × Equiv.Perm (Fin n)

/-- The `k`-th vertex of a Kuhn `n`-simplex `(b, π)` in `{0, ..., m + 1}^n`. -/
private def kuhnVertex {n m : ℕ} (σ : KuhnSimplex n m) (k : Fin (n + 1)) :
    Fin n → Fin (m + 2) :=
  fun i ↦ if (σ.2.symm i).val < k.val then (σ.1 i).succ else (σ.1 i).castSucc

/-- A Kuhn `n`-simplex is panchromatic for `c` if its `n + 1` vertices attain all `n + 1` colors. -/
private def IsPanchromatic {n m : ℕ} (c : (Fin n → Fin (m + 2)) → Fin (n + 1))
    (σ : KuhnSimplex n m) : Prop :=
  ∀ col : Fin (n + 1), ∃ k : Fin (n + 1), c (kuhnVertex σ k) = col

private instance {n m : ℕ} (c : (Fin n → Fin (m + 2)) → Fin (n + 1)) (σ : KuhnSimplex n m) :
    Decidable (IsPanchromatic c σ) :=
  inferInstanceAs (Decidable (∀ col : Fin (n + 1), ∃ k : Fin (n + 1), c (kuhnVertex σ k) = col))

/-- The `j`-th facet of a Kuhn `(n + 1)`-simplex is a door if its remaining `n + 1` vertices attain
all colors `0, ..., n` (`Fin.castSucc '' univ`). -/
private def IsDoor {n m : ℕ} (c : (Fin (n + 1) → Fin (m + 2)) → Fin (n + 2))
    (σ : KuhnSimplex (n + 1) m) (j : Fin (n + 2)) : Prop :=
  ∀ col : Fin (n + 1), ∃ k : Fin (n + 2), k ≠ j ∧ c (kuhnVertex σ k) = col.castSucc

private instance {n m : ℕ} (c : (Fin (n + 1) → Fin (m + 2)) → Fin (n + 2))
    (σ : KuhnSimplex (n + 1) m) (j : Fin (n + 2)) : Decidable (IsDoor c σ j) :=
  inferInstanceAs (Decidable (∀ col : Fin (n + 1),
    ∃ k : Fin (n + 2), k ≠ j ∧ c (kuhnVertex σ k) = col.castSucc))

/-- Kuhn's cubical Sperner coloring condition on `{0, ..., m + 1}^n`. -/
private def IsCubicalSperner {n m : ℕ} (c : (Fin n → Fin (m + 2)) → Fin (n + 1)) : Prop :=
  (∀ x (i : Fin n), x i = 0 → c x ≠ i.castSucc) ∧
    (∀ x (i : Fin n), x i = Fin.last (m + 1) → c x ≤ i.castSucc)

/-- Every panchromatic `(n + 1)`-simplex has exactly `1` door, and every non-panchromatic
`(n + 1)`-simplex has `0` or `2` doors. -/
private lemma card_doors_mod_two {n m : ℕ}
    (c : (Fin (n + 1) → Fin (m + 2)) → Fin (n + 2)) (σ : KuhnSimplex (n + 1) m) :
    (Finset.univ.filter (fun j : Fin (n + 2) ↦ IsDoor c σ j)).card % 2 =
      if IsPanchromatic c σ then 1 else 0 := by
  let g : Fin (n + 2) → Fin (n + 2) := fun k ↦ c (kuhnVertex σ k)
  let D : Finset (Fin (n + 2)) := Finset.univ.filter (fun j ↦ IsDoor c σ j)
  change D.card % 2 = if IsPanchromatic c σ then 1 else 0
  by_cases hpan : IsPanchromatic c σ
  · rw [ite_eq_left hpan]
    have hsurj : Function.Surjective g := hpan
    have hinj : Function.Injective g := Finite.injective_iff_surjective.2 hsurj
    obtain ⟨j₀, hj₀⟩ := hsurj (Fin.last (n + 1))
    have hD : D = {j₀} := by
      ext j
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hdoor
        by_contra hne
        have hgj_ne : g j ≠ Fin.last (n + 1) := fun h ↦ hne (hinj (h.trans hj₀.symm))
        have hlt : (g j).val < n + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 (g j).isLt)
          (fun heq ↦ hgj_ne (Fin.ext heq))
        obtain ⟨k, hkj, hgk⟩ := hdoor ⟨(g j).val, hlt⟩
        exact hkj (hinj (hgk.trans (Fin.ext rfl)))
      · rintro rfl col
        obtain ⟨k, hgk⟩ := hsurj col.castSucc
        refine ⟨k, ?_, hgk⟩
        intro hkj
        rw [hkj, hj₀] at hgk
        exact Fin.castSucc_ne_last col hgk.symm
    rw [hD, Finset.card_singleton]
  · rw [ite_eq_right hpan]
    rcases D.eq_empty_or_nonempty with hDe | ⟨j₁, hj₁⟩
    · simp [hDe]
    · have hdoor1 : IsDoor c σ j₁ := (Finset.mem_filter.1 hj₁).2
      have hgj1_ne : g j₁ ≠ Fin.last (n + 1) := by
        intro hlast
        apply hpan
        intro col
        refine Fin.lastCases ⟨j₁, hlast⟩ (fun col' ↦ ?_) col
        obtain ⟨k, _, hgk⟩ := hdoor1 col'
        exact ⟨k, hgk⟩
      have hlt1 : (g j₁).val < n + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 (g j₁).isLt)
        (fun heq ↦ hgj1_ne (Fin.ext heq))
      let col₀ : Fin (n + 1) := ⟨(g j₁).val, hlt1⟩
      have hgj1 : g j₁ = col₀.castSucc := Fin.ext rfl
      let S : Finset (Fin (n + 2)) := Finset.univ.erase j₁
      let T : Finset (Fin (n + 2)) := Finset.univ.image Fin.castSucc
      have hST_sub : T ⊆ S.image g := by
        intro y hy
        rcases Finset.mem_image.1 hy with ⟨col, _, rfl⟩
        obtain ⟨k, hkj, hgk⟩ := hdoor1 col
        exact Finset.mem_image.2 ⟨k, Finset.mem_erase.2 ⟨hkj, Finset.mem_univ k⟩, hgk⟩
      have hcardS : S.card = n + 1 := by simp [S]
      have hcardT : T.card = n + 1 := by
        rw [Finset.card_image_of_injective _ (Fin.castSucc_injective (n + 1)), Finset.card_fin]
      have hcard_img : (S.image g).card = S.card :=
        le_antisymm Finset.card_image_le (hcardS ▸ hcardT ▸ Finset.card_le_card hST_sub)
      have hinjS : Set.InjOn g (S : Set (Fin (n + 2))) :=
        Finset.injOn_of_card_image_eq hcard_img
      have himg_eq : S.image g = T :=
        (Finset.eq_of_subset_of_card_le hST_sub (by rw [hcard_img, hcardS, hcardT])).symm
      obtain ⟨j₂, hj₂_ne, hgj₂⟩ := hdoor1 col₀
      have hj₂S : j₂ ∈ S := Finset.mem_erase.2 ⟨hj₂_ne, Finset.mem_univ j₂⟩
      have hD : D = {j₁, j₂} := by
        ext j
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hdoor
          by_contra hnot
          push Not at hnot
          have hjS : j ∈ S := Finset.mem_erase.2 ⟨hnot.1, Finset.mem_univ j⟩
          have hgjT : g j ∈ T := himg_eq ▸ Finset.mem_image_of_mem g hjS
          rcases Finset.mem_image.1 hgjT with ⟨col, _, hgj_eq⟩
          obtain ⟨k, hkj, hgk⟩ := hdoor col
          by_cases hkj1 : k = j₁
          · rw [hkj1] at hgk
            change g j₁ = col.castSucc at hgk
            rw [hgj1] at hgk
            have hcol : col = col₀ := Fin.castSucc_injective _ hgk.symm
            have hjj2 : j = j₂ := hinjS hjS hj₂S (hgj_eq.symm.trans (by rw [hcol]; exact hgj₂.symm))
            exact hnot.2 hjj2
          · have hkS : k ∈ S := Finset.mem_erase.2 ⟨hkj1, Finset.mem_univ k⟩
            exact hkj (hinjS hkS hjS (hgk.trans hgj_eq))
        · rintro (rfl | rfl)
          · exact hdoor1
          · intro col
            by_cases hcol : col = col₀
            · refine ⟨j₁, hj₂_ne.symm, ?_⟩
              change g j₁ = col.castSucc
              rw [hgj1, hcol]
            · obtain ⟨k, hkj1, hgk⟩ := hdoor1 col
              refine ⟨k, ?_, hgk⟩
              rintro rfl
              exact hcol (Fin.castSucc_injective _ (hgk.symm.trans hgj₂))
      rw [hD, Finset.card_pair hj₂_ne.symm]

/-- Cyclic shift on `Fin (n + 1)` mapping `Fin.last n ↦ 0` and `r.castSucc ↦ r.succ`. -/
private def cyclePerm (n : ℕ) : Equiv.Perm (Fin (n + 1)) :=
  { toFun := Fin.lastCases 0 Fin.succ
    invFun := Fin.cases (Fin.last n) Fin.castSucc
    left_inv := fun k ↦ by
      refine Fin.lastCases ?_ (fun r ↦ ?_) k <;> simp
    right_inv := fun k ↦ by
      refine Fin.cases ?_ (fun r ↦ ?_) k <;> simp }

private lemma cyclePerm_last (n : ℕ) : cyclePerm n (Fin.last n) = 0 := by
  simp [cyclePerm]

private lemma cyclePerm_castSucc (n : ℕ) (r : Fin n) : cyclePerm n r.castSucc = r.succ := by
  simp [cyclePerm]

private lemma cyclePerm_symm_zero (n : ℕ) : (cyclePerm n).symm 0 = Fin.last n := by
  simp [cyclePerm]

private lemma cyclePerm_symm_succ (n : ℕ) (r : Fin n) :
    (cyclePerm n).symm r.succ = r.castSucc := by
  simp [cyclePerm]

/-- Swapping adjacent steps `j - 1` and `j` preserves all vertices except vertex `j`. -/
private lemma kuhnVertex_swap {n m : ℕ} (σ : KuhnSimplex (n + 1) m) (j : Fin (n + 2))
    (hj0 : 0 < j.val) (hjn : j.val < n + 1) (k : Fin (n + 2)) (hkj : k ≠ j) :
    kuhnVertex (σ.1, σ.2 * Equiv.swap ⟨j.val - 1, by omega⟩ ⟨j.val, hjn⟩) k =
      kuhnVertex σ k := by
  funext i
  simp only [kuhnVertex]
  let u : Fin (n + 1) := ⟨j.val - 1, by omega⟩
  let v : Fin (n + 1) := ⟨j.val, hjn⟩
  have hkj_val : k.val ≠ j.val := fun h ↦ hkj (Fin.ext h)
  have hiff : ((Equiv.swap u v) (σ.2.symm i)).val < k.val ↔ (σ.2.symm i).val < k.val := by
    by_cases hau : σ.2.symm i = u
    · rw [hau, Equiv.swap_apply_left]
      simp only [u, v]
      omega
    · by_cases hav : σ.2.symm i = v
      · rw [hav, Equiv.swap_apply_right]
        simp only [u, v]
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne hau hav]
  split_ifs with h1 h2 h3
  · rfl
  · exfalso
    have h1' : ((Equiv.swap u v) (σ.2.symm i)).val < k.val := by
      simpa [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap, u, v] using h1
    exact h2 (hiff.1 h1')
  · exfalso
    have h1' : ¬((Equiv.swap u v) (σ.2.symm i)).val < k.val := by
      simpa [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap, u, v] using h1
    exact h1' (hiff.2 h3)
  · rfl

/-- Shifting the base cube forward along `π 0` and cycling `π` matches facet `0` with facet
`Fin.last (n + 1)`. -/
private lemma kuhnVertex_shift_fwd {n m : ℕ} (b : Fin (n + 1) → Fin (m + 1))
    (π : Equiv.Perm (Fin (n + 1))) (hbm : (b (π 0)).val < m) (k : Fin (n + 1)) :
    kuhnVertex (Function.update b (π 0) ⟨(b (π 0)).val + 1, by omega⟩, π * cyclePerm n)
      k.castSucc = kuhnVertex (b, π) k.succ := by
  funext i
  simp only [kuhnVertex]
  by_cases hi : i = π 0
  · subst hi
    split_ifs with h1 h2 h3
    · exfalso
      have h1' : n < k.val := by
        simpa [Equiv.Perm.mul_def, Equiv.symm_trans_apply, cyclePerm_symm_zero] using h1
      have := k.isLt
      omega
    · exfalso
      simp at h2
    · simp only [Function.update_self]
      exact Fin.ext rfl
    · exfalso
      simp at h3
  · have hne0 : π.symm i ≠ 0 := fun h ↦ hi (by simpa using congrArg π h)
    obtain ⟨r, hr⟩ := Fin.exists_succ_eq.2 hne0
    have hleft_val : ((π * cyclePerm n).symm i).val = r.val := by
      simp [Equiv.Perm.mul_def, ← hr, cyclePerm_symm_succ]
    have hright_val : (π.symm i).val = r.val + 1 := by
      rw [← hr, Fin.val_succ]
    split_ifs with h1 h2 h3
    · rw [Function.update_of_ne hi]
    · exfalso
      rw [hleft_val, Fin.val_castSucc] at h1
      rw [hright_val, Fin.val_succ] at h2
      omega
    · exfalso
      rw [hleft_val, Fin.val_castSucc] at h1
      rw [hright_val, Fin.val_succ] at h3
      omega
    · rw [Function.update_of_ne hi]

/-- Shifting the base cube backward along `π (Fin.last n)` and inverse-cycling `π` matches facet
`Fin.last (n + 1)` with facet `0`. -/
private lemma kuhnVertex_shift_bwd {n m : ℕ} (b : Fin (n + 1) → Fin (m + 1))
    (π : Equiv.Perm (Fin (n + 1))) (hb0 : 0 < (b (π (Fin.last n))).val) (k : Fin (n + 1)) :
    kuhnVertex
      (Function.update b (π (Fin.last n)) ⟨(b (π (Fin.last n))).val - 1, by omega⟩,
        π * (cyclePerm n).symm) k.succ = kuhnVertex (b, π) k.castSucc := by
  let b' := Function.update b (π (Fin.last n)) ⟨(b (π (Fin.last n))).val - 1, by omega⟩
  let π' := π * (cyclePerm n).symm
  have hπ'0 : π' 0 = π (Fin.last n) := by
    simp [π', cyclePerm_symm_zero]
  have hb'm : (b' (π' 0)).val < m := by
    rw [hπ'0]
    simp only [b', Function.update_self]
    have := (b (π (Fin.last n))).isLt
    omega
  have hfwd := kuhnVertex_shift_fwd b' π' hb'm k
  have h1 : Function.update b' (π' 0) ⟨(b' (π' 0)).val + 1, by omega⟩ = b := by
    funext i
    by_cases hi : i = π (Fin.last n)
    · subst hi
      have hupd : Function.update b' (π' 0) ⟨(b' (π' 0)).val + 1, by omega⟩ (π (Fin.last n)) =
          ⟨(b' (π' 0)).val + 1, by omega⟩ := by
        simp [Function.update, hπ'0]
      rw [hupd]
      apply Fin.ext
      change (b' (π' 0)).val + 1 = (b (π (Fin.last n))).val
      rw [hπ'0]
      simp only [b', Function.update_self]
      omega
    · rw [Function.update_of_ne (hπ'0 ▸ hi)]
      exact Function.update_of_ne hi _ _
  have h2 : π' * cyclePerm n = π := by
    ext x
    simp [π']
  rw [h1, h2] at hfwd
  exact hfwd.symm

/-- Predicate characterizing boundary doors on the top face `x_n = m + 1`. -/
private def IsTopBoundary {n m : ℕ} (p : KuhnSimplex (n + 1) m × Fin (n + 2)) : Prop :=
  p.2 = 0 ∧ p.1.2 0 = Fin.last n ∧ p.1.1 (Fin.last n) = Fin.last m

private instance {n m : ℕ} (p : KuhnSimplex (n + 1) m × Fin (n + 2)) :
    Decidable (IsTopBoundary p) :=
  inferInstanceAs (Decidable (p.2 = 0 ∧ p.1.2 0 = Fin.last n ∧ p.1.1 (Fin.last n) = Fin.last m))

/-- On a `0`-boundary facet `j = Fin.last (n + 1)` with `b (π (Fin.last n)) = 0`, no door exists. -/
private lemma not_isDoor_zero_boundary {n m : ℕ}
    {c : (Fin (n + 1) → Fin (m + 2)) → Fin (n + 2)} (hc : IsCubicalSperner c)
    (σ : KuhnSimplex (n + 1) m) (hb0 : σ.1 (σ.2 (Fin.last n)) = 0) :
    ¬IsDoor c σ (Fin.last (n + 1)) := by
  intro hdoor
  set i₁ := σ.2 (Fin.last n)
  obtain ⟨k, hkne, hgk⟩ := hdoor i₁
  have hklt : k.val < n + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 k.isLt)
    (fun h ↦ hkne (Fin.ext h))
  have hcoord : kuhnVertex σ k i₁ = 0 := by
    simp only [kuhnVertex, i₁, Equiv.symm_apply_apply, Fin.val_last]
    split_ifs with h
    · omega
    · rw [hb0]; rfl
  exact hc.1 (kuhnVertex σ k) i₁ hcoord hgk

/-- On a non-top upper boundary facet `j = 0` with `b (π 0) = Fin.last m` and `π 0 ≠ Fin.last n`,
no door exists. -/
private lemma not_isDoor_side_boundary {n m : ℕ}
    {c : (Fin (n + 1) → Fin (m + 2)) → Fin (n + 2)} (hc : IsCubicalSperner c)
    (σ : KuhnSimplex (n + 1) m) (hbm : σ.1 (σ.2 0) = Fin.last m) (hne : σ.2 0 ≠ Fin.last n) :
    ¬IsDoor c σ 0 := by
  intro hdoor
  obtain ⟨k, hkne, hgk⟩ := hdoor (Fin.last n)
  have hkpos : 0 < k.val := Nat.pos_of_ne_zero (fun h ↦ hkne (Fin.ext h))
  set i₀ := σ.2 0
  have hcoord : kuhnVertex σ k i₀ = Fin.last (m + 1) := by
    simp only [kuhnVertex, i₀, Equiv.symm_apply_apply, Fin.val_zero]
    split_ifs with h
    · rw [hbm]; exact Fin.ext rfl
    · omega
  have hle : c (kuhnVertex σ k) ≤ i₀.castSucc := hc.2 (kuhnVertex σ k) i₀ hcoord
  rw [hgk] at hle
  have hi₀_lt : i₀.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 i₀.isLt)
    (fun h ↦ hne (Fin.ext h))
  have : n ≤ i₀.val := hle
  omega

/-- Interior pairing map on `KuhnSimplex (n + 1) m × Fin (n + 2)`. -/
private def doorPair {n m : ℕ} (p : KuhnSimplex (n + 1) m × Fin (n + 2)) :
    KuhnSimplex (n + 1) m × Fin (n + 2) :=
  let b := p.1.1
  let π := p.1.2
  let j := p.2
  if hj0 : j.val = 0 then
    if hbm : (b (π 0)).val < m then
      ((Function.update b (π 0) ⟨(b (π 0)).val + 1, by omega⟩, π * cyclePerm n), Fin.last (n + 1))
    else p
  else if hjn : j.val < n + 1 then
    ((b, π * Equiv.swap ⟨j.val - 1, by omega⟩ ⟨j.val, hjn⟩), j)
  else
    if hb0 : 0 < (b (π (Fin.last n))).val then
      ((Function.update b (π (Fin.last n)) ⟨(b (π (Fin.last n))).val - 1, by omega⟩,
        π * (cyclePerm n).symm), 0)
    else p

/-- Updating a function twice at the same index with its original value restores it. -/
private lemma update_update_cancel {α : Type*} [DecidableEq α] {m : ℕ}
    (b : α → Fin (m + 1)) (a₁ a₂ : α) (ha : a₁ = a₂) (v₁ v₂ : Fin (m + 1))
    (hv : v₂ = b a₁) :
    Function.update (Function.update b a₁ v₁) a₂ v₂ = b := by
  subst ha
  funext i
  by_cases hi : i = a₁ <;> simp [hi, hv]

/-- `doorPair` is a fixed-point-free involution on the non-top-boundary doors. -/
private lemma even_card_interior_doors {n m : ℕ}
    {c : (Fin (n + 1) → Fin (m + 2)) → Fin (n + 2)} (hc : IsCubicalSperner c) :
    Even (Finset.univ.filter (fun p : KuhnSimplex (n + 1) m × Fin (n + 2) ↦
      IsDoor c p.1 p.2 ∧ ¬IsTopBoundary p)).card := by
  let S := Finset.univ.filter (fun p : KuhnSimplex (n + 1) m × Fin (n + 2) ↦
    IsDoor c p.1 p.2 ∧ ¬IsTopBoundary p)
  have hcases : ∀ p ∈ S,
      (p.2.val = 0 ∧ (p.1.1 (p.1.2 0)).val < m) ∨
      (0 < p.2.val ∧ p.2.val < n + 1) ∨
      (p.2.val = n + 1 ∧ 0 < (p.1.1 (p.1.2 (Fin.last n))).val) := by
    intro p hp
    rcases (Finset.mem_filter.1 hp).2 with ⟨hdoor, hnotTop⟩
    by_cases hj0 : p.2.val = 0
    · left
      refine ⟨hj0, ?_⟩
      by_contra hge
      have hbm : p.1.1 (p.1.2 0) = Fin.last m := by
        apply Fin.ext
        simp only [Fin.val_last]
        have := (p.1.1 (p.1.2 0)).isLt
        omega
      have hp2 : p.2 = 0 := Fin.ext hj0
      by_cases hlast : p.1.2 0 = Fin.last n
      · exact hnotTop ⟨hp2, hlast, hlast ▸ hbm⟩
      · exact not_isDoor_side_boundary hc p.1 hbm hlast (hp2 ▸ hdoor)
    · by_cases hjn : p.2.val < n + 1
      · right; left; exact ⟨Nat.pos_of_ne_zero hj0, hjn⟩
      · right; right
        have hjlast : p.2.val = n + 1 := by
          have := p.2.isLt; omega
        refine ⟨hjlast, ?_⟩
        by_contra hle
        have hb0 : p.1.1 (p.1.2 (Fin.last n)) = 0 := by
          apply Fin.ext
          simp only [Fin.val_zero]
          omega
        have hp2 : p.2 = Fin.last (n + 1) := Fin.ext hjlast
        exact not_isDoor_zero_boundary hc p.1 hb0 (hp2 ▸ hdoor)
  refine even_card_of_fixedPointFree_invol S doorPair ?_ ?_ ?_
  · intro p hp
    have hdoor : IsDoor c p.1 p.2 := (Finset.mem_filter.1 hp).2.1
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hcases p hp with ⟨hj0, hbm⟩ | ⟨hj0, hjn⟩ | ⟨hjlast, hb0⟩
    · have hpair : doorPair p =
          ((Function.update p.1.1 (p.1.2 0) ⟨(p.1.1 (p.1.2 0)).val + 1, by omega⟩,
            p.1.2 * cyclePerm n), Fin.last (n + 1)) := by
        simp [doorPair, hj0, hbm]
      rw [hpair]
      refine ⟨?_, fun htop ↦ by have := congrArg Fin.val htop.1; simp at this⟩
      intro col
      obtain ⟨k, hkne, hgk⟩ := hdoor col
      have hkne0 : k ≠ 0 := fun h ↦ hkne (Fin.ext (by simp [h, hj0]))
      obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.2 hkne0
      refine ⟨r.castSucc, Fin.castSucc_ne_last r, ?_⟩
      rw [kuhnVertex_shift_fwd p.1.1 p.1.2 hbm r]
      exact hgk
    · have hj0' : p.2.val ≠ 0 := Nat.ne_of_gt hj0
      have hpair : doorPair p =
          ((p.1.1, p.1.2 * Equiv.swap ⟨p.2.val - 1, by omega⟩ ⟨p.2.val, hjn⟩), p.2) := by
        simp [doorPair, hj0', hjn]
      rw [hpair]
      refine ⟨?_, fun htop ↦ hj0' (congrArg Fin.val htop.1)⟩
      intro col
      obtain ⟨k, hkne, hgk⟩ := hdoor col
      refine ⟨k, hkne, ?_⟩
      rw [kuhnVertex_swap p.1 p.2 hj0 hjn k hkne]
      exact hgk
    · have hj0' : p.2.val ≠ 0 := by omega
      have hjn' : ¬(p.2.val < n + 1) := by omega
      have hpair : doorPair p =
          ((Function.update p.1.1 (p.1.2 (Fin.last n))
              ⟨(p.1.1 (p.1.2 (Fin.last n))).val - 1, by omega⟩,
            p.1.2 * (cyclePerm n).symm), 0) := by
        simp [doorPair, hj0', hjn', hb0]
      rw [hpair]
      refine ⟨?_, ?_⟩
      · intro col
        obtain ⟨k, hkne, hgk⟩ := hdoor col
        have hklt : k.val < n + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 k.isLt)
          (fun h ↦ hkne (Fin.ext (h.trans hjlast.symm)))
        let r : Fin (n + 1) := ⟨k.val, hklt⟩
        refine ⟨r.succ, Fin.succ_ne_zero r, ?_⟩
        rw [kuhnVertex_shift_bwd p.1.1 p.1.2 hb0 r]
        exact hgk
      · intro htop
        have hπ0 : (p.1.2 * (cyclePerm n).symm) 0 = p.1.2 (Fin.last n) := by
          simp [cyclePerm_symm_zero]
        have hlast_eq : p.1.2 (Fin.last n) = Fin.last n := hπ0 ▸ htop.2.1
        have hval := congrArg Fin.val htop.2.2
        dsimp only at hval
        have hval' : (Function.update p.1.1 (p.1.2 (Fin.last n))
            ⟨(p.1.1 (p.1.2 (Fin.last n))).val - 1, by omega⟩ (p.1.2 (Fin.last n))).val = m := by
          simpa [hlast_eq] using hval
        rw [Function.update_self] at hval'
        dsimp at hval'
        have := (p.1.1 (p.1.2 (Fin.last n))).isLt
        omega
  · intro p hp
    rcases hcases p hp with ⟨hj0, hbm⟩ | ⟨hj0, hjn⟩ | ⟨hjlast, hb0⟩
    · have hpair : doorPair p =
          ((Function.update p.1.1 (p.1.2 0) ⟨(p.1.1 (p.1.2 0)).val + 1, by omega⟩,
            p.1.2 * cyclePerm n), Fin.last (n + 1)) := by
        simp [doorPair, hj0, hbm]
      rw [hpair]
      have hπlast : (p.1.2 * cyclePerm n) (Fin.last n) = p.1.2 0 := by
        simp [cyclePerm_last]
      have hb0' : 0 < (Function.update p.1.1 (p.1.2 0) ⟨(p.1.1 (p.1.2 0)).val + 1, by omega⟩
          ((p.1.2 * cyclePerm n) (Fin.last n))).val := by
        rw [hπlast, Function.update_self]; dsimp; omega
      simp only [doorPair, Fin.val_last, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        lt_self_iff_false, hb0']
      refine Prod.ext (Prod.ext ?_ ?_) (Fin.ext hj0.symm)
      · exact update_update_cancel p.1.1 _ _ hπlast.symm _ _ (by
          apply Fin.ext; dsimp; rw [cyclePerm_last, Function.update_self]; dsimp)
      · ext x; simp
    · have hj0' : p.2.val ≠ 0 := Nat.ne_of_gt hj0
      simp only [doorPair, hj0', ↓reduceDIte, hjn]
      refine Prod.ext (Prod.ext rfl ?_) rfl
      ext x; simp
    · have hj0' : p.2.val ≠ 0 := by omega
      have hjn' : ¬(p.2.val < n + 1) := by omega
      have hpair : doorPair p =
          ((Function.update p.1.1 (p.1.2 (Fin.last n))
              ⟨(p.1.1 (p.1.2 (Fin.last n))).val - 1, by omega⟩,
            p.1.2 * (cyclePerm n).symm), 0) := by
        simp [doorPair, hj0', hjn', hb0]
      rw [hpair]
      have hπ0 : (p.1.2 * (cyclePerm n).symm) 0 = p.1.2 (Fin.last n) := by
        simp [cyclePerm_symm_zero]
      have hbm' : (Function.update p.1.1 (p.1.2 (Fin.last n))
          ⟨(p.1.1 (p.1.2 (Fin.last n))).val - 1, by omega⟩
          ((p.1.2 * (cyclePerm n).symm) 0)).val < m := by
        rw [hπ0, Function.update_self]; dsimp
        have := (p.1.1 (p.1.2 (Fin.last n))).isLt
        omega
      simp only [doorPair, Fin.val_zero, ↓reduceDIte, hbm']
      refine Prod.ext (Prod.ext ?_ ?_) (Fin.ext hjlast.symm)
      · exact update_update_cancel p.1.1 _ _ hπ0.symm _ _ (by
          apply Fin.ext; dsimp; rw [cyclePerm_symm_zero, Function.update_self]; dsimp; omega)
      · ext x; simp
  · intro p hp
    rcases hcases p hp with ⟨hj0, hbm⟩ | ⟨hj0, hjn⟩ | ⟨hjlast, hb0⟩
    · intro h
      have hval := congrArg (fun q ↦ q.2.val) h
      simp [doorPair, hj0, hbm] at hval
    · intro h
      have hj0' : p.2.val ≠ 0 := Nat.ne_of_gt hj0
      have hperm := congrArg (fun q ↦ q.1.2) h
      simp only [doorPair, hj0', ↓reduceDIte, hjn] at hperm
      have hswap : Equiv.swap (⟨p.2.val - 1, by omega⟩ : Fin (n + 1)) ⟨p.2.val, hjn⟩ = 1 :=
        mul_left_cancel (a := p.1.2) (by simpa using hperm)
      have hfix := congrArg (fun e : Equiv.Perm (Fin (n + 1)) ↦ (e ⟨p.2.val, hjn⟩).val) hswap
      simp at hfix
      omega
    · intro h
      have hj0' : p.2.val ≠ 0 := by omega
      have hjn' : ¬(p.2.val < n + 1) := by omega
      have hval := congrArg (fun q ↦ q.2.val) h
      simp [doorPair, hj0', hjn', hb0] at hval
      omega

/-- Lift a permutation `π'` of `Fin n` to a permutation of `Fin (n + 1)` sending `0 ↦ Fin.last n`
and `r.succ ↦ (π' r).castSucc`. -/
private def liftTopPerm {n : ℕ} (π' : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  { toFun := Fin.cases (Fin.last n) (fun r ↦ (π' r).castSucc)
    invFun := Fin.lastCases 0 (fun r ↦ (π'.symm r).succ)
    left_inv := fun k ↦ by
      refine Fin.cases ?_ (fun r ↦ ?_) k <;> simp
    right_inv := fun k ↦ by
      refine Fin.lastCases ?_ (fun r ↦ ?_) k <;> simp }

/-- Vertices `k.succ` of the lifted top-boundary simplex agree with `Fin.snoc` of the lower
simplex's vertices with `Fin.last (m + 1)`. -/
private lemma kuhnVertex_liftTop {n m : ℕ} (σ' : KuhnSimplex n m) (k : Fin (n + 1)) :
    kuhnVertex (Fin.snoc (α := fun _ ↦ Fin (m + 1)) σ'.1 (Fin.last m), liftTopPerm σ'.2) k.succ =
      Fin.snoc (α := fun _ ↦ Fin (m + 2)) (kuhnVertex σ' k) (Fin.last (m + 1)) := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [kuhnVertex, liftTopPerm, Equiv.coe_fn_symm_mk, Fin.lastCases_last, Fin.val_zero,
      Fin.val_succ, Nat.succ_pos, ↓reduceIte, Fin.snoc_last]
    exact Fin.ext rfl
  · simp only [kuhnVertex, liftTopPerm, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc,
      Fin.val_succ, Nat.add_lt_add_iff_right, Fin.snoc_castSucc]

/-- Restriction of a cubical Sperner coloring on `{0, ..., m + 1}^{n + 1}` to the top face
`x_n = m + 1`. -/
private def restrictTopColor {n m : ℕ} {c : (Fin (n + 1) → Fin (m + 2)) → Fin (n + 2)}
    (hc : IsCubicalSperner c) (y : Fin n → Fin (m + 2)) : Fin (n + 1) :=
  ⟨(c (Fin.snoc (α := fun _ ↦ Fin (m + 2)) y (Fin.last (m + 1)))).val, by
    have hle : c (Fin.snoc (α := fun _ ↦ Fin (m + 2)) y (Fin.last (m + 1))) ≤
        (Fin.last n).castSucc :=
      hc.2 _ (Fin.last n) (by simp)
    have : (c (Fin.snoc (α := fun _ ↦ Fin (m + 2)) y (Fin.last (m + 1)))).val ≤ n := hle
    omega⟩

private lemma restrictTopColor_castSucc {n m : ℕ}
    {c : (Fin (n + 1) → Fin (m + 2)) → Fin (n + 2)} (hc : IsCubicalSperner c)
    (y : Fin n → Fin (m + 2)) :
    (restrictTopColor hc y).castSucc =
      c (Fin.snoc (α := fun _ ↦ Fin (m + 2)) y (Fin.last (m + 1))) :=
  Fin.ext rfl

private lemma isCubicalSperner_restrictTopColor {n m : ℕ}
    {c : (Fin (n + 1) → Fin (m + 2)) → Fin (n + 2)} (hc : IsCubicalSperner c) :
    IsCubicalSperner (restrictTopColor hc) := by
  refine ⟨fun y i hy0 heq ↦ ?_, fun y i hym ↦ ?_⟩
  · have hsnoc : Fin.snoc (α := fun _ ↦ Fin (m + 2)) y (Fin.last (m + 1)) i.castSucc = 0 := by
      simpa using hy0
    have hne := hc.1 _ i.castSucc hsnoc
    rw [← restrictTopColor_castSucc hc y, heq] at hne
    exact hne rfl
  · have hsnoc :
        Fin.snoc (α := fun _ ↦ Fin (m + 2)) y (Fin.last (m + 1)) i.castSucc = Fin.last (m + 1) := by
      simpa using hym
    have hle := hc.2 _ i.castSucc hsnoc
    rw [← restrictTopColor_castSucc hc y] at hle
    exact hle

/-- The panchromatic `n`-simplices of `restrictTopColor hc` are in bijection with the top-boundary
doors of `c`. -/
private lemma card_topBoundary_doors_eq {n m : ℕ}
    {c : (Fin (n + 1) → Fin (m + 2)) → Fin (n + 2)} (hc : IsCubicalSperner c) :
    (Finset.univ.filter (fun σ' : KuhnSimplex n m ↦
      IsPanchromatic (restrictTopColor hc) σ')).card =
    (Finset.univ.filter (fun p : KuhnSimplex (n + 1) m × Fin (n + 2) ↦
      IsDoor c p.1 p.2 ∧ IsTopBoundary p)).card := by
  refine Finset.card_bij
    (fun (σ' : KuhnSimplex n m) _ ↦
      ((Fin.snoc (α := fun _ ↦ Fin (m + 1)) σ'.1 (Fin.last m), liftTopPerm σ'.2), 0))
    ?_ ?_ ?_
  · intro σ' hσ'
    have hpan : IsPanchromatic (restrictTopColor hc) σ' := (Finset.mem_filter.1 hσ').2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun col ↦ ?_, rfl, by simp [liftTopPerm], by simp⟩
    obtain ⟨k, hk⟩ := hpan col
    refine ⟨k.succ, Fin.succ_ne_zero k, ?_⟩
    rw [kuhnVertex_liftTop, ← restrictTopColor_castSucc hc, hk]
  · intro σ₁ _ σ₂ _ h
    have hb : Fin.snoc (α := fun _ ↦ Fin (m + 1)) σ₁.1 (Fin.last m) =
        Fin.snoc (α := fun _ ↦ Fin (m + 1)) σ₂.1 (Fin.last m) :=
      congrArg (fun p ↦ p.1.1) h
    have hπ : liftTopPerm σ₁.2 = liftTopPerm σ₂.2 := congrArg (fun p ↦ p.1.2) h
    refine Prod.ext (funext fun i ↦ ?_) (Equiv.ext fun r ↦ ?_)
    · have := congrFun hb i.castSucc
      simpa using this
    · have := congrArg (fun e : Equiv.Perm (Fin (n + 1)) ↦ e r.succ) hπ
      exact Fin.castSucc_injective _ (by simpa [liftTopPerm] using this)
  · intro p hp
    rcases (Finset.mem_filter.1 hp).2 with ⟨hdoor, hj0, hπ0, hbm⟩
    let b' : Fin n → Fin (m + 1) := fun i ↦ p.1.1 i.castSucc
    have hlt_fwd : ∀ r : Fin n, (p.1.2 r.succ).val < n := fun r ↦ by
      have hne : p.1.2 r.succ ≠ Fin.last n := fun h ↦
        Fin.succ_ne_zero r (p.1.2.injective (h.trans hπ0.symm))
      exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 (p.1.2 r.succ).isLt)
        (fun h ↦ hne (Fin.ext h))
    have hpos_bwd : ∀ r : Fin n, 0 < (p.1.2.symm r.castSucc).val := fun r ↦ by
      have hne : p.1.2.symm r.castSucc ≠ 0 := fun h ↦ by
        have := congrArg p.1.2 h
        rw [Equiv.apply_symm_apply, hπ0] at this
        exact Fin.castSucc_ne_last r this
      exact Nat.pos_of_ne_zero (fun h ↦ hne (Fin.ext h))
    let π' : Equiv.Perm (Fin n) :=
      { toFun := fun r ↦ ⟨(p.1.2 r.succ).val, hlt_fwd r⟩
        invFun := fun r ↦ ⟨(p.1.2.symm r.castSucc).val - 1, by
          have := (p.1.2.symm r.castSucc).isLt; have := hpos_bwd r; omega⟩
        left_inv := fun r ↦ by
          apply Fin.ext
          dsimp only
          have hcast : (⟨(p.1.2 r.succ).val, hlt_fwd r⟩ : Fin n).castSucc = p.1.2 r.succ :=
            Fin.ext rfl
          rw [hcast, Equiv.symm_apply_apply]
          simp
        right_inv := fun r ↦ by
          apply Fin.ext
          dsimp only
          have hsucc : (⟨(p.1.2.symm r.castSucc).val - 1, by
              have := (p.1.2.symm r.castSucc).isLt; have := hpos_bwd r; omega⟩ : Fin n).succ =
              p.1.2.symm r.castSucc := by
            apply Fin.ext
            have := hpos_bwd r
            simp; omega
          rw [hsucc, Equiv.apply_symm_apply]
          rfl }
    have hb_eq : Fin.snoc (α := fun _ ↦ Fin (m + 1)) b' (Fin.last m) = p.1.1 := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [hbm]
      · simp [b']
    have hπ_eq : liftTopPerm π' = p.1.2 := by
      ext k
      refine Fin.cases ?_ (fun r ↦ ?_) k
      · simp [liftTopPerm, hπ0]
      · simp [liftTopPerm, π']
    refine ⟨(b', π'), ?_, Prod.ext (Prod.ext hb_eq hπ_eq) hj0.symm⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro col
    obtain ⟨k, hkne, hgk⟩ := hdoor col
    have hkne0 : k ≠ 0 := hj0 ▸ hkne
    obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.2 hkne0
    refine ⟨r, Fin.castSucc_injective _ ?_⟩
    rw [restrictTopColor_castSucc, ← kuhnVertex_liftTop (b', π') r, hb_eq, hπ_eq, hgk]

/-- **Kuhn's Cubical Sperner Lemma**: for any `n m : ℕ` and any coloring
`c : (Fin n → Fin (m + 2)) → Fin (n + 1)` satisfying Kuhn's cubical Sperner boundary conditions,
the number of panchromatic Kuhn `n`-simplices in `{0, ..., m + 1}^n` is odd. -/
private theorem odd_card_panchromatic_kuhnSimplex :
    ∀ (n m : ℕ) (c : (Fin n → Fin (m + 2)) → Fin (n + 1)),
      IsCubicalSperner c →
      Odd (Finset.univ.filter (fun σ : KuhnSimplex n m ↦ IsPanchromatic c σ)).card
  | 0, m, c, _ => by
    have huniv : Finset.univ.filter (fun σ : KuhnSimplex 0 m ↦ IsPanchromatic c σ) =
        {(Fin.elim0, 1)} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _
        exact Prod.ext (funext fun i ↦ i.elim0) (Equiv.ext fun i ↦ i.elim0)
      · rintro rfl col
        refine ⟨0, Fin.ext ?_⟩
        have h1 := (c (kuhnVertex (Fin.elim0, 1) 0)).isLt
        have h2 := col.isLt
        omega
    rw [huniv, Finset.card_singleton]
    exact odd_one
  | n + 1, m, c, hc => by
    let Pan := Finset.univ.filter (fun σ : KuhnSimplex (n + 1) m ↦ IsPanchromatic c σ)
    let Doors := Finset.univ.filter (fun p : KuhnSimplex (n + 1) m × Fin (n + 2) ↦
      IsDoor c p.1 p.2)
    let TopDoors := Finset.univ.filter (fun p : KuhnSimplex (n + 1) m × Fin (n + 2) ↦
      IsDoor c p.1 p.2 ∧ IsTopBoundary p)
    let IntDoors := Finset.univ.filter (fun p : KuhnSimplex (n + 1) m × Fin (n + 2) ↦
      IsDoor c p.1 p.2 ∧ ¬IsTopBoundary p)
    have hDoors_sum : Doors.card =
        ∑ σ : KuhnSimplex (n + 1) m,
          (Finset.univ.filter (fun j : Fin (n + 2) ↦ IsDoor c σ j)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_sigma.2 ⟨Finset.mem_univ p.1,
          Finset.mem_filter.2 ⟨Finset.mem_univ p.2, (Finset.mem_filter.1 hp).2⟩⟩
      · intro p₁ _ p₂ _ h
        cases p₁; cases p₂
        simpa using h
      · intro q hq
        exact ⟨(q.1, q.2), Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (Finset.mem_filter.1 (Finset.mem_sigma.1 hq).2).2⟩, rfl⟩
    have hPan_sum : Pan.card =
        ∑ σ : KuhnSimplex (n + 1) m, if IsPanchromatic c σ then 1 else 0 :=
      Finset.card_filter _ _
    have hmod1 : Doors.card % 2 = Pan.card % 2 := by
      rw [hDoors_sum, hPan_sum, Finset.sum_nat_mod, Finset.sum_nat_mod]
      congr 1
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [card_doors_mod_two c σ]
      split_ifs <;> rfl
    have hsplit : Doors.card = TopDoors.card + IntDoors.card := by
      have hdisj : Disjoint TopDoors IntDoors := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact (Finset.mem_filter.1 hp2).2.2 (Finset.mem_filter.1 hp1).2.2
      have hunion : Doors = TopDoors ∪ IntDoors := by
        ext p
        simp only [Doors, TopDoors, IntDoors, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and]
        tauto
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hint_even : Even IntDoors.card := even_card_interior_doors hc
    have htop_odd : Odd TopDoors.card := by
      rw [← card_topBoundary_doors_eq hc]
      exact odd_card_panchromatic_kuhnSimplex n m (restrictTopColor hc)
        (isCubicalSperner_restrictTopColor hc)
    have hDoors_odd : Odd Doors.card := by
      rw [hsplit]
      exact htop_odd.add_even hint_even
    change Odd Pan.card
    rw [Nat.odd_iff] at hDoors_odd ⊢
    omega

/-- Existence form of Kuhn's cubical Sperner lemma. -/
private lemma exists_panchromatic_kuhnSimplex {n m : ℕ}
    (c : (Fin n → Fin (m + 2)) → Fin (n + 1)) (hc : IsCubicalSperner c) :
    ∃ σ : KuhnSimplex n m, IsPanchromatic c σ := by
  have hodd := odd_card_panchromatic_kuhnSimplex n m c hc
  have hpos : 0 < (Finset.univ.filter (fun σ : KuhnSimplex n m ↦ IsPanchromatic c σ)).card :=
    Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hodd)
  obtain ⟨σ, hσ⟩ := Finset.card_pos.1 hpos
  exact ⟨σ, (Finset.mem_filter.1 hσ).2⟩

/-- Embed the discrete grid `{0, ..., m + 1}^n` into `[0, 1]^n` by dividing by `m + 1`. -/
private def gridPt {n : ℕ} (m : ℕ) (v : Fin n → Fin (m + 2)) : Fin n → unitInterval :=
  fun i ↦ ⟨(v i : ℝ) / (m + 1 : ℝ), by
    have hpos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hle : (v i : ℝ) ≤ (m + 1 : ℝ) := by
      exact_mod_cast Nat.lt_succ_iff.1 (v i).isLt
    exact ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, (div_le_one hpos).2 hle⟩⟩

/-- Any two vertices of the same Kuhn simplex lie within `1 / (m + 1)` in the sup metric on
`Fin n → unitInterval`. -/
private lemma dist_gridPt_kuhnVertex_le {n m : ℕ} (σ : KuhnSimplex n m) (k₁ k₂ : Fin (n + 1)) :
    dist (gridPt m (kuhnVertex σ k₁)) (gridPt m (kuhnVertex σ k₂)) ≤ 1 / (m + 1 : ℝ) := by
  have hpos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  rw [dist_pi_le_iff (div_nonneg zero_le_one hpos.le)]
  intro i
  rw [Subtype.dist_eq, Real.dist_eq]
  simp only [gridPt, kuhnVertex]
  rw [← sub_div, abs_div, abs_of_pos hpos]
  apply div_le_div_of_nonneg_right _ hpos.le
  split_ifs <;> simp

end CubicalSperner

/-! ### Brouwer's fixed-point theorem -/

section Brouwer

/-- The set of coordinates `i : Fin n` where `0 < x i` and `f x i ≤ x i`. -/
private def brouwerSet {n : ℕ} (f : (Fin n → unitInterval) → (Fin n → unitInterval))
    (x : Fin n → unitInterval) : Finset (Fin n) :=
  open scoped Classical in
  Finset.univ.filter fun i : Fin n ↦ (0 : ℝ) < (x i : ℝ) ∧ (f x i : ℝ) ≤ (x i : ℝ)

/-- Coloring of `[0, 1]^n` induced by a self-map `f`: the least coordinate `i` with
`0 < x i` and `f x i ≤ x i`, or `Fin.last n` if no such coordinate exists. -/
private def brouwerColor {n : ℕ} (f : (Fin n → unitInterval) → (Fin n → unitInterval))
    (x : Fin n → unitInterval) : Fin (n + 1) :=
  if h : (brouwerSet f x).Nonempty then ((brouwerSet f x).min' h).castSucc else Fin.last n

private lemma brouwerColor_isCubicalSperner {n : ℕ}
    (f : (Fin n → unitInterval) → (Fin n → unitInterval)) (m : ℕ) :
    IsCubicalSperner (fun v : Fin n → Fin (m + 2) ↦ brouwerColor f (gridPt m v)) := by
  classical
  constructor
  · intro v i hvi heq
    have hzero : (gridPt m v i : ℝ) = 0 := by simp [gridPt, hvi]
    simp only [brouwerColor] at heq
    split_ifs at heq with hne
    · have hji : (brouwerSet f (gridPt m v)).min' hne = i := Fin.castSucc_injective _ heq
      have hmem : i ∈ brouwerSet f (gridPt m v) := hji ▸ Finset.min'_mem _ hne
      have hspec : (0 : ℝ) < (gridPt m v i : ℝ) ∧
          (f (gridPt m v) i : ℝ) ≤ (gridPt m v i : ℝ) := by
        simpa [brouwerSet] using hmem
      linarith [hspec.1]
    · exact Fin.castSucc_ne_last i heq.symm
  · intro v i hvi
    have hone : (gridPt m v i : ℝ) = 1 := by
      have hpos : (m + 1 : ℝ) ≠ 0 := by positivity
      simp [gridPt, hvi, hpos]
    have hmem : i ∈ brouwerSet f (gridPt m v) := by
      simp only [brouwerSet, Finset.mem_filter, Finset.mem_univ, true_and, hone]
      exact ⟨zero_lt_one, (f (gridPt m v) i).property.2⟩
    have hne : (brouwerSet f (gridPt m v)).Nonempty := ⟨i, hmem⟩
    simp only [brouwerColor, hne, ↓reduceDIte]
    exact Fin.castSucc_le_castSucc_iff.2 (Finset.min'_le _ i hmem)

/-- **Brouwer's Fixed-Point Theorem** on the finite `n`-cube `Fin n → unitInterval`. -/
theorem fixedPointProperty_fin_unitInterval (n : ℕ) :
    FixedPointProperty (Fin n → unitInterval) := by
  classical
  refine ⟨fun f hf ↦ ?_⟩
  have hpan : ∀ m : ℕ, ∃ σ : KuhnSimplex n m,
      IsPanchromatic (fun v ↦ brouwerColor f (gridPt m v)) σ :=
    fun m ↦ exists_panchromatic_kuhnSimplex _ (brouwerColor_isCubicalSperner f m)
  choose σ hσ using hpan
  have hcol : ∀ (m : ℕ) (col : Fin (n + 1)),
      ∃ k : Fin (n + 1), brouwerColor f (gridPt m (kuhnVertex (σ m) k)) = col :=
    fun m col ↦ hσ m col
  choose idx hidx using hcol
  let p : ℕ → Fin (n + 1) → (Fin n → unitInterval) :=
    fun m col ↦ gridPt m (kuhnVertex (σ m) (idx m col))
  obtain ⟨x, -, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_univ.tendsto_subseq (fun m ↦ mem_univ (p m (Fin.last n)))
  have hlim_all : ∀ col : Fin (n + 1), Tendsto (fun r ↦ p (φ r) col) atTop (𝓝 x) := by
    intro col
    rw [Metric.tendsto_atTop] at hφ_lim ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hφ_lim (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨max N₁ N₂, fun r hr ↦ ?_⟩
    have h1 : dist (p (φ r) (Fin.last n)) x < ε / 2 := hN₁ r (le_of_max_le_left hr)
    have h2 : dist (p (φ r) col) (p (φ r) (Fin.last n)) ≤ 1 / (φ r + 1 : ℝ) :=
      dist_gridPt_kuhnVertex_le (σ (φ r)) (idx (φ r) col) (idx (φ r) (Fin.last n))
    have hφ_ge : N₂ ≤ φ r := (le_of_max_le_right hr).trans (hφ_mono.id_le r)
    have h3 : (1 : ℝ) / (φ r + 1 : ℝ) < ε / 2 := by
      have hle : (N₂ + 1 : ℝ) ≤ (φ r + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hφ_ge 1
      exact (one_div_le_one_div_of_le (by positivity) hle).trans_lt hN₂
    exact (dist_triangle _ _ _).trans_lt (by linarith)
  refine ⟨x, funext fun i ↦ Subtype.ext (le_antisymm ?_ ?_)⟩
  · have hle_seq : ∀ r, (f (p (φ r) i.castSucc) i : ℝ) ≤ (p (φ r) i.castSucc i : ℝ) := by
      intro r
      set x0 : Fin n → unitInterval := p (φ r) i.castSucc
      have hc : brouwerColor f x0 = i.castSucc := hidx (φ r) i.castSucc
      simp only [brouwerColor] at hc
      split_ifs at hc with hne
      · have hji : (brouwerSet f x0).min' hne = i := Fin.castSucc_injective _ hc
        have hmem : i ∈ brouwerSet f x0 := hji ▸ Finset.min'_mem (brouwerSet f x0) hne
        exact (by simpa [brouwerSet] using hmem : (0 : ℝ) < (x0 i : ℝ) ∧
          (f x0 i : ℝ) ≤ (x0 i : ℝ)).2
      · exact (Fin.castSucc_ne_last i hc.symm).elim
    have hcont_i : Continuous (fun z : Fin n → unitInterval ↦ (z i : ℝ)) :=
      continuous_subtype_val.comp (continuous_apply i)
    have hf_lim : Tendsto (fun r ↦ (f (p (φ r) i.castSucc) i : ℝ)) atTop (𝓝 (f x i : ℝ)) :=
      (hcont_i.comp hf).continuousAt.tendsto.comp (hlim_all i.castSucc)
    have hx_lim : Tendsto (fun r ↦ (p (φ r) i.castSucc i : ℝ)) atTop (𝓝 (x i : ℝ)) :=
      hcont_i.continuousAt.tendsto.comp (hlim_all i.castSucc)
    exact le_of_tendsto_of_tendsto hf_lim hx_lim (Eventually.of_forall hle_seq)
  · have hge_seq : ∀ r, (p (φ r) (Fin.last n) i : ℝ) ≤ (f (p (φ r) (Fin.last n)) i : ℝ) := by
      intro r
      have hc := hidx (φ r) (Fin.last n)
      change brouwerColor f (p (φ r) (Fin.last n)) = Fin.last n at hc
      simp only [brouwerColor] at hc
      split_ifs at hc with hne
      · exact (Fin.castSucc_ne_last _ hc).elim
      · have hnot : ¬((0 : ℝ) < (p (φ r) (Fin.last n) i : ℝ) ∧
            (f (p (φ r) (Fin.last n)) i : ℝ) ≤ (p (φ r) (Fin.last n) i : ℝ)) := by
          intro hP
          exact hne ⟨i, by simpa [brouwerSet] using hP⟩
        by_cases hpos : (0 : ℝ) < (p (φ r) (Fin.last n) i : ℝ)
        · exact le_of_not_ge (fun hle ↦ hnot ⟨hpos, hle⟩)
        · have hzero : (p (φ r) (Fin.last n) i : ℝ) = 0 :=
            le_antisymm (le_of_not_gt hpos) (p (φ r) (Fin.last n) i).property.1
          rw [hzero]
          exact (f (p (φ r) (Fin.last n)) i).property.1
    have hcont_i : Continuous (fun z : Fin n → unitInterval ↦ (z i : ℝ)) :=
      continuous_subtype_val.comp (continuous_apply i)
    have hx_lim : Tendsto (fun r ↦ (p (φ r) (Fin.last n) i : ℝ)) atTop (𝓝 (x i : ℝ)) :=
      hcont_i.continuousAt.tendsto.comp (hlim_all (Fin.last n))
    have hf_lim : Tendsto (fun r ↦ (f (p (φ r) (Fin.last n)) i : ℝ)) atTop (𝓝 (f x i : ℝ)) :=
      (hcont_i.comp hf).continuousAt.tendsto.comp (hlim_all (Fin.last n))
    exact le_of_tendsto_of_tendsto hx_lim hf_lim (Eventually.of_forall hge_seq)

/-- Pad a finite cube point in `Fin n → unitInterval` with zeros to obtain a point of the
Hilbert cube `ℕ → unitInterval`. -/
private def padCube (n : ℕ) (y : Fin n → unitInterval) : ℕ → unitInterval :=
  fun k ↦ if h : k < n then y ⟨k, h⟩ else 0

private lemma continuous_padCube (n : ℕ) : Continuous (padCube n) := by
  refine continuous_pi fun k ↦ ?_
  by_cases h : k < n
  · simp only [padCube, h, ↓reduceDIte]
    exact continuous_apply (⟨k, h⟩ : Fin n)
  · simp only [padCube, h, ↓reduceDIte]
    exact continuous_const

private lemma isClosedEmbedding_padCube (n : ℕ) : Topology.IsClosedEmbedding (padCube n) := by
  refine (continuous_padCube n).isClosedEmbedding fun y₁ y₂ h ↦ funext fun i ↦ ?_
  have := congrFun h i.val
  simpa [padCube, i.isLt] using this

/-- **Schauder–Tychonoff / Brouwer Fixed-Point Theorem** for the Hilbert cube `ℕ → unitInterval`. -/
theorem fixedPointProperty_hilbertCube : FixedPointProperty (ℕ → unitInterval) := by
  refine ⟨fun f hf ↦ ?_⟩
  let proj : ∀ n : ℕ, (ℕ → unitInterval) → (Fin n → unitInterval) :=
    fun n x i ↦ x i.val
  have hproj_cont : ∀ n, Continuous (proj n) := fun n ↦
    continuous_pi fun i ↦ continuous_apply i.val
  have hfix : ∀ n : ℕ, ∃ y : Fin n → unitInterval, proj n (f (padCube n y)) = y := fun n ↦
    (fixedPointProperty_fin_unitInterval n).out _
      ((hproj_cont n).comp (hf.comp (continuous_padCube n)))
  choose y hy using hfix
  let x : ℕ → (ℕ → unitInterval) := fun n ↦ padCube n (y n)
  obtain ⟨xstar, hcl⟩ := exists_clusterPt_of_compactSpace (Filter.map x atTop)
  refine ⟨xstar, funext fun k ↦ ?_⟩
  have hclosed : IsClosed {z : ℕ → unitInterval | f z k = z k} :=
    isClosed_eq ((continuous_apply k).comp hf) (continuous_apply k)
  have hev : ∀ᶠ n in atTop, x n ∈ {z : ℕ → unitInterval | f z k = z k} := by
    refine Filter.eventually_atTop.2 ⟨k + 1, fun n hn ↦ ?_⟩
    have hkn : k < n := Nat.lt_of_succ_le hn
    have h1 := congrFun (hy n) ⟨k, hkn⟩
    simpa [x, proj, padCube, hkn] using h1
  have hmem : xstar ∈ closure {z : ℕ → unitInterval | f z k = z k} := by
    rw [mem_closure_iff_clusterPt]
    exact hcl.mono (le_principal_iff.2 hev)
  rwa [hclosed.closure_eq] at hmem

end Brouwer

/-! ### Lebesgue covering dimension of cubes and corollaries -/

section CoveringDimension

/-- **Lebesgue Covering Dimension lower bound**: the `(n + 1)`-cube `[0, 1]^{n + 1}` does not
have covering dimension `≤ n`. -/
theorem not_coveringDimLe_fin_unitInterval (n : ℕ) :
    ¬CoveringDimLe (Fin (n + 1) → unitInterval) n := by
  classical
  intro hdim
  let d := n + 1
  let U : Fin (d + 1) → Set (Fin d → unitInterval) :=
    Fin.lastCases
      {x | ∀ j : Fin d, (x j : ℝ) < 1}
      (fun i ↦ {x | (0 : ℝ) < (x i : ℝ) ∧ ∀ j : Fin d, j < i → (x j : ℝ) < 1})
  have hUo : ∀ k, IsOpen (U k) := fun k ↦ by
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp only [U, Fin.lastCases_last]
      have heq : {x : Fin d → unitInterval | ∀ j : Fin d, (x j : ℝ) < 1} =
          ⋂ j : Fin d, {x : Fin d → unitInterval | (x j : ℝ) < 1} := by
        ext x; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun j ↦
        isOpen_lt (continuous_subtype_val.comp (continuous_apply j)) continuous_const
    · simp only [U, Fin.lastCases_castSucc]
      have h1 : IsOpen {x : Fin d → unitInterval | (0 : ℝ) < (x i : ℝ)} :=
        isOpen_lt continuous_const (continuous_subtype_val.comp (continuous_apply i))
      have h2 : IsOpen {x : Fin d → unitInterval | ∀ j : Fin d, j < i → (x j : ℝ) < 1} := by
        have heq : {x : Fin d → unitInterval | ∀ j : Fin d, j < i → (x j : ℝ) < 1} =
            ⋂ j : {j : Fin d // j < i}, {x : Fin d → unitInterval | (x j.val : ℝ) < 1} := by
          ext x; simp
        rw [heq]
        exact isOpen_iInter_of_finite fun j ↦
          isOpen_lt (continuous_subtype_val.comp (continuous_apply j.val)) continuous_const
      exact h1.inter h2
  have hUcov : (⋃ k, U k) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    let ones : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ (x j : ℝ) = 1
    by_cases hne : ones.Nonempty
    · let i := ones.min' hne
      refine ⟨i.castSucc, ?_⟩
      simp only [U, Fin.lastCases_castSucc, mem_ofPred_eq]
      have hi1 : (x i : ℝ) = 1 := (Finset.mem_filter.1 (Finset.min'_mem ones hne)).2
      refine ⟨by linarith, fun j hji ↦ ?_⟩
      have hne1 : (x j : ℝ) ≠ 1 := by
        intro hj1
        have hle : i ≤ j := Finset.min'_le ones j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj1⟩)
        exact not_lt_of_ge hle hji
      exact lt_of_le_of_ne (x j).property.2 hne1
    · refine ⟨Fin.last d, ?_⟩
      simp only [U, Fin.lastCases_last, mem_ofPred_eq]
      intro j
      have hne1 : (x j : ℝ) ≠ 1 := fun hj1 ↦
        hne ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj1⟩⟩
      exact lt_of_le_of_ne (x j).property.2 hne1
  obtain ⟨V, hVo, hVU, hVcov, hord⟩ := hdim (d + 1) U hUo hUcov
  obtain ⟨δ, hδpos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hVo
    (fun x _ ↦ hVcov ▸ mem_univ x)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδpos
  have hcol : ∀ v : Fin d → Fin (m + 2),
      ∃ k : Fin (d + 1), Metric.ball (gridPt m v) δ ⊆ V k :=
    fun v ↦ hleb (gridPt m v) (mem_univ _)
  choose c hc using hcol
  have hsperner : IsCubicalSperner c := by
    constructor
    · intro v i hvi heq
      have hmem : gridPt m v ∈ U (c v) := hVU (c v) (hc v (Metric.mem_ball_self hδpos))
      rw [heq] at hmem
      simp only [U, Fin.lastCases_castSucc, mem_ofPred_eq, gridPt, hvi, Fin.val_zero,
        Nat.cast_zero, zero_div, lt_self_iff_false, false_and] at hmem
    · intro v i hvi
      have hmem : gridPt m v ∈ U (c v) := hVU (c v) (hc v (Metric.mem_ball_self hδpos))
      have hone : (gridPt m v i : ℝ) = 1 := by
        have hpos : (m + 1 : ℝ) ≠ 0 := by positivity
        simp [gridPt, hvi, hpos]
      by_contra hgt
      have hlt : i.castSucc < c v := not_le.1 hgt
      refine Fin.lastCases ?_ (fun j ↦ ?_) (c v) hmem hlt
      · intro hmem' _
        simp only [U, Fin.lastCases_last, mem_ofPred_eq] at hmem'
        linarith [hmem' i]
      · intro hmem' hlt'
        simp only [U, Fin.lastCases_castSucc, mem_ofPred_eq] at hmem'
        have hij : i < j := Fin.castSucc_lt_castSucc_iff.1 hlt'
        linarith [hmem'.2 i hij]
  obtain ⟨σ, hσ⟩ := exists_panchromatic_kuhnSimplex c hsperner
  let x₀ : Fin d → unitInterval := gridPt m (kuhnVertex σ 0)
  have hall : ∀ col : Fin (d + 1), x₀ ∈ V col := by
    intro col
    obtain ⟨k, hk⟩ := hσ col
    have hdist : dist x₀ (gridPt m (kuhnVertex σ k)) < δ :=
      (dist_gridPt_kuhnVertex_le σ 0 k).trans_lt hm
    exact hk ▸ hc (kuhnVertex σ k) hdist
  have hset : {col : Fin (d + 1) | x₀ ∈ V col} = univ :=
    eq_univ_of_forall hall
  have hcard : {col : Fin (d + 1) | x₀ ∈ V col}.ncard = d + 1 := by
    rw [hset, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hle := hord x₀
  rw [hcard] at hle
  omega

/-- Homeomorphism between `Fin 2 → unitInterval` and `unitInterval × unitInterval`. -/
private def finTwoUnitIntervalHomeomorph :
    (Fin 2 → unitInterval) ≃ₜ (unitInterval × unitInterval) :=
  { toFun := fun f ↦ (f 0, f 1)
    invFun := fun p i ↦ Fin.cases p.1 (fun _ ↦ p.2) i
    left_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
    right_inv := fun ⟨_, _⟩ ↦ rfl
    continuous_toFun := (continuous_apply 0).prodMk (continuous_apply 1)
    continuous_invFun := continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd }

/-- The unit square `unitInterval × unitInterval` does not have covering dimension `≤ 1`. -/
theorem not_dimAtMostOneSpace_unitInterval_sq :
    ¬DimAtMostOneSpace (unitInterval × unitInterval) := by
  intro h
  have h2 : DimAtMostOneSpace (Fin 2 → unitInterval) :=
    (TopologyByExample.Homeomorph.dimAtMostOneSpace_iff finTwoUnitIntervalHomeomorph).2 h
  exact not_coveringDimLe_fin_unitInterval 1 h2.out

/-- The Euclidean plane `ℝ × ℝ` does not have covering dimension `≤ 1`. -/
theorem not_dimAtMostOneSpace_plane : ¬DimAtMostOneSpace (ℝ × ℝ) := by
  intro h
  let f : unitInterval × unitInterval → ℝ × ℝ := fun p ↦ (p.1, p.2)
  have hf : Topology.IsClosedEmbedding f :=
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).isClosedEmbedding fun p q hpq ↦
      Prod.ext (Subtype.ext (congrArg Prod.fst hpq)) (Subtype.ext (congrArg Prod.snd hpq))
  exact not_dimAtMostOneSpace_unitInterval_sq (dimAtMostOneSpace_of_isClosedEmbedding hf)

/-- The torus `Circle × Circle` does not have covering dimension `≤ 1`. -/
theorem not_dimAtMostOneSpace_torus : ¬DimAtMostOneSpace (Circle × Circle) := by
  intro h
  let g : unitInterval → Circle := fun t ↦ Circle.exp (t : ℝ)
  have hg_cont : Continuous g := Circle.exp.continuous.comp continuous_subtype_val
  have hg_inj : Function.Injective g := by
    intro a b hab
    have hval : Complex.exp ((a : ℝ) * Complex.I) = Complex.exp ((b : ℝ) * Complex.I) :=
      congrArg Subtype.val hab
    rw [Complex.exp_eq_exp_iff_exists_int] at hval
    obtain ⟨k, hk⟩ := hval
    have hre : (a : ℝ) = (b : ℝ) + (k : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hk
      simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.intCast_re, Complex.intCast_im, mul_one, mul_zero, add_zero, zero_mul,
        sub_zero] at him
      linarith
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have ha0 : (0 : ℝ) ≤ a := a.property.1
    have ha1 : (a : ℝ) ≤ 1 := a.property.2
    have hb0 : (0 : ℝ) ≤ b := b.property.1
    have hb1 : (b : ℝ) ≤ 1 := b.property.2
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith
      · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
        nlinarith
    subst hk0
    exact Subtype.ext (by simpa using hre)
  let f : unitInterval × unitInterval → Circle × Circle := Prod.map g g
  have hf : Topology.IsClosedEmbedding f :=
    (hg_cont.prodMap hg_cont).isClosedEmbedding (hg_inj.prodMap hg_inj)
  exact not_dimAtMostOneSpace_unitInterval_sq (dimAtMostOneSpace_of_isClosedEmbedding hf)

/-- The closed half-plane `ℝ × Set.Ico (0 : ℝ) 1` does not have covering dimension `≤ 1`. -/
theorem not_dimAtMostOneSpace_closedHalfPlane :
    ¬DimAtMostOneSpace (ℝ × Set.Ico (0 : ℝ) 1) := by
  intro h
  let g : unitInterval → Set.Ico (0 : ℝ) 1 := fun b ↦
    ⟨(b : ℝ) / 2, ⟨by linarith [b.property.1], by linarith [b.property.2]⟩⟩
  let f : unitInterval × unitInterval → ℝ × Set.Ico (0 : ℝ) 1 := fun p ↦ (p.1, g p.2)
  have hf_cont : Continuous f :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (((continuous_subtype_val.comp continuous_snd).div_const 2).subtype_mk _)
  have hf_inj : Function.Injective f := by
    intro p q hpq
    have h1 : (p.1 : ℝ) = (q.1 : ℝ) := congrArg Prod.fst hpq
    have h2 : (p.2 : ℝ) / 2 = (q.2 : ℝ) / 2 := congrArg (fun z ↦ (z.2 : ℝ)) hpq
    exact Prod.ext (Subtype.ext h1) (Subtype.ext (by linarith))
  have hf : Topology.IsClosedEmbedding f := hf_cont.isClosedEmbedding hf_inj
  exact not_dimAtMostOneSpace_unitInterval_sq (dimAtMostOneSpace_of_isClosedEmbedding hf)

/-- The unit `2`-sphere does not have covering dimension `≤ 1`. -/
theorem not_dimAtMostOneSpace_sphere :
    ¬DimAtMostOneSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  intro h
  let zcoord : unitInterval × unitInterval → ℝ :=
    fun p ↦ Real.sqrt (1 - ((p.1 : ℝ) / 2) ^ 2 - ((p.2 : ℝ) / 2) ^ 2)
  let raw : unitInterval × unitInterval → EuclideanSpace ℝ (Fin 3) :=
    fun p ↦ WithLp.toLp 2 ![(p.1 : ℝ) / 2, (p.2 : ℝ) / 2, zcoord p]
  have hnorm : ∀ p : unitInterval × unitInterval,
      raw p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    intro p
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    have hnn : 0 ≤ 1 - ((p.1 : ℝ) / 2) ^ 2 - ((p.2 : ℝ) / 2) ^ 2 := by
      have ha1 : (p.1 : ℝ) ≤ 1 := p.1.property.2
      have ha0 : 0 ≤ (p.1 : ℝ) := p.1.property.1
      have hb1 : (p.2 : ℝ) ≤ 1 := p.2.property.2
      have hb0 : 0 ≤ (p.2 : ℝ) := p.2.property.1
      nlinarith
    have hsq : zcoord p ^ 2 = 1 - ((p.1 : ℝ) / 2) ^ 2 - ((p.2 : ℝ) / 2) ^ 2 :=
      Real.sq_sqrt hnn
    have hsum : ∑ i : Fin 3, ‖raw p i‖ ^ 2 = 1 := by
      simp only [Fin.sum_univ_three, raw, Real.norm_eq_abs, sq_abs]
      change ((p.1 : ℝ) / 2) ^ 2 + ((p.2 : ℝ) / 2) ^ 2 + zcoord p ^ 2 = 1
      linarith
    rw [hsum, Real.sqrt_one]
  let f : unitInterval × unitInterval → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun p ↦ ⟨raw p, hnorm p⟩
  have hraw_cont : Continuous raw := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (continuous_subtype_val.comp continuous_fst).div_const 2
    · exact (continuous_subtype_val.comp continuous_snd).div_const 2
    · exact Real.continuous_sqrt.comp
        ((continuous_const.sub
          (((continuous_subtype_val.comp continuous_fst).div_const 2).pow 2)).sub
          (((continuous_subtype_val.comp continuous_snd).div_const 2).pow 2))
  have hf_inj : Function.Injective f := by
    intro p q hpq
    have hraw_eq : raw p = raw q := congrArg Subtype.val hpq
    have h0 : (p.1 : ℝ) / 2 = (q.1 : ℝ) / 2 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hraw_eq
    have h1 : (p.2 : ℝ) / 2 = (q.2 : ℝ) / 2 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hraw_eq
    exact Prod.ext (Subtype.ext (by linarith)) (Subtype.ext (by linarith))
  have hf : Topology.IsClosedEmbedding f := (hraw_cont.subtype_mk hnorm).isClosedEmbedding hf_inj
  exact not_dimAtMostOneSpace_unitInterval_sq (dimAtMostOneSpace_of_isClosedEmbedding hf)

/-- The Hilbert cube `ℕ → unitInterval` does not have covering dimension `≤ 1`. -/
theorem not_dimAtMostOneSpace_hilbertCube : ¬DimAtMostOneSpace (ℕ → unitInterval) := by
  intro h
  have h2 : DimAtMostOneSpace (Fin 2 → unitInterval) :=
    dimAtMostOneSpace_of_isClosedEmbedding (isClosedEmbedding_padCube 2)
  exact not_coveringDimLe_fin_unitInterval 1 h2.out

/-- The Hilbert cube `ℕ → unitInterval` is not finite-dimensional. -/
theorem not_finiteDimensionalSpace_hilbertCube : ¬FiniteDimensionalSpace (ℕ → unitInterval) := by
  rintro ⟨n, hn⟩
  exact not_coveringDimLe_fin_unitInterval n
    (coveringDimLe_of_isClosedEmbedding (isClosedEmbedding_padCube (n + 1)) hn)

/-- The closed embedding of the Hilbert cube `ℕ → unitInterval` into `ℕ → ℝ`. -/
private lemma isClosedEmbedding_hilbertCube_to_realPower :
    Topology.IsClosedEmbedding (fun x : ℕ → unitInterval ↦ fun k : ℕ ↦ (x k : ℝ)) := by
  have hcont : Continuous (fun x : ℕ → unitInterval ↦ fun k : ℕ ↦ (x k : ℝ)) :=
    continuous_pi fun k ↦ continuous_subtype_val.comp (continuous_apply k)
  exact hcont.isClosedEmbedding fun x y h ↦ funext fun k ↦ Subtype.ext (congrFun h k)

/-- The countable real power `ℕ → ℝ` does not have covering dimension `≤ 1`. -/
theorem not_dimAtMostOneSpace_realPower : ¬DimAtMostOneSpace (ℕ → ℝ) := fun _ ↦
  not_dimAtMostOneSpace_hilbertCube
    (dimAtMostOneSpace_of_isClosedEmbedding isClosedEmbedding_hilbertCube_to_realPower)

/-- The countable real power `ℕ → ℝ` is not finite-dimensional. -/
theorem not_finiteDimensionalSpace_realPower : ¬FiniteDimensionalSpace (ℕ → ℝ) := fun _ ↦
  not_finiteDimensionalSpace_hilbertCube
    (finiteDimensionalSpace_of_isClosedEmbedding isClosedEmbedding_hilbertCube_to_realPower)

end CoveringDimension

/-! ### Alexandroff's essentiality theorem and strong infinite-dimensionality -/

section AlexandroffEssentiality

/-- **Alexandroff's Essentiality Theorem**: if `L i` is a partition between the opposite faces
`{x | x i = 0}` and `{x | x i = 1}` of `[0, 1]^n` for each `i : Fin n`, then the intersection
`⋂ i, L i` is nonempty. -/
theorem cube_partition_nonempty_iInter (n : ℕ) (L : Fin n → Set (Fin n → unitInterval))
    (hL : ∀ i, IsPartitionBetween (L i) {x | x i = 0} {x | x i = 1}) :
    (⋂ i, L i).Nonempty := by
  have hpart : ∀ i : Fin n, ∃ UV : Set (Fin n → unitInterval) × Set (Fin n → unitInterval),
      IsOpen UV.1 ∧ IsOpen UV.2 ∧ Disjoint UV.1 UV.2 ∧
        {x | x i = 0} ⊆ UV.1 ∧ {x | x i = 1} ⊆ UV.2 ∧ UV.1 ∪ UV.2 = (L i)ᶜ := by
    intro i
    obtain ⟨_, U, V, hUo, hVo, hUV, hA, hB, hUVL⟩ := hL i
    exact ⟨(U, V), hUo, hVo, hUV, hA, hB, hUVL⟩
  choose UV hUo hVo hUV hA hB hUVL using hpart
  let U : Fin n → Set (Fin n → unitInterval) := fun i ↦ (UV i).1
  let V : Fin n → Set (Fin n → unitInterval) := fun i ↦ (UV i).2
  let g : Fin n → (Fin n → unitInterval) → ℝ :=
    fun i x ↦ Metric.infDist x (U i)ᶜ - Metric.infDist x (V i)ᶜ
  have hg_cont : ∀ i, Continuous (g i) := fun i ↦
    (Metric.continuous_infDist_pt (U i)ᶜ).sub (Metric.continuous_infDist_pt (V i)ᶜ)
  let f : (Fin n → unitInterval) → (Fin n → unitInterval) :=
    fun x i ↦ Set.projIcc (0 : ℝ) 1 zero_le_one ((x i : ℝ) + g i x)
  have hf_cont : Continuous f :=
    continuous_pi fun i ↦ continuous_projIcc.comp
      ((continuous_subtype_val.comp (continuous_apply i)).add (hg_cont i))
  obtain ⟨x, hx⟩ := (fixedPointProperty_fin_unitInterval n).out f hf_cont
  refine ⟨x, mem_iInter.2 fun i ↦ ?_⟩
  have hUc_ne : (U i)ᶜ.Nonempty := by
    refine ⟨fun _ ↦ 1, ?_⟩
    have h1V : (fun _ : Fin n ↦ (1 : unitInterval)) ∈ V i := hB i rfl
    exact Set.disjoint_right.1 (hUV i) h1V
  have hVc_ne : (V i)ᶜ.Nonempty := by
    refine ⟨fun _ ↦ 0, ?_⟩
    have h0U : (fun _ : Fin n ↦ (0 : unitInterval)) ∈ U i := hA i rfl
    exact Set.disjoint_left.1 (hUV i) h0U
  have hnotU : x ∉ U i := by
    intro hxU
    have hxVc : x ∈ (V i)ᶜ := Set.disjoint_left.1 (hUV i) hxU
    have hdV : Metric.infDist x (V i)ᶜ = 0 := Metric.infDist_zero_of_mem hxVc
    have hdU : 0 < Metric.infDist x (U i)ᶜ :=
      ((hUo i).isClosed_compl.notMem_iff_infDist_pos hUc_ne).1 (by simpa using hxU)
    have hg_pos : 0 < g i x := by simp only [g, hdV, sub_zero]; exact hdU
    have hx_lt1 : (x i : ℝ) < 1 := by
      refine lt_of_le_of_ne (x i).property.2 fun heq ↦ ?_
      have hxV : x ∈ V i := hB i (Subtype.ext heq)
      exact hxVc hxV
    have hfx : (f x i : ℝ) = (x i : ℝ) := congrArg (fun z : Fin n → unitInterval ↦ (z i : ℝ)) hx
    have hgt : (x i : ℝ) < (f x i : ℝ) := by
      simp only [f, Set.coe_projIcc]
      exact lt_max_of_lt_right (lt_min hx_lt1 (by linarith))
    linarith
  have hnotV : x ∉ V i := by
    intro hxV
    have hxUc : x ∈ (U i)ᶜ := Set.disjoint_right.1 (hUV i) hxV
    have hdU : Metric.infDist x (U i)ᶜ = 0 := Metric.infDist_zero_of_mem hxUc
    have hdV : 0 < Metric.infDist x (V i)ᶜ :=
      ((hVo i).isClosed_compl.notMem_iff_infDist_pos hVc_ne).1 (by simpa using hxV)
    have hg_neg : g i x < 0 := by simp only [g, hdU, zero_sub]; linarith
    have hx_pos : (0 : ℝ) < (x i : ℝ) := by
      refine lt_of_le_of_ne (x i).property.1 fun heq ↦ ?_
      have hxU : x ∈ U i := hA i (Subtype.ext heq.symm)
      exact hxUc hxU
    have hfx : (f x i : ℝ) = (x i : ℝ) := congrArg (fun z : Fin n → unitInterval ↦ (z i : ℝ)) hx
    have hlt : (f x i : ℝ) < (x i : ℝ) := by
      simp only [f, Set.coe_projIcc]
      exact max_lt hx_pos (min_lt_of_right_lt (by linarith))
    linarith
  have hnotUV : x ∉ U i ∪ V i := fun h ↦ h.elim hnotU hnotV
  rw [hUVL i] at hnotUV
  exact not_not.1 hnotUV

/-- The Hilbert cube `ℕ → unitInterval` is strongly infinite-dimensional (not Alexandroff
weakly infinite-dimensional). -/
theorem not_weaklyInfiniteDimensionalSpace_hilbertCube :
    ¬WeaklyInfiniteDimensionalSpace (ℕ → unitInterval) := by
  intro h
  let A : ℕ → Set (ℕ → unitInterval) := fun n ↦ {x | x n = 0}
  let B : ℕ → Set (ℕ → unitInterval) := fun n ↦ {x | x n = 1}
  have hAB : ∀ n, IsClosed (A n) ∧ IsClosed (B n) ∧ Disjoint (A n) (B n) := fun n ↦ by
    refine ⟨isClosed_eq (continuous_apply n) continuous_const,
      isClosed_eq (continuous_apply n) continuous_const, ?_⟩
    rw [Set.disjoint_left]
    intro x hxA hxB
    have h01 : (0 : unitInterval) = 1 := hxA.symm.trans hxB
    have := congrArg Subtype.val h01
    norm_num at this
  obtain ⟨L, hLpart, hLempty⟩ := WeaklyInfiniteDimensionalSpace.out A B hAB
  have hfin : ∀ s : Finset ℕ, (⋂ n ∈ s, L n).Nonempty := by
    intro s
    let N : ℕ := s.sup id + 1
    have hpartN : ∀ i : Fin N,
        IsPartitionBetween (padCube N ⁻¹' L i.val) {y | y i = 0} {y | y i = 1} := by
      intro i
      obtain ⟨hLc, U, V, hUo, hVo, hUV, hAU, hBV, hUVL⟩ := hLpart i.val
      refine ⟨hLc.preimage (continuous_padCube N), padCube N ⁻¹' U, padCube N ⁻¹' V,
        hUo.preimage (continuous_padCube N), hVo.preimage (continuous_padCube N),
        hUV.preimage (padCube N), ?_, ?_, ?_⟩
      · intro y hy
        exact hAU (by simpa [A, padCube, i.isLt] using hy)
      · intro y hy
        exact hBV (by simpa [B, padCube, i.isLt] using hy)
      · rw [← preimage_union, hUVL, preimage_compl]
    obtain ⟨y, hy⟩ := cube_partition_nonempty_iInter N (fun i ↦ padCube N ⁻¹' L i.val) hpartN
    refine ⟨padCube N y, mem_iInter₂.2 fun n hn ↦ ?_⟩
    have hnN : n < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
    exact mem_iInter.1 hy ⟨n, hnN⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subfamily_closed L (fun n ↦ (hLpart n).1)
    (by rw [hLempty]; exact disjoint_empty _)
  obtain ⟨x, hx⟩ := hfin s
  exact Set.disjoint_left.1 hs (mem_univ x) hx

/-- The countable real power `ℕ → ℝ` is strongly infinite-dimensional (not Alexandroff
weakly infinite-dimensional). -/
theorem not_weaklyInfiniteDimensionalSpace_realPower :
    ¬WeaklyInfiniteDimensionalSpace (ℕ → ℝ) := fun _ ↦
  not_weaklyInfiniteDimensionalSpace_hilbertCube
    (weaklyInfiniteDimensionalSpace_of_isClosedEmbedding
      isClosedEmbedding_hilbertCube_to_realPower)

end AlexandroffEssentiality

end TopologyByExample.PolishSpaces
