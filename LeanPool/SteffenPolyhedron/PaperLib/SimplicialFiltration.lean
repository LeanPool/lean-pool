/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Copied from PaperLib, https://github.com/google-deepmind/formal-papers, tag v4.36.0,
commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
  `PaperLib/AlgebraicTopology/PersistentHomology/SimplicialFiltration.lean`.
Modified for Lean Pool: module paths. -/
module

public import LeanPool.SteffenPolyhedron.PaperLib.Interleaving
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.AlgebraicTopology.SimplicialComplex.Basic

import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Simplicial Precomplexes, Cover Nerves, Unoriented $\mathbb{Z}_2$-Homology, and Weight Filtrations

This module develops single-vertex and cover-nerve abstract simplicial precomplexes on
`PreAbstractSimplicialComplex`, the unoriented simplicial chain complex and homology functors over
`ZMod 2` via finitely supported chains `Finsupp`, and face-monotone weight filtrations with their
persistent simplicial homology diagrams over arbitrary preordered parameter sets.

## Main declarations

- `PreAbstractSimplicialComplex.ofVertex`: single-vertex abstract simplicial precomplex `{ {v} }`.
- `PreAbstractSimplicialComplex.Simplex`, `PreAbstractSimplicialComplex.Simplex.mapOfLE`,
  `PreAbstractSimplicialComplex.Simplex.eraseVertex`: bundled `k`-simplices of an abstract
  simplicial precomplex, functorial inclusion along `L ≤ K`, and codimension-one vertex deletion.
- `PreAbstractSimplicialComplex.nerve`, `PreAbstractSimplicialComplex.finsetNerve`: cover nerve
  precomplexes on an index set `ι` over an active subset `s : Set ι` or finite index set
  `I : Finset ι`.
- `PreAbstractSimplicialComplex.ZModTwoChain`, `PreAbstractSimplicialComplex.zmodTwoBoundaryCell`,
  `PreAbstractSimplicialComplex.zmodTwoBoundary`, `PreAbstractSimplicialComplex.zmodTwoChainMap`:
  finitely supported unoriented `k`-chains over `ZMod 2`, cell boundaries, linear boundary maps,
  and chain maps induced by subcomplex inclusions.
- `PreAbstractSimplicialComplex.zmodTwoChainComplex`,
  `PreAbstractSimplicialComplex.zmodTwoChainComplexFunctor`,
  `PreAbstractSimplicialComplex.zmodTwoHomologyFunctor`: chain complex in
  `ChainComplex (ModuleCat.{u} (ZMod 2)) ℕ` and covariant chain-complex and homology functors out of
  `PreAbstractSimplicialComplex V`.
- `PreAbstractSimplicialComplex.zmodTwoBoundary_comp_zmodTwoBoundary`,
  `PreAbstractSimplicialComplex.subsingleton_zmodTwoHomology_bot`,
  `PreAbstractSimplicialComplex.finrank_zmodTwoHomology_ofVertex_zero`,
  `PreAbstractSimplicialComplex.nontrivial_zmodTwoHomology_ofVertex_zero`,
  `PreAbstractSimplicialComplex.finiteDimensional_zmodTwoHomology_of_finite`: boundary nilpotency,
  dimension and nontriviality on `⊥` and `ofVertex v`, and finite-dimensionality for finite-face
  precomplexes.
- `PreAbstractSimplicialComplex.IsFaceMonotone`, `PreAbstractSimplicialComplex.weightSublevel`,
  `PreAbstractSimplicialComplex.weightSublevelFunctor`,
  `PreAbstractSimplicialComplex.persistentHomologyDiagram`,
  `PreAbstractSimplicialComplex.vertexThresholdDiagram`: face-monotone simplex weights into any
  preorder `P`, sublevel precomplexes, filtration functors, persistent simplicial homology diagrams,
  and single-vertex threshold diagrams.
-/

@[expose] public section

open CategoryTheory PaperLib.CategoryTheory

universe u

namespace PreAbstractSimplicialComplex

/-! ### Simplices, single-vertex precomplexes, and cover nerves -/

section SimplicesAndNerve

variable {V : Type u}

/-- The single-vertex abstract simplicial precomplex `{v}_pre` on `V`, whose only face is the
singleton `{v}`. -/
def ofVertex (v : V) : PreAbstractSimplicialComplex V where
  faces := {({v} : Finset V)}
  isRelLowerSet_faces := fun {_} hσ ↦ by
    rw [Set.mem_singleton_iff] at hσ
    subst hσ
    refine ⟨Finset.singleton_nonempty v, fun τ hτσ hτ ↦ ?_⟩
    rcases Finset.subset_singleton_iff.mp hτσ with rfl | rfl
    · exact (Finset.not_nonempty_empty hτ).elim
    · exact Set.mem_singleton ({v} : Finset V)

/-- Definitional unfolding of `PreAbstractSimplicialComplex.ofVertex`. -/
lemma ofVertex_def (v : V) :
    ofVertex v =
      { faces := {({v} : Finset V)}
        isRelLowerSet_faces := (ofVertex v).isRelLowerSet_faces } := rfl

/-- Face set of `PreAbstractSimplicialComplex.ofVertex`. -/
@[simp, grind =] lemma ofVertex_faces (v : V) : (ofVertex v).faces = {({v} : Finset V)} := rfl

/-- Membership in `PreAbstractSimplicialComplex.ofVertex`: `σ ∈ ofVertex v ↔ σ = {v}`. -/
@[simp, grind =]
lemma mem_ofVertex_iff {v : V} {σ : Finset V} : σ ∈ ofVertex v ↔ σ = {v} := Set.mem_singleton_iff

/-- The single-vertex precomplex `ofVertex v` has finitely many faces. -/
theorem finite_faces_ofVertex (v : V) : (ofVertex v).faces.Finite :=
  Set.finite_singleton ({v} : Finset V)

/-- Bundled `k`-simplices of an abstract simplicial precomplex `K`, i.e., faces `σ ∈ K` of
cardinality `k + 1`. -/
abbrev Simplex (K : PreAbstractSimplicialComplex V) (k : ℕ) : Type u :=
  {σ : Finset V // σ ∈ K ∧ σ.card = k + 1}

/-- Every `k`-simplex `σ : K.Simplex k` is a face of `K`. -/
lemma Simplex.mem {K : PreAbstractSimplicialComplex V} {k : ℕ} (σ : K.Simplex k) :
    σ.1 ∈ K := σ.2.1

/-- Every `k`-simplex `σ : K.Simplex k` has vertex cardinality `k + 1`. -/
lemma Simplex.card_eq {K : PreAbstractSimplicialComplex V} {k : ℕ} (σ : K.Simplex k) :
    σ.1.card = k + 1 := σ.2.2

/-- Functorial inclusion `L.Simplex k → K.Simplex k` induced by a subcomplex inclusion `L ≤ K`. -/
def Simplex.mapOfLE {L K : PreAbstractSimplicialComplex V} (h : L ≤ K) {k : ℕ}
    (σ : L.Simplex k) : K.Simplex k :=
  ⟨σ.1, h σ.2.1, σ.2.2⟩

/-- Definitional unfolding of `PreAbstractSimplicialComplex.Simplex.mapOfLE`. -/
lemma Simplex.mapOfLE_def {L K : PreAbstractSimplicialComplex V} (h : L ≤ K) {k : ℕ}
    (σ : L.Simplex k) :
    Simplex.mapOfLE h σ = ⟨σ.1, h σ.2.1, σ.2.2⟩ := rfl

/-- Underlying finite vertex set of `Simplex.mapOfLE h σ`. -/
@[simp, grind =]
lemma Simplex.coe_mapOfLE {L K : PreAbstractSimplicialComplex V} (h : L ≤ K) {k : ℕ}
    (σ : L.Simplex k) :
    (Simplex.mapOfLE h σ).1 = σ.1 := rfl

/-- For any subcomplex inclusion `h : L ≤ K`, the induced map `Simplex.mapOfLE h` on `k`-simplices
is injective. -/
theorem Simplex.mapOfLE_injective {L K : PreAbstractSimplicialComplex V} (h : L ≤ K) {k : ℕ} :
    Function.Injective (Simplex.mapOfLE h (k := k)) := by
  intro σ τ hστ
  exact Subtype.ext (congrArg (fun x : K.Simplex k ↦ x.1) hστ)

/-- `Simplex.mapOfLE` on the reflexive inclusion `le_rfl` is the identity map. -/
@[simp, grind =]
lemma Simplex.mapOfLE_refl (K : PreAbstractSimplicialComplex V) {k : ℕ} (σ : K.Simplex k) :
    Simplex.mapOfLE (le_refl K) σ = σ := Subtype.ext rfl

/-- `Simplex.mapOfLE` commutes with composition of subcomplex inclusions `L₁ ≤ L₂ ≤ L₃`. -/
@[simp, grind =] lemma Simplex.mapOfLE_trans {L₁ L₂ L₃ : PreAbstractSimplicialComplex V}
    (h₁₂ : L₁ ≤ L₂) (h₂₃ : L₂ ≤ L₃) {k : ℕ} (σ : L₁.Simplex k) :
    Simplex.mapOfLE h₂₃ (Simplex.mapOfLE h₁₂ σ) = Simplex.mapOfLE (h₁₂.trans h₂₃) σ :=
  Subtype.ext rfl

/-- Deleting a vertex `v ∈ σ.1` from a `(k + 1)`-simplex `σ : K.Simplex (k + 1)` yields a
codimension-one face in `K.Simplex k`. -/
def Simplex.eraseVertex [DecidableEq V] {K : PreAbstractSimplicialComplex V} {k : ℕ}
    (σ : K.Simplex (k + 1)) {v : V} (hv : v ∈ σ.1) : K.Simplex k :=
  ⟨σ.1.erase v, by
    have hcard : (σ.1.erase v).card = k + 1 := by
      rw [Finset.card_erase_of_mem hv, σ.2.2, Nat.add_sub_cancel]
    refine ⟨(K.isRelLowerSet_faces σ.2.1).2 (Finset.erase_subset v σ.1) ?_, hcard⟩
    exact Finset.card_pos.mp (by omega)⟩

/-- Definitional unfolding of `PreAbstractSimplicialComplex.Simplex.eraseVertex`. -/
lemma Simplex.eraseVertex_def [DecidableEq V] {K : PreAbstractSimplicialComplex V} {k : ℕ}
    (σ : K.Simplex (k + 1)) {v : V} (hv : v ∈ σ.1) :
    Simplex.eraseVertex σ hv = ⟨σ.1.erase v, (Simplex.eraseVertex σ hv).2⟩ := rfl

/-- Underlying finite vertex set of `Simplex.eraseVertex σ hv`. -/
@[simp, grind =]
lemma Simplex.coe_eraseVertex [DecidableEq V] {K : PreAbstractSimplicialComplex V} {k : ℕ}
    (σ : K.Simplex (k + 1)) {v : V} (hv : v ∈ σ.1) :
    (Simplex.eraseVertex σ hv).1 = σ.1.erase v := rfl

/-- If an abstract simplicial precomplex `K` has finitely many faces, then its type of
`k`-simplices `K.Simplex k` is finite in every degree `k`. -/
theorem finite_simplex_of_finite {K : PreAbstractSimplicialComplex V} (hK : K.faces.Finite)
    (k : ℕ) : Finite (K.Simplex k) := by
  have : Finite K.faces := hK.to_subtype
  refine Finite.of_injective (fun σ : K.Simplex k ↦ (⟨σ.1, σ.2.1⟩ : K.faces)) fun σ τ h ↦ ?_
  exact Subtype.ext (congrArg (fun x : K.faces ↦ x.1) h)

/-- Cover nerve precomplex `Nrv(s, U)` of an indexed family `U : ι → Set α` over an active index
subset `s : Set ι`, whose faces are the nonempty finite subsets `σ` of `s` with nonempty common
intersection `⋂ i ∈ σ, U i`. -/
def nerve {ι α : Type*} (s : Set ι) (U : ι → Set α) : PreAbstractSimplicialComplex ι where
  faces := {σ : Finset ι | σ.Nonempty ∧ (↑σ : Set ι) ⊆ s ∧ (⋂ i ∈ σ, U i).Nonempty}
  isRelLowerSet_faces := fun {_} ⟨hσne, hσs, x, hx⟩ ↦
    ⟨hσne, fun _ hτσ hτne ↦
      ⟨hτne, (Finset.coe_subset.mpr hτσ).trans hσs, x,
        Set.mem_iInter₂.mpr fun i hi ↦ Set.mem_iInter₂.mp hx i (hτσ hi)⟩⟩

/-- Definitional unfolding of `PreAbstractSimplicialComplex.nerve`. -/
lemma nerve_def {ι α : Type*} (s : Set ι) (U : ι → Set α) :
    nerve s U =
      { faces := {σ : Finset ι | σ.Nonempty ∧ (↑σ : Set ι) ⊆ s ∧ (⋂ i ∈ σ, U i).Nonempty}
        isRelLowerSet_faces := (nerve s U).isRelLowerSet_faces } := rfl

/-- Face membership characterization for `PreAbstractSimplicialComplex.nerve`. -/
@[simp, grind =] lemma mem_nerve_iff {ι α : Type*} {s : Set ι} {U : ι → Set α} {σ : Finset ι} :
    σ ∈ nerve s U ↔ σ.Nonempty ∧ (↑σ : Set ι) ⊆ s ∧ (⋂ i ∈ σ, U i).Nonempty := Iff.rfl

/-- Monotonicity of `PreAbstractSimplicialComplex.nerve` in the active index set `s ⊆ t`. -/
theorem nerve_mono_index {ι α : Type*} {s t : Set ι} (hst : s ⊆ t) (U : ι → Set α) :
    nerve s U ≤ nerve t U :=
  fun _ ⟨hne, hsub, hinter⟩ ↦ ⟨hne, hsub.trans hst, hinter⟩

/-- Monotonicity of `PreAbstractSimplicialComplex.nerve` under cover refinement `U i ⊆ W i` for
`i ∈ s`. -/
theorem nerve_mono_cover {ι α : Type*} {s : Set ι} {U W : ι → Set α}
    (hUW : ∀ i ∈ s, U i ⊆ W i) :
    nerve s U ≤ nerve s W := by
  rintro σ ⟨hne, hsub, x, hx⟩
  refine ⟨hne, hsub, x, Set.mem_iInter₂.mpr fun i hi ↦ ?_⟩
  exact hUW i (hsub (Finset.mem_coe.mpr hi)) (Set.mem_iInter₂.mp hx i hi)

/-- Whenever the active index set `s : Set ι` is finite, `nerve s U` has finitely many faces. -/
theorem finite_faces_nerve_of_finite {ι α : Type*} {s : Set ι} (hs : s.Finite) (U : ι → Set α) :
    (nerve s U).faces.Finite := by
  classical
  refine (hs.toFinset.powerset.finite_toSet).subset fun σ hσ ↦ ?_
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro i hi
  exact hs.mem_toFinset.mpr (hσ.2.1 (Finset.mem_coe.mpr hi))

/-- Specialization of `PreAbstractSimplicialComplex.nerve` to a finite index set `I : Finset ι`. -/
def finsetNerve {ι α : Type*} (I : Finset ι) (U : ι → Set α) : PreAbstractSimplicialComplex ι :=
  nerve (↑I : Set ι) U

/-- Definitional unfolding of `PreAbstractSimplicialComplex.finsetNerve`. -/
lemma finsetNerve_def {ι α : Type*} (I : Finset ι) (U : ι → Set α) :
    finsetNerve I U = nerve (↑I : Set ι) U := rfl

/-- Face membership characterization for `PreAbstractSimplicialComplex.finsetNerve`. -/
@[simp, grind =]
lemma mem_finsetNerve_iff {ι α : Type*} {I : Finset ι} {U : ι → Set α} {σ : Finset ι} :
    σ ∈ finsetNerve I U ↔ σ.Nonempty ∧ σ ⊆ I ∧ (⋂ i ∈ σ, U i).Nonempty := by
  rw [finsetNerve_def, mem_nerve_iff, Finset.coe_subset]

/-- Every finite-index nerve `finsetNerve I U` has finitely many faces. -/
theorem finite_faces_finsetNerve {ι α : Type*} (I : Finset ι) (U : ι → Set α) :
    (finsetNerve I U).faces.Finite :=
  finite_faces_nerve_of_finite I.finite_toSet U

end SimplicesAndNerve

/-! ### Unoriented simplicial chain complexes and homology over `ZMod 2` -/

section ZModTwoChainComplex

variable {V : Type u}

/-- Degree-`k` unoriented simplicial chains of `K` with coefficients in `ZMod 2`, modeled as
finitely supported functions `K.Simplex k →₀ ZMod 2`. -/
abbrev ZModTwoChain (K : PreAbstractSimplicialComplex V) (k : ℕ) : Type u :=
  K.Simplex k →₀ ZMod 2

/-- Unoriented `ZMod 2`-boundary of a single `(k + 1)`-simplex `σ : K.Simplex (k + 1)`, equal to
the sum of its codimension-one faces `σ \ {v}` over `v ∈ σ`. -/
noncomputable def zmodTwoBoundaryCell (K : PreAbstractSimplicialComplex V) {k : ℕ}
    (σ : K.Simplex (k + 1)) : K.ZModTwoChain k := by
  classical
  exact ∑ v ∈ σ.1.attach, Finsupp.single (Simplex.eraseVertex σ v.2) 1

/-- Explicit sum presentation of `PreAbstractSimplicialComplex.zmodTwoBoundaryCell` under a
decidable equality on `V`. -/
lemma zmodTwoBoundaryCell_def [DecidableEq V] (K : PreAbstractSimplicialComplex V) {k : ℕ}
    (σ : K.Simplex (k + 1)) :
    K.zmodTwoBoundaryCell σ =
      ∑ v ∈ σ.1.attach, Finsupp.single (Simplex.eraseVertex σ v.2) 1 := by
  classical
  rw [zmodTwoBoundaryCell]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  congr 1
  exact Subtype.ext (by ext; simp [Simplex.eraseVertex])

/-- Coefficient of a `k`-simplex `τ` in `K.zmodTwoBoundaryCell σ` when `τ.1 ⊆ σ.1` equals `1`. -/
theorem zmodTwoBoundaryCell_apply_of_subset {K : PreAbstractSimplicialComplex V} {k : ℕ}
    {σ : K.Simplex (k + 1)} {τ : K.Simplex k} (h : τ.1 ⊆ σ.1) :
    K.zmodTwoBoundaryCell σ τ = 1 := by
  classical
  rw [zmodTwoBoundaryCell_def, Finsupp.finsetSum_apply]
  have hcard : (σ.1 \ τ.1).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h, σ.2.2, τ.2.2]
    omega
  obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hcard
  have hv₀_mem : v₀ ∈ σ.1 \ τ.1 := hv₀ ▸ Finset.mem_singleton_self v₀
  rcases Finset.mem_sdiff.mp hv₀_mem with ⟨hv₀_σ, hv₀_not_τ⟩
  have hτ_eq : Simplex.eraseVertex σ hv₀_σ = τ := by
    apply Subtype.ext
    ext x
    simp only [Simplex.coe_eraseVertex, Finset.mem_erase]
    refine ⟨fun ⟨hne, hxσ⟩ ↦ ?_, fun hx ↦ ⟨fun hxv ↦ hv₀_not_τ (hxv ▸ hx), h hx⟩⟩
    by_contra hxτ
    have hx_single : x ∈ ({v₀} : Finset V) := hv₀ ▸ Finset.mem_sdiff.mpr ⟨hxσ, hxτ⟩
    exact hne (Finset.mem_singleton.mp hx_single)
  rw [Finset.sum_eq_single ⟨v₀, hv₀_σ⟩]
  · simp [hτ_eq]
  · rintro ⟨v, hv⟩ _ hne
    have hface_ne : Simplex.eraseVertex σ hv ≠ τ := by
      intro h_eq
      apply hne
      apply Subtype.ext
      have hnot : v ∉ τ.1 := by
        rw [← h_eq, Simplex.coe_eraseVertex]
        exact Finset.notMem_erase v σ.1
      have hv_single : v ∈ ({v₀} : Finset V) := hv₀ ▸ Finset.mem_sdiff.mpr ⟨hv, hnot⟩
      exact Finset.mem_singleton.mp hv_single
    exact Finsupp.single_eq_of_ne (Ne.symm hface_ne)
  · intro habs
    exact (habs (Finset.mem_attach _ _)).elim

/-- Coefficient of a `k`-simplex `τ` in `K.zmodTwoBoundaryCell σ` when `¬ τ.1 ⊆ σ.1` equals `0`. -/
theorem zmodTwoBoundaryCell_apply_of_not_subset {K : PreAbstractSimplicialComplex V} {k : ℕ}
    {σ : K.Simplex (k + 1)} {τ : K.Simplex k} (h : ¬ τ.1 ⊆ σ.1) :
    K.zmodTwoBoundaryCell σ τ = 0 := by
  classical
  rw [zmodTwoBoundaryCell_def, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  have hne : Simplex.eraseVertex σ v.2 ≠ τ := by
    intro h_eq
    apply h
    rw [← h_eq, Simplex.coe_eraseVertex]
    exact Finset.erase_subset v.1 σ.1
  exact Finsupp.single_eq_of_ne (Ne.symm hne)

/-- Unoriented degree-`k` simplicial boundary map
`∂_k : K.ZModTwoChain (k + 1) →ₗ[ZMod 2] K.ZModTwoChain k` extended linearly from
`K.zmodTwoBoundaryCell`. -/
noncomputable def zmodTwoBoundary (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    K.ZModTwoChain (k + 1) →ₗ[ZMod 2] K.ZModTwoChain k :=
  Finsupp.linearCombination (ZMod 2) K.zmodTwoBoundaryCell

/-- Definitional unfolding of `PreAbstractSimplicialComplex.zmodTwoBoundary`. -/
lemma zmodTwoBoundary_def (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    K.zmodTwoBoundary k = Finsupp.linearCombination (ZMod 2) K.zmodTwoBoundaryCell := rfl

/-- Evaluation of `PreAbstractSimplicialComplex.zmodTwoBoundary` on a basis chain
`Finsupp.single σ a`. -/
@[simp] lemma zmodTwoBoundary_single (K : PreAbstractSimplicialComplex V) (k : ℕ)
    (σ : K.Simplex (k + 1)) (a : ZMod 2) :
    K.zmodTwoBoundary k (Finsupp.single σ a) = a • K.zmodTwoBoundaryCell σ := by
  rw [zmodTwoBoundary_def, Finsupp.linearCombination_single]

/-- Nilpotency `∂_k ∘ ∂_{k + 1} = 0` of the unoriented `ZMod 2` simplicial boundary operator. -/
theorem zmodTwoBoundary_comp_zmodTwoBoundary (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    (K.zmodTwoBoundary k).comp (K.zmodTwoBoundary (k + 1)) = 0 := by
  classical
  refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  ext ρ
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
    Finsupp.coe_zero, Pi.zero_apply, zmodTwoBoundary_single, one_smul]
  rw [zmodTwoBoundaryCell_def, map_sum, Finsupp.finsetSum_apply]
  simp only [zmodTwoBoundary_single, one_smul]
  by_cases hsub : ρ.1 ⊆ σ.1
  · have hsdiff : (σ.1 \ ρ.1).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, σ.2.2, ρ.2.2]
      omega
    obtain ⟨u, w, huw_ne, huw⟩ := Finset.card_eq_two.mp hsdiff
    have hu : u ∈ σ.1 \ ρ.1 := huw ▸ Finset.mem_insert_self u {w}
    have hw : w ∈ σ.1 \ ρ.1 := huw ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
    rcases Finset.mem_sdiff.mp hu with ⟨huσ, huρ⟩
    rcases Finset.mem_sdiff.mp hw with ⟨hwσ, hwρ⟩
    have hfilter :
        (∑ v ∈ σ.1.attach, K.zmodTwoBoundaryCell (Simplex.eraseVertex σ v.2) ρ) =
          ∑ v ∈ σ.1.attach,
            if ρ.1 ⊆ (Simplex.eraseVertex σ v.2).1 then (1 : ZMod 2) else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : ρ.1 ⊆ (Simplex.eraseVertex σ v.2).1
      · rw [ite_eq_left hv, zmodTwoBoundaryCell_apply_of_subset hv]
      · rw [ite_eq_right hv, zmodTwoBoundaryCell_apply_of_not_subset hv]
    rw [hfilter, ← Finset.sum_filter]
    have hset :
        σ.1.attach.filter (fun v ↦ ρ.1 ⊆ (Simplex.eraseVertex σ v.2).1) =
          {⟨u, huσ⟩, ⟨w, hwσ⟩} := by
      ext ⟨x, hxσ⟩
      simp only [Finset.mem_filter, Finset.mem_attach, true_and, Simplex.coe_eraseVertex,
        Finset.subset_erase, hsub, true_and, Finset.mem_insert, Finset.mem_singleton,
        Subtype.mk.injEq]
      refine ⟨fun hxρ ↦ ?_, ?_⟩
      · have hxmem : x ∈ ({u, w} : Finset V) := huw ▸ Finset.mem_sdiff.mpr ⟨hxσ, hxρ⟩
        simpa using hxmem
      · rintro (rfl | rfl)
        · exact huρ
        · exact hwρ
    have hpair_ne : (⟨u, huσ⟩ : {x // x ∈ σ.1}) ≠ ⟨w, hwσ⟩ :=
      fun h ↦ huw_ne (congrArg Subtype.val h)
    rw [hset, Finset.sum_pair hpair_ne]
    decide
  · refine Finset.sum_eq_zero fun v _ ↦ ?_
    refine zmodTwoBoundaryCell_apply_of_not_subset fun hρ ↦ hsub ?_
    exact hρ.trans (Finset.erase_subset v.1 σ.1)

/-- Induced `ZMod 2`-linear map on degree-`k` chains associated to a subcomplex inclusion
`h : L ≤ K`. -/
noncomputable def zmodTwoChainMap {L K : PreAbstractSimplicialComplex V} (h : L ≤ K) (k : ℕ) :
    L.ZModTwoChain k →ₗ[ZMod 2] K.ZModTwoChain k :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) (Simplex.mapOfLE h)

/-- Definitional unfolding of `PreAbstractSimplicialComplex.zmodTwoChainMap`. -/
lemma zmodTwoChainMap_def {L K : PreAbstractSimplicialComplex V} (h : L ≤ K) (k : ℕ) :
    zmodTwoChainMap h k = Finsupp.lmapDomain (ZMod 2) (ZMod 2) (Simplex.mapOfLE h) := rfl

/-- Action of `PreAbstractSimplicialComplex.zmodTwoChainMap` on `Finsupp.single σ a`. -/
@[simp] lemma zmodTwoChainMap_single {L K : PreAbstractSimplicialComplex V} (h : L ≤ K) (k : ℕ)
    (σ : L.Simplex k) (a : ZMod 2) :
    zmodTwoChainMap h k (Finsupp.single σ a) = Finsupp.single (Simplex.mapOfLE h σ) a := by
  rw [zmodTwoChainMap_def, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Functoriality of `zmodTwoChainMap` on the reflexive inclusion `L ≤ L`. -/
@[simp] lemma zmodTwoChainMap_id (L : PreAbstractSimplicialComplex V) (k : ℕ) :
    zmodTwoChainMap (le_refl L) k = LinearMap.id := by
  refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  simp

/-- Functoriality of `zmodTwoChainMap` under composition of inclusions `L₁ ≤ L₂ ≤ L₃`. -/
theorem zmodTwoChainMap_comp {L₁ L₂ L₃ : PreAbstractSimplicialComplex V}
    (h₁₂ : L₁ ≤ L₂) (h₂₃ : L₂ ≤ L₃) (k : ℕ) :
    (zmodTwoChainMap h₂₃ k).comp (zmodTwoChainMap h₁₂ k) = zmodTwoChainMap (h₁₂.trans h₂₃) k := by
  refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  simp

/-- Commutativity of the unoriented `ZMod 2` boundary operator with subcomplex chain maps:
`∂_k ∘ C_{k + 1}(i) = C_k(i) ∘ ∂_k`. -/
theorem zmodTwoBoundary_comp_zmodTwoChainMap {L K : PreAbstractSimplicialComplex V} (h : L ≤ K)
    (k : ℕ) :
    (K.zmodTwoBoundary k).comp (zmodTwoChainMap h (k + 1)) =
      (zmodTwoChainMap h k).comp (L.zmodTwoBoundary k) := by
  classical
  refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, zmodTwoChainMap_single,
    zmodTwoBoundary_single, one_smul]
  rw [zmodTwoBoundaryCell_def, zmodTwoBoundaryCell_def, map_sum]
  change (∑ v ∈ (Simplex.mapOfLE h σ).1.attach,
      Finsupp.single (Simplex.eraseVertex (Simplex.mapOfLE h σ) v.2) (1 : ZMod 2)) =
    ∑ v ∈ σ.1.attach, zmodTwoChainMap h k (Finsupp.single (Simplex.eraseVertex σ v.2) 1)
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [zmodTwoChainMap_single]
  rfl

/-- Nonnegatively graded unoriented simplicial chain complex `C_•(K; ZMod 2)` in
`ChainComplex (ModuleCat.{u} (ZMod 2)) ℕ`. -/
noncomputable def zmodTwoChainComplex (K : PreAbstractSimplicialComplex V) :
    ChainComplex (ModuleCat.{u} (ZMod 2)) ℕ :=
  ChainComplex.of (fun k ↦ ModuleCat.of (ZMod 2) (K.ZModTwoChain k))
    (fun k ↦ ModuleCat.ofHom (K.zmodTwoBoundary k)) fun k ↦ by
      rw [← ModuleCat.ofHom_comp, K.zmodTwoBoundary_comp_zmodTwoBoundary k]
      rfl

/-- Definitional unfolding of `PreAbstractSimplicialComplex.zmodTwoChainComplex`. -/
lemma zmodTwoChainComplex_def (K : PreAbstractSimplicialComplex V) :
    K.zmodTwoChainComplex =
      ChainComplex.of (fun k ↦ ModuleCat.of (ZMod 2) (K.ZModTwoChain k))
        (fun k ↦ ModuleCat.ofHom (K.zmodTwoBoundary k)) (fun k ↦ by
          rw [← ModuleCat.ofHom_comp, K.zmodTwoBoundary_comp_zmodTwoBoundary k]
          rfl) := rfl

/-- Degree-`k` object of `PreAbstractSimplicialComplex.zmodTwoChainComplex`. -/
@[simp, grind =] lemma zmodTwoChainComplex_X (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    K.zmodTwoChainComplex.X k = ModuleCat.of (ZMod 2) (K.ZModTwoChain k) := rfl

/-- Differential `X (k + 1) ⟶ X k` of `PreAbstractSimplicialComplex.zmodTwoChainComplex`. -/
@[simp] lemma zmodTwoChainComplex_d (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    K.zmodTwoChainComplex.d (k + 1) k =
      eqToHom (K.zmodTwoChainComplex_X (k + 1)) ≫
        ModuleCat.ofHom (K.zmodTwoBoundary k) ≫
          eqToHom (K.zmodTwoChainComplex_X k).symm := by
  simp only [zmodTwoChainComplex, ChainComplex.of_d]
  rfl

/-- Chain complex morphism `L.zmodTwoChainComplex ⟶ K.zmodTwoChainComplex` induced by a subcomplex
inclusion `h : L ≤ K`. -/
noncomputable def zmodTwoChainComplexMap {L K : PreAbstractSimplicialComplex V} (h : L ≤ K) :
    L.zmodTwoChainComplex ⟶ K.zmodTwoChainComplex :=
  ChainComplex.ofHom (fun k ↦ ModuleCat.ofHom (zmodTwoChainMap h k)) fun k ↦ by
    simp only [zmodTwoChainComplex, ChainComplex.of_d]
    exact congrArg ModuleCat.ofHom (zmodTwoBoundary_comp_zmodTwoChainMap h k)

/-- Definitional unfolding of `PreAbstractSimplicialComplex.zmodTwoChainComplexMap`. -/
lemma zmodTwoChainComplexMap_def {L K : PreAbstractSimplicialComplex V} (h : L ≤ K) :
    zmodTwoChainComplexMap h =
      ChainComplex.ofHom (fun k ↦ ModuleCat.ofHom (zmodTwoChainMap h k)) (fun k ↦ by
        simp only [zmodTwoChainComplex, ChainComplex.of_d]
        exact congrArg ModuleCat.ofHom (zmodTwoBoundary_comp_zmodTwoChainMap h k)) := rfl

/-- Degree-`k` component of `PreAbstractSimplicialComplex.zmodTwoChainComplexMap`. -/
@[simp, grind =]
lemma zmodTwoChainComplexMap_f {L K : PreAbstractSimplicialComplex V} (h : L ≤ K) (k : ℕ) :
    (zmodTwoChainComplexMap h).f k = ModuleCat.ofHom (zmodTwoChainMap h k) := rfl

/-- `zmodTwoChainComplexMap` sends the reflexive inclusion `L ≤ L` to the identity chain map. -/
@[simp] theorem zmodTwoChainComplexMap_id (L : PreAbstractSimplicialComplex V) :
    zmodTwoChainComplexMap (le_refl L) = 𝟙 L.zmodTwoChainComplex := by
  refine HomologicalComplex.hom_ext _ _ fun k ↦ ?_
  rw [zmodTwoChainComplexMap_f, HomologicalComplex.id_f, zmodTwoChainMap_id]
  rfl

/-- `zmodTwoChainComplexMap` respects composition of subcomplex inclusions `L₁ ≤ L₂ ≤ L₃`. -/
@[simp] theorem zmodTwoChainComplexMap_comp {L₁ L₂ L₃ : PreAbstractSimplicialComplex V}
    (h₁₂ : L₁ ≤ L₂) (h₂₃ : L₂ ≤ L₃) :
    zmodTwoChainComplexMap h₁₂ ≫ zmodTwoChainComplexMap h₂₃ =
      zmodTwoChainComplexMap (h₁₂.trans h₂₃) := by
  refine HomologicalComplex.hom_ext _ _ fun k ↦ ?_
  rw [HomologicalComplex.comp_f]
  exact ModuleCat.hom_ext (zmodTwoChainMap_comp h₁₂ h₂₃ k)

/-- Covariant functor from the poset of abstract simplicial precomplexes on `V` to chain complexes
over `ZMod 2`. -/
noncomputable def zmodTwoChainComplexFunctor (V : Type u) :
    Preorder.Diagram (PreAbstractSimplicialComplex V)
      (ChainComplex (ModuleCat.{u} (ZMod 2)) ℕ) where
  obj K := K.zmodTwoChainComplex
  map h := zmodTwoChainComplexMap h.le
  map_id K := zmodTwoChainComplexMap_id K
  map_comp f g := (zmodTwoChainComplexMap_comp f.le g.le).symm

/-- Definitional unfolding of `PreAbstractSimplicialComplex.zmodTwoChainComplexFunctor`. -/
lemma zmodTwoChainComplexFunctor_def (V : Type u) :
    zmodTwoChainComplexFunctor V =
      { obj := fun K ↦ K.zmodTwoChainComplex
        map := fun h ↦ zmodTwoChainComplexMap h.le
        map_id := zmodTwoChainComplexMap_id
        map_comp := fun f g ↦ (zmodTwoChainComplexMap_comp f.le g.le).symm } := rfl

/-- Object evaluation of `PreAbstractSimplicialComplex.zmodTwoChainComplexFunctor`. -/
@[simp, grind =] lemma zmodTwoChainComplexFunctor_obj (K : PreAbstractSimplicialComplex V) :
    (zmodTwoChainComplexFunctor V).obj K = K.zmodTwoChainComplex := rfl

/-- Morphism action of `PreAbstractSimplicialComplex.zmodTwoChainComplexFunctor`. -/
@[simp] lemma zmodTwoChainComplexFunctor_map {L K : PreAbstractSimplicialComplex V} (h : L ⟶ K) :
    (zmodTwoChainComplexFunctor V).map h = zmodTwoChainComplexMap h.le := rfl

/-- Degree-`k` unoriented simplicial homology functor `H_k(-; ZMod 2)` from
`PreAbstractSimplicialComplex V` to `ModuleCat.{u} (ZMod 2)`. -/
noncomputable def zmodTwoHomologyFunctor (V : Type u) (k : ℕ) :
    Preorder.Diagram (PreAbstractSimplicialComplex V) (ModuleCat.{u} (ZMod 2)) :=
  zmodTwoChainComplexFunctor V ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{u} (ZMod 2)) (ComplexShape.down ℕ) k

/-- Definitional unfolding of `PreAbstractSimplicialComplex.zmodTwoHomologyFunctor`. -/
lemma zmodTwoHomologyFunctor_def (V : Type u) (k : ℕ) :
    zmodTwoHomologyFunctor V k =
      zmodTwoChainComplexFunctor V ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{u} (ZMod 2)) (ComplexShape.down ℕ) k := rfl

/-- Object evaluation of `PreAbstractSimplicialComplex.zmodTwoHomologyFunctor` at `K`. -/
@[simp, grind =] lemma zmodTwoHomologyFunctor_obj (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    (zmodTwoHomologyFunctor V k).obj K = K.zmodTwoChainComplex.homology k := rfl

/-- Morphism action of `PreAbstractSimplicialComplex.zmodTwoHomologyFunctor` on `h : L ⟶ K`. -/
@[simp]
lemma zmodTwoHomologyFunctor_map {L K : PreAbstractSimplicialComplex V} (k : ℕ) (h : L ⟶ K) :
    (zmodTwoHomologyFunctor V k).map h =
      HomologicalComplex.homologyMap (zmodTwoChainComplexMap h.le) k := rfl

/-- In every degree `k : ℕ`, the unoriented `ZMod 2` homology of the empty precomplex `⊥` is a
subsingleton. -/
theorem subsingleton_zmodTwoHomology_bot (V : Type u) (k : ℕ) :
    Subsingleton ((zmodTwoHomologyFunctor V k).obj ⊥) := by
  have : IsEmpty ((⊥ : PreAbstractSimplicialComplex V).Simplex k) := ⟨fun σ ↦ σ.2.1⟩
  let S := (⊥ : PreAbstractSimplicialComplex V).zmodTwoChainComplex.sc k
  have : Subsingleton S.X₂ := by
    change Subsingleton ((⊥ : PreAbstractSimplicialComplex V).ZModTwoChain k)
    infer_instance
  have : Subsingleton S.moduleCatLeftHomologyData.H := by
    change Subsingleton (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles)
    infer_instance
  exact S.moduleCatHomologyIso.toLinearEquiv.toEquiv.subsingleton

/-- The `ZMod 2`-dimension of `H_k(⊥; ZMod 2)` vanishes in every degree `k : ℕ`. -/
theorem finrank_zmodTwoHomology_bot (V : Type u) (k : ℕ) :
    Module.finrank (ZMod 2) ((zmodTwoHomologyFunctor V k).obj ⊥) = 0 := by
  have := subsingleton_zmodTwoHomology_bot V k
  exact Module.finrank_eq_of_rank_eq (by rw [rank_zero_iff.mpr inferInstance, Nat.cast_zero])

/-- For any vertex `v : V`, the zeroth unoriented `ZMod 2` homology of the single-vertex precomplex
`ofVertex v` has `finrank` equal to `1`. -/
theorem finrank_zmodTwoHomology_ofVertex_zero (v : V) :
    Module.finrank (ZMod 2) ((zmodTwoHomologyFunctor V 0).obj (ofVertex v)) = 1 := by
  let K := ofVertex v
  let S := K.zmodTwoChainComplex.sc 0
  let eH : ((zmodTwoHomologyFunctor V 0).obj K) ≃ₗ[ZMod 2] S.moduleCatLeftHomologyData.H :=
    S.moduleCatHomologyIso.toLinearEquiv
  have : IsEmpty (K.Simplex 1) := by
    refine ⟨fun ⟨σ, hσ, hcard⟩ ↦ ?_⟩
    rw [mem_ofVertex_iff] at hσ
    subst hσ
    rw [Finset.card_singleton] at hcard
    omega
  have : Subsingleton S.X₁ := by
    have hprev : (ComplexShape.down ℕ).prev 0 = 1 := by simp
    change Subsingleton (K.zmodTwoChainComplex.X ((ComplexShape.down ℕ).prev 0))
    rw [hprev]
    change Subsingleton (K.ZModTwoChain 1)
    infer_instance
  have hrange : LinearMap.range S.moduleCatToCycles = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x 0, map_zero, Submodule.mem_bot]
  have hker : LinearMap.ker S.g.hom = ⊤ := by
    have hg0 : S.g = 0 := by
      change K.zmodTwoChainComplex.d 0 ((ComplexShape.down ℕ).next 0) = 0
      exact K.zmodTwoChainComplex.shape 0 _ (by simp [ComplexShape.down_Rel])
    ext x
    simp [hg0]
  let eQ : S.moduleCatLeftHomologyData.H ≃ₗ[ZMod 2] LinearMap.ker S.g.hom :=
    Submodule.quotEquivOfEqBot _ hrange
  let eK : LinearMap.ker S.g.hom ≃ₗ[ZMod 2] S.X₂ :=
    LinearEquiv.ofTop _ hker
  have : Unique (K.Simplex 0) :=
    { default := ⟨{v}, mem_ofVertex_iff.mpr rfl, Finset.card_singleton v⟩
      uniq := fun ⟨σ, hσ, _⟩ ↦ Subtype.ext (mem_ofVertex_iff.mp hσ) }
  let eC : K.ZModTwoChain 0 ≃ₗ[ZMod 2] ZMod 2 :=
    (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (K.Simplex 0)).trans
      (LinearEquiv.funUnique (K.Simplex 0) (ZMod 2) (ZMod 2))
  let eTot : ((zmodTwoHomologyFunctor V 0).obj K) ≃ₗ[ZMod 2] ZMod 2 :=
    ((eH.trans eQ).trans eK).trans eC
  rw [eTot.finrank_eq]
  exact CommSemiring.finrank_self (ZMod 2)

/-- For any vertex `v : V`, the zeroth unoriented `ZMod 2` homology of `ofVertex v` is
nontrivial. -/
theorem nontrivial_zmodTwoHomology_ofVertex_zero (v : V) :
    Nontrivial ((zmodTwoHomologyFunctor V 0).obj (ofVertex v)) := by
  have h := finrank_zmodTwoHomology_ofVertex_zero v
  exact (rank_pos_iff_nontrivial (R := ZMod 2)).mp
    (Module.lt_rank_of_lt_finrank (by omega))

/-- Whenever an abstract simplicial precomplex `K` has finitely many faces, its degree-`k`
unoriented `ZMod 2` homology is finite-dimensional over `ZMod 2` in every degree `k : ℕ`. -/
theorem finiteDimensional_zmodTwoHomology_of_finite {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) (k : ℕ) :
    FiniteDimensional (ZMod 2) ((zmodTwoHomologyFunctor V k).obj K) := by
  have : Finite (K.Simplex k) := finite_simplex_of_finite hK k
  let S := K.zmodTwoChainComplex.sc k
  have : FiniteDimensional (ZMod 2) S.X₂ := by
    change FiniteDimensional (ZMod 2) (K.ZModTwoChain k)
    infer_instance
  have : FiniteDimensional (ZMod 2) S.moduleCatLeftHomologyData.H := by
    change FiniteDimensional (ZMod 2) (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles)
    infer_instance
  exact FiniteDimensional.of_injective S.moduleCatHomologyIso.toLinearEquiv.toLinearMap
    S.moduleCatHomologyIso.toLinearEquiv.injective

end ZModTwoChainComplex

/-! ### Face-monotone weight filtrations and persistent homology diagrams -/

section WeightFiltrations

variable {V : Type u}

/-- A weight function `w : Finset V → P` into a preorder `P` is face-monotone on an abstract
simplicial precomplex `K` if `w τ ≤ w σ` for every face `σ ∈ K` and every nonempty subset
`τ ⊆ σ`. -/
def IsFaceMonotone (K : PreAbstractSimplicialComplex V) {P : Type*} [Preorder P]
    (w : Finset V → P) : Prop :=
  ∀ ⦃σ τ : Finset V⦄, σ ∈ K → τ.Nonempty → τ ⊆ σ → w τ ≤ w σ

/-- Unfolding characterization of `PreAbstractSimplicialComplex.IsFaceMonotone`. -/
@[grind =]
lemma isFaceMonotone_iff {K : PreAbstractSimplicialComplex V} {P : Type*} [Preorder P]
    {w : Finset V → P} :
    K.IsFaceMonotone w ↔ ∀ ⦃σ τ : Finset V⦄, σ ∈ K → τ.Nonempty → τ ⊆ σ → w τ ≤ w σ := Iff.rfl

/-- Face monotonicity of `w` on `K` holds if and only if for every threshold `a : P`, the weight
sublevel collection `{σ ∈ K | w σ ≤ a}` is closed under nonempty subsets. -/
theorem isFaceMonotone_iff_sublevel_downwardClosed (K : PreAbstractSimplicialComplex V)
    {P : Type*} [Preorder P] (w : Finset V → P) :
    K.IsFaceMonotone w ↔
      ∀ (a : P) ⦃σ τ : Finset V⦄, σ ∈ K → w σ ≤ a → τ.Nonempty → τ ⊆ σ →
        τ ∈ K ∧ w τ ≤ a := by
  rw [isFaceMonotone_iff]
  refine ⟨fun hw a σ τ hσ hwa hτ hτσ ↦
    ⟨(K.isRelLowerSet_faces hσ).2 hτσ hτ, (hw hσ hτ hτσ).trans hwa⟩,
    fun h σ τ hσ hτ hτσ ↦ (h (w σ) hσ le_rfl hτ hτσ).2⟩

/-- Weight sublevel abstract simplicial precomplex `K_{≤ a}(w) = {σ ∈ K | w σ ≤ a}` associated to
a face-monotone weight `hw : K.IsFaceMonotone w` and scale `a : P`. -/
def weightSublevel (K : PreAbstractSimplicialComplex V) {P : Type*} [Preorder P]
    {w : Finset V → P} (hw : K.IsFaceMonotone w) (a : P) :
    PreAbstractSimplicialComplex V where
  faces := {σ ∈ K.faces | w σ ≤ a}
  isRelLowerSet_faces := fun {_} ⟨hσ, hwa⟩ ↦
    ⟨(K.isRelLowerSet_faces hσ).1, fun _ hτσ hτ ↦
      ⟨(K.isRelLowerSet_faces hσ).2 hτσ hτ, (hw hσ hτ hτσ).trans hwa⟩⟩

/-- Definitional unfolding of `PreAbstractSimplicialComplex.weightSublevel`. -/
lemma weightSublevel_def (K : PreAbstractSimplicialComplex V) {P : Type*} [Preorder P]
    {w : Finset V → P} (hw : K.IsFaceMonotone w) (a : P) :
    K.weightSublevel hw a =
      { faces := {σ ∈ K.faces | w σ ≤ a}
        isRelLowerSet_faces := (K.weightSublevel hw a).isRelLowerSet_faces } := rfl

/-- Face membership characterization for `PreAbstractSimplicialComplex.weightSublevel`. -/
@[simp, grind =]
lemma mem_weightSublevel_iff {K : PreAbstractSimplicialComplex V} {P : Type*} [Preorder P]
    {w : Finset V → P} {hw : K.IsFaceMonotone w} {a : P} {σ : Finset V} :
    σ ∈ K.weightSublevel hw a ↔ σ ∈ K ∧ w σ ≤ a := Iff.rfl

/-- Every weight sublevel precomplex `K.weightSublevel hw a` is a subcomplex of `K`. -/
theorem weightSublevel_le_self (K : PreAbstractSimplicialComplex V) {P : Type*} [Preorder P]
    {w : Finset V → P} (hw : K.IsFaceMonotone w) (a : P) :
    K.weightSublevel hw a ≤ K := fun _ hσ ↦ hσ.1

/-- When `w σ ≤ a` for every face `σ ∈ K`, the weight sublevel precomplex `K.weightSublevel hw a`
coincides with `K`. -/
theorem weightSublevel_eq_self {K : PreAbstractSimplicialComplex V} {P : Type*} [Preorder P]
    {w : Finset V → P} (hw : K.IsFaceMonotone w) {a : P} (ha : ∀ σ ∈ K, w σ ≤ a) :
    K.weightSublevel hw a = K := by
  ext σ
  exact ⟨fun h ↦ h.1, fun hσ ↦ ⟨hσ, ha σ hσ⟩⟩

/-- Monotonicity of `PreAbstractSimplicialComplex.weightSublevel`: if `a ≤ b`, then
`K.weightSublevel hw a ≤ K.weightSublevel hw b`. -/
theorem weightSublevel_mono (K : PreAbstractSimplicialComplex V) {P : Type*} [Preorder P]
    {w : Finset V → P} (hw : K.IsFaceMonotone w) {a b : P} (hab : a ≤ b) :
    K.weightSublevel hw a ≤ K.weightSublevel hw b :=
  fun _ ⟨hσ, hwa⟩ ↦ ⟨hσ, hwa.trans hab⟩

/-- Whenever `K` has finitely many faces, every weight sublevel precomplex `K.weightSublevel hw a`
also has finitely many faces. -/
theorem finite_faces_weightSublevel {K : PreAbstractSimplicialComplex V} (hK : K.faces.Finite)
    {P : Type*} [Preorder P] {w : Finset V → P} (hw : K.IsFaceMonotone w) (a : P) :
    (K.weightSublevel hw a).faces.Finite :=
  hK.subset (K.weightSublevel_le_self hw a)

/-- Filtration diagram `a ↦ K.weightSublevel hw a` from `P` to `PreAbstractSimplicialComplex V`. -/
def weightSublevelFunctor (K : PreAbstractSimplicialComplex V) {P : Type*} [Preorder P]
    {w : Finset V → P} (hw : K.IsFaceMonotone w) :
    Preorder.Diagram P (PreAbstractSimplicialComplex V) where
  obj a := K.weightSublevel hw a
  map h := homOfLE (K.weightSublevel_mono hw h.le)

/-- Definitional unfolding of `PreAbstractSimplicialComplex.weightSublevelFunctor`. -/
lemma weightSublevelFunctor_def (K : PreAbstractSimplicialComplex V) {P : Type*} [Preorder P]
    {w : Finset V → P} (hw : K.IsFaceMonotone w) :
    K.weightSublevelFunctor hw =
      { obj := fun a ↦ K.weightSublevel hw a
        map := fun h ↦ homOfLE (K.weightSublevel_mono hw h.le) } := rfl

/-- Object evaluation of `PreAbstractSimplicialComplex.weightSublevelFunctor` at `a`. -/
@[simp, grind =]
lemma weightSublevelFunctor_obj (K : PreAbstractSimplicialComplex V) {P : Type*} [Preorder P]
    {w : Finset V → P} (hw : K.IsFaceMonotone w) (a : P) :
    (K.weightSublevelFunctor hw).obj a = K.weightSublevel hw a := rfl

/-- Morphism action of `PreAbstractSimplicialComplex.weightSublevelFunctor` on `h : a ⟶ b`. -/
@[simp]
lemma weightSublevelFunctor_map (K : PreAbstractSimplicialComplex V) {P : Type*} [Preorder P]
    {w : Finset V → P} (hw : K.IsFaceMonotone w) {a b : P} (h : a ⟶ b) :
    (K.weightSublevelFunctor hw).map h = homOfLE (K.weightSublevel_mono hw h.le) := rfl

/-- Degree-`k` simplicial persistent homology diagram `a ↦ H_k(K_{≤ a}(w); ZMod 2)` over a
preordered parameter set `P`. -/
noncomputable def persistentHomologyDiagram (K : PreAbstractSimplicialComplex V)
    {P : Type*} [Preorder P] {w : Finset V → P} (hw : K.IsFaceMonotone w) (k : ℕ) :
    Preorder.Diagram P (ModuleCat.{u} (ZMod 2)) :=
  K.weightSublevelFunctor hw ⋙ zmodTwoHomologyFunctor V k

/-- Definitional unfolding of `PreAbstractSimplicialComplex.persistentHomologyDiagram`. -/
lemma persistentHomologyDiagram_def (K : PreAbstractSimplicialComplex V)
    {P : Type*} [Preorder P] {w : Finset V → P} (hw : K.IsFaceMonotone w) (k : ℕ) :
    K.persistentHomologyDiagram hw k =
      K.weightSublevelFunctor hw ⋙ zmodTwoHomologyFunctor V k := rfl

/-- Object evaluation of `PreAbstractSimplicialComplex.persistentHomologyDiagram` at `a`. -/
@[simp, grind =] lemma persistentHomologyDiagram_obj (K : PreAbstractSimplicialComplex V)
    {P : Type*} [Preorder P] {w : Finset V → P} (hw : K.IsFaceMonotone w) (k : ℕ) (a : P) :
    (K.persistentHomologyDiagram hw k).obj a =
      (zmodTwoHomologyFunctor V k).obj (K.weightSublevel hw a) := rfl

/-- Morphism action of `PreAbstractSimplicialComplex.persistentHomologyDiagram` on `h : a ⟶ b`. -/
@[simp] lemma persistentHomologyDiagram_map (K : PreAbstractSimplicialComplex V)
    {P : Type*} [Preorder P] {w : Finset V → P} (hw : K.IsFaceMonotone w) (k : ℕ)
    {a b : P} (h : a ⟶ b) :
    (K.persistentHomologyDiagram hw k).map h =
      (zmodTwoHomologyFunctor V k).map (homOfLE (K.weightSublevel_mono hw h.le)) := rfl

/-- The natural-number cardinality weight `σ ↦ σ.card` is face-monotone on every abstract
simplicial precomplex `K`. -/
theorem isFaceMonotone_natCard (K : PreAbstractSimplicialComplex V) :
    K.IsFaceMonotone (fun σ : Finset V ↦ σ.card) :=
  fun _ _ _ _ hτσ ↦ Finset.card_le_card hτσ

/-- The real-valued cardinality weight `σ ↦ (σ.card : ℝ)` is face-monotone on every abstract
simplicial precomplex `K`. -/
theorem isFaceMonotone_card (K : PreAbstractSimplicialComplex V) :
    K.IsFaceMonotone (fun σ : Finset V ↦ (σ.card : ℝ)) :=
  fun _ _ _ _ hτσ ↦ Nat.cast_le.mpr (Finset.card_le_card hτσ)

/-- Every constant weight `σ ↦ w₀` into a preorder `P` is face-monotone on `K`. -/
theorem isFaceMonotone_const (K : PreAbstractSimplicialComplex V) {P : Type*} [Preorder P]
    (w₀ : P) :
    K.IsFaceMonotone (fun _ : Finset V ↦ w₀) := fun _ _ _ _ _ ↦ le_rfl

/-- Single-vertex threshold persistent homology diagram at vertex `v : V` and birth threshold
`w₀ : P` in degree `k : ℕ`. -/
noncomputable def vertexThresholdDiagram (v : V) {P : Type*} [Preorder P] (w₀ : P) (k : ℕ) :
    Preorder.Diagram P (ModuleCat.{u} (ZMod 2)) :=
  (ofVertex v).persistentHomologyDiagram (isFaceMonotone_const (ofVertex v) w₀) k

/-- Definitional unfolding of `PreAbstractSimplicialComplex.vertexThresholdDiagram`. -/
lemma vertexThresholdDiagram_def (v : V) {P : Type*} [Preorder P] (w₀ : P) (k : ℕ) :
    vertexThresholdDiagram v w₀ k =
      (ofVertex v).persistentHomologyDiagram (isFaceMonotone_const (ofVertex v) w₀) k := rfl

/-- Object evaluation of `PreAbstractSimplicialComplex.vertexThresholdDiagram` at `a`. -/
@[simp, grind =]
lemma vertexThresholdDiagram_obj (v : V) {P : Type*} [Preorder P] (w₀ : P) (k : ℕ) (a : P) :
    (vertexThresholdDiagram v w₀ k).obj a =
      (zmodTwoHomologyFunctor V k).obj
        ((ofVertex v).weightSublevel (isFaceMonotone_const (ofVertex v) w₀) a) := rfl

/-- Morphism action of `PreAbstractSimplicialComplex.vertexThresholdDiagram` on `h : a ⟶ b`. -/
@[simp] lemma vertexThresholdDiagram_map (v : V) {P : Type*} [Preorder P] (w₀ : P) (k : ℕ)
    {a b : P} (h : a ⟶ b) :
    (vertexThresholdDiagram v w₀ k).map h =
      (zmodTwoHomologyFunctor V k).map
        (homOfLE ((ofVertex v).weightSublevel_mono
          (isFaceMonotone_const (ofVertex v) w₀) h.le)) := rfl

/-- When `w₀ ≤ a`, the constant-weight sublevel precomplex of `ofVertex v` equals `ofVertex v`. -/
theorem weightSublevel_ofVertex_const_of_le (v : V) {P : Type*} [Preorder P] {w₀ a : P}
    (h : w₀ ≤ a) :
    (ofVertex v).weightSublevel (isFaceMonotone_const (ofVertex v) w₀) a = ofVertex v :=
  weightSublevel_eq_self (isFaceMonotone_const (ofVertex v) w₀) fun _ _ ↦ h

/-- When `¬ w₀ ≤ a`, the constant-weight sublevel precomplex of `ofVertex v` equals `⊥`. -/
theorem weightSublevel_ofVertex_const_of_not_le (v : V) {P : Type*} [Preorder P] {w₀ a : P}
    (h : ¬ w₀ ≤ a) :
    (ofVertex v).weightSublevel (isFaceMonotone_const (ofVertex v) w₀) a = ⊥ :=
  le_bot_iff.mp fun _ hσ ↦ (h hσ.2).elim

/-- For `w₀ ≤ a`, the degree-`0` fiber `(vertexThresholdDiagram v w₀ 0).obj a` has `finrank` `1`
over `ZMod 2`. -/
theorem finrank_vertexThresholdDiagram_zero_of_le (v : V) {P : Type*} [Preorder P] {w₀ a : P}
    (h : w₀ ≤ a) :
    Module.finrank (ZMod 2) ((vertexThresholdDiagram v w₀ 0).obj a) = 1 := by
  rw [vertexThresholdDiagram_obj, weightSublevel_ofVertex_const_of_le v h]
  exact finrank_zmodTwoHomology_ofVertex_zero v

/-- For `w₀ ≤ a`, the degree-`0` fiber `(vertexThresholdDiagram v w₀ 0).obj a` is nontrivial. -/
theorem nontrivial_vertexThresholdDiagram_zero_of_le (v : V) {P : Type*} [Preorder P] {w₀ a : P}
    (h : w₀ ≤ a) :
    Nontrivial ((vertexThresholdDiagram v w₀ 0).obj a) := by
  rw [vertexThresholdDiagram_obj, weightSublevel_ofVertex_const_of_le v h]
  exact nontrivial_zmodTwoHomology_ofVertex_zero v

/-- For `¬ w₀ ≤ a`, the fiber `(vertexThresholdDiagram v w₀ k).obj a` is a subsingleton in every
degree `k : ℕ`. -/
theorem subsingleton_vertexThresholdDiagram_of_not_le (v : V) {P : Type*} [Preorder P] {w₀ a : P}
    (h : ¬ w₀ ≤ a) (k : ℕ) :
    Subsingleton ((vertexThresholdDiagram v w₀ k).obj a) := by
  rw [vertexThresholdDiagram_obj, weightSublevel_ofVertex_const_of_not_le v h]
  exact subsingleton_zmodTwoHomology_bot V k

end WeightFiltrations

/-! ### Domain-authentic positive and negative witnesses on `Fin 2` -/

section FinTwoWitnesses

/-- Real-valued weight function on `Finset (Fin 2)` assigning `2` to `{0}` and `1` to every other
finite subset, violating face monotonicity along `{0} ⊆ {0, 1}` on
`⊤ : PreAbstractSimplicialComplex (Fin 2)`. -/
def finTwoNonMonotoneWeight (σ : Finset (Fin 2)) : ℝ :=
  if σ = {0} then 2 else 1

/-- Definitional unfolding of `PreAbstractSimplicialComplex.finTwoNonMonotoneWeight`. -/
lemma finTwoNonMonotoneWeight_def (σ : Finset (Fin 2)) :
    finTwoNonMonotoneWeight σ = if σ = {0} then 2 else 1 := rfl

/-- Positive witness: on the full precomplex `⊤ : PreAbstractSimplicialComplex (Fin 2)`, the
real-valued cardinality weight `σ ↦ (σ.card : ℝ)` satisfies `IsFaceMonotone`. -/
theorem isFaceMonotone_top_finTwo_card :
    (⊤ : PreAbstractSimplicialComplex (Fin 2)).IsFaceMonotone
      (fun σ : Finset (Fin 2) ↦ (σ.card : ℝ)) :=
  isFaceMonotone_card ⊤

/-- Negative witness: on the full precomplex `⊤ : PreAbstractSimplicialComplex (Fin 2)`,
`finTwoNonMonotoneWeight` fails `IsFaceMonotone` along `{0} ⊆ {0, 1}`. -/
theorem not_isFaceMonotone_top_finTwoNonMonotoneWeight :
    ¬ (⊤ : PreAbstractSimplicialComplex (Fin 2)).IsFaceMonotone finTwoNonMonotoneWeight := by
  intro hw
  have hmem : ({0, 1} : Finset (Fin 2)) ∈ (⊤ : PreAbstractSimplicialComplex (Fin 2)) :=
    ⟨0, by simp⟩
  have hsub : ({0} : Finset (Fin 2)) ⊆ {0, 1} := by decide
  have hle := hw hmem (Finset.singleton_nonempty 0) hsub
  have h0 : finTwoNonMonotoneWeight {0} = 2 := by simp [finTwoNonMonotoneWeight]
  have h01 : finTwoNonMonotoneWeight {0, 1} = 1 := by
    have hne : ({0, 1} : Finset (Fin 2)) ≠ {0} := by decide
    simp [finTwoNonMonotoneWeight, hne]
  rw [h0, h01] at hle
  norm_num at hle

/-- Combined positive and negative witness for `IsFaceMonotone` on
`⊤ : PreAbstractSimplicialComplex (Fin 2)`. -/
theorem exists_isFaceMonotone_and_not_isFaceMonotone_finTwo :
    (∃ w : Finset (Fin 2) → ℝ, (⊤ : PreAbstractSimplicialComplex (Fin 2)).IsFaceMonotone w) ∧
      ∃ w : Finset (Fin 2) → ℝ, ¬ (⊤ : PreAbstractSimplicialComplex (Fin 2)).IsFaceMonotone w :=
  ⟨⟨fun σ ↦ (σ.card : ℝ), isFaceMonotone_top_finTwo_card⟩,
    ⟨finTwoNonMonotoneWeight, not_isFaceMonotone_top_finTwoNonMonotoneWeight⟩⟩

end FinTwoWitnesses

end PreAbstractSimplicialComplex

end
