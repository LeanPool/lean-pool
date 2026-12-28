/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Copied from PaperLib, https://github.com/google-deepmind/formal-papers, tag v4.36.0,
commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
  `PaperLib/AlgebraicTopology/SimplicialComplex/Pseudomanifold.lean`.
Modified for Lean Pool: module paths. -/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure

/-!
# Combinatorial Pseudomanifolds, Boundary Subcomplexes, and Door-Counting Parity

Combinatorial weak and strong $d$-pseudomanifolds on `PreAbstractSimplicialComplex` and
`AbstractSimplicialComplex`, boundary subcomplexes $\partial_d K$, standard simplex balls and
simplex-boundary spheres, and codimension-one door-counting handshaking parity on finite weak
pseudomanifolds.

## Main declarations

- `PreAbstractSimplicialComplex.IsRidge`, `PreAbstractSimplicialComplex.incidentFacets`,
  `PreAbstractSimplicialComplex.IsWeakPseudomanifold`,
  `PreAbstractSimplicialComplex.IsBoundaryRidge`, `PreAbstractSimplicialComplex.IsInteriorRidge`:
  $d$-ridges, cardinal-safe `Set.encard` incident facet degrees, weak $d$-pseudomanifolds, and the
  boundary--interior dichotomy.
- `PreAbstractSimplicialComplex.pseudomanifoldBoundary`,
  `PreAbstractSimplicialComplex.IsClosedWeakPseudomanifold`,
  `PreAbstractSimplicialComplex.RidgeAdjacent`, `PreAbstractSimplicialComplex.IsPseudomanifold`:
  boundary precomplex $\partial_d K$, closed weak pseudomanifolds, ridge adjacency without
  `[DecidableEq ι]`, strong $d$-pseudomanifolds, and standard ball and sphere models.
- `AbstractSimplicialComplex.IsWeakPseudomanifold`, `AbstractSimplicialComplex.IsPseudomanifold`,
  `AbstractSimplicialComplex.pseudomanifoldBoundary`,
  `AbstractSimplicialComplex.IsClosedWeakPseudomanifold`,
  `AbstractSimplicialComplex.IsInteriorRidge`, `AbstractSimplicialComplex.IsBoundaryRidge`:
  abstract simplicial complex lifts, `standardSuccSimplexBoundary d` sphere models, and
  `[Nontrivial]` separation witnesses.
- `PreAbstractSimplicialComplex.facetDoors`,
  `PreAbstractSimplicialComplex.finsum_ncard_facetDoors_eq`,
  `PreAbstractSimplicialComplex.ncard_odd_facetDoors_mod_two_eq`,
  `PreAbstractSimplicialComplex.odd_ncard_odd_facetDoors_iff`,
  `PreAbstractSimplicialComplex.exists_facet_odd_ncard_facetDoors`: facet--ridge handshaking sum
  and modulo-two door-counting parity on finite weak pseudomanifolds.
-/

public section

namespace PreAbstractSimplicialComplex
section Definitions

variable {ι : Type*}

/-- A $d$-ridge of a simplicial precomplex $K$ is a face $\rho \in K$ of cardinality $d$. -/
def IsRidge (K : PreAbstractSimplicialComplex ι) (d : ℕ) (ρ : Finset ι) : Prop :=
  ρ ∈ K ∧ ρ.card = d

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsRidge`. -/
theorem isRidge_def (K : PreAbstractSimplicialComplex ι) (d : ℕ) (ρ : Finset ι) :
    K.IsRidge d ρ ↔ ρ ∈ K ∧ ρ.card = d := by rfl

/-- Characterization of `K.IsRidge d ρ`: `ρ` is a face of `K` of cardinality `d`. -/
@[simp, grind =]
theorem isRidge_iff {K : PreAbstractSimplicialComplex ι} {d : ℕ} {ρ : Finset ι} :
    K.IsRidge d ρ ↔ ρ ∈ K ∧ ρ.card = d := by rfl

/-- Every $d$-ridge of a simplicial precomplex forces $1 \le d$, since faces are nonempty. -/
theorem IsRidge.one_le {K : PreAbstractSimplicialComplex ι} {d : ℕ} {ρ : Finset ι}
    (h : K.IsRidge d ρ) : 1 ≤ d := by
  have := Finset.card_pos.mpr (K.isRelLowerSet_faces h.1).1; have := h.2; omega

/-- No simplicial precomplex has a $0$-ridge. -/
theorem not_isRidge_zero (K : PreAbstractSimplicialComplex ι) (ρ : Finset ι) :
    ¬ K.IsRidge 0 ρ := fun h ↦ Nat.not_succ_le_zero 0 h.one_le

/-- The set $\mathrm{Inc}_d(K, \rho)$ of $d$-simplices ($\lvert\sigma\rvert = d + 1$) of $K$
containing $\rho$. -/
def incidentFacets (K : PreAbstractSimplicialComplex ι) (d : ℕ) (ρ : Finset ι) : Set (Finset ι) :=
  {σ : Finset ι | σ ∈ K ∧ ρ ⊆ σ ∧ σ.card = d + 1}

/-- Definitional equation for `PreAbstractSimplicialComplex.incidentFacets`. -/
theorem incidentFacets_def (K : PreAbstractSimplicialComplex ι) (d : ℕ) (ρ : Finset ι) :
    K.incidentFacets d ρ = {σ : Finset ι | σ ∈ K ∧ ρ ⊆ σ ∧ σ.card = d + 1} := by rfl

/-- Membership in `K.incidentFacets d ρ`: `σ` is a $d$-simplex of `K` containing `ρ`. -/
@[simp, grind =]
theorem mem_incidentFacets_iff {K : PreAbstractSimplicialComplex ι} {d : ℕ} {ρ σ : Finset ι} :
    σ ∈ K.incidentFacets d ρ ↔ σ ∈ K ∧ ρ ⊆ σ ∧ σ.card = d + 1 := by rfl

/-- When $K$ has finitely many faces, every incident $d$-facet set is finite. -/
theorem finite_incidentFacets_of_finite_faces {K : PreAbstractSimplicialComplex ι}
    (hfin : K.faces.Finite) (d : ℕ) (ρ : Finset ι) :
    (K.incidentFacets d ρ).Finite := hfin.subset fun _ h ↦ h.1

/-- A simplicial precomplex $K$ is a weak $d$-pseudomanifold if $K$ is pure of dimension $d$ and
every $d$-ridge $\rho \in K$ belongs to at most two $d$-simplices of $K$ (via `Set.encard`). -/
def IsWeakPseudomanifold (K : PreAbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  K.IsPure d ∧ ∀ ⦃ρ : Finset ι⦄, K.IsRidge d ρ → (K.incidentFacets d ρ).encard ≤ 2

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsWeakPseudomanifold`. -/
theorem isWeakPseudomanifold_def (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    K.IsWeakPseudomanifold d ↔
      (K.IsPure d ∧ ∀ ⦃ρ : Finset ι⦄, K.IsRidge d ρ → (K.incidentFacets d ρ).encard ≤ 2) := by rfl

/-- Characterization of `K.IsWeakPseudomanifold d`: `K` is pure of dimension `d` and every
$d$-ridge has at most two incident $d$-simplices. -/
@[simp, grind =]
theorem isWeakPseudomanifold_iff {K : PreAbstractSimplicialComplex ι} {d : ℕ} :
    K.IsWeakPseudomanifold d ↔
      K.IsPure d ∧ ∀ ⦃ρ : Finset ι⦄, K.IsRidge d ρ → (K.incidentFacets d ρ).encard ≤ 2 := by rfl

/-- Every weak $d$-pseudomanifold is pure of dimension $d$. -/
theorem IsWeakPseudomanifold.isPure {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (h : K.IsWeakPseudomanifold d) : K.IsPure d := h.1

/-- On a finite-face precomplex, `IsWeakPseudomanifold` is equivalent to
`(K.incidentFacets d ρ).ncard ≤ 2` on all $d$-ridges. -/
theorem isWeakPseudomanifold_iff_ncard_of_finite {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hfin : K.faces.Finite) :
    K.IsWeakPseudomanifold d ↔
      K.IsPure d ∧ ∀ ⦃ρ : Finset ι⦄, K.IsRidge d ρ → (K.incidentFacets d ρ).ncard ≤ 2 := by
  refine and_congr_right fun _ ↦ forall_congr' fun ρ ↦ imp_congr_right fun _ ↦ ?_
  rw [← (finite_incidentFacets_of_finite_faces hfin d ρ).cast_ncard_eq]; exact_mod_cast Iff.rfl

/-- A boundary $d$-ridge of $K$ is a $d$-ridge contained in exactly one $d$-simplex of $K$. -/
def IsBoundaryRidge (K : PreAbstractSimplicialComplex ι) (d : ℕ) (ρ : Finset ι) : Prop :=
  K.IsRidge d ρ ∧ (K.incidentFacets d ρ).encard = 1

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsBoundaryRidge`. -/
theorem isBoundaryRidge_def (K : PreAbstractSimplicialComplex ι) (d : ℕ) (ρ : Finset ι) :
    K.IsBoundaryRidge d ρ ↔ K.IsRidge d ρ ∧ (K.incidentFacets d ρ).encard = 1 := by rfl

/-- Characterization of `K.IsBoundaryRidge d ρ`: `ρ` is a $d$-ridge with exactly one incident
$d$-simplex. -/
@[simp, grind =]
theorem isBoundaryRidge_iff {K : PreAbstractSimplicialComplex ι} {d : ℕ} {ρ : Finset ι} :
    K.IsBoundaryRidge d ρ ↔ K.IsRidge d ρ ∧ (K.incidentFacets d ρ).encard = 1 := by rfl

/-- A $d$-ridge is a boundary ridge if and only if it belongs to a unique $d$-simplex of $K$. -/
theorem isBoundaryRidge_iff_existsUnique {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    {ρ : Finset ι} :
    K.IsBoundaryRidge d ρ ↔ K.IsRidge d ρ ∧ ∃! σ, σ ∈ K.incidentFacets d ρ := by
  rw [isBoundaryRidge_iff, Set.encard_eq_one]
  refine and_congr_right fun _ ↦ ⟨fun ⟨σ, hσ⟩ ↦
    ⟨σ, hσ ▸ Set.mem_singleton σ, fun τ hτ ↦ Set.mem_singleton_iff.mp (hσ ▸ hτ)⟩,
    fun ⟨σ, hσ, huniq⟩ ↦ ⟨σ, Set.Subset.antisymm
      (fun τ hτ ↦ Set.mem_singleton_iff.mpr (huniq τ hτ)) (Set.singleton_subset_iff.mpr hσ)⟩⟩

/-- On a finite-face precomplex, boundary $d$-ridges are characterized by
`(K.incidentFacets d ρ).ncard = 1`. -/
theorem isBoundaryRidge_iff_ncard_of_finite {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    {ρ : Finset ι} (hfin : K.faces.Finite) :
    K.IsBoundaryRidge d ρ ↔ K.IsRidge d ρ ∧ (K.incidentFacets d ρ).ncard = 1 := by
  rw [isBoundaryRidge_iff, ← (finite_incidentFacets_of_finite_faces hfin d ρ).cast_ncard_eq]
  exact_mod_cast Iff.rfl

/-- An interior $d$-ridge of $K$ is a $d$-ridge contained in exactly two $d$-simplices of $K$. -/
def IsInteriorRidge (K : PreAbstractSimplicialComplex ι) (d : ℕ) (ρ : Finset ι) : Prop :=
  K.IsRidge d ρ ∧ (K.incidentFacets d ρ).encard = 2

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsInteriorRidge`. -/
theorem isInteriorRidge_def (K : PreAbstractSimplicialComplex ι) (d : ℕ) (ρ : Finset ι) :
    K.IsInteriorRidge d ρ ↔ K.IsRidge d ρ ∧ (K.incidentFacets d ρ).encard = 2 := by rfl

/-- Characterization of `K.IsInteriorRidge d ρ`: `ρ` is a $d$-ridge with exactly two incident
$d$-simplices. -/
@[simp, grind =]
theorem isInteriorRidge_iff {K : PreAbstractSimplicialComplex ι} {d : ℕ} {ρ : Finset ι} :
    K.IsInteriorRidge d ρ ↔ K.IsRidge d ρ ∧ (K.incidentFacets d ρ).encard = 2 := by rfl

/-- A $d$-ridge is an interior ridge if and only if its incident $d$-facet set consists of two
distinct $d$-simplices. -/
theorem isInteriorRidge_iff_exists_pair {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    {ρ : Finset ι} :
    K.IsInteriorRidge d ρ ↔
      K.IsRidge d ρ ∧ ∃ σ₁ σ₂, σ₁ ≠ σ₂ ∧ K.incidentFacets d ρ = {σ₁, σ₂} := by
  rw [isInteriorRidge_iff, Set.encard_eq_two]

/-- On a finite-face precomplex, interior $d$-ridges are characterized by
`(K.incidentFacets d ρ).ncard = 2`. -/
theorem isInteriorRidge_iff_ncard_of_finite {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    {ρ : Finset ι} (hfin : K.faces.Finite) :
    K.IsInteriorRidge d ρ ↔ K.IsRidge d ρ ∧ (K.incidentFacets d ρ).ncard = 2 := by
  rw [isInteriorRidge_iff, ← (finite_incidentFacets_of_finite_faces hfin d ρ).cast_ncard_eq]
  exact_mod_cast Iff.rfl

/-- Boundary $d$-ridges and interior $d$-ridges are disjoint. -/
theorem IsBoundaryRidge.not_isInteriorRidge {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    {ρ : Finset ι} (h : K.IsBoundaryRidge d ρ) : ¬ K.IsInteriorRidge d ρ := by
  intro hint; exact absurd (h.2.symm.trans hint.2) (by decide)

/-- Interior $d$-ridges and boundary $d$-ridges are disjoint. -/
theorem IsInteriorRidge.not_isBoundaryRidge {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    {ρ : Finset ι} (h : K.IsInteriorRidge d ρ) : ¬ K.IsBoundaryRidge d ρ :=
  fun hb ↦ hb.not_isInteriorRidge h

/-- The $d$-dimensional pseudomanifold boundary $\partial_d K$ of a simplicial precomplex $K$,
consisting of all nonempty subsets of boundary $d$-ridges of $K$. -/
def pseudomanifoldBoundary (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    PreAbstractSimplicialComplex ι where
  faces := {τ : Finset ι | τ.Nonempty ∧ ∃ ρ, K.IsBoundaryRidge d ρ ∧ τ ⊆ ρ}
  isRelLowerSet_faces := fun {_} ⟨hτ, ρ, hρ, hτρ⟩ ↦
    ⟨hτ, fun _ hωτ hω ↦ ⟨hω, ρ, hρ, hωτ.trans hτρ⟩⟩

/-- Definitional equation for the face set of
`PreAbstractSimplicialComplex.pseudomanifoldBoundary`. -/
theorem pseudomanifoldBoundary_def (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    (K.pseudomanifoldBoundary d).faces =
      {τ : Finset ι | τ.Nonempty ∧ ∃ ρ, K.IsBoundaryRidge d ρ ∧ τ ⊆ ρ} := by rfl

/-- Membership in `K.pseudomanifoldBoundary d`: a finite set `τ` is a face iff it is nonempty and
contained in some boundary $d$-ridge of `K`. -/
@[simp, grind =]
theorem mem_pseudomanifoldBoundary_iff {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    {τ : Finset ι} :
    τ ∈ K.pseudomanifoldBoundary d ↔ τ.Nonempty ∧ ∃ ρ, K.IsBoundaryRidge d ρ ∧ τ ⊆ ρ := by rfl

/-- The pseudomanifold boundary $\partial_d K$ is empty if and only if $K$ has no boundary
$d$-ridges. -/
theorem pseudomanifoldBoundary_eq_bot_iff {K : PreAbstractSimplicialComplex ι} {d : ℕ} :
    K.pseudomanifoldBoundary d = ⊥ ↔ ∀ ρ, ¬ K.IsBoundaryRidge d ρ :=
  ⟨fun hbot ρ hρ ↦ by
    have hmem : ρ ∈ K.pseudomanifoldBoundary d :=
      ⟨(K.isRelLowerSet_faces hρ.1.1).1, ρ, hρ, Finset.Subset.rfl⟩
    rw [hbot] at hmem; exact hmem.elim,
   fun hno ↦ eq_bot_iff.mpr fun τ hτ ↦ by
    obtain ⟨-, ρ, hρ, -⟩ := mem_pseudomanifoldBoundary_iff.mp hτ; exact (hno ρ hρ).elim⟩

/-- A simplicial precomplex $K$ is a closed weak $d$-pseudomanifold if it is a weak
$d$-pseudomanifold with empty pseudomanifold boundary $\partial_d K = \bot$. -/
def IsClosedWeakPseudomanifold (K : PreAbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  K.IsWeakPseudomanifold d ∧ K.pseudomanifoldBoundary d = ⊥

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsClosedWeakPseudomanifold`. -/
theorem isClosedWeakPseudomanifold_def (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    K.IsClosedWeakPseudomanifold d ↔
      (K.IsWeakPseudomanifold d ∧ K.pseudomanifoldBoundary d = ⊥) := by rfl

/-- Characterization of `K.IsClosedWeakPseudomanifold d`: `K` is a weak $d$-pseudomanifold with
empty pseudomanifold boundary. -/
@[simp, grind =]
theorem isClosedWeakPseudomanifold_iff {K : PreAbstractSimplicialComplex ι} {d : ℕ} :
    K.IsClosedWeakPseudomanifold d ↔
      K.IsWeakPseudomanifold d ∧ K.pseudomanifoldBoundary d = ⊥ := by rfl

/-- Two finite sets $\sigma_1, \sigma_2$ are $d$-ridge-adjacent if $\sigma_1 \neq \sigma_2$ and
their intersection has cardinality $d$ (via `Set.ncard` on `Set ι` to avoid `[DecidableEq ι]`). -/
def RidgeAdjacent (d : ℕ) (σ₁ σ₂ : Finset ι) : Prop :=
  σ₁ ≠ σ₂ ∧ ((σ₁ : Set ι) ∩ (σ₂ : Set ι)).ncard = d

/-- Definitional characterization of `PreAbstractSimplicialComplex.RidgeAdjacent`. -/
theorem ridgeAdjacent_def (d : ℕ) (σ₁ σ₂ : Finset ι) :
    RidgeAdjacent d σ₁ σ₂ ↔ σ₁ ≠ σ₂ ∧ ((σ₁ : Set ι) ∩ (σ₂ : Set ι)).ncard = d := by rfl

/-- Characterization of `RidgeAdjacent d σ₁ σ₂`: `σ₁ ≠ σ₂` and the set intersection of `σ₁` and
`σ₂` has `Set.ncard` equal to `d`. -/
@[simp, grind =]
theorem ridgeAdjacent_iff {d : ℕ} {σ₁ σ₂ : Finset ι} :
    RidgeAdjacent d σ₁ σ₂ ↔ σ₁ ≠ σ₂ ∧ ((σ₁ : Set ι) ∩ (σ₂ : Set ι)).ncard = d := by rfl

/-- Over `[DecidableEq ι]`, `RidgeAdjacent d σ₁ σ₂` is equivalent to
`σ₁ ≠ σ₂ ∧ (σ₁ ∩ σ₂).card = d`. -/
theorem ridgeAdjacent_iff_card_inter [DecidableEq ι] {d : ℕ} {σ₁ σ₂ : Finset ι} :
    RidgeAdjacent d σ₁ σ₂ ↔ σ₁ ≠ σ₂ ∧ (σ₁ ∩ σ₂).card = d := by
  rw [ridgeAdjacent_iff, ← Finset.coe_inter, Set.ncard_coe_finset]

/-- Ridge adjacency is symmetric. -/
theorem RidgeAdjacent.symm {d : ℕ} {σ₁ σ₂ : Finset ι} (h : RidgeAdjacent d σ₁ σ₂) :
    RidgeAdjacent d σ₂ σ₁ := ⟨h.1.symm, Set.inter_comm (σ₂ : Set ι) (σ₁ : Set ι) ▸ h.2⟩

/-- A simplicial precomplex $K$ is a (strong) $d$-pseudomanifold if it is a weak $d$-pseudomanifold
and any two $d$-simplices of $K$ are joined by a finite gallery of ridge-adjacent $d$-simplices in
$K$. -/
def IsPseudomanifold (K : PreAbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  K.IsWeakPseudomanifold d ∧
    ∀ σ₁ σ₂ : {σ : Finset ι // σ ∈ K ∧ σ.card = d + 1},
      Relation.ReflTransGen (fun τ₁ τ₂ ↦ RidgeAdjacent d τ₁.1 τ₂.1) σ₁ σ₂

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsPseudomanifold`. -/
theorem isPseudomanifold_def (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    K.IsPseudomanifold d ↔
      (K.IsWeakPseudomanifold d ∧
        ∀ σ₁ σ₂ : {σ : Finset ι // σ ∈ K ∧ σ.card = d + 1},
          Relation.ReflTransGen (fun τ₁ τ₂ ↦ RidgeAdjacent d τ₁.1 τ₂.1) σ₁ σ₂) := by rfl

/-- Characterization of `K.IsPseudomanifold d`: `K` is a weak $d$-pseudomanifold whose
$d$-simplices are strongly connected via $d$-ridge adjacency. -/
@[simp, grind =]
theorem isPseudomanifold_iff {K : PreAbstractSimplicialComplex ι} {d : ℕ} :
    K.IsPseudomanifold d ↔
      K.IsWeakPseudomanifold d ∧
        ∀ σ₁ σ₂ : {σ : Finset ι // σ ∈ K ∧ σ.card = d + 1},
          Relation.ReflTransGen (fun τ₁ τ₂ ↦ RidgeAdjacent d τ₁.1 τ₂.1) σ₁ σ₂ := by rfl

/-- Every (strong) $d$-pseudomanifold is a weak $d$-pseudomanifold. -/
theorem IsPseudomanifold.isWeakPseudomanifold {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (h : K.IsPseudomanifold d) : K.IsWeakPseudomanifold d := h.1

/-- Every $d$-ridge of a weak $d$-pseudomanifold belongs to at least one and at most two
$d$-simplices. -/
theorem IsWeakPseudomanifold.encard_incidentFacets_bounds {K : PreAbstractSimplicialComplex ι}
    {d : ℕ} {ρ : Finset ι} (hK : K.IsWeakPseudomanifold d) (hρ : K.IsRidge d ρ) :
    1 ≤ (K.incidentFacets d ρ).encard ∧ (K.incidentFacets d ρ).encard ≤ 2 := by
  obtain ⟨σ, hσ, hρσ, hcard⟩ := hK.isPure.exists_coface hρ.1
  exact ⟨Set.one_le_encard_iff_nonempty.mpr ⟨σ, hσ, hρσ, hcard⟩, hK.2 hρ⟩

/-- Every $d$-ridge of a weak $d$-pseudomanifold is either a boundary ridge or an interior ridge. -/
theorem IsWeakPseudomanifold.isBoundaryRidge_or_isInteriorRidge
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} {ρ : Finset ι}
    (hK : K.IsWeakPseudomanifold d) (hρ : K.IsRidge d ρ) :
    K.IsBoundaryRidge d ρ ∨ K.IsInteriorRidge d ρ := by
  obtain ⟨hle1, hle2⟩ := hK.encard_incidentFacets_bounds hρ
  obtain ⟨-, n, hn, hnle⟩ := (Set.encard_le_coe_iff (k := 2)).mp hle2
  have hn1 : 1 ≤ n := by rw [hn] at hle1; exact_mod_cast hle1
  rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
  · exact Or.inl ⟨hρ, hn⟩
  · exact Or.inr ⟨hρ, hn⟩

/-- In a weak $d$-pseudomanifold, a finite set is a boundary $d$-ridge if and only if it is a
$d$-ridge that is not an interior $d$-ridge. -/
theorem IsWeakPseudomanifold.isBoundaryRidge_iff_not_isInteriorRidge
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} {ρ : Finset ι} (hK : K.IsWeakPseudomanifold d) :
    K.IsBoundaryRidge d ρ ↔ K.IsRidge d ρ ∧ ¬ K.IsInteriorRidge d ρ :=
  ⟨fun hb ↦ ⟨hb.1, hb.not_isInteriorRidge⟩,
   fun ⟨hρ, hni⟩ ↦ (hK.isBoundaryRidge_or_isInteriorRidge hρ).resolve_right hni⟩

/-- In a weak $d$-pseudomanifold, a finite set is an interior $d$-ridge if and only if it is a
$d$-ridge that is not a boundary $d$-ridge. -/
theorem IsWeakPseudomanifold.isInteriorRidge_iff_not_isBoundaryRidge
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} {ρ : Finset ι} (hK : K.IsWeakPseudomanifold d) :
    K.IsInteriorRidge d ρ ↔ K.IsRidge d ρ ∧ ¬ K.IsBoundaryRidge d ρ :=
  ⟨fun hi ↦ ⟨hi.1, hi.not_isBoundaryRidge⟩,
   fun ⟨hρ, hnb⟩ ↦ (hK.isBoundaryRidge_or_isInteriorRidge hρ).resolve_left hnb⟩

/-- The pseudomanifold boundary $\partial_d K$ is a subcomplex of $K$. -/
theorem pseudomanifoldBoundary_le (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    K.pseudomanifoldBoundary d ≤ K :=
  fun _ ⟨hτ, _, hρ, hτρ⟩ ↦ (K.isRelLowerSet_faces hρ.1.1).2 hτρ hτ

/-- For $1 \le d$, the pseudomanifold boundary $\partial_d K$ is pure of dimension $d - 1$. -/
theorem isPure_pseudomanifoldBoundary (K : PreAbstractSimplicialComplex ι) {d : ℕ} (hd : 1 ≤ d) :
    (K.pseudomanifoldBoundary d).IsPure (d - 1) :=
  isPure_iff.mpr fun _ hτ ↦ by
    obtain ⟨-, ρ, hρ, hτρ⟩ := mem_pseudomanifoldBoundary_iff.mp hτ
    exact ⟨ρ, mem_pseudomanifoldBoundary_iff.mpr
      ⟨(K.isRelLowerSet_faces hρ.1.1).1, ρ, hρ, Finset.Subset.rfl⟩, hτρ,
      by have := hρ.1.2; omega⟩

/-- For any finite set $V$ of cardinality $d + 1$, the simplex $\Delta(V)$ is a (strong)
$d$-pseudomanifold. -/
theorem isPseudomanifold_simplex {V : Finset ι} {d : ℕ} (hV : V.card = d + 1) :
    (simplex V).IsPseudomanifold d := by
  have huniq : ∀ {σ : Finset ι}, σ ∈ simplex V → σ.card = d + 1 → σ = V := fun hσ hcard ↦
    Finset.eq_of_subset_of_card_le (mem_simplex.mp hσ).2 (by omega)
  refine ⟨⟨isPure_simplex hV, fun ρ _ ↦ ?_⟩, fun σ₁ σ₂ ↦ ?_⟩
  · have hsub : (simplex V).incidentFacets d ρ ⊆ {V} := fun σ hσ ↦
      Set.mem_singleton_iff.mpr (huniq hσ.1 hσ.2.2)
    exact (Set.encard_mono hsub).trans (by simp)
  · exact Subtype.ext ((huniq σ₁.2.1 σ₁.2.2).trans (huniq σ₂.2.1 σ₂.2.2).symm) ▸
      Relation.ReflTransGen.refl

/-- For $1 \le d$ and $\lvert V \rvert = d + 1$, the pseudomanifold boundary of $\Delta(V)$
coincides with the simplex boundary $\partial\Delta(V)$. -/
theorem pseudomanifoldBoundary_simplex {V : Finset ι} {d : ℕ} (hd : 1 ≤ d)
    (hV : V.card = d + 1) :
    (simplex V).pseudomanifoldBoundary d = simplexBoundary V := by
  classical
  refine SetLike.ext fun τ ↦ ?_
  rw [mem_pseudomanifoldBoundary_iff, mem_simplexBoundary]
  refine ⟨fun ⟨hτ, ρ, hρ, hτρ⟩ ↦ ⟨hτ, hτρ.trans_ssubset (Finset.ssubset_iff_subset_ne.mpr
    ⟨(mem_simplex.mp hρ.1.1).2, fun h ↦ by have := h ▸ hρ.1.2; omega⟩)⟩, fun ⟨hτ, hτV⟩ ↦ ?_⟩
  obtain ⟨ρ, hτρ, hρV, hρcard⟩ := Finset.exists_subsuperset_card_eq (n := d) hτV.subset
    (by have := Finset.card_lt_card hτV; omega) (by omega)
  have hinc : (simplex V).incidentFacets d ρ = {V} := by
    ext σ; rw [mem_incidentFacets_iff, Set.mem_singleton_iff]
    refine ⟨fun hσ ↦ Finset.eq_of_subset_of_card_le (mem_simplex.mp hσ.1).2 (by omega), ?_⟩
    rintro rfl; exact ⟨self_mem_simplex.mpr (Finset.card_pos.mp (by omega)), hρV, hV⟩
  exact ⟨hτ, ρ, ⟨⟨mem_simplex.mpr ⟨Finset.card_pos.mp (by omega), hρV⟩, hρcard⟩,
    by simp [hinc]⟩, hτρ⟩

private lemma incidentFacets_simplexBoundary_encard {W : Finset ι} {d : ℕ}
    (hW : W.card = d + 2) {ρ : Finset ι} (hρ : (simplexBoundary W).IsRidge d ρ) :
    ((simplexBoundary W).incidentFacets d ρ).encard = 2 := by
  classical
  have hd : 1 ≤ d := hρ.one_le
  have hρW : ρ ⊆ W := (mem_simplexBoundary.mp hρ.1).2.subset
  obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp
    (by rw [Finset.card_sdiff_of_subset hρW, hW, hρ.2]; omega : (W \ ρ).card = 2)
  have huW : u ∈ W := (Finset.mem_sdiff.mp (huv_eq ▸ Finset.mem_insert_self u {v})).1
  suffices hset : (simplexBoundary W).incidentFacets d ρ = {W.erase u, W.erase v} by
    rw [hset, Set.encard_pair (fun h ↦ huv ((Finset.erase_inj W huW).mp h))]
  ext σ; rw [mem_incidentFacets_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hσ, hρσ, hσcard⟩
    have hσW : σ ⊆ W := (mem_simplexBoundary.mp hσ).2.subset
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp
      (by rw [Finset.card_sdiff_of_subset hσW, hW, hσcard]; omega : (W \ σ).card = 1)
    have hx_mem : x ∈ W \ σ := hx.symm ▸ Finset.mem_singleton_self x
    obtain ⟨hxW, hxσ⟩ := Finset.mem_sdiff.mp hx_mem
    have hσ_eq : σ = W.erase x := Finset.eq_of_subset_of_card_le
      (fun y hy ↦ Finset.mem_erase.mpr ⟨fun hyx ↦ hxσ (hyx ▸ hy), hσW hy⟩)
      (by rw [Finset.card_erase_of_mem hxW, hW]; omega)
    rcases Finset.mem_insert.mp
        (huv_eq ▸ Finset.sdiff_subset_sdiff Finset.Subset.rfl hρσ hx_mem) with rfl | hxv
    · exact Or.inl hσ_eq
    · exact Or.inr (Finset.mem_singleton.mp hxv ▸ hσ_eq)
  · have hmem_erase : ∀ {z : ι}, z ∈ W \ ρ →
        W.erase z ∈ simplexBoundary W ∧ ρ ⊆ W.erase z ∧ (W.erase z).card = d + 1 := by
      intro z hz; obtain ⟨hzW, hzρ⟩ := Finset.mem_sdiff.mp hz
      have hcard : (W.erase z).card = d + 1 := by rw [Finset.card_erase_of_mem hzW, hW]; omega
      exact ⟨mem_simplexBoundary.mpr ⟨Finset.card_pos.mp (by omega), Finset.erase_ssubset hzW⟩,
        fun y hy ↦ Finset.mem_erase.mpr ⟨fun hyz ↦ hzρ (hyz ▸ hy), hρW hy⟩, hcard⟩
    rintro (rfl | rfl)
    · exact hmem_erase (huv_eq ▸ Finset.mem_insert_self u {v})
    · exact hmem_erase (huv_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))

/-- For any finite set $W$ of cardinality $d + 2$, the simplex boundary $\partial\Delta(W)$ is a
(strong) $d$-pseudomanifold. -/
theorem isPseudomanifold_simplexBoundary {W : Finset ι} {d : ℕ} (hW : W.card = d + 2) :
    (simplexBoundary W).IsPseudomanifold d := by
  classical
  refine ⟨⟨isPure_simplexBoundary hW, fun ρ hρ ↦ ?_⟩, fun σ₁ σ₂ ↦ ?_⟩
  · rw [incidentFacets_simplexBoundary_encard hW hρ]
  · by_cases h12 : σ₁ = σ₂
    · exact h12 ▸ Relation.ReflTransGen.refl
    · have hne : σ₁.1 ≠ σ₂.1 := fun h ↦ h12 (Subtype.ext h)
      refine Relation.ReflTransGen.single (ridgeAdjacent_iff_card_inter.mpr ⟨hne, ?_⟩)
      have hunion_le : (σ₁.1 ∪ σ₂.1).card ≤ d + 2 := hW ▸ Finset.card_le_card
        (Finset.union_subset (mem_simplexBoundary.mp σ₁.2.1).2.subset
          (mem_simplexBoundary.mp σ₂.2.1).2.subset)
      have hunion_gt : d + 1 < (σ₁.1 ∪ σ₂.1).card := by
        by_contra hnot
        have hsub : σ₁.1 = σ₁.1 ∪ σ₂.1 := Finset.eq_of_subset_of_card_le Finset.subset_union_left
          (by rw [σ₁.2.2]; omega)
        exact hne (Finset.eq_of_subset_of_card_le (hsub ▸ Finset.subset_union_right)
          (by rw [σ₁.2.2, σ₂.2.2])).symm
      have hinter := Finset.card_union_add_card_inter σ₁.1 σ₂.1
      rw [σ₁.2.2, σ₂.2.2] at hinter; omega

/-- For any finite set $W$ of cardinality $d + 2$, the simplex boundary $\partial\Delta(W)$ has
empty pseudomanifold boundary $\partial_d(\partial\Delta(W)) = \bot$. -/
theorem pseudomanifoldBoundary_simplexBoundary {W : Finset ι} {d : ℕ} (hW : W.card = d + 2) :
    (simplexBoundary W).pseudomanifoldBoundary d = ⊥ := by
  refine pseudomanifoldBoundary_eq_bot_iff.mpr fun ρ hρ ↦ ?_
  exact absurd (hρ.2.symm.trans (incidentFacets_simplexBoundary_encard hW hρ.1)) (by decide)

/-- For any finite set $W$ of cardinality $d + 2$, the simplex boundary $\partial\Delta(W)$ is a
closed weak $d$-pseudomanifold. -/
theorem isClosedWeakPseudomanifold_simplexBoundary {W : Finset ι} {d : ℕ} (hW : W.card = d + 2) :
    (simplexBoundary W).IsClosedWeakPseudomanifold d :=
  ⟨(isPseudomanifold_simplexBoundary hW).isWeakPseudomanifold,
    pseudomanifoldBoundary_simplexBoundary hW⟩

/-- The set of $d$-element subsets of $\sigma$ satisfying a ridge predicate $D$. -/
def facetDoors (D : Finset ι → Prop) (d : ℕ) (σ : Finset ι) : Set (Finset ι) :=
  {ρ : Finset ι | ρ ⊆ σ ∧ ρ.card = d ∧ D ρ}

/-- Definitional equation for `PreAbstractSimplicialComplex.facetDoors`. -/
theorem facetDoors_def (D : Finset ι → Prop) (d : ℕ) (σ : Finset ι) :
    facetDoors D d σ = {ρ : Finset ι | ρ ⊆ σ ∧ ρ.card = d ∧ D ρ} := by rfl

/-- Membership in `facetDoors D d σ`: `ρ` is a `d`-element subset of `σ` satisfying `D ρ`. -/
@[simp, grind =]
theorem mem_facetDoors_iff {D : Finset ι → Prop} {d : ℕ} {σ ρ : Finset ι} :
    ρ ∈ facetDoors D d σ ↔ ρ ⊆ σ ∧ ρ.card = d ∧ D ρ := by rfl

/-- For every finite set $\sigma$, `facetDoors D d σ` is finite. -/
theorem finite_facetDoors (D : Finset ι → Prop) (d : ℕ) (σ : Finset ι) :
    (facetDoors D d σ).Finite :=
  σ.powerset.finite_toSet.subset fun _ h ↦ Finset.mem_powerset.mpr h.1

private lemma finsum_facets_eq {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hfin : K.faces.Finite) (f : Finset ι → ℕ) :
    (∑ᶠ σ : {σ : Finset ι // σ ∈ K ∧ σ.card = d + 1}, f σ.1) =
      ∑ σ ∈ hfin.toFinset.filter (fun σ ↦ σ.card = d + 1), f σ := by
  classical
  let facets := hfin.toFinset.filter (fun σ ↦ σ.card = d + 1)
  let eFacet : {σ : Finset ι // σ ∈ K ∧ σ.card = d + 1} ≃ {σ : Finset ι // σ ∈ facets} :=
    { toFun := fun σ ↦ ⟨σ.1, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr σ.2.1, σ.2.2⟩⟩
      invFun := fun σ ↦ ⟨σ.1, hfin.mem_toFinset.mp (Finset.mem_filter.mp σ.2).1,
        (Finset.mem_filter.mp σ.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let _ : Fintype {σ : Finset ι // σ ∈ K ∧ σ.card = d + 1} := Fintype.ofEquiv _ eFacet.symm
  rw [finsum_eq_sum_of_fintype]
  exact (Fintype.sum_equiv eFacet (fun σ ↦ f σ.1) (fun σ ↦ f σ.1) (fun _ ↦ rfl)).trans
    (by rw [Finset.univ_eq_attach, Finset.sum_attach facets f])

/-- Facet--ridge door-counting handshaking identity: on a finite weak $d$-pseudomanifold ($1 \le d$)
and for any predicate $D$ on finite vertex subsets, summing the number of $D$-doors over all
$d$-simplices of $K$ equals twice the number of interior $D$-ridges plus the number of boundary
$D$-ridges. -/
theorem finsum_ncard_facetDoors_eq {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hd : 1 ≤ d) (hK : K.IsWeakPseudomanifold d) (hfin : K.faces.Finite)
    (D : Finset ι → Prop) :
    (∑ᶠ σ : {σ : Finset ι // σ ∈ K ∧ σ.card = d + 1}, Set.ncard (facetDoors D d σ.1)) =
      2 * Set.ncard {ρ : Finset ι | K.IsInteriorRidge d ρ ∧ D ρ} +
        Set.ncard {ρ : Finset ι | K.IsBoundaryRidge d ρ ∧ D ρ} := by
  classical
  let F := hfin.toFinset
  let facets := F.filter fun σ ↦ σ.card = d + 1
  let ridges := F.filter fun ρ ↦ ρ.card = d ∧ D ρ
  let intR := F.filter fun ρ ↦ K.IsInteriorRidge d ρ ∧ D ρ
  let bdryR := F.filter fun ρ ↦ K.IsBoundaryRidge d ρ ∧ D ρ
  have hmemF : ∀ {τ : Finset ι}, τ ∈ F ↔ τ ∈ K := fun {τ} ↦ hfin.mem_toFinset
  have hlhs : (∑ᶠ σ : {σ : Finset ι // σ ∈ K ∧ σ.card = d + 1}, Set.ncard (facetDoors D d σ.1)) =
      ∑ σ ∈ facets, ((σ.powersetCard d).filter D).card := by
    rw [finsum_facets_eq hfin (fun σ ↦ Set.ncard (facetDoors D d σ))]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hset : facetDoors D d σ = ↑((σ.powersetCard d).filter D) := by
      ext ρ; simp [Finset.mem_powersetCard, and_assoc]
    rw [hset, Set.ncard_coe_finset]
  have hdouble : (∑ σ ∈ facets, ((σ.powersetCard d).filter D).card) =
      ∑ ρ ∈ ridges, (K.incidentFacets d ρ).ncard := by
    have h1 : (∑ σ ∈ facets, ((σ.powersetCard d).filter D).card) =
        ∑ ρ ∈ ridges, (facets.filter fun σ ↦ ρ ⊆ σ).card := by
      simp only [Finset.card_eq_sum_ones]; rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ (⟨p.2, p.1⟩ : (_ : Finset ι) × Finset ι))
        (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ by cases p₁; cases p₂; cases h; rfl)
        (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
      · obtain ⟨hσF, hρF⟩ := Finset.mem_sigma.mp hp
        obtain ⟨hρpow, hDρ⟩ := Finset.mem_filter.mp hρF
        obtain ⟨hρσ, hρcard⟩ := Finset.mem_powersetCard.mp hρpow
        have hρK : p.2 ∈ K := (K.isRelLowerSet_faces (hmemF.mp (Finset.mem_filter.mp hσF).1)).2
          hρσ (Finset.card_pos.mp (by omega))
        exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hmemF.mpr hρK, hρcard, hDρ⟩,
          Finset.mem_filter.mpr ⟨hσF, hρσ⟩⟩
      · obtain ⟨hρR, hσR⟩ := Finset.mem_sigma.mp hq
        obtain ⟨_, hρcard, hDρ⟩ := Finset.mem_filter.mp hρR
        obtain ⟨hσF, hρσ⟩ := Finset.mem_filter.mp hσR
        exact ⟨⟨q.2, q.1⟩, Finset.mem_sigma.mpr
          ⟨hσF, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hρσ, hρcard⟩, hDρ⟩⟩, rfl⟩
    refine h1.trans (Finset.sum_congr rfl fun ρ _ ↦ ?_)
    have hset : (K.incidentFacets d ρ) = ↑(facets.filter fun σ ↦ ρ ⊆ σ) := by
      ext σ; simp only [mem_incidentFacets_iff, Finset.mem_coe, Finset.mem_filter, facets, hmemF]
      tauto
    rw [hset, Set.ncard_coe_finset]
  have hunion : ridges = intR ∪ bdryR := by
    ext ρ; simp only [ridges, intR, bdryR, Finset.mem_union, Finset.mem_filter, hmemF]
    exact ⟨fun ⟨hρK, hρcard, hD⟩ ↦ (hK.isBoundaryRidge_or_isInteriorRidge ⟨hρK, hρcard⟩).elim
        (fun hb ↦ Or.inr ⟨hρK, hb, hD⟩) (fun hi ↦ Or.inl ⟨hρK, hi, hD⟩),
      fun h ↦ h.elim (fun ⟨hρK, hi, hD⟩ ↦ ⟨hρK, hi.1.2, hD⟩)
        (fun ⟨hρK, hb, hD⟩ ↦ ⟨hρK, hb.1.2, hD⟩)⟩
  have hdisj : Disjoint intR bdryR := Finset.disjoint_left.mpr fun ρ hi hb ↦
    (Finset.mem_filter.mp hi).2.1.not_isBoundaryRidge (Finset.mem_filter.mp hb).2.1
  have hint_sum : (∑ ρ ∈ intR, (K.incidentFacets d ρ).ncard) =
      2 * Set.ncard {ρ : Finset ι | K.IsInteriorRidge d ρ ∧ D ρ} := by
    have h1 := Finset.sum_congr (s₁ := intR) rfl fun ρ hρ ↦
      ((isInteriorRidge_iff_ncard_of_finite hfin).mp (Finset.mem_filter.mp hρ).2.1).2
    have h2 : {ρ : Finset ι | K.IsInteriorRidge d ρ ∧ D ρ} = ↑intR := by
      ext ρ; simp only [intR, Finset.mem_coe, Finset.mem_filter, hmemF, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨h.1.1.1, h⟩, fun h ↦ h.2⟩
    rw [h1, Finset.sum_const, smul_eq_mul, mul_comm, h2, Set.ncard_coe_finset]
  have hbdry_sum : (∑ ρ ∈ bdryR, (K.incidentFacets d ρ).ncard) =
      Set.ncard {ρ : Finset ι | K.IsBoundaryRidge d ρ ∧ D ρ} := by
    have h1 := Finset.sum_congr (s₁ := bdryR) rfl fun ρ hρ ↦
      ((isBoundaryRidge_iff_ncard_of_finite hfin).mp (Finset.mem_filter.mp hρ).2.1).2
    have h2 : {ρ : Finset ι | K.IsBoundaryRidge d ρ ∧ D ρ} = ↑bdryR := by
      ext ρ; simp only [bdryR, Finset.mem_coe, Finset.mem_filter, hmemF, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨h.1.1.1, h⟩, fun h ↦ h.2⟩
    rw [h1, Finset.sum_const, smul_eq_mul, mul_one, h2, Set.ncard_coe_finset]
  rw [hlhs, hdouble, hunion, Finset.sum_union hdisj, hint_sum, hbdry_sum]

/-- Modulo-two door-counting parity congruence: on a finite weak $d$-pseudomanifold ($1 \le d$),
the number of $d$-simplices containing an odd number of $D$-doors is congruent modulo $2$ to the
number of boundary $d$-ridges satisfying $D$. -/
theorem ncard_odd_facetDoors_mod_two_eq {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hd : 1 ≤ d) (hK : K.IsWeakPseudomanifold d) (hfin : K.faces.Finite)
    (D : Finset ι → Prop) :
    Set.ncard {σ : Finset ι | σ ∈ K ∧ σ.card = d + 1 ∧ Odd (Set.ncard (facetDoors D d σ))} % 2 =
      Set.ncard {ρ : Finset ι | K.IsBoundaryRidge d ρ ∧ D ρ} % 2 := by
  classical
  let facets := hfin.toFinset.filter fun σ ↦ σ.card = d + 1
  have hmod_sum : (∑ σ ∈ facets, Set.ncard (facetDoors D d σ)) % 2 =
      (facets.filter fun σ ↦ Odd (Set.ncard (facetDoors D d σ))).card % 2 := by
    rw [Finset.sum_nat_mod, Finset.card_filter]
    refine congrArg (· % 2) (Finset.sum_congr rfl fun σ _ ↦ ?_)
    by_cases hodd : Odd (Set.ncard (facetDoors D d σ))
    · simp [hodd, Nat.odd_iff.mp hodd]
    · simp [hodd, Nat.even_iff.mp (Nat.not_odd_iff_even.mp hodd)]
  have hodd_set :
      {σ : Finset ι | σ ∈ K ∧ σ.card = d + 1 ∧ Odd (Set.ncard (facetDoors D d σ))} =
        ↑(facets.filter fun σ ↦ Odd (Set.ncard (facetDoors D d σ))) := by
    ext σ; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, facets,
      hfin.mem_toFinset]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
  have hhand := congrArg (· % 2) (finsum_ncard_facetDoors_eq hd hK hfin D)
  rw [finsum_facets_eq hfin (fun σ ↦ Set.ncard (facetDoors D d σ)), hmod_sum,
    ← Set.ncard_coe_finset, ← hodd_set] at hhand; omega

/-- Parity equivalence for $D$-doors: on a finite weak $d$-pseudomanifold ($1 \le d$), the number
of $d$-simplices with an odd number of $D$-doors is odd if and only if the number of boundary
$d$-ridges satisfying $D$ is odd. -/
theorem odd_ncard_odd_facetDoors_iff {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hd : 1 ≤ d) (hK : K.IsWeakPseudomanifold d) (hfin : K.faces.Finite)
    (D : Finset ι → Prop) :
    Odd (Set.ncard {σ : Finset ι | σ ∈ K ∧ σ.card = d + 1 ∧ Odd (Set.ncard (facetDoors D d σ))}) ↔
      Odd (Set.ncard {ρ : Finset ι | K.IsBoundaryRidge d ρ ∧ D ρ}) := by
  rw [Nat.odd_iff, Nat.odd_iff, ncard_odd_facetDoors_mod_two_eq hd hK hfin D]

/-- Existence of an odd-door $d$-simplex: if a finite weak $d$-pseudomanifold ($1 \le d$) has an
odd number of boundary $D$-doors, then at least one $d$-simplex of $K$ contains an odd number of
$D$-doors. -/
theorem exists_facet_odd_ncard_facetDoors {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hd : 1 ≤ d) (hK : K.IsWeakPseudomanifold d) (hfin : K.faces.Finite) {D : Finset ι → Prop}
    (hodd : Odd (Set.ncard {ρ : Finset ι | K.IsBoundaryRidge d ρ ∧ D ρ})) :
    ∃ σ ∈ K, σ.card = d + 1 ∧ Odd (Set.ncard (facetDoors D d σ)) := by
  have hodd_facets := (odd_ncard_odd_facetDoors_iff hd hK hfin D).mpr hodd
  obtain ⟨σ, hσK, hσcard, hσodd⟩ := Set.nonempty_of_ncard_ne_zero
    (fun h0 ↦ Nat.not_odd_zero (h0 ▸ hodd_facets))
  exact ⟨σ, hσK, hσcard, hσodd⟩

end Definitions
end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex
section Lifts

variable {ι : Type*}

/-- Abstract simplicial complexes on a type with at least two vertices form a nontrivial type
(`⊥ ≠ ⊤`). -/
instance instNontrivial [Nontrivial ι] : Nontrivial (AbstractSimplicialComplex ι) := by
  classical
  obtain ⟨u, v, huv⟩ := ‹Nontrivial ι›
  refine ⟨⊥, ⊤, fun h ↦ ?_⟩
  have hmem : ({u, v} : Finset ι) ∈ (⊤ : AbstractSimplicialComplex ι) :=
    TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.insert_nonempty u {v})
  rw [← h, TauCeti.AbstractSimplicialComplex.mem_bot] at hmem
  obtain ⟨w, hw⟩ := hmem
  have hu : u = w := Finset.mem_singleton.mp (hw ▸ Finset.mem_insert_self u {v})
  have hv : v = w := Finset.mem_singleton.mp
    (hw ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  exact huv (hu.trans hv.symm)

/-- An abstract simplicial complex is a weak $d$-pseudomanifold when its underlying simplicial
precomplex is a weak $d$-pseudomanifold. -/
def IsWeakPseudomanifold (K : AbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  K.toPreAbstractSimplicialComplex.IsWeakPseudomanifold d

/-- Definitional bridge from `AbstractSimplicialComplex.IsWeakPseudomanifold` to
`PreAbstractSimplicialComplex.IsWeakPseudomanifold`. -/
theorem isWeakPseudomanifold_def (K : AbstractSimplicialComplex ι) (d : ℕ) :
    K.IsWeakPseudomanifold d ↔ K.toPreAbstractSimplicialComplex.IsWeakPseudomanifold d := by rfl

/-- Characterization of `K.IsWeakPseudomanifold d` via `K.toPreAbstractSimplicialComplex`. -/
@[simp, grind =]
theorem isWeakPseudomanifold_iff {K : AbstractSimplicialComplex ι} {d : ℕ} :
    K.IsWeakPseudomanifold d ↔ K.toPreAbstractSimplicialComplex.IsWeakPseudomanifold d := by rfl

/-- The underlying precomplex of `K` is a weak $d$-pseudomanifold iff `K` is. -/
theorem isWeakPseudomanifold_toPreAbstractSimplicialComplex_iff
    {K : AbstractSimplicialComplex ι} {d : ℕ} :
    K.toPreAbstractSimplicialComplex.IsWeakPseudomanifold d ↔ K.IsWeakPseudomanifold d := by rfl

/-- An abstract simplicial complex is a (strong) $d$-pseudomanifold when its underlying simplicial
precomplex is a (strong) $d$-pseudomanifold. -/
def IsPseudomanifold (K : AbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  K.toPreAbstractSimplicialComplex.IsPseudomanifold d

/-- Definitional bridge from `AbstractSimplicialComplex.IsPseudomanifold` to
`PreAbstractSimplicialComplex.IsPseudomanifold`. -/
theorem isPseudomanifold_def (K : AbstractSimplicialComplex ι) (d : ℕ) :
    K.IsPseudomanifold d ↔ K.toPreAbstractSimplicialComplex.IsPseudomanifold d := by rfl

/-- Characterization of `K.IsPseudomanifold d` via `K.toPreAbstractSimplicialComplex`. -/
@[simp, grind =]
theorem isPseudomanifold_iff {K : AbstractSimplicialComplex ι} {d : ℕ} :
    K.IsPseudomanifold d ↔ K.toPreAbstractSimplicialComplex.IsPseudomanifold d := by rfl

/-- The underlying precomplex of `K` is a (strong) $d$-pseudomanifold iff `K` is. -/
theorem isPseudomanifold_toPreAbstractSimplicialComplex_iff
    {K : AbstractSimplicialComplex ι} {d : ℕ} :
    K.toPreAbstractSimplicialComplex.IsPseudomanifold d ↔ K.IsPseudomanifold d := by rfl

/-- Every (strong) $d$-pseudomanifold abstract simplicial complex is a weak $d$-pseudomanifold. -/
theorem IsPseudomanifold.isWeakPseudomanifold {K : AbstractSimplicialComplex ι} {d : ℕ}
    (h : K.IsPseudomanifold d) : K.IsWeakPseudomanifold d := h.1

/-- The $d$-dimensional pseudomanifold boundary $\partial_d K$ of an abstract simplicial complex,
valued in `PreAbstractSimplicialComplex ι`. -/
def pseudomanifoldBoundary (K : AbstractSimplicialComplex ι) (d : ℕ) :
    PreAbstractSimplicialComplex ι := K.toPreAbstractSimplicialComplex.pseudomanifoldBoundary d

/-- Definitional equation for `AbstractSimplicialComplex.pseudomanifoldBoundary`. -/
theorem pseudomanifoldBoundary_def (K : AbstractSimplicialComplex ι) (d : ℕ) :
    K.pseudomanifoldBoundary d = K.toPreAbstractSimplicialComplex.pseudomanifoldBoundary d := by rfl

/-- The pseudomanifold boundary of `K.toPreAbstractSimplicialComplex` equals
`K.pseudomanifoldBoundary d`. -/
@[simp, grind =]
theorem pseudomanifoldBoundary_toPreAbstractSimplicialComplex
    (K : AbstractSimplicialComplex ι) (d : ℕ) :
    K.toPreAbstractSimplicialComplex.pseudomanifoldBoundary d = K.pseudomanifoldBoundary d := by rfl

/-- An abstract simplicial complex is a closed weak $d$-pseudomanifold when its underlying
precomplex is a closed weak $d$-pseudomanifold. -/
def IsClosedWeakPseudomanifold (K : AbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  K.toPreAbstractSimplicialComplex.IsClosedWeakPseudomanifold d

/-- Definitional bridge from `AbstractSimplicialComplex.IsClosedWeakPseudomanifold` to
`PreAbstractSimplicialComplex.IsClosedWeakPseudomanifold`. -/
theorem isClosedWeakPseudomanifold_def (K : AbstractSimplicialComplex ι) (d : ℕ) :
    K.IsClosedWeakPseudomanifold d ↔
      K.toPreAbstractSimplicialComplex.IsClosedWeakPseudomanifold d := by rfl

/-- The underlying precomplex of `K` is a closed weak $d$-pseudomanifold iff `K` is. -/
theorem isClosedWeakPseudomanifold_toPreAbstractSimplicialComplex_iff
    {K : AbstractSimplicialComplex ι} {d : ℕ} :
    K.toPreAbstractSimplicialComplex.IsClosedWeakPseudomanifold d ↔
      K.IsClosedWeakPseudomanifold d := by rfl

/-- Characterization of `K.IsClosedWeakPseudomanifold d`: `K` is a weak $d$-pseudomanifold with
empty pseudomanifold boundary. -/
@[simp, grind =]
theorem isClosedWeakPseudomanifold_iff {K : AbstractSimplicialComplex ι} {d : ℕ} :
    K.IsClosedWeakPseudomanifold d ↔ K.IsWeakPseudomanifold d ∧ K.pseudomanifoldBoundary d = ⊥ := by
  rfl

/-- An interior $d$-ridge of an abstract simplicial complex $K$. -/
def IsInteriorRidge (K : AbstractSimplicialComplex ι) (d : ℕ) (ρ : Finset ι) : Prop :=
  K.toPreAbstractSimplicialComplex.IsInteriorRidge d ρ

/-- Definitional bridge from `AbstractSimplicialComplex.IsInteriorRidge` to
`PreAbstractSimplicialComplex.IsInteriorRidge`. -/
theorem isInteriorRidge_def (K : AbstractSimplicialComplex ι) (d : ℕ) (ρ : Finset ι) :
    K.IsInteriorRidge d ρ ↔ K.toPreAbstractSimplicialComplex.IsInteriorRidge d ρ := by rfl

/-- Characterization of `K.IsInteriorRidge d ρ` via `K.toPreAbstractSimplicialComplex`. -/
@[simp, grind =]
theorem isInteriorRidge_iff {K : AbstractSimplicialComplex ι} {d : ℕ} {ρ : Finset ι} :
    K.IsInteriorRidge d ρ ↔ K.toPreAbstractSimplicialComplex.IsInteriorRidge d ρ := by rfl

/-- `ρ` is an interior $d$-ridge of `K.toPreAbstractSimplicialComplex` iff it is one of `K`. -/
theorem isInteriorRidge_toPreAbstractSimplicialComplex_iff
    {K : AbstractSimplicialComplex ι} {d : ℕ} {ρ : Finset ι} :
    K.toPreAbstractSimplicialComplex.IsInteriorRidge d ρ ↔ K.IsInteriorRidge d ρ := by rfl

/-- A boundary $d$-ridge of an abstract simplicial complex $K$. -/
def IsBoundaryRidge (K : AbstractSimplicialComplex ι) (d : ℕ) (ρ : Finset ι) : Prop :=
  K.toPreAbstractSimplicialComplex.IsBoundaryRidge d ρ

/-- Definitional bridge from `AbstractSimplicialComplex.IsBoundaryRidge` to
`PreAbstractSimplicialComplex.IsBoundaryRidge`. -/
theorem isBoundaryRidge_def (K : AbstractSimplicialComplex ι) (d : ℕ) (ρ : Finset ι) :
    K.IsBoundaryRidge d ρ ↔ K.toPreAbstractSimplicialComplex.IsBoundaryRidge d ρ := by rfl

/-- Characterization of `K.IsBoundaryRidge d ρ` via `K.toPreAbstractSimplicialComplex`. -/
@[simp, grind =]
theorem isBoundaryRidge_iff {K : AbstractSimplicialComplex ι} {d : ℕ} {ρ : Finset ι} :
    K.IsBoundaryRidge d ρ ↔ K.toPreAbstractSimplicialComplex.IsBoundaryRidge d ρ := by rfl

/-- `ρ` is a boundary $d$-ridge of `K.toPreAbstractSimplicialComplex` iff it is one of `K`. -/
theorem isBoundaryRidge_toPreAbstractSimplicialComplex_iff
    {K : AbstractSimplicialComplex ι} {d : ℕ} {ρ : Finset ι} :
    K.toPreAbstractSimplicialComplex.IsBoundaryRidge d ρ ↔ K.IsBoundaryRidge d ρ := by rfl

/-- Membership in `K.pseudomanifoldBoundary d`: a finite set `τ` is a face iff it is nonempty and
contained in some boundary $d$-ridge of `K`. -/
@[simp, grind =]
theorem mem_pseudomanifoldBoundary_iff {K : AbstractSimplicialComplex ι} {d : ℕ}
    {τ : Finset ι} :
    τ ∈ K.pseudomanifoldBoundary d ↔ τ.Nonempty ∧ ∃ ρ, K.IsBoundaryRidge d ρ ∧ τ ⊆ ρ := by rfl

end Lifts
section StandardSphereAndWitnesses

/-- For every $d \in \mathbb{N}$, `standardSuccSimplexBoundary d` on `Fin (d + 2)` is a (strong)
$d$-pseudomanifold. -/
theorem isPseudomanifold_standardSuccSimplexBoundary (d : ℕ) :
    (standardSuccSimplexBoundary d).IsPseudomanifold d := by
  rw [isPseudomanifold_def, standardSuccSimplexBoundary_toPreAbstractSimplicialComplex]
  exact PreAbstractSimplicialComplex.isPseudomanifold_simplexBoundary (by simp)

/-- For every $d \in \mathbb{N}$, `standardSuccSimplexBoundary d` has empty pseudomanifold
boundary. -/
@[simp]
theorem pseudomanifoldBoundary_standardSuccSimplexBoundary (d : ℕ) :
    (standardSuccSimplexBoundary d).pseudomanifoldBoundary d = ⊥ := by
  rw [pseudomanifoldBoundary_def, standardSuccSimplexBoundary_toPreAbstractSimplicialComplex]
  exact PreAbstractSimplicialComplex.pseudomanifoldBoundary_simplexBoundary (by simp)

/-- For every $d \in \mathbb{N}$, `standardSuccSimplexBoundary d` is a closed weak
$d$-pseudomanifold. -/
theorem isClosedWeakPseudomanifold_standardSuccSimplexBoundary (d : ℕ) :
    (standardSuccSimplexBoundary d).IsClosedWeakPseudomanifold d :=
  ⟨(isPseudomanifold_standardSuccSimplexBoundary d).isWeakPseudomanifold,
    pseudomanifoldBoundary_standardSuccSimplexBoundary d⟩

private def pureComplexOfFacets {n : ℕ} (facets : Finset (Finset (Fin n)))
    (hsing : ∀ v : Fin n, ∃ t ∈ facets, v ∈ t) : AbstractSimplicialComplex (Fin n) where
  faces := {σ | σ.Nonempty ∧ ∃ t ∈ facets, σ ⊆ t}
  isRelLowerSet_faces := fun {_} ⟨hσ, t, ht, hσt⟩ ↦
    ⟨hσ, fun _ hτσ hτ ↦ ⟨hτ, t, ht, hτσ.trans hσt⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by
    obtain ⟨t, ht, hvt⟩ := hsing v; exact ⟨t, ht, Finset.singleton_subset_iff.mpr hvt⟩⟩

private lemma isPure_pureComplexOfFacets {n d : ℕ} {facets : Finset (Finset (Fin n))}
    (hsing : ∀ v : Fin n, ∃ t ∈ facets, v ∈ t) (hcard : ∀ t ∈ facets, t.card = d + 1) :
    (pureComplexOfFacets facets hsing).toPreAbstractSimplicialComplex.IsPure d :=
  PreAbstractSimplicialComplex.isPure_iff.mpr fun _ ⟨_, t, ht, hσt⟩ ↦
    ⟨t, ⟨Finset.card_pos.mp (by have := hcard t ht; omega), t, ht, Finset.Subset.rfl⟩,
      hσt, hcard t ht⟩

/-- Positive existential witness for `IsPseudomanifold` and `IsClosedWeakPseudomanifold` on the
nontrivial vertex type `Fin (d + 2)`. -/
theorem exists_isPseudomanifold_and_isClosedWeakPseudomanifold (d : ℕ) :
    ∃ K : AbstractSimplicialComplex (Fin (d + 2)),
      K.IsPseudomanifold d ∧ K.IsClosedWeakPseudomanifold d :=
  ⟨standardSuccSimplexBoundary d, isPseudomanifold_standardSuccSimplexBoundary d,
    isClosedWeakPseudomanifold_standardSuccSimplexBoundary d⟩

/-- Separation witness on `Fin 4`: two disjoint edges $\{0, 1\}$ and $\{2, 3\}$ form a weak
$1$-pseudomanifold that is not a (strong) $1$-pseudomanifold. -/
theorem exists_isWeakPseudomanifold_not_isPseudomanifold :
    ∃ K : AbstractSimplicialComplex (Fin 4),
      K.IsWeakPseudomanifold 1 ∧ ¬ K.IsPseudomanifold 1 := by
  let edges : Finset (Finset (Fin 4)) := {{0, 1}, {2, 3}}
  have hedge_card : ∀ e ∈ edges, e.card = 2 := by decide
  have hedge_or : ∀ e ∈ edges, e = {0, 1} ∨ e = {2, 3} := by decide
  let K := pureComplexOfFacets edges (by decide)
  refine ⟨K, ⟨isPure_pureComplexOfFacets _ hedge_card, fun ρ _ ↦ ?_⟩, fun hpm ↦ ?_⟩
  · have hsub : K.toPreAbstractSimplicialComplex.incidentFacets 1 ρ ⊆ ↑edges := by
      rintro σ ⟨⟨-, e, he, hσe⟩, -, hσcard⟩
      have hecard := hedge_card e he
      exact Finset.eq_of_subset_of_card_le hσe (by omega) ▸ Finset.mem_coe.mpr he
    exact (Set.encard_mono hsub).trans
      (by rw [← (Finset.finite_toSet edges).cast_ncard_eq, Set.ncard_coe_finset]; decide)
  · let e₁ : {σ : Finset (Fin 4) // σ ∈ K.toPreAbstractSimplicialComplex ∧ σ.card = 2} :=
      ⟨{0, 1}, ⟨by decide, {0, 1}, by decide, Finset.Subset.rfl⟩, by decide⟩
    let e₂ : {σ : Finset (Fin 4) // σ ∈ K.toPreAbstractSimplicialComplex ∧ σ.card = 2} :=
      ⟨{2, 3}, ⟨by decide, {2, 3}, by decide, Finset.Subset.rfl⟩, by decide⟩
    have hiso : ∀ τ : {σ : Finset (Fin 4) // σ ∈ K.toPreAbstractSimplicialComplex ∧ σ.card = 2},
        Relation.ReflTransGen
          (fun τ₁ τ₂ ↦ PreAbstractSimplicialComplex.RidgeAdjacent 1 τ₁.1 τ₂.1) e₁ τ →
        τ = e₁ := fun τ hrel ↦ by
      induction hrel with
      | refl => rfl
      | @tail b c _ hstep ih =>
        subst ih
        obtain ⟨hne, hcard⟩ := PreAbstractSimplicialComplex.ridgeAdjacent_iff_card_inter.mp hstep
        obtain ⟨⟨-, e, he, hce⟩, hccard⟩ := c.2
        have hecard := hedge_card e he
        have hceq : c.1 = e := Finset.eq_of_subset_of_card_le hce (by omega)
        rcases hedge_or e he with rfl | rfl
        · exact (hne hceq.symm).elim
        · rw [hceq] at hcard; exact absurd hcard (by decide)
    have hval := congrArg Subtype.val (hiso e₂ (hpm.2 e₁ e₂)); revert hval; decide

/-- Separation witness on `Fin 4`: the three-edge star $\{0, 1\}, \{0, 2\}, \{0, 3\}$ is pure of
dimension $1$ yet fails to be a weak $1$-pseudomanifold because $\{0\}$ has three incident edges. -/
theorem exists_isPure_not_isWeakPseudomanifold :
    ∃ K : AbstractSimplicialComplex (Fin 4),
      K.toPreAbstractSimplicialComplex.IsPure 1 ∧ ¬ K.IsWeakPseudomanifold 1 := by
  let edges : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {0, 3}}
  have hedge_card : ∀ e ∈ edges, e.card = 2 := by decide
  have hedge_zero : ∀ e ∈ edges, ({0} : Finset (Fin 4)) ⊆ e := by decide
  let K := pureComplexOfFacets edges (by decide)
  refine ⟨K, isPure_pureComplexOfFacets _ hedge_card, fun hweak ↦ ?_⟩
  have hsub : (↑edges : Set (Finset (Fin 4))) ⊆
      K.toPreAbstractSimplicialComplex.incidentFacets 1 {0} := fun e he ↦ by
    have he' : e ∈ edges := he; have hcard := hedge_card e he'
    exact ⟨⟨Finset.card_pos.mp (by omega), e, he', Finset.Subset.rfl⟩, hedge_zero e he', hcard⟩
  have h3 : (↑edges : Set (Finset (Fin 4))).encard = 3 := by
    rw [← (Finset.finite_toSet edges).cast_ncard_eq, Set.ncard_coe_finset]; decide
  have hle : (3 : ℕ∞) ≤ 2 :=
    h3 ▸ (Set.encard_mono hsub).trans (hweak.2 ⟨K.singleton_mem 0, by decide⟩)
  exact absurd hle (by decide)

end StandardSphereAndWitnesses
end AbstractSimplicialComplex
