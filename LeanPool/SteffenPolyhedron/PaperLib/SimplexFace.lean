/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Copied from PaperLib, https://github.com/google-deepmind/formal-papers, tag v4.36.0,
commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
  `PaperLib/LinearAlgebra/AffineSpace/SimplexFace.lean`.
Modified for Lean Pool: module paths. -/
module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Centroid
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Order.Partition.Finpartition

/-!
# Affine Simplices, Face Lattices, Barycentric Coordinates, and Vertex Partitions

This module develops the affine, convex, topological, and combinatorial theory of simplices and
their faces in modules and real topological vector spaces, together with extremal sum identities
for finite partitions of vertex index sets:

- Edge-vector characterization of affine independence over an arbitrary ring $k$ and construction
  of $n$-simplices from $n + 1$ points with linearly independent edge vectors $x_{i+1} - x_0$;
- Closed simplices $\Delta(s) = \mathrm{conv}\{x_0, \dots, x_n\}$ and face hulls
  $\Delta_K(s) = \mathrm{conv}\{x_i : i \in K\}$ for $K \subseteq \{0, \dots, n\}$, together with
  vertex incidence, lattice monotonicity, convexity, compactness, closedness, and Borel
  measurability;
- Unique barycentric coordinate representations $y = \sum_{i=0}^n \alpha_i x_i$
  ($\alpha_i \ge 0$, $\sum_{i=0}^n \alpha_i = 1$), the canonical barycentric equivalence onto
  $\Delta(s)$, and simplex and face barycenters $b_K(s)$ ($b_{\emptyset}(s) = 0$ and
  $b_K(s) = |K|^{-1} \sum_{i \in K} x_i$ for nonempty $K$);
- Extremal top and bottom partition part-sum formulas extending `TauCeti`'s finite partition API,
  together with strict refinement $\bot < \top$ on three-element vertex sets.

## Main declarations

- `affineIndependent_iff_linearIndependent_sub_zero`: affine independence of $n + 1$ points over a
  ring $k$ is equivalent to linear independence of the $n$ edge vectors $x_{i+1} - x_0$.
- `Affine.Simplex.ofLinearIndependentSubZero`: constructs an $n$-simplex from $n + 1$ points with
  linearly independent edge vectors from $x_0$.
- `Affine.Simplex.closedSimplex`: the closed simplex hull
  $\Delta(s) = \mathrm{conv}\{x_0, \dots, x_n\}$.
- `Affine.Simplex.faceSet`: the face hull $\Delta_K(s) = \mathrm{conv}\{x_i : i \in K\}$.
- `Affine.Simplex.existsUnique_barycentric_coords`: unique existence of barycentric coordinates for
  every point in a closed simplex.
- `Affine.Simplex.barycentricEquiv`: canonical equivalence between barycentric coordinate tuples
  and `Affine.Simplex.closedSimplex`.
- `Affine.Simplex.faceCentroid`: the barycenter $b_K(s)$ of the face $\Delta_K(s)$
  ($0$ at $K = \emptyset$).
- `Finpartition.sum_parts_top_of_nonempty`: summing over the parts of $\top$ on a nonempty finite
  set evaluates at the whole set.
- `Finpartition.sum_parts_bot`: summing over the parts of $\bot$ sums over singleton parts.
-/

@[expose] public section

section SimplexConstruction

variable {k V : Type*} [Ring k] [AddCommGroup V] [Module k V] {n : ℕ}

/-- Let $k$ be a ring and $V$ be a $k$-module. A family of $n + 1$ points
$x \colon \mathrm{Fin}(n + 1) \to V$ is affinely independent over $k$ if and only if the $n$ edge
vectors $i \mapsto x_{i+1} - x_0$ ($i \in \mathrm{Fin}\,n$) are linearly independent over $k$. -/
@[simp, grind =]
theorem affineIndependent_iff_linearIndependent_sub_zero (x : Fin (n + 1) → V) :
    AffineIndependent k x ↔ LinearIndependent k (fun i : Fin n ↦ x i.succ - x 0) := by
  rw [affineIndependent_iff_linearIndependent_vsub k x 0]
  have heq : (fun i : Fin n ↦ x i.succ - x 0) =
      (fun i : { j : Fin (n + 1) // j ≠ 0 } ↦ x i -ᵥ x 0) ∘ finSuccAboveEquiv 0 := by
    ext i
    simp [vsub_eq_sub, finSuccAboveEquiv_apply]
  rw [heq, linearIndependent_equiv]

namespace Affine.Simplex

/-- Let $k$ be a ring and $V$ be a $k$-module. Given a tuple of $n + 1$ points
$x \colon \mathrm{Fin}(n + 1) \to V$ whose $n$ edge vectors $x_{i+1} - x_0$
($i \in \mathrm{Fin}\,n$) are linearly independent over $k$, this constructs the associated
$n$-simplex in $V$ with vertex family $x$. -/
def ofLinearIndependentSubZero (x : Fin (n + 1) → V)
    (hx : LinearIndependent k (fun i : Fin n ↦ x i.succ - x 0)) : Affine.Simplex k V n where
  points := x
  independent := (affineIndependent_iff_linearIndependent_sub_zero x).mpr hx

/-- Definitional unfolding of `Affine.Simplex.ofLinearIndependentSubZero`. -/
theorem ofLinearIndependentSubZero_def (x : Fin (n + 1) → V)
    (hx : LinearIndependent k (fun i : Fin n ↦ x i.succ - x 0)) :
    ofLinearIndependentSubZero x hx =
      ⟨x, (affineIndependent_iff_linearIndependent_sub_zero x).mpr hx⟩ :=
  rfl

/-- The vertex map of `Affine.Simplex.ofLinearIndependentSubZero` applied to $x$ is $x$. -/
@[simp, grind =]
theorem ofLinearIndependentSubZero_points (x : Fin (n + 1) → V)
    (hx : LinearIndependent k (fun i : Fin n ↦ x i.succ - x 0)) :
    (ofLinearIndependentSubZero x hx).points = x :=
  rfl

/-- For any $n$-simplex $s$ in a $k$-module $V$, the $n$ edge vectors
$s.\mathrm{points}(i+1) - s.\mathrm{points}(0)$ ($i \in \mathrm{Fin}\,n$) are linearly independent
over $k$. -/
theorem linearIndependent_points_succ_sub_zero (s : Affine.Simplex k V n) :
    LinearIndependent k (fun i : Fin n ↦ s.points i.succ - s.points 0) :=
  (affineIndependent_iff_linearIndependent_sub_zero s.points).mp s.independent

end Affine.Simplex

end SimplexConstruction

section ClosedSimplexAndFaces

open Finset

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}

namespace Affine.Simplex

/-- Let $V$ be a real vector space and $s$ be an $n$-simplex in $V$. The closed simplex
$\Delta(s) = \mathrm{conv}\{x_0, \dots, x_n\} \subseteq V$ is the convex hull of the vertex range
of $s$. -/
def closedSimplex (s : Affine.Simplex ℝ V n) : Set V :=
  convexHull ℝ (Set.range s.points)

/-- Definitional unfolding of `Affine.Simplex.closedSimplex` as the convex hull of the vertex
range. -/
theorem closedSimplex_def (s : Affine.Simplex ℝ V n) :
    s.closedSimplex = convexHull ℝ (Set.range s.points) :=
  rfl

/-- The closed simplex $\Delta(s)$ of a real $n$-simplex $s$ coincides with its closed affine
interior `Affine.Simplex.closedInterior`. -/
theorem closedSimplex_eq_closedInterior (s : Affine.Simplex ℝ V n) :
    s.closedSimplex = s.closedInterior :=
  s.convexHull_eq_closedInterior

/-- Let $V$ be a real vector space, $s$ be an $n$-simplex in $V$, and
$K \subseteq \mathrm{Fin}(n + 1)$ be a finite subset of vertex indices. The face set
$\Delta_K(s) = \mathrm{conv}\{x_i : i \in K\} \subseteq V$ is the convex hull of the vertices of
$s$ indexed by $K$. -/
def faceSet (s : Affine.Simplex ℝ V n) (K : Finset (Fin (n + 1))) : Set V :=
  convexHull ℝ (s.points '' (K : Set (Fin (n + 1))))

/-- Definitional unfolding of `Affine.Simplex.faceSet` as the convex hull of the vertices indexed
by $K$. -/
theorem faceSet_def (s : Affine.Simplex ℝ V n) (K : Finset (Fin (n + 1))) :
    s.faceSet K = convexHull ℝ (s.points '' (K : Set (Fin (n + 1)))) :=
  rfl

/-- If $K \subseteq \mathrm{Fin}(n + 1)$ has cardinality $k + 1$, the closed simplex of the
$k$-dimensional face `Affine.Simplex.face` over $K$ coincides with `Affine.Simplex.faceSet` at
$K$. -/
@[simp, grind =]
theorem face_closedSimplex (s : Affine.Simplex ℝ V n) {K : Finset (Fin (n + 1))} {k : ℕ}
    (hK : #K = k + 1) : (s.face hK).closedSimplex = s.faceSet K := by
  rw [closedSimplex, range_face_points, faceSet]

/-- The face set indexed by `Finset.univ` equals `Affine.Simplex.closedSimplex`. -/
@[simp, grind =]
theorem faceSet_univ (s : Affine.Simplex ℝ V n) : s.faceSet Finset.univ = s.closedSimplex := by
  simp [faceSet, closedSimplex]

/-- The face set indexed by the empty set is empty. -/
@[simp, grind =]
theorem faceSet_empty (s : Affine.Simplex ℝ V n) : s.faceSet ∅ = ∅ := by
  simp [faceSet]

/-- For each vertex index $i \in \mathrm{Fin}(n + 1)$, the face set indexed by $\{i\}$ is the
singleton $\{s.\mathrm{points}\,i\}$. -/
@[simp, grind =]
theorem faceSet_singleton (s : Affine.Simplex ℝ V n) (i : Fin (n + 1)) :
    s.faceSet {i} = {s.points i} := by
  simp [faceSet]

/-- The closed simplex of the $0$-simplex at a point $p \in V$ is the singleton $\{p\}$. -/
@[simp, grind =]
theorem mkOfPoint_closedSimplex (p : V) :
    (Affine.Simplex.mkOfPoint ℝ p).closedSimplex = {p} := by
  simp [closedSimplex]

/-- For $n \ge 1$ and $i \in \mathrm{Fin}(n + 1)$, the closed simplex of the facet opposite to
vertex $i$ equals $\Delta_{\{i\}^c}(s)$ (`Affine.Simplex.faceSet`). -/
@[simp, grind =]
theorem faceOpposite_closedSimplex [NeZero n] (s : Affine.Simplex ℝ V n) (i : Fin (n + 1)) :
    (s.faceOpposite i).closedSimplex = s.faceSet ({i}ᶜ) := by
  simp [faceOpposite]

/-- Every vertex of a real simplex $s$ belongs to its closed simplex $\Delta(s)$. -/
@[simp, grind ←]
theorem point_mem_closedSimplex (s : Affine.Simplex ℝ V n) (i : Fin (n + 1)) :
    s.points i ∈ s.closedSimplex :=
  subset_convexHull ℝ _ (Set.mem_range_self i)

/-- Every vertex of $s$ with index $i \in K$ belongs to the face set $\Delta_K(s)$. -/
theorem point_mem_faceSet (s : Affine.Simplex ℝ V n) {K : Finset (Fin (n + 1))}
    {i : Fin (n + 1)} (hi : i ∈ K) : s.points i ∈ s.faceSet K :=
  subset_convexHull ℝ _ (Set.mem_image_of_mem _ hi)

/-- A vertex $s.\mathrm{points}\,i$ of $s$ belongs to the face set $\Delta_K(s)$ if and only if
$i \in K$. -/
@[simp, grind =]
theorem point_mem_faceSet_iff (s : Affine.Simplex ℝ V n) {K : Finset (Fin (n + 1))}
    {i : Fin (n + 1)} : s.points i ∈ s.faceSet K ↔ i ∈ K := by
  rcases K.eq_empty_or_nonempty with rfl | hK
  · simp
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hK)
    rw [← s.face_closedSimplex hk, closedSimplex_eq_closedInterior,
      s.point_mem_closedInterior_face_iff hk]

/-- If $K \subseteq L$ are finite subsets of $\mathrm{Fin}(n + 1)$, then
$\Delta_K(s) \subseteq \Delta_L(s)$. -/
@[gcongr]
theorem faceSet_mono (s : Affine.Simplex ℝ V n) {K L : Finset (Fin (n + 1))} (hKL : K ⊆ L) :
    s.faceSet K ⊆ s.faceSet L :=
  convexHull_mono (Set.image_mono hKL)

/-- Every face set $\Delta_K(s)$ is contained in the closed simplex $\Delta(s)$. -/
theorem faceSet_subset_closedSimplex (s : Affine.Simplex ℝ V n) (K : Finset (Fin (n + 1))) :
    s.faceSet K ⊆ s.closedSimplex := by
  rw [← s.faceSet_univ]
  exact s.faceSet_mono (Finset.subset_univ K)

/-- The closed simplex $\Delta(s)$ is a convex subset of $V$. -/
theorem convex_closedSimplex (s : Affine.Simplex ℝ V n) : Convex ℝ s.closedSimplex :=
  convex_convexHull ℝ _

/-- Every face set $\Delta_K(s)$ of a simplex $s$ is a convex subset of $V$. -/
theorem convex_faceSet (s : Affine.Simplex ℝ V n) (K : Finset (Fin (n + 1))) :
    Convex ℝ (s.faceSet K) :=
  convex_convexHull ℝ _

/-- The closed simplex $\Delta(s)$ of any real simplex $s$ is nonempty. -/
theorem closedSimplex_nonempty (s : Affine.Simplex ℝ V n) : s.closedSimplex.Nonempty :=
  ⟨s.points 0, s.point_mem_closedSimplex 0⟩

/-- Whenever $K \subseteq \mathrm{Fin}(n + 1)$ is nonempty, the face set $\Delta_K(s)$ is
nonempty. -/
theorem faceSet_nonempty (s : Affine.Simplex ℝ V n) {K : Finset (Fin (n + 1))}
    (hK : K.Nonempty) : (s.faceSet K).Nonempty := by
  obtain ⟨i, hi⟩ := hK
  exact ⟨s.points i, s.point_mem_faceSet hi⟩

end Affine.Simplex

end ClosedSimplexAndFaces

section ClosedSimplexTopological

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

namespace Affine.Simplex

/-- In a topological vector space over $\mathbb{R}$, the closed simplex $\Delta(s)$ is compact. -/
theorem isCompact_closedSimplex (s : Affine.Simplex ℝ V n) : IsCompact s.closedSimplex :=
  (Set.finite_range s.points).isCompact_convexHull ℝ

/-- In a topological vector space over $\mathbb{R}$, every face set $\Delta_K(s)$ is compact. -/
theorem isCompact_faceSet (s : Affine.Simplex ℝ V n) (K : Finset (Fin (n + 1))) :
    IsCompact (s.faceSet K) :=
  (K.finite_toSet.image s.points).isCompact_convexHull ℝ

/-- In a Hausdorff topological vector space over $\mathbb{R}$, the closed simplex $\Delta(s)$ is
closed. -/
theorem isClosed_closedSimplex [T2Space V] (s : Affine.Simplex ℝ V n) :
    IsClosed s.closedSimplex :=
  s.isCompact_closedSimplex.isClosed

/-- In a Hausdorff topological vector space over $\mathbb{R}$, every face set $\Delta_K(s)$ is
closed. -/
theorem isClosed_faceSet [T2Space V] (s : Affine.Simplex ℝ V n) (K : Finset (Fin (n + 1))) :
    IsClosed (s.faceSet K) :=
  (s.isCompact_faceSet K).isClosed

/-- In a Hausdorff topological vector space over $\mathbb{R}$ equipped with a measurable space in
which open sets are measurable, the closed simplex $\Delta(s)$ is measurable. -/
theorem measurableSet_closedSimplex [T2Space V] [MeasurableSpace V] [OpensMeasurableSpace V]
    (s : Affine.Simplex ℝ V n) : MeasurableSet s.closedSimplex :=
  s.isClosed_closedSimplex.measurableSet

/-- In a Hausdorff topological vector space over $\mathbb{R}$ equipped with a measurable space in
which open sets are measurable, every face set $\Delta_K(s)$ is measurable. -/
theorem measurableSet_faceSet [T2Space V] [MeasurableSpace V] [OpensMeasurableSpace V]
    (s : Affine.Simplex ℝ V n) (K : Finset (Fin (n + 1))) : MeasurableSet (s.faceSet K) :=
  (s.isClosed_faceSet K).measurableSet

end Affine.Simplex

end ClosedSimplexTopological

section BarycentricCoordinatesAndBarycenter

open Finset

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}

namespace Affine.Simplex

/-- In a real vector space $V$, an affine combination of the vertices of $s$ with weights
$\alpha \colon \mathrm{Fin}(n + 1) \to \mathbb{R}$ summing to $1$ coincides with the linear
combination $\sum_{i=0}^n \alpha_i x_i$. -/
theorem affineCombination_univ_eq_sum_smul (s : Affine.Simplex ℝ V n) {α : Fin (n + 1) → ℝ}
    (hα : ∑ i, α i = 1) :
    Finset.univ.affineCombination ℝ s.points α = ∑ i, α i • s.points i :=
  Finset.affineCombination_eq_linear_combination Finset.univ s.points α hα

/-- A point $y \in V$ belongs to the closed simplex $\Delta(s)$ if and only if there exist weights
$\alpha \colon \mathrm{Fin}(n + 1) \to \mathbb{R}$ with $\alpha_i \ge 0$,
$\sum_{i=0}^n \alpha_i = 1$, and $\sum_{i=0}^n \alpha_i x_i = y$. -/
@[grind =]
theorem mem_closedSimplex_iff (s : Affine.Simplex ℝ V n) {y : V} :
    y ∈ s.closedSimplex ↔
      ∃ α : Fin (n + 1) → ℝ, (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧ ∑ i, α i • s.points i = y := by
  rw [closedSimplex_eq_closedInterior, Affine.Simplex.closedInterior, Affine.Simplex.setInterior,
    Set.mem_ofPred_eq]
  refine ⟨fun ⟨α, hsum, hIcc, hy⟩ ↦ ?_, fun ⟨α, hnonneg, hsum, hy⟩ ↦ ?_⟩
  · refine ⟨α, fun i ↦ (hIcc i).1, hsum, ?_⟩
    rwa [← s.affineCombination_univ_eq_sum_smul hsum]
  · refine ⟨α, hsum, fun i ↦ ⟨hnonneg i, ?_⟩, ?_⟩
    · rw [← hsum]
      exact Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)
    · rwa [s.affineCombination_univ_eq_sum_smul hsum]

/-- If two weight tuples $\alpha, \beta \colon \mathrm{Fin}(n + 1) \to \mathbb{R}$ with
$\sum_{i=0}^n \alpha_i = 1$ and $\sum_{i=0}^n \beta_i = 1$ satisfy
$\sum_{i=0}^n \alpha_i x_i = \sum_{i=0}^n \beta_i x_i$ for the vertices of $s$, then
$\alpha = \beta$. -/
theorem barycentric_coords_injective (s : Affine.Simplex ℝ V n) {α β : Fin (n + 1) → ℝ}
    (hα : ∑ i, α i = 1) (hβ : ∑ i, β i = 1)
    (h : ∑ i, α i • s.points i = ∑ i, β i • s.points i) : α = β := by
  rw [← s.affineCombination_univ_eq_sum_smul hα,
    ← s.affineCombination_univ_eq_sum_smul hβ] at h
  exact (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ s.points).mp
    s.independent α β hα hβ h

/-- Every point $y$ in the closed simplex $\Delta(s)$ admits a unique barycentric coordinate
representation $y = \sum_{i=0}^n \alpha_i x_i$ with $\alpha_i \ge 0$ and
$\sum_{i=0}^n \alpha_i = 1$. -/
theorem existsUnique_barycentric_coords (s : Affine.Simplex ℝ V n) {y : V}
    (hy : y ∈ s.closedSimplex) :
    ∃! α : Fin (n + 1) → ℝ, (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧ ∑ i, α i • s.points i = y := by
  obtain ⟨α, hα0, hα1, rfl⟩ := s.mem_closedSimplex_iff.mp hy
  refine ⟨α, ⟨hα0, hα1, rfl⟩, ?_⟩
  rintro β ⟨-, hβ1, hβy⟩
  exact s.barycentric_coords_injective hβ1 hα1 hβy

/-- If $K \subseteq \mathrm{Fin}(n + 1)$ has cardinality $k + 1$, every point $y \in \Delta_K(s)$
admits a unique barycentric coordinate representation $y = \sum_{i=0}^k \alpha_i y_i$ with
$\alpha_i \ge 0$ and $\sum_{i=0}^k \alpha_i = 1$, where
$y_i = (s.\mathrm{face}\,h_K).\mathrm{points}\,i$. -/
theorem existsUnique_face_barycentric_coords (s : Affine.Simplex ℝ V n)
    {K : Finset (Fin (n + 1))} {k : ℕ} (hK : #K = k + 1) {y : V} (hy : y ∈ s.faceSet K) :
    ∃! α : Fin (k + 1) → ℝ,
      (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧ ∑ i, α i • (s.face hK).points i = y := by
  rw [← s.face_closedSimplex hK] at hy
  exact (s.face hK).existsUnique_barycentric_coords hy

/-- Let $V$ be a real vector space and $s$ be an $n$-simplex in $V$. The barycentric coordinate
equivalence sends a non-negative weight tuple $\alpha \colon \mathrm{Fin}(n + 1) \to \mathbb{R}$
with $\sum_{i=0}^n \alpha_i = 1$ to the convex combination
$\sum_{i=0}^n \alpha_i x_i \in \Delta(s)$. -/
noncomputable def barycentricEquiv (s : Affine.Simplex ℝ V n) :
    {α : Fin (n + 1) → ℝ // (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1} ≃ s.closedSimplex :=
  Equiv.ofBijective
    (fun α ↦ ⟨∑ i, α.1 i • s.points i,
      s.mem_closedSimplex_iff.mpr ⟨α.1, α.2.1, α.2.2, rfl⟩⟩)
    ⟨fun α β h ↦ Subtype.ext <|
      s.barycentric_coords_injective α.2.2 β.2.2 (Subtype.ext_iff.mp h),
      fun ⟨y, hy⟩ ↦ by
        obtain ⟨α, hα0, hα1, hαy⟩ := s.mem_closedSimplex_iff.mp hy
        exact ⟨⟨α, hα0, hα1⟩, Subtype.ext hαy⟩⟩

/-- Definitional evaluation of `Affine.Simplex.barycentricEquiv` as a subtype element of
`Affine.Simplex.closedSimplex`. -/
theorem barycentricEquiv_def (s : Affine.Simplex ℝ V n)
    (α : {α : Fin (n + 1) → ℝ // (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1}) :
    s.barycentricEquiv α =
      ⟨∑ i, α.1 i • s.points i, s.mem_closedSimplex_iff.mpr ⟨α.1, α.2.1, α.2.2, rfl⟩⟩ :=
  rfl

/-- Applying `Affine.Simplex.barycentricEquiv` to barycentric weights $\alpha$ yields the convex
combination $\sum_{i=0}^n \alpha_i x_i$. -/
@[simp, grind =]
theorem barycentricEquiv_apply_coe (s : Affine.Simplex ℝ V n)
    (α : {α : Fin (n + 1) → ℝ // (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1}) :
    (s.barycentricEquiv α : V) = ∑ i, α.1 i • s.points i :=
  rfl

/-- Reconstructing $y \in \Delta(s)$ from its inverse barycentric weights under
`Affine.Simplex.barycentricEquiv` recovers $y$. -/
@[simp]
theorem sum_barycentricEquiv_symm_smul (s : Affine.Simplex ℝ V n) (y : s.closedSimplex) :
    ∑ i, (s.barycentricEquiv.symm y).1 i • s.points i = (y : V) :=
  congrArg Subtype.val (s.barycentricEquiv.apply_symm_apply y)

/-- The inverse barycentric map sends $y \in \Delta(s)$ to $\alpha$ if and only if
$\sum_{i=0}^n \alpha_i x_i = y$. -/
theorem barycentricEquiv_symm_apply_eq_iff (s : Affine.Simplex ℝ V n) (y : s.closedSimplex)
    (α : {α : Fin (n + 1) → ℝ // (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1}) :
    s.barycentricEquiv.symm y = α ↔ ∑ i, α.1 i • s.points i = (y : V) := by
  rw [Equiv.symm_apply_eq, Subtype.ext_iff, barycentricEquiv_apply_coe, eq_comm]

/-- Let $V$ be a real vector space, $s$ be an $n$-simplex in $V$, and
$K \subseteq \mathrm{Fin}(n + 1)$ be a finite subset of vertex indices. The face barycenter
$b_K(s) \in V$ is the center of mass of the vertex family of $s$ over $K$ with unit weights,
evaluating to the affine centroid over $K$ when $K$ is nonempty and to $0$ when $K = \emptyset$. -/
noncomputable def faceCentroid (s : Affine.Simplex ℝ V n) (K : Finset (Fin (n + 1))) : V :=
  K.centerMass (fun _ ↦ (1 : ℝ)) s.points

/-- Definitional unfolding of `Affine.Simplex.faceCentroid` via `Finset.centerMass` with unit
weights. -/
theorem faceCentroid_def (s : Affine.Simplex ℝ V n) (K : Finset (Fin (n + 1))) :
    s.faceCentroid K = K.centerMass (fun _ ↦ (1 : ℝ)) s.points :=
  rfl

/-- The face barycenter over the empty vertex index set is $0$. -/
@[simp, grind =]
theorem faceCentroid_empty (s : Affine.Simplex ℝ V n) :
    s.faceCentroid ∅ = 0 :=
  Finset.centerMass_empty _ _

/-- For any nonempty subset $K \subseteq \mathrm{Fin}(n + 1)$, `Affine.Simplex.faceCentroid` agrees
with the affine centroid `Finset.centroid` of `s.points` over $K$. -/
theorem faceCentroid_eq_centroid (s : Affine.Simplex ℝ V n) {K : Finset (Fin (n + 1))}
    (hK : K.Nonempty) :
    s.faceCentroid K = K.centroid ℝ s.points := by
  rw [Finset.centroid_eq_centerMass K hK s.points,
    Finset.centerMass_eq_of_sum_1 _ _ (K.sum_centroidWeights_eq_one_of_nonempty ℝ hK)]
  simp [faceCentroid, Finset.centerMass, Finset.centroidWeights_apply, ← Finset.smul_sum]

/-- For $K \subseteq \mathrm{Fin}(n + 1)$ of cardinality $k + 1$, the centroid of the $k$-face
`Affine.Simplex.face` over $K$ equals `Affine.Simplex.faceCentroid` at $K$. -/
theorem face_centroid (s : Affine.Simplex ℝ V n) {K : Finset (Fin (n + 1))} {k : ℕ}
    (hK : #K = k + 1) : (s.face hK).centroid = s.faceCentroid K := by
  rw [s.faceCentroid_eq_centroid (Finset.card_pos.mp (by omega))]
  exact s.face_centroid_eq_centroid hK

/-- The face barycenter over `Finset.univ` equals `Affine.Simplex.centroid`. -/
@[simp, grind =]
theorem faceCentroid_univ (s : Affine.Simplex ℝ V n) :
    s.faceCentroid Finset.univ = s.centroid :=
  s.faceCentroid_eq_centroid Finset.univ_nonempty

/-- The face barycenter over a singleton $\{i\}$ equals the vertex $s.\mathrm{points}\,i$. -/
@[simp, grind =]
theorem faceCentroid_singleton (s : Affine.Simplex ℝ V n) (i : Fin (n + 1)) :
    s.faceCentroid {i} = s.points i :=
  Finset.centerMass_singleton i s.points one_ne_zero

/-- The barycenter of a real $n$-simplex $s$ equals $(n + 1)^{-1} \sum_{i=0}^n x_i$. -/
theorem centroid_eq_smul_sum (s : Affine.Simplex ℝ V n) :
    s.centroid = (n + 1 : ℝ)⁻¹ • ∑ i : Fin (n + 1), s.points i := by
  simpa [vsub_eq_sub] using s.centroid_vsub_eq (0 : V)

/-- For any subset $K \subseteq \mathrm{Fin}(n + 1)$, the face barycenter $b_K(s)$ equals
$(|K| : \mathbb{R})^{-1} \sum_{i \in K} x_i$ (evaluating to $|K|^{-1} \sum_{i \in K} x_i$ when $K$
is nonempty and to $0$ when $K = \emptyset$). -/
theorem faceCentroid_eq_smul_sum (s : Affine.Simplex ℝ V n) (K : Finset (Fin (n + 1))) :
    s.faceCentroid K = (#K : ℝ)⁻¹ • ∑ i ∈ K, s.points i := by
  simp [faceCentroid, Finset.centerMass]

/-- For any subset $K \subseteq \mathrm{Fin}(n + 1)$, scaling the face barycenter $b_K(s)$ by
$|K|$ recovers $\sum_{i \in K} x_i$. -/
theorem card_smul_faceCentroid (s : Affine.Simplex ℝ V n) (K : Finset (Fin (n + 1))) :
    (#K : ℝ) • s.faceCentroid K = ∑ i ∈ K, s.points i := by
  rcases K.eq_empty_or_nonempty with rfl | hK
  · simp
  · have hcard : (#K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hK)
    rw [s.faceCentroid_eq_smul_sum, smul_smul, mul_inv_cancel₀ hcard, one_smul]

/-- If $K \subseteq \mathrm{Fin}(n + 1)$ has cardinality $k + 1$, the face barycenter $b_K(s)$
equals $(k + 1)^{-1} \sum_{i=0}^k (s.\mathrm{face}\,h_K).\mathrm{points}\,i$. -/
theorem faceCentroid_eq_smul_sum_face_points (s : Affine.Simplex ℝ V n)
    {K : Finset (Fin (n + 1))} {k : ℕ} (hK : #K = k + 1) :
    s.faceCentroid K = (k + 1 : ℝ)⁻¹ • ∑ i : Fin (k + 1), (s.face hK).points i := by
  rw [← s.face_centroid hK, (s.face hK).centroid_eq_smul_sum]

/-- The barycenter of a real simplex $s$ belongs to its closed simplex $\Delta(s)$. -/
@[grind ←]
theorem centroid_mem_closedSimplex (s : Affine.Simplex ℝ V n) :
    s.centroid ∈ s.closedSimplex := by
  rw [closedSimplex, Affine.Simplex.centroid,
    Finset.centroid_eq_centerMass Finset.univ Finset.univ_nonempty s.points]
  refine Finset.centerMass_mem_convexHull Finset.univ ?_ ?_ (fun i _ ↦ Set.mem_range_self i)
  · intro i _
    rw [Finset.centroidWeights_apply]
    positivity
  · rw [Finset.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ Finset.univ_nonempty]
    exact zero_lt_one

/-- For every nonempty subset $K \subseteq \mathrm{Fin}(n + 1)$, the face barycenter $b_K(s)$
belongs to the face set $\Delta_K(s)$. -/
theorem faceCentroid_mem_faceSet (s : Affine.Simplex ℝ V n) {K : Finset (Fin (n + 1))}
    (hK : K.Nonempty) : s.faceCentroid K ∈ s.faceSet K := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hK)
  rw [← s.face_centroid hk, ← s.face_closedSimplex hk]
  exact (s.face hk).centroid_mem_closedSimplex

/-- For every nonempty subset $K \subseteq \mathrm{Fin}(n + 1)$, the face barycenter $b_K(s)$
belongs to the closed simplex $\Delta(s)$. -/
theorem faceCentroid_mem_closedSimplex (s : Affine.Simplex ℝ V n) {K : Finset (Fin (n + 1))}
    (hK : K.Nonempty) : s.faceCentroid K ∈ s.closedSimplex :=
  s.faceSet_subset_closedSimplex K (s.faceCentroid_mem_faceSet hK)

end Affine.Simplex

end BarycentricCoordinatesAndBarycenter

namespace Finpartition

section ExtremalSums

open scoped Finset

variable {α : Type*} [DecidableEq α]

/-- For a nonempty finite type $\alpha$, the indiscrete top partition $\top$ of `Finset.univ` has
the singleton `{Finset.univ}` as its parts. -/
theorem parts_top_univ [Fintype α] [Nonempty α] :
    (⊤ : Finpartition (Finset.univ : Finset α)).parts = {Finset.univ} :=
  parts_top Finset.univ_nonempty.ne_empty

/-- Summing a function $f$ over the parts of the indiscrete top partition $\top$ of a nonempty
finite set $s$ evaluates $f$ at $s$. -/
theorem sum_parts_top_of_nonempty {s : Finset α} (hs : s.Nonempty) {M : Type*} [AddCommMonoid M]
    (f : Finset α → M) :
    ∑ K ∈ (⊤ : Finpartition s).parts, f K = f s := by
  rw [parts_top hs.ne_empty, Finset.sum_singleton]

/-- Summing a function $f$ over the parts of the indiscrete top partition $\top$ of a nonempty
`Finset.univ` evaluates $f$ at `Finset.univ`. -/
theorem sum_parts_top_univ [Fintype α] [Nonempty α] {M : Type*} [AddCommMonoid M]
    (f : Finset α → M) :
    ∑ K ∈ (⊤ : Finpartition (Finset.univ : Finset α)).parts, f K = f Finset.univ :=
  sum_parts_top_of_nonempty Finset.univ_nonempty f

/-- Summing a function $f$ over the parts of the discrete bottom partition $\bot$ of $s$ equals
summing $f(\{i\})$ over $i \in s$. -/
theorem sum_parts_bot (s : Finset α) {M : Type*} [AddCommMonoid M] (f : Finset α → M) :
    ∑ K ∈ (⊥ : Finpartition s).parts, f K = ∑ i ∈ s, f {i} := by
  rw [parts_bot, Finset.sum_map]
  rfl

/-- Summing a function $f$ over the parts of the discrete bottom partition $\bot$ of `Finset.univ`
equals summing $f(\{i\})$ over all $i : \alpha$. -/
theorem sum_parts_bot_univ [Fintype α] {M : Type*} [AddCommMonoid M] (f : Finset α → M) :
    ∑ K ∈ (⊥ : Finpartition (Finset.univ : Finset α)).parts, f K = ∑ i : α, f {i} :=
  sum_parts_bot Finset.univ f

end ExtremalSums

/-- On the three-element index set $\mathrm{Fin}\,3$, the discrete bottom partition $\bot$ strictly
refines the indiscrete top partition $\top$. -/
theorem bot_lt_top_fin_three :
    (⊥ : Finpartition (Finset.univ : Finset (Fin 3))) < ⊤ := by
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  have hparts := congrArg (fun P ↦ P.parts.card) h
  simp [parts_bot, parts_top_univ] at hparts

end Finpartition
