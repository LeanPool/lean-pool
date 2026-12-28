/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Copied from PaperLib, https://github.com/google-deepmind/formal-papers, tag v4.36.0,
commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
  `PaperLib/LinearAlgebra/AffineSpace/SimplexChart.lean`.
Modified for Lean Pool: module paths. -/
module

public import LeanPool.SteffenPolyhedron.PaperLib.SimplexFace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Geometry.Convex.FullSimplex

/-!
# Standard Simplex Parameterizations, Canonical Affine Charts, and Euclidean Simplices

This module develops the coordinate, topological, and differential theory of canonical affine
parameterizations of simplices over `TauCeti`'s full-dimensional Euclidean standard simplex
`TauCeti.fullSimplex`, together with the canonical Euclidean $k$-simplex realization in
$\mathbb{R}^k$:

- Complementary topological, metric, and measure-theoretic properties of `TauCeti.fullSimplex`
  ($E_k = \{\alpha \in \mathbb{R}^k \mid (\forall i,\ \alpha_i \ge 0) \wedge
  \sum_{i=0}^{k-1} \alpha_i \le 1\}$), including dimension-zero triviality, nonemptiness,
  the Euclidean $L^2$ unit-ball norm bound $\|\alpha\| \le 1$, boundedness, Borel measurability,
  and the explicit open-interior characterization
  $\mathrm{int}(E_k) = \{\alpha \in \mathbb{R}^k \mid (\forall i,\ \alpha_i > 0) \wedge
  \sum_{i=0}^{k-1} \alpha_i < 1\}$;
- Extended barycentric weight tuples
  $\widehat{\alpha} = (1 - \sum_{i=0}^{k-1} \alpha_i, \alpha_0, \dots, \alpha_{k-1}) \in
  \mathbb{R}^{k+1}$ (`Affine.Simplex.coordBarycentric`), their bijectivity onto the weight range of
  `Convexity.StdSimplex`, and their compatibility with the canonical homeomorphism
  `TauCeti.fullSimplexEquivStdSimplex`;
- Canonical edge-vector linear maps $L_s \colon \mathbb{R}^k \to V$ (`Affine.Simplex.coordLinear`),
  canonical affine coordinate maps $\varphi_s \colon \mathbb{R}^k \to V$
  (`Affine.Simplex.coordMap`), and the induced coordinate equivalence
  $\Phi_s \colon E_k \xrightarrow{\sim} \Delta(s)$ (`Affine.Simplex.coordEquiv`);
- Continuity and everywhere Fréchet differentiability of $\varphi_s \colon \mathbb{R}^k \to E$ into
  any real normed vector space $E$, with constant Fréchet derivative $D\varphi_s(\alpha) = L_s$ and
  directional derivatives $D\varphi_s(\alpha)(e_i) = y_{i+1} - y_0$;
- The canonical Euclidean $k$-simplex $s_{\mathrm{std},k}$ in $\mathbb{R}^k$ with vertices
  $0, e_0, \dots, e_{k-1}$ (`Affine.Simplex.stdEuclideanSimplex`), satisfying
  $\varphi_{s_{\mathrm{std},k}}(\alpha) = \alpha$ and $\Delta(s_{\mathrm{std},k}) = E_k$, together
  with concrete two-dimensional non-vacuity and non-tautology witnesses.

## Main declarations

- `TauCeti.norm_le_one_of_mem_fullSimplex`: every point in `TauCeti.fullSimplex` has Euclidean
  $L^2$ norm at most $1$ (`TauCeti.fullSimplex_subset_closedBall`).
- `TauCeti.interior_fullSimplex`: the interior of `TauCeti.fullSimplex` consists of vectors with
  strictly positive coordinates summing to strictly less than $1$.
- `Affine.Simplex.coordBarycentric`: extends $\alpha \in \mathbb{R}^k$ to the barycentric weight
  tuple $(1 - \sum_{i=0}^{k-1} \alpha_i, \alpha_0, \dots, \alpha_{k-1}) \in \mathbb{R}^{k+1}$.
- `Affine.Simplex.fullSimplexEquivStdSimplex_weights_eq_coordBarycentric`: identifies the weight
  map of `TauCeti.fullSimplexEquivStdSimplex` with `Affine.Simplex.coordBarycentric`.
- `Affine.Simplex.coordLinear`: the canonical edge-vector linear map
  $L_s \colon \mathbb{R}^k \to V$ of a $k$-simplex $s$.
- `Affine.Simplex.coordMap`: the canonical affine coordinate parameterization
  $\varphi_s \colon \mathbb{R}^k \to V$ of a $k$-simplex $s$.
- `Affine.Simplex.coordEquiv`: the canonical coordinate equivalence
  $\Phi_s \colon E_k \xrightarrow{\sim} \Delta(s)$ from `TauCeti.fullSimplex` onto
  `Affine.Simplex.closedSimplex`.
- `Affine.Simplex.hasFDerivAt_coordMap`: constant Fréchet derivative $D\varphi_s(\alpha) = L_s$ of
  the canonical affine chart into a real normed space.
- `Affine.Simplex.stdEuclideanSimplex`: the canonical Euclidean $k$-simplex in $\mathbb{R}^k$
  whose closed hull equals `TauCeti.fullSimplex`.
- `TauCeti.quarter_mem_interior_fullSimplex_two`, `TauCeti.single_two_notMem_fullSimplex_two`:
  concrete two-dimensional interior and exterior point witnesses for `TauCeti.fullSimplex`.
- `Affine.Simplex.exists_stdSimplex_two_compact_centroid_mem_notMem`: concrete two-dimensional
  joint witness for compactness, barycenter membership, and non-tautological exclusion on
  `Affine.Simplex.closedSimplex`.
-/

@[expose] public section

section FullSimplexComplements

namespace TauCeti

/-- In dimension $0$, the standard coordinate simplex `TauCeti.fullSimplex` is the entire ambient
space. -/
@[simp, grind =]
theorem fullSimplex_zero : fullSimplex 0 = Set.univ := by
  ext α
  simp

/-- For every $k \in \mathbb{N}$, the standard coordinate simplex `TauCeti.fullSimplex` is
nonempty. -/
theorem fullSimplex_nonempty (k : ℕ) : (fullSimplex k).Nonempty :=
  ⟨0, zero_mem_fullSimplex k⟩

/-- Every point $\alpha$ in the standard coordinate simplex `TauCeti.fullSimplex` has Euclidean
$L^2$ norm at most $1$. -/
theorem norm_le_one_of_mem_fullSimplex {k : ℕ} {α : EuclideanSpace ℝ (Fin k)}
    (hα : α ∈ fullSimplex k) : ‖α‖ ≤ 1 := by
  obtain ⟨hα0, hα1⟩ := mem_fullSimplex_iff.mp hα
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_one]
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hα1
  rw [Real.norm_of_nonneg (hα0 i), sq]
  exact mul_le_of_le_one_right (hα0 i)
    ((Finset.single_le_sum (fun j _ ↦ hα0 j) (Finset.mem_univ i)).trans hα1)

/-- For every $k \in \mathbb{N}$, the standard coordinate simplex `TauCeti.fullSimplex` is
contained in the closed Euclidean unit ball centered at the origin. -/
theorem fullSimplex_subset_closedBall (k : ℕ) : fullSimplex k ⊆ Metric.closedBall 0 1 :=
  fun _ hα ↦ mem_closedBall_zero_iff.mpr (norm_le_one_of_mem_fullSimplex hα)

/-- For every $k \in \mathbb{N}$, the standard coordinate simplex `TauCeti.fullSimplex` is
bounded. -/
theorem isBounded_fullSimplex (k : ℕ) : Bornology.IsBounded (fullSimplex k) :=
  (isCompact_fullSimplex k).isBounded

/-- For every $k \in \mathbb{N}$, the standard coordinate simplex `TauCeti.fullSimplex` is Borel
measurable in $\mathbb{R}^k$. -/
theorem measurableSet_fullSimplex (k : ℕ) : MeasurableSet (fullSimplex k) :=
  (isClosed_fullSimplex k).measurableSet

/-- For every $k \in \mathbb{N}$, the interior of `TauCeti.fullSimplex` consists of all vectors
$\alpha \in \mathbb{R}^k$ with strictly positive coordinates whose sum is strictly less than $1$. -/
theorem interior_fullSimplex (k : ℕ) :
    interior (fullSimplex k) = {α | (∀ i, 0 < α i) ∧ ∑ i, α i < 1} := by
  have hpre : fullSimplex k =
      (EuclideanSpace.equiv (Fin k) ℝ) ⁻¹' coordinateSimplex (Fin k) := by
    ext α
    simp only [mem_fullSimplex_iff, Set.mem_preimage, mem_coordinateSimplex]
    rfl
  have hint :=
    (EuclideanSpace.equiv (Fin k) ℝ).toHomeomorph.preimage_interior (coordinateSimplex (Fin k))
  rw [ContinuousLinearEquiv.coe_toHomeomorph] at hint
  rw [hpre, ← hint, interior_coordinateSimplex]
  rfl

/-- A point $\alpha \in \mathbb{R}^k$ belongs to the interior of `TauCeti.fullSimplex` if and only
if $\alpha_i > 0$ for all $i$ and $\sum_{i=0}^{k-1} \alpha_i < 1$. -/
@[simp, grind =]
theorem mem_interior_fullSimplex_iff {k : ℕ} {α : EuclideanSpace ℝ (Fin k)} :
    α ∈ interior (fullSimplex k) ↔ (∀ i, 0 < α i) ∧ ∑ i, α i < 1 := by
  rw [interior_fullSimplex, Set.mem_ofPred_eq]

end TauCeti

end FullSimplexComplements

section StandardSimplexBarycentric

namespace Affine.Simplex

variable {k : ℕ}

/-- Extend a coordinate vector $\alpha \in \mathbb{R}^k$ to the barycentric weight tuple
$(1 - \sum_{i=0}^{k-1} \alpha_i, \alpha_0, \dots, \alpha_{k-1}) \in \mathbb{R}^{k+1}$. -/
def coordBarycentric (α : EuclideanSpace ℝ (Fin k)) : Fin (k + 1) → ℝ :=
  Fin.cases (1 - ∑ i : Fin k, α i) (fun i ↦ α i)

/-- Definitional unfolding of `Affine.Simplex.coordBarycentric` via `Fin.cases`. -/
theorem coordBarycentric_def (α : EuclideanSpace ℝ (Fin k)) :
    coordBarycentric α = Fin.cases (1 - ∑ i : Fin k, α i) (fun i ↦ α i) :=
  rfl

/-- The zeroth coordinate of `Affine.Simplex.coordBarycentric` at $\alpha$ is
$1 - \sum_{i=0}^{k-1} \alpha_i$. -/
@[simp, grind =]
theorem coordBarycentric_zero (α : EuclideanSpace ℝ (Fin k)) :
    coordBarycentric α 0 = 1 - ∑ i : Fin k, α i :=
  rfl

/-- The $(i + 1)$-st coordinate of `Affine.Simplex.coordBarycentric` at $\alpha$ is $\alpha_i$. -/
@[simp, grind =]
theorem coordBarycentric_succ (α : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    coordBarycentric α i.succ = α i :=
  rfl

/-- The coordinates of `Affine.Simplex.coordBarycentric` at $\alpha$ always sum to $1$. -/
@[simp, grind =]
theorem sum_coordBarycentric (α : EuclideanSpace ℝ (Fin k)) :
    ∑ i : Fin (k + 1), coordBarycentric α i = 1 := by
  rw [Fin.sum_univ_succ]
  simp

/-- The extended tuple `Affine.Simplex.coordBarycentric` at $\alpha$ has non-negative coordinates
if and only if $\alpha$ belongs to `TauCeti.fullSimplex`. -/
@[simp, grind =_]
theorem coordBarycentric_nonneg_iff {α : EuclideanSpace ℝ (Fin k)} :
    (∀ i, 0 ≤ coordBarycentric α i) ↔ α ∈ TauCeti.fullSimplex k := by
  rw [Fin.forall_fin_succ, coordBarycentric_zero, sub_nonneg, TauCeti.mem_fullSimplex_iff, and_comm]
  simp

/-- For every $k \in \mathbb{N}$, the extended barycentric coordinate map
`Affine.Simplex.coordBarycentric` is injective. -/
theorem coordBarycentric_injective (k : ℕ) :
    Function.Injective (coordBarycentric (k := k)) := by
  intro α β h
  ext i
  simpa only [coordBarycentric_succ] using congr_fun h i.succ

/-- The extended tuple `Affine.Simplex.coordBarycentric` at $\alpha$ belongs to the weight range of
`Convexity.StdSimplex` over $\mathrm{Fin}(k + 1)$ if and only if $\alpha$ belongs to
`TauCeti.fullSimplex`. -/
@[grind =]
theorem coordBarycentric_mem_range_weights_iff {α : EuclideanSpace ℝ (Fin k)} :
    coordBarycentric α ∈
      Set.range (fun w : Convexity.StdSimplex ℝ (Fin (k + 1)) ↦ (w.weights : Fin (k + 1) → ℝ)) ↔
      α ∈ TauCeti.fullSimplex k := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  simp [sum_coordBarycentric]

/-- Evaluating the $i$-th weight of `TauCeti.fullSimplexEquivStdSimplex` at $\alpha \in E_k$ agrees
with `Affine.Simplex.coordBarycentric` at $\alpha$ and $i$. -/
@[grind =]
theorem fullSimplexEquivStdSimplex_weights_apply (α : TauCeti.fullSimplex k) (i : Fin (k + 1)) :
    (TauCeti.fullSimplexEquivStdSimplex k α).weights i = coordBarycentric α.1 i := by
  cases i using Fin.cases <;> simp

/-- The weight function of `TauCeti.fullSimplexEquivStdSimplex` at $\alpha \in E_k$ equals
`Affine.Simplex.coordBarycentric` at $\alpha$. -/
theorem fullSimplexEquivStdSimplex_weights_eq_coordBarycentric (α : TauCeti.fullSimplex k) :
    ((TauCeti.fullSimplexEquivStdSimplex k α).weights : Fin (k + 1) → ℝ) =
      coordBarycentric α.1 :=
  funext (fullSimplexEquivStdSimplex_weights_apply α)

/-- Extending the inverse of `TauCeti.fullSimplexEquivStdSimplex` at $w \in \Delta^k$ via
`Affine.Simplex.coordBarycentric` recovers the weight function of $w$. -/
@[grind =]
theorem coordBarycentric_fullSimplexEquivStdSimplex_symm
    (w : Convexity.StdSimplex ℝ (Fin (k + 1))) :
    coordBarycentric ((TauCeti.fullSimplexEquivStdSimplex k).symm w).1 = w.weights := by
  rw [← fullSimplexEquivStdSimplex_weights_eq_coordBarycentric, Homeomorph.apply_symm_apply]

/-- The image of `TauCeti.fullSimplex` under `Affine.Simplex.coordBarycentric` equals the weight
range of `Convexity.StdSimplex` over $\mathrm{Fin}(k + 1)$. -/
@[simp, grind =]
theorem image_coordBarycentric_fullSimplex (k : ℕ) :
    coordBarycentric '' TauCeti.fullSimplex k =
      Set.range (fun w : Convexity.StdSimplex ℝ (Fin (k + 1)) ↦ (w.weights : Fin (k + 1) → ℝ)) := by
  ext β
  refine ⟨?_, fun hβ ↦ ?_⟩
  · rintro ⟨α, hα, rfl⟩
    exact coordBarycentric_mem_range_weights_iff.mpr hα
  · obtain ⟨w, rfl⟩ := hβ
    exact ⟨((TauCeti.fullSimplexEquivStdSimplex k).symm w).1,
      ((TauCeti.fullSimplexEquivStdSimplex k).symm w).2,
      coordBarycentric_fullSimplexEquivStdSimplex_symm w⟩

/-- `Affine.Simplex.coordBarycentric` maps `TauCeti.fullSimplex` bijectively onto the weight range
of `Convexity.StdSimplex` over $\mathrm{Fin}(k + 1)$. -/
theorem bijOn_coordBarycentric_fullSimplex (k : ℕ) :
    Set.BijOn coordBarycentric (TauCeti.fullSimplex k)
      (Set.range (fun w : Convexity.StdSimplex ℝ (Fin (k + 1)) ↦
        (w.weights : Fin (k + 1) → ℝ))) :=
  ⟨fun _ hα ↦ coordBarycentric_mem_range_weights_iff.mpr hα,
   (coordBarycentric_injective k).injOn,
   (image_coordBarycentric_fullSimplex k).ge⟩

end Affine.Simplex

end StandardSimplexBarycentric

section StandardSimplexCoordMap

namespace Affine.Simplex

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}

/-- Let $V$ be a real vector space and $s$ be a $k$-simplex in $V$. The canonical coordinate linear
map $L_s \colon \mathbb{R}^k \to V$ sends $(\alpha_0, \dots, \alpha_{k-1})$ to
$\sum_{i=0}^{k-1} \alpha_i (y_{i+1} - y_0)$. -/
def coordLinear (s : Affine.Simplex ℝ V k) : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] V where
  toFun α := ∑ i : Fin k, α i • (s.points i.succ - s.points 0)
  map_add' α β := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r α := by simp [mul_smul, Finset.smul_sum]

/-- Definitional unfolding of the underlying function of `Affine.Simplex.coordLinear`. -/
theorem coordLinear_def (s : Affine.Simplex ℝ V k) :
    ⇑s.coordLinear = fun α ↦ ∑ i : Fin k, α i • (s.points i.succ - s.points 0) :=
  rfl

/-- Pointwise evaluation of `Affine.Simplex.coordLinear` at $\alpha \in \mathbb{R}^k$. -/
theorem coordLinear_apply (s : Affine.Simplex ℝ V k) (α : EuclideanSpace ℝ (Fin k)) :
    s.coordLinear α = ∑ i : Fin k, α i • (s.points i.succ - s.points 0) :=
  rfl

/-- `Affine.Simplex.coordLinear` sends a scaled standard basis vector $r e_i$ to
$r (y_{i+1} - y_0)$. -/
@[simp, grind =]
theorem coordLinear_single (s : Affine.Simplex ℝ V k) (i : Fin k) (r : ℝ) :
    s.coordLinear (EuclideanSpace.single i r) = r • (s.points i.succ - s.points 0) := by
  rw [coordLinear_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- For any real $k$-simplex $s$, the canonical coordinate linear map `Affine.Simplex.coordLinear`
is injective. -/
theorem coordLinear_injective (s : Affine.Simplex ℝ V k) :
    Function.Injective s.coordLinear := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro α hα
  rw [LinearMap.mem_ker, coordLinear_apply] at hα
  have hli := Fintype.linearIndependent_iff.mp s.linearIndependent_points_succ_sub_zero α hα
  ext i
  exact hli i

/-- Let $V$ be a real vector space and $s$ be a $k$-simplex in $V$. The canonical affine coordinate
map $\varphi_s \colon \mathbb{R}^k \to V$ sends $\alpha \in \mathbb{R}^k$ to
$y_0 + \sum_{i=0}^{k-1} \alpha_i (y_{i+1} - y_0)$. -/
def coordMap (s : Affine.Simplex ℝ V k) : EuclideanSpace ℝ (Fin k) →ᵃ[ℝ] V where
  toFun α := s.points 0 + s.coordLinear α
  linear := s.coordLinear
  map_vadd' p v := by
    simp only [vadd_eq_add, map_add]
    abel

/-- Definitional unfolding of the underlying function of `Affine.Simplex.coordMap`. -/
theorem coordMap_def (s : Affine.Simplex ℝ V k) :
    ⇑s.coordMap = fun α ↦ s.points 0 + s.coordLinear α :=
  rfl

/-- The linear part of `Affine.Simplex.coordMap` is `Affine.Simplex.coordLinear`. -/
@[simp, grind =]
theorem coordMap_linear (s : Affine.Simplex ℝ V k) : s.coordMap.linear = s.coordLinear :=
  rfl

/-- Pointwise evaluation of `Affine.Simplex.coordMap` at $\alpha \in \mathbb{R}^k$ as an edge-vector
expansion from $y_0$. -/
theorem coordMap_apply (s : Affine.Simplex ℝ V k) (α : EuclideanSpace ℝ (Fin k)) :
    s.coordMap α = s.points 0 + ∑ i : Fin k, α i • (s.points i.succ - s.points 0) :=
  rfl

/-- `Affine.Simplex.coordMap` expressed as translation of `Affine.Simplex.coordLinear` by $y_0$. -/
theorem coordMap_eq_add_coordLinear (s : Affine.Simplex ℝ V k) (α : EuclideanSpace ℝ (Fin k)) :
    s.coordMap α = s.points 0 + s.coordLinear α :=
  rfl

/-- `Affine.Simplex.coordMap` sends $0 \in \mathbb{R}^k$ to the base vertex $y_0$. -/
@[simp, grind =]
theorem coordMap_zero (s : Affine.Simplex ℝ V k) : s.coordMap 0 = s.points 0 := by
  simp [coordMap_eq_add_coordLinear]

/-- `Affine.Simplex.coordMap` sends the $i$-th standard basis vector $e_i$ to the vertex
$y_{i+1}$. -/
@[simp, grind =]
theorem coordMap_single_one (s : Affine.Simplex ℝ V k) (i : Fin k) :
    s.coordMap (EuclideanSpace.single i 1) = s.points i.succ := by
  rw [coordMap_eq_add_coordLinear, coordLinear_single, one_smul, add_sub_cancel]

/-- For any $\alpha \in \mathbb{R}^k$, `Affine.Simplex.coordMap` at $\alpha$ equals the barycentric
combination $\sum_{i=0}^k \widehat{\alpha}_i y_i$ weighted by `Affine.Simplex.coordBarycentric`. -/
theorem coordMap_eq_sum_coordBarycentric (s : Affine.Simplex ℝ V k)
    (α : EuclideanSpace ℝ (Fin k)) :
    s.coordMap α = ∑ i : Fin (k + 1), coordBarycentric α i • s.points i := by
  rw [Fin.sum_univ_succ, coordBarycentric_zero, sub_smul, one_smul, Finset.sum_smul,
    coordMap_apply]
  simp only [coordBarycentric_succ, smul_sub, Finset.sum_sub_distrib]
  abel

/-- For any real $k$-simplex $s$, the canonical affine coordinate map `Affine.Simplex.coordMap` is
injective. -/
theorem coordMap_injective (s : Affine.Simplex ℝ V k) : Function.Injective s.coordMap := by
  intro α β h
  apply s.coordLinear_injective
  simpa [coordMap_eq_add_coordLinear] using h

/-- For $\alpha \in \mathbb{R}^k$, `Affine.Simplex.coordMap` at $\alpha$ belongs to
`Affine.Simplex.closedSimplex` if and only if $\alpha$ belongs to `TauCeti.fullSimplex`. -/
@[simp, grind =]
theorem coordMap_mem_closedSimplex_iff (s : Affine.Simplex ℝ V k)
    {α : EuclideanSpace ℝ (Fin k)} :
    s.coordMap α ∈ s.closedSimplex ↔ α ∈ TauCeti.fullSimplex k := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨β, hβ0, hβ1, hβy⟩ := s.mem_closedSimplex_iff.mp h
    rw [s.coordMap_eq_sum_coordBarycentric α] at hβy
    have heq := s.barycentric_coords_injective hβ1 (sum_coordBarycentric α) hβy
    subst heq
    exact coordBarycentric_nonneg_iff.mp hβ0
  · rw [s.mem_closedSimplex_iff]
    exact ⟨coordBarycentric α, coordBarycentric_nonneg_iff.mpr h, sum_coordBarycentric α,
      (s.coordMap_eq_sum_coordBarycentric α).symm⟩

/-- The image of `TauCeti.fullSimplex` under `Affine.Simplex.coordMap` is the closed simplex
`Affine.Simplex.closedSimplex`. -/
@[simp, grind =]
theorem image_coordMap_fullSimplex (s : Affine.Simplex ℝ V k) :
    s.coordMap '' TauCeti.fullSimplex k = s.closedSimplex := by
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨α, hα, rfl⟩
    exact s.coordMap_mem_closedSimplex_iff.mpr hα
  · obtain ⟨β, hβ0, hβ1, rfl⟩ := s.mem_closedSimplex_iff.mp hy
    have hβ : β ∈ coordBarycentric '' TauCeti.fullSimplex k := by
      rw [image_coordBarycentric_fullSimplex, Convexity.StdSimplex.range_toFun_comp_weights]
      simp [hβ0, hβ1]
    obtain ⟨α, hα, hcoord⟩ := hβ
    exact ⟨α, hα, by rw [s.coordMap_eq_sum_coordBarycentric, hcoord]⟩

/-- The canonical affine map `Affine.Simplex.coordMap` restricts to a bijection from
`TauCeti.fullSimplex` onto `Affine.Simplex.closedSimplex`. -/
theorem bijOn_coordMap_fullSimplex (s : Affine.Simplex ℝ V k) :
    Set.BijOn s.coordMap (TauCeti.fullSimplex k) s.closedSimplex :=
  ⟨fun _ hα ↦ s.coordMap_mem_closedSimplex_iff.mpr hα,
   s.coordMap_injective.injOn,
   s.image_coordMap_fullSimplex.ge⟩

/-- Let $V$ be a real vector space and $s$ be a $k$-simplex in $V$. The canonical coordinate
equivalence $\Phi_s \colon E_k \xrightarrow{\sim} \Delta(s)$ identifies `TauCeti.fullSimplex` with
`Affine.Simplex.closedSimplex` via `Affine.Simplex.coordMap`. -/
noncomputable def coordEquiv (s : Affine.Simplex ℝ V k) :
    TauCeti.fullSimplex k ≃ s.closedSimplex :=
  s.bijOn_coordMap_fullSimplex.equiv

/-- Definitional unfolding of `Affine.Simplex.coordEquiv` via
`Affine.Simplex.bijOn_coordMap_fullSimplex`. -/
theorem coordEquiv_def (s : Affine.Simplex ℝ V k) :
    s.coordEquiv = s.bijOn_coordMap_fullSimplex.equiv :=
  rfl

/-- Applying `Affine.Simplex.coordEquiv` to $\alpha \in E_k$ evaluates `Affine.Simplex.coordMap` at
$\alpha$. -/
@[simp, grind =]
theorem coordEquiv_apply_coe (s : Affine.Simplex ℝ V k) (α : TauCeti.fullSimplex k) :
    (s.coordEquiv α : V) = s.coordMap α :=
  rfl

/-- Applying `Affine.Simplex.coordEquiv` to $\alpha \in E_k$ equals the convex combination of the
vertices of $s$ weighted by `TauCeti.fullSimplexEquivStdSimplex`. -/
theorem coordEquiv_apply_eq_sum_fullSimplexEquivStdSimplex (s : Affine.Simplex ℝ V k)
    (α : TauCeti.fullSimplex k) :
    (s.coordEquiv α : V) =
      ∑ i : Fin (k + 1), (TauCeti.fullSimplexEquivStdSimplex k α).weights i • s.points i := by
  rw [coordEquiv_apply_coe, s.coordMap_eq_sum_coordBarycentric α.1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fullSimplexEquivStdSimplex_weights_apply]

/-- Applying `Affine.Simplex.coordMap` to the inverse of `Affine.Simplex.coordEquiv` at
$y \in \Delta(s)$ recovers $y$. -/
@[simp, grind =]
theorem coordMap_coordEquiv_symm (s : Affine.Simplex ℝ V k) (y : s.closedSimplex) :
    s.coordMap (s.coordEquiv.symm y) = (y : V) :=
  congrArg Subtype.val (s.coordEquiv.apply_symm_apply y)

/-- The inverse of `Affine.Simplex.coordEquiv` sends $y \in \Delta(s)$ to $\alpha \in E_k$ if and
only if $\varphi_s(\alpha) = y$. -/
theorem coordEquiv_symm_apply_eq_iff (s : Affine.Simplex ℝ V k) (y : s.closedSimplex)
    (α : TauCeti.fullSimplex k) :
    s.coordEquiv.symm y = α ↔ s.coordMap α = (y : V) := by
  rw [Equiv.symm_apply_eq, Subtype.ext_iff, coordEquiv_apply_coe, eq_comm]

end Affine.Simplex

end StandardSimplexCoordMap

section CoordMapCalculus

namespace Affine.Simplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

/-- In a real normed vector space $E$, the canonical affine coordinate map
$\varphi_s \colon \mathbb{R}^k \to E$ is continuous. -/
@[fun_prop]
theorem continuous_coordMap (s : Affine.Simplex ℝ E k) : Continuous s.coordMap :=
  continuous_const.add s.coordLinear.continuous_of_finiteDimensional

/-- In a real normed vector space $E$, the canonical affine coordinate map $\varphi_s$ has Fréchet
derivative given by `Affine.Simplex.coordLinear` at every point $\alpha \in \mathbb{R}^k$. -/
theorem hasFDerivAt_coordMap (s : Affine.Simplex ℝ E k) (α : EuclideanSpace ℝ (Fin k)) :
    HasFDerivAt s.coordMap s.coordLinear.toContinuousLinearMap α := by
  have heq : (s.coordMap : EuclideanSpace ℝ (Fin k) → E) =
      fun x ↦ s.points 0 + s.coordLinear.toContinuousLinearMap x := rfl
  rw [heq]
  simpa using (s.coordLinear.toContinuousLinearMap.hasFDerivAt (x := α)).const_add (s.points 0)

/-- In a real normed vector space $E$, the canonical affine coordinate map
$\varphi_s \colon \mathbb{R}^k \to E$ is everywhere Fréchet differentiable. -/
@[fun_prop]
theorem differentiable_coordMap (s : Affine.Simplex ℝ E k) : Differentiable ℝ s.coordMap :=
  fun α ↦ (s.hasFDerivAt_coordMap α).differentiableAt

/-- The Fréchet derivative of $\varphi_s$ at any point $\alpha \in \mathbb{R}^k$ equals
`Affine.Simplex.coordLinear` viewed as a continuous linear map. -/
@[simp, grind =]
theorem fderiv_coordMap (s : Affine.Simplex ℝ E k) (α : EuclideanSpace ℝ (Fin k)) :
    fderiv ℝ s.coordMap α = s.coordLinear.toContinuousLinearMap :=
  (s.hasFDerivAt_coordMap α).fderiv

/-- The directional derivative of $\varphi_s$ at $\alpha \in \mathbb{R}^k$ along the $i$-th standard
basis vector $e_i$ equals the edge vector $y_{i+1} - y_0$. -/
theorem fderiv_coordMap_single_one (s : Affine.Simplex ℝ E k) (α : EuclideanSpace ℝ (Fin k))
    (i : Fin k) :
    fderiv ℝ s.coordMap α (EuclideanSpace.single i 1) = s.points i.succ - s.points 0 := by
  rw [fderiv_coordMap, LinearMap.coe_toContinuousLinearMap', coordLinear_single, one_smul]

end Affine.Simplex

end CoordMapCalculus

section CanonicalEuclideanSimplex

namespace TauCeti

/-- In dimension $2$, the point $(1/4, 1/4) \in \mathbb{R}^2$ belongs to the open interior of the
standard coordinate $2$-simplex `TauCeti.fullSimplex`. -/
theorem quarter_mem_interior_fullSimplex_two :
    WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 4 : ℝ)) ∈ interior (fullSimplex 2) := by
  rw [mem_interior_fullSimplex_iff]
  refine ⟨fun _ ↦ by norm_num, ?_⟩
  norm_num [Fin.sum_univ_two]

/-- In dimension $2$, there exists a point in $\mathbb{R}^2$ belonging to the open interior of the
standard coordinate $2$-simplex `TauCeti.fullSimplex`. -/
theorem exists_mem_interior_fullSimplex_two :
    ∃ α : EuclideanSpace ℝ (Fin 2), α ∈ interior (fullSimplex 2) :=
  ⟨WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 4 : ℝ)), quarter_mem_interior_fullSimplex_two⟩

/-- In dimension $2$, the vector $2 e_0 \in \mathbb{R}^2$ does not belong to the standard
coordinate $2$-simplex `TauCeti.fullSimplex`. -/
theorem single_two_notMem_fullSimplex_two :
    EuclideanSpace.single 0 (2 : ℝ) ∉ fullSimplex 2 := by
  simp

/-- In dimension $2$, there exists a vector in $\mathbb{R}^2$ that does not belong to the standard
coordinate $2$-simplex `TauCeti.fullSimplex`. -/
theorem exists_notMem_fullSimplex_two :
    ∃ α : EuclideanSpace ℝ (Fin 2), α ∉ fullSimplex 2 :=
  ⟨EuclideanSpace.single 0 (2 : ℝ), single_two_notMem_fullSimplex_two⟩

end TauCeti

namespace Affine.Simplex

/-- The canonical Euclidean vertex family $v^{(k)} \colon \mathrm{Fin}(k + 1) \to \mathbb{R}^k$
with $v^{(k)}_0 = 0$ and $v^{(k)}_{i+1} = e_i$ ($i \in \mathrm{Fin}\,k$). -/
noncomputable def stdEuclideanVertices (k : ℕ) :
    Fin (k + 1) → EuclideanSpace ℝ (Fin k) :=
  Fin.cases 0 (fun j : Fin k ↦ EuclideanSpace.single j (1 : ℝ))

/-- Definitional unfolding of `Affine.Simplex.stdEuclideanVertices` via `Fin.cases`. -/
theorem stdEuclideanVertices_def (k : ℕ) :
    stdEuclideanVertices k = Fin.cases 0 (fun j : Fin k ↦ EuclideanSpace.single j (1 : ℝ)) :=
  rfl

/-- The $0$-th vertex of `Affine.Simplex.stdEuclideanVertices` is $0$. -/
@[simp, grind =]
theorem stdEuclideanVertices_zero (k : ℕ) :
    stdEuclideanVertices k 0 = 0 :=
  rfl

/-- The $(i + 1)$-st vertex of `Affine.Simplex.stdEuclideanVertices` is the $i$-th standard basis
vector $e_i$. -/
@[simp, grind =]
theorem stdEuclideanVertices_succ (k : ℕ) (i : Fin k) :
    stdEuclideanVertices k i.succ = EuclideanSpace.single i (1 : ℝ) :=
  rfl

/-- For every $k \in \mathbb{N}$, the edge vectors $v^{(k)}_{i+1} - v^{(k)}_0 = e_i$ of
`Affine.Simplex.stdEuclideanVertices` are linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_stdEuclideanVertices (k : ℕ) :
    LinearIndependent ℝ
      (fun i : Fin k ↦ stdEuclideanVertices k i.succ - stdEuclideanVertices k 0) := by
  refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
  have hgi := congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v i) hg
  simpa [Pi.single_apply] using hgi

/-- The canonical Euclidean $k$-simplex $s_{\mathrm{std},k}$ in $\mathbb{R}^k$ with vertices
$0, e_0, \dots, e_{k-1}$. -/
noncomputable def stdEuclideanSimplex (k : ℕ) :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin k)) k :=
  ofLinearIndependentSubZero (stdEuclideanVertices k) (linearIndependent_stdEuclideanVertices k)

/-- Definitional unfolding of `Affine.Simplex.stdEuclideanSimplex` via
`Affine.Simplex.ofLinearIndependentSubZero`. -/
theorem stdEuclideanSimplex_def (k : ℕ) :
    stdEuclideanSimplex k =
      ofLinearIndependentSubZero (stdEuclideanVertices k)
        (linearIndependent_stdEuclideanVertices k) :=
  rfl

/-- The $0$-th vertex of `Affine.Simplex.stdEuclideanSimplex` is $0$. -/
@[simp, grind =]
theorem stdEuclideanSimplex_points_zero (k : ℕ) :
    (stdEuclideanSimplex k).points 0 = 0 :=
  rfl

/-- The $(i + 1)$-st vertex of `Affine.Simplex.stdEuclideanSimplex` is the $i$-th standard basis
vector $e_i$. -/
@[simp, grind =]
theorem stdEuclideanSimplex_points_succ (k : ℕ) (i : Fin k) :
    (stdEuclideanSimplex k).points i.succ = EuclideanSpace.single i (1 : ℝ) :=
  rfl

/-- Applying the canonical affine coordinate map `Affine.Simplex.coordMap` of
`Affine.Simplex.stdEuclideanSimplex` to $\alpha \in \mathbb{R}^k$ returns $\alpha$. -/
@[simp, grind =]
theorem stdEuclideanSimplex_coordMap_apply {k : ℕ} (α : EuclideanSpace ℝ (Fin k)) :
    (stdEuclideanSimplex k).coordMap α = α := by
  ext j
  simp [coordMap_apply, Pi.single_apply]

/-- The closed simplex of `Affine.Simplex.stdEuclideanSimplex` coincides with
`TauCeti.fullSimplex`. -/
@[simp, grind =]
theorem stdEuclideanSimplex_closedSimplex (k : ℕ) :
    (stdEuclideanSimplex k).closedSimplex = TauCeti.fullSimplex k := by
  rw [← (stdEuclideanSimplex k).image_coordMap_fullSimplex]
  ext α
  simp

/-- For any positive-dimensional real simplex $s$ ($k \ge 1$) in a real vector space $V$, its
closed simplex $\Delta(s)$ contains at least two distinct points. -/
theorem nontrivial_closedSimplex {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ} [NeZero k]
    (s : Affine.Simplex ℝ V k) : Nontrivial s.closedSimplex := by
  refine ⟨⟨s.points 0, s.point_mem_closedSimplex 0⟩,
    ⟨s.points (Fin.last k), s.point_mem_closedSimplex (Fin.last k)⟩, ?_⟩
  intro h
  have hidx : (0 : Fin (k + 1)) = Fin.last k :=
    s.independent.injective (congrArg Subtype.val h)
  exact (NeZero.ne k) (congrArg Fin.val hidx).symm

/-- The closed simplex of the canonical Euclidean $2$-simplex in $\mathbb{R}^2$ is nontrivial. -/
instance instNontrivialClosedSimplexStdTwo :
    Nontrivial (stdEuclideanSimplex 2).closedSimplex :=
  (stdEuclideanSimplex 2).nontrivial_closedSimplex

/-- In dimension $2$, there exists a $2$-simplex $s$ in $\mathbb{R}^2$ whose closed simplex
$\Delta(s)$ is compact, contains its barycenter, and does not contain $2 e_0$. -/
theorem exists_stdSimplex_two_compact_centroid_mem_notMem :
    ∃ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2,
      IsCompact s.closedSimplex ∧ s.centroid ∈ s.closedSimplex ∧
        EuclideanSpace.single 0 (2 : ℝ) ∉ s.closedSimplex :=
  ⟨stdEuclideanSimplex 2, (stdEuclideanSimplex 2).isCompact_closedSimplex,
    (stdEuclideanSimplex 2).centroid_mem_closedSimplex,
    by rw [stdEuclideanSimplex_closedSimplex]; exact TauCeti.single_two_notMem_fullSimplex_two⟩

/-- In dimension $2$, there exists a $2$-simplex $s$ in $\mathbb{R}^2$ whose closed simplex
$\Delta(s)$ is compact. -/
theorem exists_isCompact_closedSimplex_two :
    ∃ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2, IsCompact s.closedSimplex :=
  ⟨stdEuclideanSimplex 2, (stdEuclideanSimplex 2).isCompact_closedSimplex⟩

/-- In dimension $2$, there exists a $2$-simplex $s$ in $\mathbb{R}^2$ whose barycenter belongs to
`Affine.Simplex.closedSimplex`. -/
theorem exists_centroid_mem_closedSimplex_two :
    ∃ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2, s.centroid ∈ s.closedSimplex :=
  ⟨stdEuclideanSimplex 2, (stdEuclideanSimplex 2).centroid_mem_closedSimplex⟩

/-- In dimension $2$, there exists a $2$-simplex $s$ in $\mathbb{R}^2$ such that $2 e_0$ does not
belong to `Affine.Simplex.closedSimplex`. -/
theorem exists_single_two_notMem_closedSimplex_two :
    ∃ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2,
      EuclideanSpace.single 0 (2 : ℝ) ∉ s.closedSimplex :=
  ⟨stdEuclideanSimplex 2,
    by rw [stdEuclideanSimplex_closedSimplex]; exact TauCeti.single_two_notMem_fullSimplex_two⟩

end Affine.Simplex

end CanonicalEuclideanSimplex
