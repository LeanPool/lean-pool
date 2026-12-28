/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.Polytopes.EulerCharacteristic
public import LeanPool.Polytopes.MainTheorem
public import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Euler's relation for convex polytopes

For the convex hull of a nonempty finite set of points in a finite-dimensional real inner product
space, the numbers `f_d` of faces of dimension `d` satisfy `f₀ - f₁ + f₂ - ⋯ = 1`, the polytope
itself being counted. In dimension three this is Euler's formula: the vertices and the
two-dimensional faces of a polytope with nonempty interior exceed its edges by two.

Faces are defined without reference to a presentation, as the nonempty convex extreme subsets. For
a polytope given by finitely many linear inequalities, every face is the set of points where some of
the inequalities are equalities (`exists_closedCell`). The sets of points with the same equalities
partition the polytope into relatively open convex pieces, one for each face. The Minkowski–Weyl
theorem (`MainTheoremOfPolytopes`) passes from inequalities to convex hulls.

## Main definitions

* `EulerRelation.IsConvexFace`: the nonempty faces of a set.
* `EulerRelation.faceCount`: the number of nonempty faces of a given dimension.

## Main statements

* `EulerRelation.sum_neg_one_pow_mul_faceCount_halfspaceInter`: Euler's relation for a bounded
  intersection of finitely many half-spaces.
* `EulerRelation.sum_neg_one_pow_mul_faceCount_convexHull`: Euler's relation for the convex hull of
  a finite set.
* `EulerRelation.ncard_extremePoints_add_faceCount_two`: Euler's formula in dimension three.

## References

* L. Euler, *Elementa doctrinae solidorum* (E230), Proposition IV, where the formula is stated and
  its proof left open.
* J. Lawrence, *A short proof of Euler's relation for convex polytopes*, Canad. Math. Bull. 40
  (1997), 471–474, for another proof and the history.
-/

@[expose] public section

open Finset

namespace EulerRelation

section Compact

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### Faces of an intersection of half-spaces -/

/-- A nonempty face of `P`, of any dimension: a nonempty convex extreme subset of `P`. The set `P`
itself is one when it is convex and nonempty. -/
def IsConvexFace (P F : Set V) : Prop := IsExtreme ℝ P F ∧ Convex ℝ F ∧ F.Nonempty

/-- The number of nonempty faces of dimension `d` (`0` if there are infinitely many). -/
noncomputable def faceCount (P : Set V) (d : ℕ) : ℕ :=
  {F | IsConvexFace P F ∧ Module.finrank ℝ (vectorSpan ℝ F) = d}.ncard

variable {I : Type*} [Fintype I]

/-- The intersection of the half-spaces `l i x ≤ b i`. -/
def halfspaceInter (l : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) : Set V := {x | ∀ i, l i x ≤ b i}

variable (l : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)

open Classical in
/-- The constraints that are equalities at `x`. -/
noncomputable def activeSet (x : V) : Finset I := univ.filter fun i ↦ l i x = b i

/-- The common kernel of the linear forms indexed by `A`. -/
def activeDirection (A : Finset I) : Submodule ℝ V := ⨅ i ∈ A, LinearMap.ker (l i)

/-- The points at which the constraints of `A`, and no others, are equalities. -/
def openCell (A : Finset I) : Set V := {x | x ∈ halfspaceInter l b ∧ activeSet l b x = A}

/-- The points at which the constraints of `A`, and perhaps others, are equalities. -/
def closedCell (A : Finset I) : Set V := {x | x ∈ halfspaceInter l b ∧ ∀ i ∈ A, l i x = b i}

variable {l b}

theorem mem_activeSet {x : V} {i : I} : i ∈ activeSet l b x ↔ l i x = b i := by simp [activeSet]

omit [Fintype I] in
theorem mem_activeDirection {A : Finset I} {w : V} :
    w ∈ activeDirection l A ↔ ∀ i ∈ A, l i w = 0 := by
  simp [activeDirection]

theorem openCell_subset_closedCell {A : Finset I} : openCell l b A ⊆ closedCell l b A := by
  rintro x ⟨hx, rfl⟩
  exact ⟨hx, fun i hi ↦ mem_activeSet.1 hi⟩

omit [Fintype I] in
theorem convex_halfspaceInter : Convex ℝ (halfspaceInter l b) := by
  intro x hx y hy p q hp hq hpq i
  have h1 := mul_le_mul_of_nonneg_left (hx i) hp
  have h2 := mul_le_mul_of_nonneg_left (hy i) hq
  have h3 : p * b i + q * b i = b i := by rw [← add_mul, hpq, one_mul]
  simp only [map_add, map_smul, smul_eq_mul]
  linarith

omit [Fintype I] in
theorem convex_closedCell (A : Finset I) : Convex ℝ (closedCell l b A) := by
  intro x hx y hy p q hp hq hpq
  refine ⟨convex_halfspaceInter hx.1 hy.1 hp hq hpq, fun i hi ↦ ?_⟩
  simp only [map_add, map_smul, smul_eq_mul, hx.2 i hi, hy.2 i hi]
  rw [← add_mul, hpq, one_mul]

omit [Fintype I] in
/-- A constraint that is an equality inside a segment is an equality at both ends. -/
theorem eq_and_eq_of_mem_openSegment {x y z : V} (hx : x ∈ halfspaceInter l b)
    (hy : y ∈ halfspaceInter l b) (hz : z ∈ openSegment ℝ x y) {i : I} (hi : l i z = b i) :
    l i x = b i ∧ l i y = b i := by
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hz
  simp only [map_add, map_smul, smul_eq_mul] at hi
  have h1 := hx i
  have h2 := hy i
  have h3 : p * (b i - l i x) + q * (b i - l i y) = 0 := by
    linear_combination b i * hpq - hi
  have h4 : 0 ≤ p * (b i - l i x) := mul_nonneg hp.le (sub_nonneg.2 h1)
  have h5 : 0 ≤ q * (b i - l i y) := mul_nonneg hq.le (sub_nonneg.2 h2)
  have h6 : b i - l i x = 0 :=
    (mul_eq_zero.1 (by linarith : p * (b i - l i x) = 0)).resolve_left hp.ne'
  have h7 : b i - l i y = 0 :=
    (mul_eq_zero.1 (by linarith : q * (b i - l i y) = 0)).resolve_left hq.ne'
  constructor <;> linarith

theorem exists_add_smul_mem_openCell {A : Finset I} {x w : V} (hx : x ∈ openCell l b A)
    (hw : w ∈ activeDirection l A) :
    ∃ ε > 0, ∀ s : ℝ, |s| < ε → x + s • w ∈ openCell l b A := by
  obtain ⟨hxs, rfl⟩ := hx
  have h1 : ∀ᶠ s : ℝ in nhds 0, ∀ i, l i x < b i → l i x + s * l i w < b i := by
    refine Filter.eventually_all.2 fun i ↦ ?_
    by_cases hi : l i x < b i
    · have : Filter.Tendsto (fun s : ℝ ↦ l i x + s * l i w) (nhds 0) (nhds (l i x + 0 * l i w)) :=
        (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
      rw [zero_mul, add_zero] at this
      exact (this.eventually_lt_const hi).mono fun s hs _ ↦ hs
    · exact Filter.Eventually.of_forall fun s h ↦ absurd h hi
  obtain ⟨ε, h0, hε⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨ε, h0, fun s hs ↦ ?_⟩
  have h2 := hε (y := s) (by simpa using hs)
  have h3 : ∀ i, l i (x + s • w) = l i x + s * l i w := fun i ↦ by simp
  have h4 : ∀ i, l i x = b i → l i w = 0 := fun i hi ↦
    mem_activeDirection.1 hw i (mem_activeSet.2 hi)
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [h3]
    rcases (hxs i).lt_or_eq with h | h
    · exact (h2 i h).le
    · rw [h4 i h, mul_zero, add_zero, h]
  · ext i
    rw [mem_activeSet, mem_activeSet, h3]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h4 i h, mul_zero, add_zero, h]⟩
    by_contra hne
    exact (h2 i ((hxs i).lt_of_ne hne)).ne h

theorem isConvexPiece_openCell {A : Finset I} (hA : (openCell l b A).Nonempty) :
    IsConvexPiece (openCell l b A) (activeDirection l A) where
  nonempty := hA
  convex := by
    refine convex_iff_openSegment_subset.2 fun x hx y hy z hz ↦ ?_
    have hzs : z ∈ halfspaceInter l b :=
      convex_iff_openSegment_subset.1 convex_halfspaceInter hx.1 hy.1 hz
    refine ⟨hzs, ?_⟩
    ext i
    rw [mem_activeSet]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← hx.2, mem_activeSet]
      exact (eq_and_eq_of_mem_openSegment hx.1 hy.1 hz h).1
    · obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hz
      exact (convex_closedCell A (openCell_subset_closedCell hx) (openCell_subset_closedCell hy)
        hp.le hq.le hpq).2 i h
  sub_mem x hx y hy := mem_activeDirection.2 fun i hi ↦ by
    rw [map_sub, (openCell_subset_closedCell hx).2 i hi, (openCell_subset_closedCell hy).2 i hi,
      sub_self]
  move _ hx _ hw := exists_add_smul_mem_openCell hx hw

theorem vectorSpan_closedCell {A : Finset I} (hA : (openCell l b A).Nonempty) :
    vectorSpan ℝ (closedCell l b A) = activeDirection l A := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun w hw ↦ ?_
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact mem_activeDirection.2 fun i hi ↦ by
      change l i (x - y) = 0
      rw [map_sub, hx.2 i hi, hy.2 i hi, sub_self]
  · obtain ⟨x, hx⟩ := hA
    obtain ⟨ε, h0, hε⟩ := exists_add_smul_mem_openCell hx hw
    have h1 := hε (ε / 2) (by rw [abs_of_pos (by positivity)]; linarith)
    have h2 := vsub_mem_vectorSpan ℝ (openCell_subset_closedCell h1) (openCell_subset_closedCell hx)
    rw [vsub_eq_sub, add_sub_cancel_left] at h2
    exact (Submodule.smul_mem_iff _ (by positivity)).1 h2

theorem isConvexFace_closedCell {A : Finset I} (hA : (openCell l b A).Nonempty) :
    IsConvexFace (halfspaceInter l b) (closedCell l b A) := by
  refine ⟨⟨fun x hx ↦ hx.1, fun x hx y hy z hz h ↦ ⟨hx, fun i hi ↦ ?_⟩⟩, convex_closedCell A,
    hA.mono openCell_subset_closedCell⟩
  exact (eq_and_eq_of_mem_openSegment hx hy h (hz.2 i hi)).1

/-- Every nonempty face is a closed cell. -/
theorem exists_closedCell {F : Set V} (hF : IsConvexFace (halfspaceInter l b) F) :
    ∃ A : Finset I, (openCell l b A).Nonempty ∧ closedCell l b A = F := by
  classical
  obtain ⟨hE, hc, hn⟩ := hF
  -- a point of the face with as few equalities as possible
  obtain ⟨x, hx, hmin⟩ := exists_minimalFor_of_wellFoundedLT (· ∈ F) (fun x ↦ #(activeSet l b x)) hn
  have hxs := hE.subset hx
  refine ⟨activeSet l b x, ⟨x, hxs, rfl⟩, Set.Subset.antisymm ?_ fun y hy ↦ ?_⟩
  · rintro y ⟨hys, hy⟩
    -- the segment from `y` to `x` can be prolonged
    have hw : x - y ∈ activeDirection l (activeSet l b x) := mem_activeDirection.2 fun i hi ↦ by
      rw [map_sub, hy i hi, mem_activeSet.1 hi, sub_self]
    obtain ⟨ε, h0, hε⟩ :=
      exists_add_smul_mem_openCell (⟨hxs, rfl⟩ : x ∈ openCell l b (activeSet l b x)) hw
    have h1 := hε (ε / 2) (by rw [abs_of_pos (by positivity)]; linarith)
    refine hE.left_mem_of_mem_openSegment hys h1.1 hx ?_
    have h2 : (0 : ℝ) < 1 + ε / 2 := by positivity
    refine ⟨ε / 2 / (1 + ε / 2), 1 / (1 + ε / 2), by positivity, by positivity, by
      field_simp; ring, ?_⟩
    have h3 : x + (ε / 2) • (x - y) = (1 + ε / 2) • x - (ε / 2) • y := by module
    rw [h3, smul_sub, smul_smul, smul_smul, one_div, inv_mul_cancel₀ h2.ne', one_smul,
      div_eq_inv_mul]
    abel
  · refine ⟨hE.subset hy, fun i hi ↦ ?_⟩
    -- the equalities at the midpoint of `x` and `y` are those common to both
    set z : V := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y with hz
    have hzo : z ∈ openSegment ℝ x y := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hzF : z ∈ F := hc hx hy (by norm_num) (by norm_num) (by norm_num)
    have hsub : activeSet l b z ⊆ activeSet l b x := fun k hk ↦
      mem_activeSet.2 (eq_and_eq_of_mem_openSegment hxs (hE.subset hy) hzo (mem_activeSet.1 hk)).1
    have heq : activeSet l b z = activeSet l b x :=
      eq_of_subset_of_card_le hsub (hmin hzF (card_le_card hsub))
    rw [← heq] at hi
    exact (eq_and_eq_of_mem_openSegment hxs (hE.subset hy) hzo (mem_activeSet.1 hi)).2

theorem closedCell_injOn {A B : Finset I} (hA : (openCell l b A).Nonempty)
    (hB : (openCell l b B).Nonempty) (h : closedCell l b A = closedCell l b B) : A = B := by
  obtain ⟨x, hx⟩ := hA
  obtain ⟨y, hy⟩ := hB
  refine Subset.antisymm (fun i hi ↦ ?_) fun i hi ↦ ?_
  · rw [← hy.2, mem_activeSet]
    exact (h ▸ openCell_subset_closedCell hy : y ∈ closedCell l b A).2 i hi
  · rw [← hx.2, mem_activeSet]
    exact (h ▸ openCell_subset_closedCell hx : x ∈ closedCell l b B).2 i hi

open Classical in
/-- The sets of constraints whose open cell is nonempty. -/
noncomputable def cells (l : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) : Finset (Finset I) :=
  univ.filter fun A ↦ (openCell l b A).Nonempty

theorem mem_cells {A : Finset I} : A ∈ cells l b ↔ (openCell l b A).Nonempty := by simp [cells]

theorem faceCount_eq_card_cells (d : ℕ) : faceCount (halfspaceInter l b) d =
    #{A ∈ cells l b | Module.finrank ℝ (activeDirection l A) = d} := by
  classical
  rw [faceCount, ← Set.ncard_coe_finset, eq_comm]
  refine Set.ncard_congr (fun A _ ↦ closedCell l b A) ?_ ?_ ?_
  · intro A hA
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hA)
    exact ⟨isConvexFace_closedCell (mem_cells.1 h1), by
      rwa [vectorSpan_closedCell (mem_cells.1 h1)]⟩
  · intro A B hA hB h
    exact closedCell_injOn (mem_cells.1 (mem_filter.1 (mem_coe.1 hA)).1)
      (mem_cells.1 (mem_filter.1 (mem_coe.1 hB)).1) h
  · rintro F ⟨hF, hd⟩
    obtain ⟨A, hA, rfl⟩ := exists_closedCell hF
    exact ⟨A, mem_coe.2 (mem_filter.2 ⟨mem_cells.2 hA, by rwa [← vectorSpan_closedCell hA]⟩), rfl⟩

omit [Fintype I] in
theorem isCompact_halfspaceInter [FiniteDimensional ℝ V]
    (hb : Bornology.IsBounded (halfspaceInter l b)) :
    IsCompact (halfspaceInter l b) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ hb
  rw [halfspaceInter, Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_le (l i).continuous_of_finiteDimensional continuous_const

omit [Fintype I] in
/-- **Euler's relation** for a nonempty bounded intersection of finitely many half-spaces: the
alternating sum of the numbers of faces, the polytope itself included, is `1`. -/
theorem sum_neg_one_pow_mul_faceCount_halfspaceInter [Finite I]
    [FiniteDimensional ℝ V]
    (hb : Bornology.IsBounded (halfspaceInter l b)) (hn : (halfspaceInter l b).Nonempty) :
    ∑ d ∈ range (Module.finrank ℝ V + 1), (-1 : ℤ) ^ d * faceCount (halfspaceInter l b) d = 1 := by
  classical
  have := Fintype.ofFinite I
  have h := sum_neg_one_pow_finrank_eq_one _ (⊤ : Submodule ℝ V) rfl
    (halfspaceInter l b) (isCompact_halfspaceInter hb) convex_halfspaceInter hn
    (fun _ _ _ _ ↦ Submodule.mem_top) (cells l b) (openCell l b) (activeDirection l)
    (fun A hA ↦ isConvexPiece_openCell (mem_cells.1 hA))
    (fun A _ B _ x hx hx' ↦ hx.2.symm.trans hx'.2)
    fun x ↦ ⟨fun hx ↦ ⟨activeSet l b x, mem_cells.2 ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx⟩ ↦ hx.1⟩
  refine Eq.trans ?_ h
  rw [← sum_fiberwise_of_maps_to (s := cells l b) (t := range (Module.finrank ℝ V + 1))
    (g := fun A ↦ Module.finrank ℝ (activeDirection l A))
    fun A _ ↦ mem_range.2 (Nat.lt_succ_of_le (Submodule.finrank_le _))]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [faceCount_eq_card_cells, sum_congr rfl (g := fun _ ↦ (-1 : ℤ) ^ d) fun A hA ↦
    congrArg ((-1 : ℤ) ^ ·) (mem_filter.1 hA).2,
    sum_const, nsmul_eq_mul, mul_comm]

/-- The faces of dimension `0` are the extreme points. -/
theorem faceCount_zero [FiniteDimensional ℝ V] (P : Set V) :
    faceCount P 0 = (P.extremePoints ℝ).ncard := by
  rw [faceCount, ← Set.ncard_image_of_injective (P.extremePoints ℝ) Set.singleton_injective]
  congr 1
  ext F
  constructor
  · rintro ⟨⟨hE, -, x, hx⟩, hd⟩
    have h0 : vectorSpan ℝ F = ⊥ := Submodule.finrank_eq_zero.1 hd
    have hF : F = {x} := by
      refine Set.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy ↦ ?_⟩
      have := vsub_mem_vectorSpan ℝ hy hx
      rwa [h0, Submodule.mem_bot, vsub_eq_zero_iff_eq] at this
    exact ⟨x, isExtreme_singleton.1 (hF ▸ hE), hF.symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨isExtreme_singleton.2 hx, convex_singleton x, Set.singleton_nonempty x⟩, by simp⟩

omit [Fintype I] in
/-- A polytope with nonempty interior is its only face of full dimension. -/
theorem faceCount_finrank [Finite I] [FiniteDimensional ℝ V]
    (hi : (interior (halfspaceInter l b)).Nonempty) :
    faceCount (halfspaceInter l b) (Module.finrank ℝ V) = 1 := by
  have := Fintype.ofFinite I
  rw [faceCount, Set.ncard_eq_one]
  refine ⟨halfspaceInter l b, Set.eq_singleton_iff_unique_mem.2 ⟨⟨⟨IsExtreme.refl ℝ _,
    convex_halfspaceInter, hi.mono interior_subset⟩, ?_⟩, ?_⟩⟩
  · rw [← direction_affineSpan,
      (convex_halfspaceInter.interior_nonempty_iff_affineSpan_eq_top).1 hi,
      AffineSubspace.direction_top, finrank_top]
  · rintro F ⟨hF, hd⟩
    obtain ⟨A, hA, rfl⟩ := exists_closedCell hF
    rw [vectorSpan_closedCell hA] at hd
    have h1 : activeDirection l A = ⊤ := Submodule.eq_top_of_finrank_eq hd
    obtain ⟨x, hx⟩ := hA
    refine Set.Subset.antisymm (fun y hy ↦ hy.1) fun y hy ↦ ⟨hy, fun i hiA ↦ ?_⟩
    have h2 := mem_activeDirection.1 (h1 ▸ Submodule.mem_top : y - x ∈ activeDirection l A) i hiA
    rwa [map_sub, (openCell_subset_closedCell hx).2 i hiA, sub_eq_zero] at h2

end Compact

section ConvexHull

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The convex hull of a nonempty finite set is an intersection of finitely many half-spaces. -/
theorem exists_halfspaceInter_eq_convexHull {S : Set E} (hS : S.Finite) (hn : S.Nonempty) :
    ∃ (I : Type) (_ : Finite I) (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ),
      halfspaceInter l b = convexHull ℝ S := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rcases subsingleton_or_nontrivial E with h | h
  · refine ⟨Empty, inferInstance, fun i ↦ i.elim, fun i ↦ i.elim, ?_⟩
    obtain ⟨x, hx⟩ := hn
    refine Set.eq_of_subset_of_subset (fun y _ ↦ ?_) fun y _ i ↦ i.elim
    rw [Subsingleton.elim y x]
    exact subset_convexHull ℝ S hx
  · obtain ⟨H, hH, hHS⟩ := MainTheoremOfPolytopes.1 S hS
    refine ⟨H, hH, fun i ↦ i.val.f.val.toLinearMap, fun i ↦ i.val.α, ?_⟩
    rw [← Vpolytope_def hS, ← hHS, Hpolytope_def]
    ext x
    simp only [Set.mem_sInter, Set.forall_mem_image, Halfspace_mem]
    exact Subtype.forall

/-- **Euler's relation** for the convex hull of a nonempty finite set: the alternating sum of the
numbers of faces of dimension `0`, `1`, `2`, …, the polytope itself included, is `1`. -/
theorem sum_neg_one_pow_mul_faceCount_convexHull {S : Set E} (hS : S.Finite) (hn : S.Nonempty) :
    ∑ d ∈ range (Module.finrank ℝ E + 1), (-1 : ℤ) ^ d * faceCount (convexHull ℝ S) d = 1 := by
  obtain ⟨I, _, l, b, h⟩ := exists_halfspaceInter_eq_convexHull hS hn
  rw [← h]
  refine sum_neg_one_pow_mul_faceCount_halfspaceInter ?_ (h ▸ hn.convexHull)
  exact h ▸ (hS.isCompact_convexHull ℝ).isBounded

/-- **Euler's formula** `V + F = E + 2` for the convex hull of a finite set with nonempty interior
in a space of dimension three. -/
theorem ncard_extremePoints_add_faceCount_two (hE : Module.finrank ℝ E = 3) {S : Set E}
    (hS : S.Finite) (hi : (interior (convexHull ℝ S)).Nonempty) :
    ((convexHull ℝ S).extremePoints ℝ).ncard + faceCount (convexHull ℝ S) 2 =
      faceCount (convexHull ℝ S) 1 + 2 := by
  have hn : S.Nonempty := convexHull_nonempty_iff.1 (hi.mono interior_subset)
  have h := sum_neg_one_pow_mul_faceCount_convexHull hS hn
  obtain ⟨I, _, l, b, hl⟩ := exists_halfspaceInter_eq_convexHull hS hn
  have h3 := faceCount_finrank (l := l) (b := b) (hl ▸ hi)
  rw [hl, hE] at h3
  rw [hE] at h
  simp only [sum_range_succ, sum_range_zero, faceCount_zero, h3] at h
  norm_num at h
  lia

end ConvexHull

end EulerRelation
