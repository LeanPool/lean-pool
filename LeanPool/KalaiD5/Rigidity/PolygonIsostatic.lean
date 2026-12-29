/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.PolygonEdges
public import LeanPool.KalaiD5.Rigidity.Complete
public import LeanPool.KalaiD5.Rigidity.Skeleton
public import LeanPool.KalaiD5.Rigidity.Stress

/-!
# Triangulated polygons are isostatic

Let `C` be a polytope with two-dimensional vector span, with an arbitrary apex choice `a`. The
vertices are listed cyclically as `x 0, …, x (n + 2)` with `x 0` the apex of `C`
(`PolytopeSet.exists_polygon_labelling`, rotated). The only 2-face of `C` is `C`, so the
triangulated two-skeleton is the fan `s(x 0, x i)`, `1 ≤ i ≤ n + 2`, together with the rim edges
`s(x i, x (i + 1))`, `1 ≤ i ≤ n + 1`: `2 (n + 3) - 3` bars (`twoSkeleton_eq_range_polyBar`).
The rows are linearly independent: evaluating a relation at the last vertex `x (n + 2)`, which lies
only on the bars to `x 0` and to `x (n + 1)`, gives two independent vectors by
`not_collinear_of_mem_extremePoints`, and one peels off vertices downwards
(`linearIndependent_barRow_polyBar`).

* `PolytopeSet.finite_twoSkeleton`: the two-skeleton of any polytope is finite.
* `PolytopeSet.linearIndependent_barRow_twoSkeleton_of_finrank_eq_two`,
  `stressSpace_twoSkeleton_of_finrank_eq_two`, `ncard_twoSkeleton_of_finrank_eq_two`,
  `rowspace_twoSkeleton_of_finrank_eq_two`: the four assertions of the isostaticity of polygons, in
  the polytope form. The count is the additive `|B| + 3 = 2 f₀`, avoiding natural-number
  subtraction.

Here `E` is a real vector space with no finite-dimension or topology assumption. A 2-face `F` of a
polytope `R` is covered by applying these results to the polytope `F` with `a.restrict F`.
-/

@[expose] public section

open Set Module
open scoped Fin.NatCast

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### Finiteness of the two-skeleton -/

/-- The triangulated two-skeleton of a polytope is finite: every bar is a pair of vertices
(`mem_extremePoints_of_mem_twoSkeleton`) and the vertex set is finite. -/
theorem PolytopeSet.finite_twoSkeleton {P : Set E} (hP : PolytopeSet P) (a : ApexChoice P) :
    (twoSkeleton P a).Finite := by
  have hV := hP.extremePoints_finite
  refine ((hV.prod hV).image fun p : E × E => s(p.1, p.2)).subset fun e he => ?_
  induction e using Sym2.ind with
  | h x y =>
    exact ⟨(x, y), ⟨mem_extremePoints_of_mem_twoSkeleton he (Sym2.mem_mk_left _ _),
      mem_extremePoints_of_mem_twoSkeleton he (Sym2.mem_mk_right _ _)⟩, rfl⟩

/-! ### A labelling of a polygon starting at a given vertex -/

/-- A polygon labelling whose first vertex is a prescribed vertex: rotate the labelling of
`PolytopeSet.exists_polygon_labelling`. -/
private theorem exists_polygon_labelling_apex {C : Set E} (hC : PolytopeSet C)
    (h2 : Module.finrank ℝ (vectorSpan ℝ C) = 2) {c : E} (hc : c ∈ Set.extremePoints ℝ C) :
    ∃ (n : ℕ) (x : Fin (n + 3) → E), Function.Injective x ∧
      Set.range x = Set.extremePoints ℝ C ∧ x 0 = c ∧
      ∀ y z, IsEdge C y z ↔
        ∃ i : Fin (n + 3), (y = x i ∧ z = x (i + 1)) ∨ (y = x (i + 1) ∧ z = x i) := by
  obtain ⟨n, x, hinj, hrange, hedge⟩ := hC.exists_polygon_labelling h2
  obtain ⟨k, rfl⟩ : c ∈ range x := hrange ▸ hc
  refine ⟨n, fun i => x (i + k), hinj.comp (add_left_injective k), ?_, by simp, fun y z => ?_⟩
  · rw [← hrange]
    exact (Equiv.addRight k).surjective.range_comp x
  · rw [hedge]
    constructor
    · rintro ⟨i, h⟩
      refine ⟨i - k, ?_⟩
      have e1 : i - k + k = i := sub_add_cancel i k
      have e2 : i - k + 1 + k = i + 1 := by rw [add_right_comm, e1]
      simpa only [e1, e2] using h
    · rintro ⟨i, h⟩
      exact ⟨i + k, by simpa [add_right_comm] using h⟩

/-! ### Two vectors at a vertex are independent -/

/-- For three distinct vertices `a, b, c`, the vectors `c - a` and `c - b` are linearly
independent: no three vertices are collinear (`not_collinear_of_mem_extremePoints`). -/
private theorem eq_zero_of_smul_sub_add_smul_sub {P : Set E} {a b c : E}
    (ha : a ∈ Set.extremePoints ℝ P) (hb : b ∈ Set.extremePoints ℝ P)
    (hc : c ∈ Set.extremePoints ℝ P) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {α β : ℝ}
    (h : α • (c - a) + β • (c - b) = 0) : α = 0 ∧ β = 0 := by
  have hind : AffineIndependent ℝ ![a, b, c] :=
    affineIndependent_iff_not_collinear_set.2
      (not_collinear_of_mem_extremePoints ha hb hc hab hac hbc)
  have key := affineIndependent_iff.1 hind Finset.univ ![-α, -β, α + β]
    (by simp [Fin.sum_univ_three]; ring) (by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [← h]
      simp only [smul_sub, add_smul, neg_smul]
      abel)
  exact ⟨neg_eq_zero.1 (key 0 (Finset.mem_univ _)), neg_eq_zero.1 (key 1 (Finset.mem_univ _))⟩

/-! ### The fan-and-rim bars of a polygon -/

/-- The bars of the triangulated polygon on the vertices `v 0, …, v (n + 2)`: the fan bars
`s(v 0, v (k + 1))`, `k < n + 2`, and the rim bars `s(v (k + 1), v (k + 2))`, `k < n + 1`. -/
private def polyBar (n : ℕ) (v : ℕ → E) : Fin (n + 2) ⊕ Fin (n + 1) → Sym2 E
  | .inl k => s(v 0, v (k + 1))
  | .inr k => s(v (k + 1), v (k + 2))

/-- The coefficient of the `k`-th fan bar, extended by zero to all `k : ℕ`. -/
private def coefA (n : ℕ) (g : Fin (n + 2) ⊕ Fin (n + 1) → ℝ) (k : ℕ) : ℝ :=
  if h : k < n + 2 then g (.inl ⟨k, h⟩) else 0

/-- The coefficient of the `k`-th rim bar, extended by zero to all `k : ℕ`. -/
private def coefB (n : ℕ) (g : Fin (n + 2) ⊕ Fin (n + 1) → ℝ) (k : ℕ) : ℝ :=
  if h : k < n + 1 then g (.inr ⟨k, h⟩) else 0

open Classical in
omit [Module ℝ E] in
/-- The row of `s(a, b)` at a point `p`. -/
private theorem barRow_apply (a b p : E) :
    barRow s(a, b) p = (if p = a then a - b else 0) + (if p = b then b - a else 0) := by
  classical
  rw [barRow_mk, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp only [eq_comm]

/-- Evaluating a combination of the rows of the polygon bars at the vertex `v (m + 1)`. -/
private theorem eval_polyBar {n : ℕ} {v : ℕ → E}
    (hv : ∀ a b, a ≤ n + 2 → b ≤ n + 2 → v a = v b → a = b)
    (g : Fin (n + 2) ⊕ Fin (n + 1) → ℝ) {m : ℕ} (hm : m ≤ n + 1) :
    (∑ i, g i • barRow (polyBar n v i)) (v (m + 1)) =
      coefA n g m • (v (m + 1) - v 0) + coefB n g m • (v (m + 1) - v (m + 2)) +
        (if m = 0 then 0 else coefB n g (m - 1)) • (v (m + 1) - v m) := by
  classical
  rw [Finsupp.finsetSum_apply, Fintype.sum_sum_type]
  have hfan : ∀ k : Fin (n + 2), (g (.inl k) • barRow (polyBar n v (.inl k))) (v (m + 1)) =
      if (k : ℕ) = m then coefA n g m • (v (m + 1) - v 0) else 0 := by
    intro k
    have h0 : v (m + 1) ≠ v 0 := fun h => by
      have := hv _ _ (by omega) (by omega) h
      omega
    have hk : g (.inl k) = coefA n g k := by simp [coefA, k.2]
    simp only [polyBar, Finsupp.smul_apply, barRow_apply, h0, ite_false, zero_add, hk]
    by_cases hkm : (k : ℕ) = m
    · subst hkm
      simp
    · have : v (m + 1) ≠ v (k + 1) := fun h => hkm (by
        have := hv _ _ (by omega) (by omega) h
        omega)
      simp [this, hkm]
  have hrim : ∀ k : Fin (n + 1), (g (.inr k) • barRow (polyBar n v (.inr k))) (v (m + 1)) =
      (if (k : ℕ) = m then coefB n g m • (v (m + 1) - v (m + 2)) else 0) +
        (if (k : ℕ) + 1 = m then coefB n g k • (v (m + 1) - v m) else 0) := by
    intro k
    have hk : g (.inr k) = coefB n g k := by simp [coefB, k.2]
    simp only [polyBar, Finsupp.smul_apply, barRow_apply, hk, smul_add, smul_ite, smul_zero]
    have e1 : v (m + 1) = v (k + 1) ↔ (k : ℕ) = m := by
      constructor
      · intro h
        have := hv _ _ (by omega) (by omega) h
        omega
      · intro h
        rw [h]
    have e2 : v (m + 1) = v (k + 2) ↔ (k : ℕ) + 1 = m := by
      constructor
      · intro h
        have := hv _ _ (by omega) (by omega) h
        omega
      · intro h
        rw [← h]
    simp only [e1, e2]
    refine congrArg₂ _ ?_ ?_
    · split_ifs with h
      · subst h
        rfl
      · rfl
    · split_ifs with h
      · subst h
        rfl
      · rfl
  simp only [hfan, hrim]
  rw [Fin.sum_univ_eq_sum_range
    (fun k => if k = m then coefA n g m • (v (m + 1) - v 0) else 0) (n + 2),
    Finset.sum_ite_eq', Finset.sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range
    (fun k => if k = m then coefB n g m • (v (m + 1) - v (m + 2)) else 0) (n + 1),
    Fin.sum_univ_eq_sum_range
    (fun k => if k + 1 = m then coefB n g k • (v (m + 1) - v m) else 0) (n + 1)]
  have hmr : m ∈ Finset.range (n + 2) := Finset.mem_range.2 (by omega)
  rw [Finset.sum_ite_eq']
  simp only [hmr, ↓reduceIte, add_assoc]
  congr 1
  congr 1
  · by_cases hmn : m < n + 1
    · simp [hmn]
    · have : coefB n g m = 0 := by simp [coefB, hmn]
      simp [this]
  · rcases m with _ | j
    · simp
    · have h0 : j + 1 ≠ 0 := Nat.succ_ne_zero j
      simp only [h0, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [hi]
      · intro h
        exact absurd (Finset.mem_range.2 (by omega)) h

/-- **The rows of the polygon bars are linearly independent.** Peeling off the last vertex: the
relation evaluated at `v (m + 1)` involves only the fan bar to `v 0` and the rim bars to `v m`
and `v (m + 2)`; for `m = n + 1` there is no bar to `v (n + 3)`, so the rim coefficients vanish
by downward induction, and the fan coefficients last. -/
private theorem linearIndependent_barRow_polyBar {C : Set E} {n : ℕ} {v : ℕ → E}
    (hv : ∀ a b, a ≤ n + 2 → b ≤ n + 2 → v a = v b → a = b)
    (hext : ∀ k, k ≤ n + 2 → v k ∈ Set.extremePoints ℝ C) :
    LinearIndependent ℝ (fun i => barRow (polyBar n v i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have heval : ∀ m, m ≤ n + 1 →
      coefA n g m • (v (m + 1) - v 0) + coefB n g m • (v (m + 1) - v (m + 2)) +
        (if m = 0 then 0 else coefB n g (m - 1)) • (v (m + 1) - v m) = 0 := fun m hm => by
    rw [← eval_polyBar hv g hm, hg]
    rfl
  have hne : ∀ a b, a ≤ n + 2 → b ≤ n + 2 → a ≠ b → v a ≠ v b := fun a b ha hb hab h =>
    hab (hv a b ha hb h)
  have hB : ∀ d m, m + d = n + 1 → coefB n g m = 0 := by
    intro d
    induction d with
    | zero => intro m hm; simp [coefB, show m = n + 1 by omega]
    | succ d ih =>
      intro m hm
      have h1 := ih (m + 1) (by omega)
      have h2 := heval (m + 1) (by omega)
      rw [h1, zero_smul, add_zero] at h2
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h2
      exact (eq_zero_of_smul_sub_add_smul_sub (hext 0 (by omega)) (hext (m + 1) (by omega))
        (hext (m + 1 + 1) (by omega))
        (hne _ _ (by omega) (by omega) (by omega)) (hne _ _ (by omega) (by omega) (by omega))
        (hne _ _ (by omega) (by omega) (by omega)) h2).2
  have hBall : ∀ j, j ≤ n + 1 → coefB n g j = 0 := fun j hj => hB (n + 1 - j) j (by omega)
  have hA : ∀ m, m ≤ n + 1 → coefA n g m = 0 := by
    intro m hm
    have h3 : (if m = 0 then 0 else coefB n g (m - 1)) = 0 := by
      by_cases h : m = 0
      · simp [h]
      · simp only [h, ↓reduceIte]
        exact hBall _ (by omega)
    have h1 := heval m hm
    rw [hBall m hm, h3, zero_smul, zero_smul, add_zero, add_zero] at h1
    rcases smul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd (sub_eq_zero.1 h) (hne _ _ (by omega) (by omega) (by omega))
  rintro (k | k)
  · simpa [coefA, k.2] using hA k (by omega)
  · simpa [coefB, k.2] using hBall k (by omega)

/-! ### The two-skeleton of a polygon is the fan and rim -/

/-- The top face `C` of a polytope, as a `Face C`. -/
private def topFace (C : Set E) (hC : PolytopeSet C) : Face C := ⟨C, IsFaceOf.self hC.convex⟩

/-- The top face of a polygon has rank `3`. -/
private theorem rank_topFace {C : Set E} (hC : PolytopeSet C)
    (h2 : Module.finrank ℝ (vectorSpan ℝ C) = 2) (hne : C.Nonempty) : (topFace C hC).rank = 3 := by
  rw [topFace, Face.rank_eq_finrank_vectorSpan_add_one _ hne]
  exact congrArg (· + 1) h2

/-- The only 2-face of a polygon is the polygon itself. -/
private theorem eq_topFace_of_rank_eq_three {C : Set E} (hC : PolytopeSet C)
    (h2 : Module.finrank ℝ (vectorSpan ℝ C) = 2) (hne : C.Nonempty) {G : Face C}
    (hG : G.rank = 3) : G = topFace C hC :=
  SetLike.coe_injective ((Face.coe_eq_iff_rank_eq hC hne G).2 (by rw [hG, h2]))

/-- The combinatorial data of a polygon with a given apex choice: vertices `v 0, …, v (n + 2)`,
pairwise distinct, listing the `n + 3` vertices of `C`, with `twoSkeleton C a` the fan-and-rim
bars `polyBar n v`. -/
private theorem exists_polyBar {C : Set E} (hC : PolytopeSet C)
    (h2 : Module.finrank ℝ (vectorSpan ℝ C) = 2) (a : ApexChoice C) :
    ∃ (n : ℕ) (v : ℕ → E), (∀ a b, a ≤ n + 2 → b ≤ n + 2 → v a = v b → a = b) ∧
      (∀ k, k ≤ n + 2 → v k ∈ Set.extremePoints ℝ C) ∧
      (Set.extremePoints ℝ C).ncard = n + 3 ∧ twoSkeleton C a = range (polyBar n v) := by
  classical
  have hne : C.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    rw [vectorSpan_empty, finrank_bot] at h2
    omega
  have hrk := rank_topFace hC h2 hne
  have hc : a.apex (topFace C hC) ∈ Set.extremePoints ℝ C := a.apex_mem _ hrk
  obtain ⟨n, x, hinj, hrange, hx0, hedge⟩ := exists_polygon_labelling_apex hC h2 hc
  set v : ℕ → E := fun k => x (k : Fin (n + 3)) with hvdef
  have hv : ∀ a b, a ≤ n + 2 → b ≤ n + 2 → v a = v b → a = b := by
    intro a b ha hb h
    have := congrArg Fin.val (hinj h)
    simpa [Fin.val_natCast, Nat.mod_eq_of_lt (show a < n + 3 by omega),
      Nat.mod_eq_of_lt (show b < n + 3 by omega)] using this
  have hext : ∀ k, v k ∈ Set.extremePoints ℝ C := fun k => hrange ▸ mem_range_self _
  have hv0 : v 0 = a.apex (topFace C hC) := by simp [hvdef, hx0]
  have hvsucc : ∀ k : ℕ, v (k + 1) = x ((k : Fin (n + 3)) + 1) := fun k => by
    simp [hvdef, Nat.cast_succ]
  have hvlast : v (n + 3) = v 0 := by simp [hvdef]
  -- every vertex is `v j` with `j ≤ n + 2`
  have hvert : ∀ q ∈ Set.extremePoints ℝ C, ∃ j, j ≤ n + 2 ∧ q = v j := by
    intro q hq
    obtain ⟨i, rfl⟩ : q ∈ range x := hrange ▸ hq
    exact ⟨i.val, by omega, by simp [hvdef]⟩
  -- edges are the consecutive pairs
  have hedge' : ∀ p q, IsEdge C p q ↔ ∃ j, j ≤ n + 2 ∧
      ((p = v j ∧ q = v (j + 1)) ∨ (p = v (j + 1) ∧ q = v j)) := by
    intro p q
    rw [hedge]
    constructor
    · rintro ⟨i, h⟩
      refine ⟨i.val, by omega, ?_⟩
      rw [hvsucc]
      simpa [hvdef] using h
    · rintro ⟨j, hj, h⟩
      refine ⟨(j : Fin (n + 3)), ?_⟩
      rw [hvsucc] at h
      simpa [hvdef] using h
  refine ⟨n, v, hv, fun k _ => hext k, ?_, ?_⟩
  · rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  · have hfan : ∀ q ∈ Set.extremePoints ℝ C, q ≠ v 0 → s(v 0, q) ∈ range (polyBar n v) := by
      intro q hq hq0
      obtain ⟨j, hj, rfl⟩ := hvert q hq
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by
        have : j ≠ 0 := fun h => hq0 (by rw [h])
        omega⟩
      exact ⟨.inl ⟨k, by omega⟩, rfl⟩
    have hrim : ∀ j, j ≤ n + 2 → s(v j, v (j + 1)) ∈ range (polyBar n v) := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · exact ⟨.inl ⟨0, by omega⟩, rfl⟩
      by_cases hjl : j = n + 2
      · subst hjl
        rw [hvlast, Sym2.eq_swap]
        exact ⟨.inl ⟨n + 1, by omega⟩, rfl⟩
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        exact ⟨.inr ⟨k, by omega⟩, rfl⟩
    ext e
    constructor
    · rintro ⟨p, q, rfl, h | ⟨G, hG, rfl, hq, hqp, -⟩⟩
      · obtain ⟨j, hj, h | h⟩ := (hedge' p q).1 h
        · obtain ⟨rfl, rfl⟩ := h
          exact hrim j hj
        · obtain ⟨rfl, rfl⟩ := h
          rw [Sym2.eq_swap]
          exact hrim j hj
      · obtain rfl := eq_topFace_of_rank_eq_three hC h2 hne hG
        rw [← hv0]
        rw [← hv0] at hqp
        exact hfan q hq hqp
    · rintro ⟨i | i, rfl⟩
      · by_cases hed : IsEdge C (v 0) (v (i + 1))
        · exact ⟨_, _, rfl, Or.inl hed⟩
        · refine ⟨_, _, rfl, Or.inr ⟨topFace C hC, hrk, hv0, hext _, ?_, hed⟩⟩
          intro h
          have := hv _ _ (by omega) (by omega) h
          omega
      · exact ⟨_, _, rfl, Or.inl ((hedge' _ _).2 ⟨i + 1, by omega, Or.inl ⟨rfl, rfl⟩⟩)⟩

/-! ### The four assertions of the isostaticity of polygons -/

namespace PolytopeSet

variable {C : Set E}

/-- **Triangulated polygons have independent rows**. For a polytope `C`
with two-dimensional vector span and any apex choice, the rows of the bars of the triangulated
two-skeleton are linearly independent. -/
theorem linearIndependent_barRow_twoSkeleton_of_finrank_eq_two (hC : PolytopeSet C)
    (h2 : Module.finrank ℝ (vectorSpan ℝ C) = 2) (a : ApexChoice C) :
    LinearIndependent ℝ (fun e : twoSkeleton C a => barRow (e : Sym2 E)) := by
  obtain ⟨n, v, hv, hext, -, hset⟩ := exists_polyBar hC h2 a
  have hli := linearIndependent_barRow_polyBar hv (fun k hk => hext k hk)
  have hinj : Function.Injective (polyBar n v) := fun i j h => hli.injective (congrArg barRow h)
  let e : (Fin (n + 2) ⊕ Fin (n + 1)) ≃ twoSkeleton C a :=
    (Equiv.ofInjective (polyBar n v) hinj).trans (Equiv.subtypeEquivRight fun x => by rw [hset])
  exact (linearIndependent_equiv e).1 hli

/-- **Triangulated polygons carry no stress**: `S(B_C) = 0`. -/
theorem stressSpace_twoSkeleton_of_finrank_eq_two (hC : PolytopeSet C)
    (h2 : Module.finrank ℝ (vectorSpan ℝ C) = 2) (a : ApexChoice C) :
    stressSpace (twoSkeleton C a) = ⊥ :=
  linearIndependent_iff_ker.1 (hC.linearIndependent_barRow_twoSkeleton_of_finrank_eq_two h2 a)

/-- **The bar count of a triangulated polygon**: `|B_C| = 2 f₀ - 3`, in
the additive form `|B_C| + 3 = 2 f₀`. -/
theorem ncard_twoSkeleton_of_finrank_eq_two (hC : PolytopeSet C)
    (h2 : Module.finrank ℝ (vectorSpan ℝ C) = 2) (a : ApexChoice C) :
    (twoSkeleton C a).ncard + 3 = 2 * (Set.extremePoints ℝ C).ncard := by
  obtain ⟨n, v, hv, hext, hcard, hset⟩ := exists_polyBar hC h2 a
  have hli := linearIndependent_barRow_polyBar hv (fun k hk => hext k hk)
  have hinj : Function.Injective (polyBar n v) := fun i j h => hli.injective (congrArg barRow h)
  rw [hset, Set.ncard_range_of_injective hinj, hcard, Nat.card_eq_fintype_card,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

/-- The vector span of the vertices of a polytope is its vector span. -/
private theorem vectorSpan_extremePoints (hC : PolytopeSet C) :
    vectorSpan ℝ (Set.extremePoints ℝ C) = vectorSpan ℝ C := by
  conv_rhs => rw [← hC.convexHull_extremePoints]
  rw [← direction_affineSpan, ← direction_affineSpan, affineSpan_convexHull]

/-- **The rowspace of a triangulated polygon is its equilibrium loads**:
`Row(B_C) = Eq(V(C))`. The rows are equilibrium loads (`rowspace_le_eqLoads`), and the dimensions
agree: `|B_C| = 2 f₀ - 3 = dim Eq(V(C))` by `finrank_eqLoads_add_choose` with `k = 2`. -/
theorem rowspace_twoSkeleton_of_finrank_eq_two (hC : PolytopeSet C)
    (h2 : Module.finrank ℝ (vectorSpan ℝ C) = 2) (a : ApexChoice C) :
    rowspace (twoSkeleton C a) = eqLoads (Set.extremePoints ℝ C) := by
  have hle : rowspace (twoSkeleton C a) ≤ eqLoads (Set.extremePoints ℝ C) :=
    rowspace_le_eqLoads fun e he z hz => mem_extremePoints_of_mem_twoSkeleton he hz
  have hnull := finrank_stressSpace_add_finrank_rowspace (hC.finite_twoSkeleton a)
  rw [hC.stressSpace_twoSkeleton_of_finrank_eq_two h2 a, finrank_bot] at hnull
  have hcount := hC.ncard_twoSkeleton_of_finrank_eq_two h2 a
  have heq := finrank_eqLoads_add_choose hC.extremePoints_finite
  rw [vectorSpan_extremePoints hC, h2] at heq
  have hchoose : (2 + 1).choose 2 = 3 := by decide
  rw [hchoose] at heq
  have hrank : finrank ℝ (eqLoads (Set.extremePoints ℝ C)) = finrank ℝ (rowspace (twoSkeleton C
    a)) := by
    omega
  have : Module.Finite ℝ (eqLoads (Set.extremePoints ℝ C)) :=
    Module.finite_of_finrank_pos (by omega)
  exact Submodule.eq_of_le_of_finrank_eq hle hrank.symm

end PolytopeSet

end KalaiD5
