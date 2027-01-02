/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.CutNormSampling.VertexCutNorm
public import LeanPool.HypergraphonCounting.CliqueHypergraphon
public import LeanPool.HypergraphonCounting.CutNorm

/-!
# The vertex cut norm has no counting lemma

The most direct generalisation of the cut norm of graphons tests a kernel against products of
functions of one *vertex* coordinate each. For `k = 2` it is the cut norm, and the counting lemma
holds. For `k = 3` it fails: the triangles of `G(n, p)` and independent triples of probability
`p ^ 3` are at distance `0`, since given the vertices alone a triangle appears with probability
`p ^ 3`, but their densities of `K₄⁽³⁾` are `p ^ 6` and `p ^ 12`.

The norm is `vertexCutNorm`, in `LeanPool.CutNormSampling.VertexCutNorm`.

## Main results

* `vertexCutNorm_clique_sub_const`: the two hypergraphons are at distance `0`.
* `not_exists_counting_vertexCutNorm`: no constant gives a counting lemma for this norm.

## References

* Y. Zhao, *Hypergraph limits: a regularity approach*, Random Structures Algorithms 47 (2015),
  205-226, doi:10.1002/rsa.20537, arXiv:1302.1634, Section 3, for this example with finite 3-uniform
  hypergraphs. The statements here are for hypergraphons.
-/

@[expose] public section

open MeasureTheory unitInterval

namespace HypergraphLimits

variable {k : ℕ}

/-- The pairs among the coordinates of a `k`-uniform hypergraphon. -/
def pairFaces (k : ℕ) : Finset (LowerFace (Fin k) k) := {s | s.val.card = 2}

theorem clique_apply_eq_prod (p : I) (x : LowerFace (Fin k) k → I) :
    ((Hypergraphon.clique k p x : I) : ℝ) =
      ∏ s ∈ pairFaces k, (Set.Iic p).indicator (fun _ => (1 : ℝ)) (x s) := by
  classical
  simp only [Set.indicator_apply, Set.mem_Iic, Finset.prod_ite_zero, Finset.prod_const_one]
  change ((if ∀ s : LowerFace (Fin k) k, s.val.card = 2 → x s ≤ p then (1 : I) else 0 : I) : ℝ) = _
  simp only [pairFaces, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> simp

/-- Against functions of the vertices, the clique hypergraphon is its mean. -/
theorem integral_clique_mul_prod (hk : 1 < k) (p : I)
    {u : Fin k → (LowerFace (Fin k) k → I) → ℝ} (hu : IsVertexCutTest u) :
    ∫ x, (Hypergraphon.clique k p x : ℝ) * ∏ i, u i x =
      (p : ℝ) ^ (pairFaces k).card * ∫ x, ∏ i, u i x := by
  classical
  let v : Fin k → LowerFace (Fin k) k := fun i => ⟨{i}, by simp, by simpa using hk⟩
  let w : Fin k → I → ℝ := fun i a => u i fun _ => a
  have hw : ∀ i x, u i x = w i (x (v i)) := fun i x =>
    hu.dependsOn i fun s hs => by
      have : s = v i := Subtype.ext hs
      rw [this]
  -- the vertex factor carried by a face
  let a : LowerFace (Fin k) k → I → ℝ := fun s y => ∏ i with v i = s, w i y
  let b : LowerFace (Fin k) k → I → ℝ := fun s y =>
    if s ∈ pairFaces k then (Set.Iic p).indicator (fun _ => (1 : ℝ)) y else 1
  have ha : ∀ x : LowerFace (Fin k) k → I, ∏ i, u i x = ∏ s, a s (x s) := by
    intro x
    rw [← Finset.prod_fiberwise Finset.univ v]
    refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun i hi => ?_
    rw [hw, (Finset.mem_filter.1 hi).2]
  have hb : ∀ x : LowerFace (Fin k) k → I,
      (Hypergraphon.clique k p x : ℝ) = ∏ s, b s (x s) := by
    intro x
    rw [clique_apply_eq_prod, Finset.prod_ite_mem, Finset.univ_inter]
  have ha1 : ∀ s ∈ pairFaces k, ∀ y, a s y = 1 := by
    intro s hs y
    refine Finset.prod_eq_one fun i hi => ?_
    have h2 : s.val.card = 2 := (Finset.mem_filter.1 hs).2
    rw [← (Finset.mem_filter.1 hi).2] at h2
    simp [v] at h2
  have hs : ∀ s, ∫ y, b s y * a s y = (if s ∈ pairFaces k then (p : ℝ) else 1) * ∫ y, a s y := by
    intro s
    by_cases h : s ∈ pairFaces k
    · simp only [b, h, ite_true, ha1 s h, mul_one, integral_indicator_Iic]
      simp
    · simp [b, h]
  simp_rw [ha, hb, ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod fun s y => b s y * a s y,
    integral_fintype_prod_volume_eq_prod a]
  simp_rw [hs]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- The `k`-cliques of `G(n, p)` and independent `k`-sets of the same density are at distance `0`
for the vertex cut norm. -/
theorem vertexCutNorm_clique_sub_const_pow (hk : 1 < k) (p : I) :
    vertexCutNorm (fun x => (Hypergraphon.clique k p x : ℝ) -
      Hypergraphon.const k (p ^ (pairFaces k).card) x) = 0 := by
  have h : ∀ u : {u : Fin k → (LowerFace (Fin k) k → I) → ℝ // IsVertexCutTest u},
      |∫ x, ((Hypergraphon.clique k p x : ℝ) - Hypergraphon.const k (p ^ (pairFaces k).card) x) *
        ∏ i, u.val i x| = 0 := by
    rintro ⟨u, hu⟩
    have hprod : Measurable fun x => ∏ i, u i x :=
      Finset.measurable_fun_prod _ fun i _ => hu.measurable i
    have h0 : ∀ x, 0 ≤ ∏ i, u i x := fun x => Finset.prod_nonneg fun i _ => (hu.mem_Icc i x).1
    have h1 : ∀ x, ∏ i, u i x ≤ 1 := fun x =>
      Finset.prod_le_one₀ (fun i _ => (hu.mem_Icc i x).1) fun i _ => (hu.mem_Icc i x).2
    have hint : Integrable fun x => ∏ i, u i x :=
      Integrable.of_bound (C := 1) hprod.aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]
        exact h1 x)
    have hint' : Integrable fun x => (Hypergraphon.clique k p x : ℝ) * ∏ i, u i x := by
      refine Integrable.of_bound (C := 1) ((measurable_subtypeVal.comp
        (Hypergraphon.clique k p).measurable).mul hprod).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Hypergraphon.clique k p x).property.1 (h0 x))]
      exact (mul_le_of_le_one_right (Hypergraphon.clique k p x).property.1 (h1 x)).trans
        (Hypergraphon.clique k p x).property.2
    have hc : ∀ x, ((Hypergraphon.const k (p ^ (pairFaces k).card) x : I) : ℝ) =
        (p : ℝ) ^ (pairFaces k).card := fun x => by
      simp [Hypergraphon.const]
    simp_rw [hc, sub_mul]
    rw [integral_sub hint' (hint.const_mul _), integral_clique_mul_prod hk p hu,
      integral_const_mul, sub_self, abs_zero]
  unfold vertexCutNorm
  simp_rw [h]
  exact Real.iSup_const_zero

/-- The triangles of `G(n, p)` and independent triples of probability `p ^ 3` are at distance `0`
for the vertex cut norm. -/
theorem vertexCutNorm_clique_sub_const (p : I) :
    vertexCutNorm (fun x => (Hypergraphon.clique 3 p x : ℝ) - Hypergraphon.const 3 (p ^ 3) x) =
      0 := by
  have hcard : (pairFaces 3).card = 3 := by decide
  simpa only [hcard] using vertexCutNorm_clique_sub_const_pow (k := 3) (by norm_num) p

/-- **No counting lemma for the vertex cut norm.** For `k = 3`, no constant `C` bounds the
difference of the densities of `K₄⁽³⁾` by `C` times the vertex cut norm of the difference. -/
theorem not_exists_counting_vertexCutNorm :
    ¬ ∃ C : ℝ, ∀ U W : Hypergraphon 3,
      |Hypergraphon.homDensity (TauCeti.UniformHypergraph.complete 3 (Fin 4)) U -
        Hypergraphon.homDensity (TauCeti.UniformHypergraph.complete 3 (Fin 4)) W| ≤
        C * vertexCutNorm fun x => (U x : ℝ) - W x := by
  rintro ⟨C, hC⟩
  let p : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have h0 : 0 < p := Subtype.coe_lt_coe.1 (by norm_num [p])
  have h1 : p < 1 := Subtype.coe_lt_coe.1 (by norm_num [p])
  have h := hC (Hypergraphon.clique 3 p) (Hypergraphon.const 3 (p ^ 3))
  rw [vertexCutNorm_clique_sub_const, mul_zero] at h
  exact Hypergraphon.homDensity_tetrahedron_clique_ne h0 h1
    (sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h (abs_nonneg _))))

end HypergraphLimits
