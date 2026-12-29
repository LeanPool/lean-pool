/-
Copyright (c) 2026 Caius Folkerts, The Formal Papers Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts, The Formal Papers Authors
-/

/-
Adapted from PaperLib.Combinatorics.StructuralDecomposition.AckermanCrossing
at a83cc06f548cf3e81555fba2de928e8d66fbe8e5 (Apache-2.0).
We prove the two bounds assumed at this revision. The induction starts with three vertices.
See the source and attribution links in the project entry.
-/
module

public import LeanPool.CrossingInequalities.Preliminaries.KPlanarDrawing

import LeanPool.CrossingInequalities.AckermanReduction
import LeanPool.CrossingInequalities.AckermanTriangleFreeCharge
import LeanPool.CrossingInequalities.AckermanTripleCharge
import LeanPool.CrossingInequalities.PachLinear
import LeanPool.CrossingInequalities.PlanarizationDigon
import LeanPool.CrossingInequalities.PlanarizationDrawing

/-!
# Linear crossing inequalities and Ackerman's crossing lemma

We prove the linear inequality of Pach, Radoičić, Tardos and Tóth and Ackerman's bound of
$6(n-2)$ edges for a $4$-planar graph. Both proofs cut continuous paths at their interior
intersections and count face boundaries in a rotation system. In particular, we need no
transversality assumption or bound of one intersection per pair of independent edges.

* For `pach_radoicic_tardos_toth_linear_crossing_le`, deleting heavily crossed edges reduces
  the problem to three crossings per edge. A single discharging argument then gives the
  slope $4$ and intercept $-103(n-2)/6$ directly.
* For `IsKPlanar.ackerman_fourPlanar_ncard_edgeSet_le`, we isolate triples of pairwise
  intersecting edges. A separate Euler count pays for the edges deleted in isolating them.
  This leaves a discharging argument on the part with no such triples.

Greedy edge deletion and random vertex sampling now give Ackerman's linear bound and the
two cubic estimates `ackerman_sharp_div_le_topologicalCrossingNumber` and
`ackerman_div_le_topologicalCrossingNumber`. Both require $n > 0$ and $m ≥ 6.95n$.

## References

* J. Pach, R. Radoičić, G. Tardos and G. Tóth,
  [Improving the Crossing Lemma by Finding More Crossings in Sparse Graphs](
  https://doi.org/10.1007/s00454-006-1264-9) (2006), Corollary 4.1.
* E. Ackerman, [On topological graphs with at most four crossings per edge](
  https://doi.org/10.1016/j.comgeo.2019.101574) (2019),
  [preprint](https://arxiv.org/abs/1509.01932), Theorems 4–6.
* A. Büngener, [A Simplified Proof for the Edge-Density of 4-Planar Graphs](
  https://arxiv.org/abs/2509.20999v3) (2026), Theorem 1.
* A. Dumitrescu, [The Dirac–Goodman–Pollack Conjecture](https://arxiv.org/abs/2204.06101)
  (2022), licensed under CC BY 4.0.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

universe u

private lemma two_mul_ncard_edgeSet_le {V : Type*} [Finite V] (G : SimpleGraph V) :
    2 * G.edgeSet.ncard ≤ Nat.card V * (Nat.card V - 1) := by
  classical
  let _ := Fintype.ofFinite V
  rw [← coe_edgeFinset G, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
  have h := card_edgeFinset_le_card_choose_two (G := G)
  rw [Nat.choose_two_right] at h
  omega

private lemma ncard_induce_compl {V : Type*} (G : SimpleGraph V) [Finite V] (v : V) :
    Nat.card ({v}ᶜ : Set V) = Nat.card V - 1 ∧
    (G.induce ({v}ᶜ : Set V)).edgeSet.ncard =
      G.edgeSet.ncard - (G.neighborSet v).ncard := by
  classical
  let _ := Fintype.ofFinite V
  constructor
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_compl_set,
      Fintype.card_unique (α := ↥({v} : Set V))]
  · simp only [← coe_edgeFinset, Set.ncard_coe_finset, ncard_neighborSet]
    rw [card_edgeFinset_induce_compl_singleton, card_edgeFinset_deleteIncidenceSet]

/-- **Pach–Radoičić–Tardos–Tóth linear crossing bound** (J. Pach, R. Radoičić, G. Tardos, and
G. Tóth, *Discrete Comput. Geom.* **36** (2006), no. 4, 527–552, Corollary 4.1): every
finite simple graph `G` with `3 ≤ Nat.card V` satisfies
$\mathrm{cr}(G) \ge 4 |E(G)| - \frac{103}{6}(|V| - 2)$, i.e.
`24 * |E(G)| ≤ 6 * G.topologicalCrossingNumber + 103 * (|V| - 2)`.

Delete a vertex of degree at most one or an edge with at least four crossings in a
minimum drawing. The remaining case follows by discharging on a planarization with
at most three crossings per edge. -/
theorem pach_radoicic_tardos_toth_linear_crossing_le
    {V : Type u} [Finite V] (G : SimpleGraph V) (hV : 3 ≤ Nat.card V) :
    24 * G.edgeSet.ncard ≤ 6 * G.topologicalCrossingNumber + 103 * (Nat.card V - 2) := by
  classical
  by_cases hs : Nat.card V = 3
  · have hdeg := two_mul_ncard_edgeSet_le G
    rw [hs] at hdeg
    omega
  by_cases hd : ∀ v, 2 ≤ (G.neighborSet v).ncard
  · obtain ⟨ν, γ, hD, hc⟩ := G.exists_isSimpleDrawing_crossingCount_eq
    by_cases h3 : ∀ e ∈ G.edgeSet, G.edgeCrossingCount ν γ e ≤ 3
    · rw [← hc]
      have hsupp : G.support = Set.univ := Set.eq_univ_of_forall fun v ↦
        (Set.one_lt_ncard_iff_nontrivial.mp (hd v)).nonempty
      obtain ⟨D, _, P, hP⟩ := hD.exists_planarization (by rwa [hsupp, Set.ncard_univ])
      have hk : ∀ d, P.depth d ≤ 3 := fun d ↦ (hP.depth_le d).trans (h3 _ (hP.adj d))
      have hrot (d : D) (ho : P.Original d) : P.rot d ≠ d := by
        have hn := Set.one_lt_ncard_iff_nontrivial.mp (hd (P.tail d))
        obtain ⟨w, hw, hne⟩ := hn.exists_ne (P.tail (P.rev d))
        exact hP.rot_ne_of_adj ho hw hne
      obtain ⟨D', _, Q, hQ⟩ := P.exists_reduction (fun _ ↦ False)
        (fun _ _ _ ↦ Iff.rfl) (fun d ho _ ↦ hrot d ho)
      have h := Q.pach_linear (hQ.euler hP.euler) (fun d ↦ hQ.opposite d id)
        (hQ.depth (k := fun _ ↦ 3) hk) (fun d ↦ hQ.face d id)
      rw [hQ.card_original, hP.card_original, hsupp, Set.ncard_univ] at h
      have := hQ.card_crossing.trans_eq hP.card_crossing
      omega
    push Not at h3
    obtain ⟨e, he, hgt⟩ := h3
    have hm : (G.deleteEdges {e}).edgeSet.ncard + 1 = G.edgeSet.ncard := by
      rw [edgeSet_deleteEdges]
      exact Set.ncard_sdiff_singleton_add_one he (Set.toFinite _)
    have hdel := hD.crossingCount_deleteEdges_add_edgeCrossingCount_le e
    have hmon := (hD.mono (G.deleteEdges_le {e})).topologicalCrossingNumber_le
    have h := pach_radoicic_tardos_toth_linear_crossing_le (G.deleteEdges {e}) hV
    omega
  · push Not at hd
    obtain ⟨v, hv⟩ := hd
    obtain ⟨hn, hm⟩ := ncard_induce_compl G v
    have hc := topologicalCrossingNumber_le_of_copy (Copy.induce G ({v}ᶜ : Set V))
    have h := pach_radoicic_tardos_toth_linear_crossing_le (G.induce ({v}ᶜ : Set V)) (by omega)
    omega
termination_by Nat.card V + G.edgeSet.ncard
decreasing_by all_goals omega

/-- **Ackerman's $4$-planar topological graph edge bound** (E. Ackerman, *Comput. Geom.* **85**
(2019), article 101574). Every finite $4$-planar simple graph `G` with `4 ≤ Nat.card V`
has at most `6 * Nat.card V - 12` edges.

Theorem 4 of the preprint treats simple topological drawings. The
[remark at the end of Section 2](https://arxiv.org/pdf/1509.01932v2#page=38) excludes balanced
lenses in its announced extension. This variant for simple graphs allows balanced lenses
between independent edges and counts tangencies and repeated interior meetings. -/
theorem IsKPlanar.ackerman_fourPlanar_ncard_edgeSet_le
    {V : Type u} [Finite V] {G : SimpleGraph V} (h4 : G.IsKPlanar 4) (hV : 4 ≤ Nat.card V) :
    G.edgeSet.ncard + 12 ≤ 6 * Nat.card V := by
  classical
  by_contra! hbad
  obtain ⟨D, ι, _, _, Q, T, n, he, ht, ho, hm⟩ :=
    h4.exists_heavy_triangleFreeOutside (by omega) hbad
  let := Fintype.ofFinite D
  obtain ⟨w, hw, hs⟩ := ht.exists_charge
  have hc := ho.charge_bound hw
  unfold Planarization.HasEulerBound at he
  have hpart := Q.card_darts ho.crossing
  omega

/-- **Ackerman's integral linear crossing bound (`4 ≤ |V|`)**: combining greedy $5$-crossing edge
deletion (`exists_le_isKPlanar_topologicalCrossingNumber G 4`), Ackerman's $4$-planar bound
(`ackerman_fourPlanar_ncard_edgeSet_le`), and the Pach–Radoičić–Tardos–Tóth bound yields
`30 * |E(G)| ≤ 6 * G.topologicalCrossingNumber + 139 * (|V| - 2)`. -/
theorem ackerman_linear_topologicalCrossingNumber_le_of_four_le
    {V : Type u} [Finite V] (G : SimpleGraph V) (hV : 4 ≤ Nat.card V) :
    30 * G.edgeSet.ncard ≤ 6 * G.topologicalCrossingNumber + 139 * (Nat.card V - 2) := by
  obtain ⟨H, -, hH4, hHcard, hHcr⟩ := exists_le_isKPlanar_topologicalCrossingNumber G 4
  have hHedge := IsKPlanar.ackerman_fourPlanar_ncard_edgeSet_le hH4 hV
  have hHprtt := pach_radoicic_tardos_toth_linear_crossing_le H (by omega)
  omega

/-- **Ackerman's universal linear crossing lower bound**: every finite simple graph `G` (including
$|V| \le 3$) satisfies
$5 |E(G)| - \frac{139}{6} |V| \le \mathrm{cr}(G)$. -/
theorem ackerman_linear_topologicalCrossingNumber_ge
    {V : Type u} [Finite V] (G : SimpleGraph V) :
    5 * (G.edgeSet.ncard : ℝ) - (139 / 6 : ℝ) * (Nat.card V : ℝ) ≤
      (G.topologicalCrossingNumber : ℝ) := by
  by_cases hV : 4 ≤ Nat.card V
  · have hnat := ackerman_linear_topologicalCrossingNumber_le_of_four_le G hV
    have h1 : ((30 * G.edgeSet.ncard : ℕ) : ℝ) ≤
        ((6 * G.topologicalCrossingNumber + 139 * (Nat.card V - 2) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast [Nat.cast_sub (show 2 ≤ Nat.card V by omega)] at h1
    linarith
  · have he : G.edgeSet.ncard ≤ Nat.card V := by
      have := (two_mul_ncard_edgeSet_le G).trans
        (Nat.mul_le_mul_left _ (show Nat.card V - 1 ≤ 2 by omega))
      omega
    have h : (G.edgeSet.ncard : ℝ) ≤ Nat.card V := by exact_mod_cast he
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.card V),
      Nat.cast_nonneg (α := ℝ) G.topologicalCrossingNumber]

/-- **Ackerman's crossing lemma with the unrounded sampling constant.**
For every nonempty finite simple graph `G` with `(695 / 100) * |V| ≤ |E(G)|`,
`(2000 / 57963) * |E(G)| ^ 3 / |V| ^ 2 ≤ G.topologicalCrossingNumber`. -/
theorem ackerman_sharp_div_le_topologicalCrossingNumber
    {V : Type u} [Finite V] (G : SimpleGraph V) (hn : 0 < Nat.card V)
    (hm : (695 / 100 : ℝ) * (Nat.card V : ℝ) ≤ (G.edgeSet.ncard : ℝ)) :
    (2000 / 57963 : ℝ) * (G.edgeSet.ncard : ℝ) ^ 3 / (Nat.card V : ℝ) ^ 2 ≤
      (G.topologicalCrossingNumber : ℝ) := by
  have h := mul_pow_three_div_le_topologicalCrossingNumber_of_linear G
    (a := 5) (b := 139 / 6) (by norm_num) (by norm_num) hn
    (by convert hm using 2; norm_num)
    (fun S ↦ ackerman_linear_topologicalCrossingNumber_ge (G.induce S))
  convert h using 2; norm_num

/-- **Ackerman's $1 / 29$ Crossing Lemma** (E. Ackerman, *Comput. Geom.* **85** (2019), article
101574, Theorem 6 of the preprint, dense case). For every nonempty finite simple graph `G` with
`(695 / 100) * |V| ≤ |E(G)|`,
`(1 / 29) * |E(G)| ^ 3 / |V| ^ 2 ≤ G.topologicalCrossingNumber`. -/
theorem ackerman_div_le_topologicalCrossingNumber
    {V : Type u} [Finite V] (G : SimpleGraph V) (hn : 0 < Nat.card V)
    (hm : (695 / 100 : ℝ) * (Nat.card V : ℝ) ≤ (G.edgeSet.ncard : ℝ)) :
    (1 / 29 : ℝ) * (G.edgeSet.ncard : ℝ) ^ 3 / (Nat.card V : ℝ) ^ 2 ≤
      (G.topologicalCrossingNumber : ℝ) := by
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by norm_num : (1 / 29 : ℝ) ≤ 2000 / 57963) (by positivity)) (sq_nonneg _)).trans
    (ackerman_sharp_div_le_topologicalCrossingNumber G hn hm)

end PaperLib.SimpleGraph
