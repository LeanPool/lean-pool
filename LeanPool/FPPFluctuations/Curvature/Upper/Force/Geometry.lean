/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.Defs
public import Mathlib.Combinatorics.SimpleGraph.Walk.Subwalks
public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Space.Point
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPFluctuations.Lattice.ScForce.TubeGeometry
public import LeanPool.FPPFluctuations.Lattice.ScForceCov
public import LeanPool.FPPFluctuations.Lattice.Classical.Bump
import LeanPool.FPPFluctuations.Lattice.Classical.BumpLaw
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.ConcentrationRestricted
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart

/-! Chart crossings and edge counts for the force estimate (pl:1240–1243). -/

public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice SimpleGraph Set
open scoped NNReal BigOperators

private theorem force_chart_step {σ : ℤ} (hσ : |σ| ≤ 1) {u v : Vertex 1}
    (h : (latticeGraph 1).Adj u v) : |corColumn σ v - corColumn σ u| ≤ 1 := by
  rcases cor_adj_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have he : corColumn σ v - corColumn σ u = v.1 - u.1 := by
      simp only [corColumn, h₂]
      ring
    rw [he, h₁]
  · have he : corColumn σ v - corColumn σ u = σ * (v.2 0 - u.2 0) := by
      simp only [corColumn, h₁]
      ring
    rwa [he, abs_mul, h₂, mul_one]

/-- Start at the last visit to the left column before the first visit to the right column. -/
theorem force_exists_chart_subwalk {σ : ℤ} (hσ : |σ| ≤ 1) {x y : Vertex 1} (p : (latticeGraph
  1).Walk x y)
    {a b : ℤ} (hx : corColumn σ x ≤ a) (hab : a < b) (hy : b ≤ corColumn σ y) :
    ∃ (u v : Vertex 1) (q : (latticeGraph 1).Walk u v), q.IsSubwalk p ∧
      corColumn σ u = a ∧ corColumn σ v = b ∧
      ∀ z ∈ q.support, a ≤ corColumn σ z ∧ corColumn σ z ≤ b := by
  let col (i : ℕ) := corColumn σ (p.getVert i)
  have hc₀ : col 0 = corColumn σ x := by simp [col]
  have hcN : col p.length = corColumn σ y := by simp [col]
  have hstep (i : ℕ) (hi : i < p.length) : |col (i + 1) - col i| ≤ 1 :=
    force_chart_step hσ (p.adj_getVert_succ hi)
  have hhit : ∃ j, b ≤ col j := ⟨p.length, hcN ▸ hy⟩
  let j := Nat.find hhit
  have hj : b ≤ col j := Nat.find_spec hhit
  have hjN : j ≤ p.length := Nat.find_min' hhit (hcN ▸ hy)
  have hj₀ : 0 < j := by
    by_contra! h
    have he : j = 0 := by omega
    rw [he, hc₀] at hj
    omega
  have hjmin (l : ℕ) (hl : l < j) : col l < b := lt_of_not_ge (Nat.find_min hhit hl)
  have hjb : col j = b := by
    have hst := abs_le.mp (hstep (j - 1) (by omega))
    rw [show j - 1 + 1 = j by omega] at hst
    have hp := hjmin (j - 1) (by omega)
    omega
  have hret : ∃ k, col (j - k) ≤ a := ⟨j, by rwa [Nat.sub_self, hc₀]⟩
  let k := Nat.find hret
  let i := j - k
  have hi : col i ≤ a := Nat.find_spec hret
  have hkj : k ≤ j := Nat.find_min' hret (by rwa [Nat.sub_self, hc₀])
  have hij : i < j := by
    by_contra! h
    have he : i = j := by dsimp [i]; omega
    rw [he, hjb] at hi
    omega
  have hafter (l : ℕ) (hil : i < l) (hlj : l ≤ j) : a < col l := by
    have hmin := Nat.find_min hret (m := j - l) (show j - l < k by dsimp [i] at hil; omega)
    rwa [show j - (j - l) = l by omega, not_le] at hmin
  have hia : col i = a := by
    have hst := abs_le.mp (hstep i (by omega))
    have hsucc := hafter (i + 1) (by omega) (by omega)
    omega
  have hcopy : (p.take j).getVert i = p.getVert i := by
    rw [Walk.take_getVert, min_eq_right hij.le]
  let q := ((p.take j).drop i).copy hcopy rfl
  refine ⟨p.getVert i, p.getVert j, q, ?_, hia, hjb, ?_⟩
  · exact (((p.take j).isSubwalk_drop i).trans (p.isSubwalk_take j)).copy hcopy rfl rfl rfl
  · intro z hz
    obtain ⟨l, rfl, hl⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    have hqLen : q.length = j - i := by simp [q, min_eq_left hjN]
    have hlj : i + l ≤ j := by omega
    have he : corColumn σ (q.getVert l) = col (i + l) := by
      simp [q, col, Walk.drop_getVert, Walk.take_getVert, min_eq_right hlj]
    rw [he]
    constructor
    · by_cases heq : i + l = i
      · rw [heq, hia]
      · exact (hafter _ (by omega) hlj).le
    · rcases hlj.eq_or_lt with heq | hlt
      · rw [heq, hjb]
      · exact (hjmin _ hlt).le

/-- A contiguous subwalk of a minimizing walk also minimizes passage time. -/
theorem force_walkCost_eq_passageTime_of_subwalk {x y u v : Vertex 1} {ω : Config 1}
    {p : (latticeGraph 1).Walk x y} {q : (latticeGraph 1).Walk u v}
    (hq : q.IsSubwalk p) (hp : walkCost ω p = passageTime ω x y) :
    walkCost ω q = passageTime ω u v := by
  obtain ⟨r, s, rfl⟩ := hq
  have h₁ := passageTime_triangle ω x u y
  have h₂ := passageTime_triangle ω u v y
  have h₃ := passageTime_le_walkCost ω r
  have h₄ := passageTime_le_walkCost ω s
  apply le_antisymm _ (passageTime_le_walkCost ω q)
  rw [walkCost_append, walkCost_append] at hp
  have h₁' : (passageTime ω x y : ℝ) ≤ passageTime ω x u + passageTime ω u y := by
    exact_mod_cast h₁
  have h₂' : (passageTime ω u y : ℝ) ≤ passageTime ω u v + passageTime ω v y := by
    exact_mod_cast h₂
  have h₃' : (passageTime ω x u : ℝ) ≤ walkCost ω r := by exact_mod_cast h₃
  have h₄' : (passageTime ω v y : ℝ) ≤ walkCost ω s := by exact_mod_cast h₄
  have hp' : (walkCost ω r : ℝ) + walkCost ω q + walkCost ω s = passageTime ω x y := by
    exact_mod_cast hp
  exact NNReal.coe_le_coe.mp (by linarith only [h₁', h₂', h₃', h₄', hp'])

/-- Count distinct heavy edges of a geodesic segment inside a deterministic edge set. -/
theorem force_heavyCount_le_sum {u y z : Vertex 1}
    (γ : (latticeGraph 1).Walk 0 z) (q : (latticeGraph 1).Walk u y)
    (hq : q.IsSubwalk γ) (hp : γ.IsPath) {ω : Config 1}
    (hc : walkCost ω γ = passageTime ω 0 z) (v : ℝ≥0) (E : Finset (Edge 1))
    (hE : ∀ e : Edge 1, (∀ x ∈ e.val, x ∈ q.support) → e ∈ E) :
    (heavyCount v ω q : ℝ) ≤
      ∑ e ∈ E, (scHeavyGeodesicEdge v z e).indicator (fun _ => (1 : ℝ)) ω := by
  classical
  have hqp := SimpleGraph.Walk.isPath_of_isSubwalk hq hp
  have hh := walkCost_bumpConfig v ω q
  rw [walkCost_eq_sum_walkEdgeFinset _ q hqp, walkCost_eq_sum_walkEdgeFinset _ q hqp] at hh
  have he (e : Edge 1) :
      ((bumpConfig v ω e : ℝ≥0) : ℝ) = ω e + if v ≤ ω e then 1 else 0 := by
    by_cases h : v ≤ ω e <;> simp [bumpConfig, bumpWeight, h]
  simp_rw [he] at hh
  rw [Finset.sum_add_distrib] at hh
  have hsum : (heavyCount v ω q : ℝ) =
      ∑ e ∈ walkEdgeFinset q, (if v ≤ ω e then 1 else 0 : ℝ) := by linarith only [hh]
  rw [hsum]
  have hmem {e : Edge 1} (he' : e ∈ walkEdgeFinset q) : e.val ∈ q.edges := by
    rw [walkEdgeFinset, List.mem_toFinset, List.mem_map] at he'
    obtain ⟨d, hd, rfl⟩ := he'
    exact List.mem_map.mpr ⟨d, hd, rfl⟩
  have hsub : walkEdgeFinset q ⊆ E := by
    intro e he'
    apply hE e
    intro x hx
    exact SimpleGraph.Walk.mem_support_iff_exists_mem_edges.mpr
      (Or.inr ⟨e.val, hmem he', hx⟩)
  calc
    _ ≤ ∑ e ∈ walkEdgeFinset q, (scHeavyGeodesicEdge v z e).indicator (fun _ => (1 : ℝ)) ω := by
      apply Finset.sum_le_sum
      intro e he'
      by_cases h : v ≤ ω e
      · have hw : ω ∈ scHeavyGeodesicEdge v z e := ⟨h, γ, hp, hc, hq.edges_subset (hmem he')⟩
        simp [h, Set.indicator_of_mem hw]
      · simp only [ite_eq_right h]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)

/-- The tube has the same vertex count bound in chart coordinates as in ordinary columns. -/
theorem force_exists_chart_tube_vertices (σ : ℤ) (n : ℕ) (t r : ℝ) (hr : 0 ≤ r) :
    ∃ V : Finset (Vertex 1),
      (∀ x, x ∈ V ↔ 0 ≤ corColumn σ x ∧ corColumn σ x ≤ n ∧
        |(x.2 0 : ℝ) - t * corColumn σ x| ≤ r) ∧
      (V.card : ℝ) ≤ (n + 1) * (2 * r + 1) := by
  classical
  obtain ⟨V, hV, hcard⟩ := scForce_exists_tube_vertices n t r hr
  let f (x : Vertex 1) := corVtx σ x.1 (x.2 0)
  refine ⟨V.image f, fun x => ?_, (Nat.cast_le.mpr Finset.card_image_le).trans hcard⟩
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simpa only [f, corColumn_corVtx, corVtx_height] using (hV y).mp hy
  · intro hx
    refine Finset.mem_image.mpr ⟨vtx (corColumn σ x) (x.2 0), (hV _).mpr hx, ?_⟩
    exact corVtx_corColumn σ x

theorem force_point_eq_pt2 (x : Vertex 1) : point x = pt2 x.1 (x.2 0) := by
  symm
  refine pt_ext rfl ?_
  ext j
  rw [Subsingleton.elim j 0]
  rfl

/-- A unit chart can shrink horizontal separation by at most a factor of two. -/
theorem force_chart_dist_lower {σ : ℤ} (hσ : |σ| ≤ 1) (x y : Vertex 1) :
    |((corColumn σ (y - x) : ℤ) : ℝ)| ≤ 2 * ‖point y - point x‖ := by
  rw [← point_sub]
  let z := y - x
  have hσR : |(σ : ℝ)| ≤ 1 := by exact_mod_cast hσ
  have hf : |(z.1 : ℝ)| ≤ ‖point z‖ :=
    WithLp.norm_fst_le ℝ (point z)
  have hj : |(z.2 0 : ℝ)| ≤ ‖point z‖ :=
    (PiLp.norm_apply_le (point z).snd 0).trans (WithLp.norm_snd_le ℝ (point z))
  change |((corColumn σ z : ℤ) : ℝ)| ≤ _
  simp only [corColumn, Int.cast_add, Int.cast_mul]
  calc
    _ ≤ |(z.1 : ℝ)| + |(σ : ℝ) * (z.2 0 : ℝ)| := abs_add_le ..
    _ ≤ _ := by
      rw [abs_mul]
      linarith only [hf, hj, mul_le_mul_of_nonneg_right hσR (abs_nonneg (z.2 0 : ℝ))]

/-- Points in the chart tube have pairwise physical distance at most `6n + 4r`. -/
theorem force_chart_dist_upper {σ : ℤ} (hσ : |σ| ≤ 1) {n : ℕ} {s r : ℝ}
    (hs : |s| ≤ 1) {x y : Vertex 1}
    (hx : 0 ≤ corColumn σ x ∧ corColumn σ x ≤ n ∧
        |(x.2 0 : ℝ) - s * corColumn σ x| ≤ r)
    (hy : 0 ≤ corColumn σ y ∧ corColumn σ y ≤ n ∧
        |(y.2 0 : ℝ) - s * corColumn σ y| ≤ r) :
    ‖point y - point x‖ ≤ 6 * (n : ℝ) + 4 * r := by
  have hσR : |(σ : ℝ)| ≤ 1 := by exact_mod_cast hσ
  have hcoords (z : Vertex 1) (hz : 0 ≤ corColumn σ z ∧ corColumn σ z ≤ n ∧
      |(z.2 0 : ℝ) - s * corColumn σ z| ≤ r) : ‖point z‖ ≤ 3 * n + 2 * r := by
    have hc : 0 ≤ (corColumn σ z : ℝ) := by exact_mod_cast hz.1
    have hcn : (corColumn σ z : ℝ) ≤ n := by exact_mod_cast hz.2.1
    have hj : |(z.2 0 : ℝ)| ≤ r + n := calc
      _ = |((z.2 0 : ℝ) - s * corColumn σ z) + s * corColumn σ z| := by ring_nf
      _ ≤ _ := (abs_add_le ..).trans (add_le_add hz.2.2 (by
        rw [abs_mul, abs_of_nonneg hc]
        exact (mul_le_mul_of_nonneg_right hs hc).trans (by simpa only [one_mul] using hcn)))
    have hEq : (z.1 : ℝ) = corColumn σ z - (σ : ℝ) * z.2 0 := by
      simp only [corColumn, Int.cast_add, Int.cast_mul]
      ring
    have hfst : |(z.1 : ℝ)| ≤ n + (r + n) := by
      rw [hEq]
      refine (abs_sub _ _).trans (add_le_add (by rwa [abs_of_nonneg hc]) ?_)
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hσR (abs_nonneg _)).trans (by rwa [one_mul])
    rw [force_point_eq_pt2, apGeom_pt2_norm]
    have h : Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2 0 : ℝ) ^ 2) ≤ |(z.1 : ℝ)| + |(z.2 0 : ℝ)| := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt (by positivity)]
      nlinarith only [sq_abs (z.1 : ℝ), sq_abs (z.2 0 : ℝ),
        mul_nonneg (abs_nonneg (z.1 : ℝ)) (abs_nonneg (z.2 0 : ℝ))]
    linarith only [h, hfst, hj]
  linarith only [norm_sub_le (point y) (point x), hcoords x hx, hcoords y hy]

end FPPCurvature
