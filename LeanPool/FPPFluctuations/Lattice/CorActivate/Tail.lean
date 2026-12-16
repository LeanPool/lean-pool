/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorFill.Certificate
import LeanPool.FPPFluctuations.Lattice.CorActivate.Walk
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Geometry
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-! Locating a good refill center on a simple tail, and cutting the prescribed chord. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance SimpleGraph

private theorem corActivate_exists_annulus_piece {k : ℤ} (hk : |k| ≤ 1) {p t : Vertex 1}
    (γ : (latticeGraph 1).Walk p t) (hγ : γ.IsPath) {R : ℕ} (hR : 0 < R)
    (ht : 2 * R ≤ corRadius k (t - p)) :
    ∃ (u v : Vertex 1) (δ : (latticeGraph 1).Walk u v), δ.IsPath ∧
      corRadius k (u - p) = R ∧ corRadius k (v - p) = 2 * R ∧
      ∀ w ∈ δ.support, w ∈ γ.support ∧ R ≤ corRadius k (w - p) ∧
        w ∈ corBox k p (2 * R) := by
  classical
  have hp0 : corRadius k (p - p) = 0 := by simp [corRadius, corColumn]
  obtain ⟨i, _, hi, hbox⟩ :=
    corActivate_exists_first_radius hk γ (show corRadius k (p - p) ≤ 2 * R by rw [hp0]; omega) ht
  let v := γ.getVert i
  let β := (γ.take i).reverse
  obtain ⟨u, hu, δ, α, he, hd⟩ :=
    corActivate_exists_first_visit (corBox k p R) β
      ⟨p, β.end_mem_support, by change corRadius k (p - p) ≤ R; omega⟩
  have hδv : ¬δ.Nil := by
    intro hn
    cases δ with
    | nil =>
      change corRadius k (v - p) ≤ R at hu
      change corRadius k (v - p) = 2 * R at hi
      omega
    | cons adj tail => simp at hn
  have hlen : 0 < δ.length := Nat.pos_of_ne_zero (fun hh => hδv (Walk.length_eq_zero_iff.mp hh))
  have hpos (j : ℕ) (hj : j < δ.length) : R < corRadius k (δ.getVert j - p) := by
    have hj' : j < δ.darts.length := by simpa only [Walk.length_darts]
    have hm := hd δ.darts[j] (List.getElem_mem (l := δ.darts) hj')
    rw [Walk.darts_getElem_eq_getVert j hj'] at hm
    exact lt_of_not_ge hm
  have hu' : corRadius k (u - p) = R := by
    have hnext : δ.length - 1 + 1 = δ.length := by omega
    have hj : δ.length - 1 < δ.length := by omega
    have hstep := corCoarse_radius_sub_le_add k p u (δ.getVert (δ.length - 1))
    have hjadj := δ.adj_getVert_succ hj
    rw [hnext, Walk.getVert_length] at hjadj
    rw [corRadius_eq_one_of_adj hk hjadj.symm] at hstep
    have hlow := hpos _ hj
    change corRadius k (u - p) ≤ R at hu
    omega
  have hpβ : β.IsPath := (hγ.take i).reverse
  have hpδ : δ.IsPath := (by rwa [he] : (δ.append α).IsPath).of_append_left
  refine ⟨u, v, δ.reverse, hpδ.reverse, hu', hi, ?_⟩
  intro w hw
  have hwδ : w ∈ δ.support := by simpa only [Walk.support_reverse, List.mem_reverse] using hw
  have hwβ : w ∈ β.support := by rw [← he, Walk.mem_support_append_iff]; exact Or.inl hwδ
  have hwγtake : w ∈ (γ.take i).support := by
    simpa only [β, Walk.support_reverse, List.mem_reverse] using hwβ
  refine ⟨?_, ?_, hbox w hwγtake⟩
  · rw [← γ.append_take_drop_eq i, Walk.mem_support_append_iff]
    exact Or.inl hwγtake
  · obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hwδ
    rcases hj.lt_or_eq with hj' | rfl
    · exact (hpos _ hj').le
    · rw [Walk.getVert_length, hu']

theorem corActivate_exists_good_chord {P : Measure (Config 1)} {μ : PtNorm 1}
    {k N : ℤ} (hk : |k| ≤ 1) {p : Vertex 1} {R l r s : ℕ} (hl : 0 < l)
    (hlR : l ≤ R) {h u : ℝ} {ω : Config 1} {j : ℤ}
    (γ : (latticeGraph 1).Walk p (corVtx k N j)) (hγ : γ.IsPath)
    (hstrip : corWalkIn (corStripEdges k 0 N) γ) (hp : corInStrip k 0 N p)
    (hfar : 4 * (R : ℤ) ≤ N - corColumn k p)
    (hbad : ¬corBadChain P μ k N p R r s h u ω) :
    ∃ x ∈ corBox k p (2 * R), R ≤ corRadius k (x - p) ∧
      corGood P μ k N x r s h u ω ∧
      ∃ (y : Vertex 1) (α : (latticeGraph 1).Walk p x) (β : (latticeGraph 1).Walk x y)
        (δ : (latticeGraph 1).Walk y (corVtx k N j)),
        (α.append β).append δ = γ ∧ corRadius k (y - x) = l := by
  classical
  have hR : 0 < R := hl.trans_le hlR
  let t := corVtx k N j
  have htcol : corColumn k t = N := by simp [t, corColumn, corVtx, vtx]
  have hcol {v : Vertex 1} {m : ℕ} (hm : (m : ℤ) ≤ N - corColumn k v) :
      m ≤ corRadius k (t - v) := by
    have ha : (m : ℤ) ≤ |corColumn k (t - v)| := by
      rw [corColumn_sub, htcol]
      exact hm.trans (le_abs_self _)
    rw [← Int.natCast_natAbs] at ha
    exact (by exact_mod_cast ha : m ≤ (corColumn k (t - v)).natAbs).trans (le_max_left _ _)
  have ht : 2 * R ≤ corRadius k (t - p) := hcol (by push_cast; omega)
  obtain ⟨a, z, θ, hpθ, ha, hz, hθ⟩ := corActivate_exists_annulus_piece hk γ hγ hR ht
  have hdist : R ≤ corRadius k (z - a) := by
    have H := corCoarse_radius_sub_le_add k p a z
    omega
  have hex : ∃ x ∈ θ.support, corGood P μ k N x r s h u ω := by
    by_contra! h
    apply hbad
    refine ⟨a, z, θ, hpθ, by omega, ?_⟩
    intro x hx
    obtain ⟨hxγ, _, hxbox⟩ := hθ x hx
    exact ⟨corActivate_support_of_walkIn (A := corStripEdges k 0 N) (B := {v | corInStrip k 0 N v})
      (fun _ he => he.1) hstrip hp hxγ, hxbox, h x hx⟩
  obtain ⟨x, hx, hg⟩ := hex
  obtain ⟨hxγ, hxp, hxbox⟩ := hθ x hx
  have hxc := (mem_corBox_iff k p x (2 * R)).mp hxbox
  have hxt : l ≤ corRadius k (t - x) := hcol (by push_cast at hxc; omega)
  let α := γ.takeUntil x hxγ
  let rest := γ.dropUntil x hxγ
  have hx0 : corRadius k (x - x) ≤ l := by simp [corRadius, corColumn]
  obtain ⟨i, _, hi, _⟩ := corActivate_exists_first_radius hk rest hx0 hxt
  refine ⟨x, hxbox, hxp, hg, rest.getVert i, α, rest.take i, rest.drop i, ?_, hi⟩
  rw [← Walk.append_assoc, Walk.append_take_drop_eq]
  exact γ.take_spec hxγ

end FPPLattice
