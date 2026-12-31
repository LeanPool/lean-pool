/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Profile.Variation.Walks
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPFluctuations.Curvature.Profile.Variation.Cell
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.WalksAPI
import LeanPool.FPPFluctuations.Lattice.Planar.StripCrossing
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Data.Fin.Tuple.Sort

/-! Cutting ordered disjoint crossings into pieces while retaining their full costs. -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph
open scoped NNReal BigOperators

/-- The extra unit spacings are placed first. -/
def crowdCut (a : ℤ) (s m j : ℕ) : ℤ :=
  a + (j * (s / m) + min j (s % m) : ℕ)

theorem crowdCut_step (a : ℤ) (s m j : ℕ) :
    crowdCut a s m (j + 1) = crowdCut a s m j + (s / m : ℕ) ∨
    crowdCut a s m (j + 1) = crowdCut a s m j + ((s / m : ℕ) + 1 : ℤ) := by
  unfold crowdCut
  simp only [Nat.succ_mul, Nat.cast_add]
  by_cases hj : j < s % m
  · rw [min_eq_left hj.le, min_eq_left (by omega : j + 1 ≤ s % m)]
    right
    push_cast
    ring
  · rw [min_eq_right (by omega : s % m ≤ j), min_eq_right (by omega : s % m ≤ j + 1)]
    left
    ring

theorem crowdCut_zero (a : ℤ) (s m : ℕ) : crowdCut a s m 0 = a := by
  simp [crowdCut]

theorem crowdCut_end (a : ℤ) (s : ℕ) {m : ℕ} (hm : 0 < m) :
    crowdCut a s m m = a + s := by
  rw [crowdCut, min_eq_right (Nat.mod_lt _ hm).le, Nat.div_add_mod]

private theorem crowd_strip_columns {a b : ℤ} {x y : Vertex 1}
    (π : (latticeGraph 1).Walk x y) (hπ : IsStripWalk a b π) (hy : a ≤ y.1 ∧ y.1 ≤ b) :
    ∀ z ∈ π.support, a ≤ z.1 ∧ z.1 ≤ b := by
  induction π with
  | nil =>
    intro z hz
    exact (Walk.mem_support_nil_iff.mp hz).symm ▸ hy
  | cons h π ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact (hπ ⟨_, h⟩ (by rw [Walk.darts_cons]; exact List.mem_cons_self)).1
        _ (Sym2.mem_mk_left _ _)
    · exact ih (fun d hd => hπ d (by rw [Walk.darts_cons]; exact List.mem_cons_of_mem _ hd)) hy z hz

private theorem crowd_getVert_le_firstHit {x y : Vertex 1}
    (π : (latticeGraph 1).Walk x y) {c : ℤ} (hx : x.1 ≤ c) (hy : c ≤ y.1) :
    ∀ n ≤ firstHitIndex π c, (π.getVert n).1 ≤ c := by
  have hs := firstHitIndex_spec π c hx hy
  intro n hn
  induction n with
  | zero => simpa only [Walk.getVert_zero] using hx
  | succ n ih =>
    have hn' : n < firstHitIndex π c := by omega
    have hlt : (π.getVert n).1 < c :=
      lt_of_le_of_ne (ih hn'.le) (hs.2.2 _ hn')
    have hAdj := CurvatureVariance.Infra.FPP.latticeGraph_adj.1
      (π.adj_getVert_succ (hn'.trans_le hs.1))
    have hle : (π.getVert (n + 1)).1 ≤ (π.getVert n).1 + 1 := by
      rcases hAdj with h | h | ⟨_, h | h⟩ <;> rw [h] <;>
        simp only [Prod.fst_add, Prod.fst_sub] <;> omega
    omega

private theorem crowd_order_end {a b : ℤ} {x x' y y' : Vertex 1}
    (p : (latticeGraph 1).Walk x y) (q : (latticeGraph 1).Walk x' y')
    (hx : x.1 = a) (hx' : x'.1 = a) (hy : y.1 = b) (hy' : y'.1 = b)
    (hp : ∀ z ∈ p.support, a ≤ z.1 ∧ z.1 ≤ b)
    (hq : ∀ z ∈ q.support, a ≤ z.1 ∧ z.1 ≤ b)
    (hd : List.Disjoint p.support q.support) (horder : x.2 0 ≤ x'.2 0) : y.2 0 ≤ y'.2 0 := by
  have hv (v : Vertex 1) {c : ℤ} (hc : v.1 = c) : v = vtx c (v.2 0) := by
    apply Prod.ext hc
    funext j
    rw [Subsingleton.elim j 0]
    rfl
  have hstart : x.2 0 < x'.2 0 := by
    refine lt_of_le_of_ne horder ?_
    intro he
    have hxx : x = x' := by rw [hv x hx, hv x' hx', he]
    exact hd p.start_mem_support (hxx.symm ▸ q.start_mem_support)
  by_contra! h
  let pp := p.copy (hv x hx) (hv y hy)
  let qq := q.copy (hv x' hx') (hv y' hy')
  have hp' : ∀ z ∈ pp.support, a ≤ z.1 ∧ z.1 ≤ b := by simpa [pp] using hp
  have hq' : ∀ z ∈ qq.support, a ≤ z.1 ∧ z.1 ≤ b := by simpa [qq] using hq
  obtain ⟨z, hz, hz'⟩ := exists_mem_support_of_crossing hstart h pp qq hp' hq'
  exact hd (by simpa [pp] using hz) (by simpa [qq] using hz')

private def crowdIndex {x y : Vertex 1} (π : (latticeGraph 1).Walk x y)
    {m : ℕ} (cut : ℕ → ℤ) (j : Fin (m + 1)) : ℕ :=
  if j.val = m then π.length else firstHitIndex π (cut j)

private theorem crowdIndex_mono {x y : Vertex 1} (π : (latticeGraph 1).Walk x y)
    {m : ℕ} (cut : ℕ → ℤ) (hx : x.1 = cut 0) (hy : y.1 = cut m)
    (hc : ∀ j < m, cut j < cut (j + 1)) : Monotone (crowdIndex π cut : Fin (m + 1) → ℕ) := by
  have hc' : StrictMono (fun j : Fin (m + 1) => cut j) :=
    Fin.strictMono_iff_lt_succ.mpr fun j => hc j j.isLt
  have hf (j : Fin (m + 1)) := firstHitIndex_spec π (cut j)
    (hx.symm ▸ hc'.monotone (Fin.zero_le j)) (hy.symm ▸ hc'.monotone (Fin.le_last j))
  intro i j hij
  by_cases hj : j.val = m
  · by_cases hi : i.val = m
    · simp [crowdIndex, hi, hj]
    · simpa [crowdIndex, hi, hj] using (hf i).1
  · have hi : i.val ≠ m := by have : i.val ≤ j.val := hij; omega
    simpa [crowdIndex, hi, hj] using variation_firstHit_mono π cut hx hy hc hij

private theorem crowdIndex_spec {x y : Vertex 1} (π : (latticeGraph 1).Walk x y)
    {m : ℕ} (cut : ℕ → ℤ) (hx : x.1 = cut 0) (hy : y.1 = cut m)
    (hc : ∀ j < m, cut j < cut (j + 1)) (hπ : IsStripWalk (cut 0) (cut m) π)
    (j : Fin (m + 1)) :
    (π.getVert (crowdIndex π cut j)).1 = cut j ∧
      ∀ n ≤ crowdIndex π cut j, (π.getVert n).1 ≤ cut j := by
  have hc' : StrictMono (fun j : Fin (m + 1) => cut j) :=
    Fin.strictMono_iff_lt_succ.mpr fun j => hc j j.isLt
  by_cases hj : j.val = m
  · simp only [crowdIndex, hj, ite_true, Walk.getVert_length]
    refine ⟨hy, fun n _ => ?_⟩
    exact (crowd_strip_columns π hπ ⟨hy ▸ hc'.monotone (Fin.zero_le (Fin.last m)),
      hy.le⟩ _ (π.getVert_mem_support n)).2
  · have hlo : x.1 ≤ cut j := hx.symm ▸ hc'.monotone (Fin.zero_le j)
    have hhi : cut j ≤ y.1 := hy.symm ▸ hc'.monotone (Fin.le_last j)
    simpa only [crowdIndex, hj, ite_false] using
      And.intro (firstHitIndex_spec π (cut j) hlo hhi).2.1 (crowd_getVert_le_firstHit π hlo hhi)

private theorem crowd_prefix_bound {x y : Vertex 1} (π : (latticeGraph 1).Walk x y)
    {a b c : ℤ} {n : ℕ} (hπ : IsStripWalk a b π) (hy : a ≤ y.1 ∧ y.1 ≤ b)
    (hc : ∀ j ≤ n, (π.getVert j).1 ≤ c) :
    ∀ z ∈ (π.take n).support, a ≤ z.1 ∧ z.1 ≤ c := by
  intro z hz
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
  rw [Walk.support_getElem_eq_getVert, Walk.take_getVert]
  exact ⟨(crowd_strip_columns π hπ hy _ (π.getVert_mem_support _)).1, hc _ (min_le_left _ _)⟩

private theorem crowd_segment_edges_subset {x y : Vertex 1} (π : (latticeGraph 1).Walk x y)
    {i j : ℕ} (hij : i ≤ j) :
    (scLargeLowerSegment π hij).edges ⊆ π.edges := by
  intro e he
  simp only [scLargeLowerSegment, Walk.edges_copy, Walk.edges_take, Walk.edges_drop] at he
  exact List.mem_of_mem_drop (List.mem_of_mem_take he)

private theorem crowd_edges_disjoint_of_support {x y x' y' : Vertex 1}
    (p : (latticeGraph 1).Walk x y) (q : (latticeGraph 1).Walk x' y')
    (hd : List.Disjoint p.support q.support) : List.Disjoint p.edges q.edges := by
  intro e he he'
  induction e using Sym2.ind with
  | mk v w => exact hd (p.fst_mem_support_of_mem_edges he) (q.fst_mem_support_of_mem_edges he')

private theorem crowd_drop_end_cost (μ : PtNorm 1) (t d : ℝ) (ω : Config 1)
    {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) :
    reducedCost μ t d ω (π.drop π.length) = 0 := by
  have hd : (π.drop π.length).darts = [] := by
    apply List.length_eq_zero_iff.mp
    rw [Walk.length_darts, Walk.drop_length, Nat.sub_self]
  simp [reducedCost, Walk.getVert_length, tangentLine, walkCost, hd]

/-- Order the crossings by their start heights and cut at first visits, using the
actual endpoint at the final column. Segment costs add to the entire crossing cost. -/
theorem crowd_ordered_pieces {k m : ℕ} (hm : 0 < m) (cut : ℕ → ℤ)
    (hc : ∀ j < m, cut j < cut (j + 1))
    (x y : Fin k → Vertex 1) (π : ∀ i, (latticeGraph 1).Walk (x i) (y i))
    (hpath : ∀ i, (π i).IsPath) (hstrip : ∀ i, IsStripWalk (cut 0) (cut m) (π i))
    (hx : ∀ i, (x i).1 = cut 0) (hy : ∀ i, (y i).1 = cut m)
    (hd : Pairwise fun i j => Disjoint (π i).support.toFinset (π j).support.toFinset) :
    ∃ (e : Equiv.Perm (Fin k)) (z : Fin k → Fin (m + 1) → Vertex 1)
      (p : Fin k × Fin m → VariationWalk),
      (∀ i, z i 0 = x (e i)) ∧ (∀ i j, (z i j).1 = cut j) ∧
      (∀ j, Monotone fun i => (z i j).2 0) ∧
      (∀ i j, (p (i, j)).1 = z i j.castSucc ∧ (p (i, j)).2.1 = z i j.succ) ∧
      Pairwise (fun i j => List.Disjoint (p i).2.2.edges (p j).2.2.edges) ∧
      ∀ (μ : PtNorm 1) (t d : ℝ) (ω : Config 1),
        ∑ v, reducedCost μ t d ω (p v).2.2 = ∑ i, reducedCost μ t d ω (π i) := by
  classical
  let e := Tuple.sort (fun i => (x i).2 0)
  let J (i : Fin k) (j : Fin (m + 1)) := crowdIndex (π (e i)) cut j
  let z (i : Fin k) (j : Fin (m + 1)) := (π (e i)).getVert (J i j)
  have hJ (i : Fin k) : Monotone (J i) := crowdIndex_mono _ cut (hx _) (hy _) hc
  have hJ0 (i : Fin k) : J i 0 = 0 := by
    change (if (0 : Fin (m + 1)).val = m then (π (e i)).length else
      firstHitIndex (π (e i)) (cut 0)) = 0
    rw [ite_eq_right (show (0 : Fin (m + 1)).val ≠ m by simpa using hm.ne),
      ← hx (e i), variation_firstHit_start]
  have hJL (i : Fin k) : J i (Fin.last m) = (π (e i)).length := by simp [J, crowdIndex]
  have hc' : StrictMono (fun j : Fin (m + 1) => cut j) :=
    Fin.strictMono_iff_lt_succ.mpr fun j => hc j j.isLt
  have hspec (i : Fin k) (j : Fin (m + 1)) :=
    crowdIndex_spec (π (e i)) cut (hx _) (hy _) hc (hstrip _) j
  have hd' {i i' : Fin k} (hii : i ≠ i') : List.Disjoint (π (e i)).support (π (e i')).support :=
    fun _ hv hv' => Finset.disjoint_left.mp (hd (fun h => hii (e.injective h)))
      (List.mem_toFinset.mpr hv) (List.mem_toFinset.mpr hv')
  let p (v : Fin k × Fin m) : VariationWalk :=
    ⟨z v.1 v.2.castSucc, z v.1 v.2.succ, scLargeLowerSegment _ (hJ v.1 v.2.castSucc_le_succ)⟩
  refine ⟨e, z, p, fun i => (congrArg (π (e i)).getVert (hJ0 i)).trans (Walk.getVert_zero _),
    fun i j => (hspec i j).1, ?_, fun _ _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro j i i' hii
    rcases hii.eq_or_lt with rfl | hii
    · exact le_rfl
    have H (r : Fin k) : ∀ v ∈ ((π (e r)).take (J r j)).support,
        cut 0 ≤ v.1 ∧ v.1 ≤ cut j :=
      crowd_prefix_bound _ (hstrip _) ⟨(hy (e r)).symm ▸ hc'.monotone (Fin.zero_le (Fin.last m)),
        (hy _).le⟩ (hspec r j).2
    have hD : List.Disjoint ((π (e i)).take (J i j)).support
        ((π (e i')).take (J i' j)).support := by
      intro v hv hv'
      simp only [Walk.support_take] at hv hv'
      exact hd' hii.ne (List.mem_of_mem_take hv) (List.mem_of_mem_take hv')
    exact crowd_order_end _ _ (hx _) (hx _) (hspec i j).1 (hspec i' j).1
      (H i) (H i') hD (Tuple.monotone_sort (fun r => (x r).2 0) hii.le)
  · rintro ⟨i, j⟩ ⟨i', j'⟩ hneq
    change List.Disjoint (scLargeLowerSegment (π (e i)) (hJ i j.castSucc_le_succ)).edges
      (scLargeLowerSegment (π (e i')) (hJ i' j'.castSucc_le_succ)).edges
    by_cases h : i = i'
    · subst i'
      rcases lt_or_gt_of_ne (show j ≠ j' from fun hj => hneq (by rw [hj])) with hj | hj
      · exact variation_segment_edges_disjoint (hpath (e i)) (hJ i j.castSucc_le_succ)
          (hJ i (show j.succ ≤ j'.castSucc from hj)) (hJ i j'.castSucc_le_succ)
      · exact (variation_segment_edges_disjoint (hpath (e i)) (hJ i j'.castSucc_le_succ)
          (hJ i (show j'.succ ≤ j.castSucc from hj)) (hJ i j.castSucc_le_succ)).symm
    · intro v hv hv'
      exact crowd_edges_disjoint_of_support _ _ (hd' h)
        (crowd_segment_edges_subset _ _ hv) (crowd_segment_edges_subset _ _ hv')
  · intro μ t d ω
    rw [Fintype.sum_prod_type, ← Equiv.sum_comp e (fun i => reducedCost μ t d ω (π i))]
    apply Finset.sum_congr rfl
    intro i _
    have hs := variation_reducedCost_segments μ t d ω (π (e i)) (J i) (hJ0 i) (hJ i)
    rwa [hJL, crowd_drop_end_cost, add_zero] at hs

end FPPCurvature
