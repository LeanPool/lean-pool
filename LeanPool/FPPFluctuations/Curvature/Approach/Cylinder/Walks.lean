/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cylinder
public import LeanPool.FPPFluctuations.Curvature.Stability.Compare.Defs
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-! Cut geometry and layerwise loop erasure for the cylinder argument at pl:4115–4117. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP
open scoped NNReal

theorem cylinder_layered_isStripWalk {L : ℕ} (hL : 1 ≤ L) {i j : ℤ} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : IsLayeredWalk L i j p) :
    IsStripWalk (i * L) (j * L) p := by
  intro d hd
  obtain ⟨hn, hi, hj⟩ := hp.1 d hd
  let k := layerOf L ⟨d.edge, d.edge_mem⟩
  have hs := (inLayer_iff_mem_stripEdgeSet hL k ⟨d.edge, d.edge_mem⟩).mp ⟨hn, rfl⟩
  have hL₀ : (0 : ℤ) ≤ L := Int.natCast_nonneg L
  refine ⟨fun z hz => ⟨(mul_le_mul_of_nonneg_right hi hL₀).trans (hs.1 z hz).1,
    (hs.1 z hz).2.trans (mul_le_mul_of_nonneg_right (show k + 1 ≤ j by omega) hL₀)⟩, ?_⟩
  rintro ⟨c, hc, hface⟩
  have hf := hface d.fst (Sym2.mem_mk_left _ _)
  have hg := hface d.snd (Sym2.mem_mk_right _ _)
  apply hn
  change d.fst.1 = d.snd.1 ∧ (L : ℤ) ∣ min d.fst.1 d.snd.1
  refine ⟨hf.trans hg.symm, ?_⟩
  rw [hf, hg, min_self]
  rcases hc with rfl | rfl
  · exact dvd_mul_left _ _
  · exact dvd_mul_left _ _

private theorem cylinder_strip_face_neighbor {a b : ℤ} {x y : Vertex 1}
    (hxy : (latticeGraph 1).Adj x y)
    (he : (⟨s(x, y), hxy⟩ : Edge 1) ∈ stripEdgeSet a b) :
    (x.1 = a → y = x + (1, 0)) ∧ (x.1 = b → y = x - (1, 0)) := by
  have hy := he.1 y (Sym2.mem_mk_right x y)
  have hv : x.1 = y.1 → x.1 = a ∨ x.1 = b → False := by
    intro h hface
    apply he.2
    exact ⟨x.1, hface, fun v hv => (Sym2.mem_iff.mp hv).elim
      (fun hv => congrArg Prod.fst hv) (fun hv => (congrArg Prod.fst hv).trans h.symm)⟩
  rcases latticeGraph_adj.mp hxy with rfl | rfl | ⟨l, rfl | rfl⟩
  · exact ⟨fun _ => rfl, fun h => False.elim (by simp at hy; omega)⟩
  · exact ⟨fun h => False.elim (by simp at hy; omega), fun _ => rfl⟩
  · exact ⟨fun h => (hv (by simp) (Or.inl h)).elim, fun h => (hv (by simp) (Or.inr h)).elim⟩
  · exact ⟨fun h => (hv (by simp) (Or.inl h)).elim, fun h => (hv (by simp) (Or.inr h)).elim⟩

private theorem cylinder_strip_path_face {a b : ℤ} {x y z : Vertex 1}
    (q : (latticeGraph 1).Walk x y) (hq : q.IsPath) (hs : IsStripWalk a b q)
    (hz : z ∈ q.support) (hc : z.1 = a ∨ z.1 = b) : z = x ∨ z = y := by
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  by_cases h₀ : i = 0
  · exact Or.inl (h₀ ▸ q.getVert_zero)
  by_cases h₁ : i = q.length
  · exact Or.inr (h₁ ▸ q.getVert_length)
  have hi₀ : i - 1 < q.darts.length := by simpa only [Walk.length_darts] using (show i - 1 <
    q.length by omega)
  have hi₁ : i < q.darts.length := by simpa only [Walk.length_darts] using (show i < q.length by
    omega)
  have hin := hs _ (List.getElem_mem hi₀)
  have hout := hs _ (List.getElem_mem hi₁)
  rw [q.darts_getElem_eq_getVert _ hi₀] at hin
  rw [q.darts_getElem_eq_getVert _ hi₁] at hout
  have ha : (latticeGraph 1).Adj (q.getVert i) (q.getVert (i - 1)) := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ i by omega)] using
      (q.adj_getVert_succ (show i - 1 < q.length by omega)).symm
  have hrev : (⟨s(q.getVert i, q.getVert (i - 1)), ha⟩ : Edge 1) ∈ stripEdgeSet a b := by
    convert hin using 1
    apply Subtype.ext
    change s(q.getVert i, q.getVert (i - 1)) = s(q.getVert (i - 1), q.getVert (i - 1 + 1))
    refine Sym2.eq_swap.trans ?_
    exact congrArg (fun v => s(q.getVert (i - 1), q.getVert v))
      (Nat.sub_add_cancel (show 1 ≤ i by omega)).symm
  have hm := cylinder_strip_face_neighbor _ hrev
  have hp := cylinder_strip_face_neighbor _ hout
  have heq : q.getVert (i - 1) = q.getVert (i + 1) :=
    hc.elim (fun h => (hm.1 h).trans (hp.1 h).symm) (fun h => (hm.2 h).trans (hp.2 h).symm)
  have hidx := hq.getVert_injOn (show i - 1 ≤ q.length by omega)
    (show i + 1 ≤ q.length by omega) heq
  omega

theorem cylinder_layered_support_columns {L : ℕ} (hL : 1 ≤ L) {i j : ℤ} {u v z : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : IsLayeredWalk L i j p)
    (hu : i * L ≤ u.1 ∧ u.1 ≤ j * L) (hz : z ∈ p.support) :
    i * L ≤ z.1 ∧ z.1 ≤ j * L := by
  rw [← Walk.cons_map_snd_darts, List.mem_cons, List.mem_map] at hz
  rcases hz with rfl | ⟨d, hd, rfl⟩
  · exact hu
  · exact (cylinder_layered_isStripWalk hL hp d hd).1 _ (Sym2.mem_mk_right _ _)

theorem cylinder_layered_bandCrossing {L : ℕ} (hL : 1 ≤ L) {i j : ℤ} {n : ℕ} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : IsLayeredWalk L i j p) (hpath : p.IsPath)
    (hu : u.1 = i * L) (hv : v.1 = j * L) (hn : i * L + n = j * L) :
    IsBandCrossing (i * L) n p := by
  refine ⟨hpath, hu, hv.trans hn.symm, fun z hz => ?_⟩
  have hc := cylinder_layered_support_columns hL hp
    ⟨hu.ge, hu.le.trans (hn ▸ Int.le_add_of_nonneg_right (Int.natCast_nonneg n))⟩ hz
  by_cases hi : z.1 = i * L ∨ z.1 = j * L
  · exact Or.inr (cylinder_strip_path_face p hpath (cylinder_layered_isStripWalk hL hp) hz hi)
  · rw [hn]
    omega

private theorem cylinder_same_cut_nil {L : ℕ} {i : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L i i p) : p.Nil := by
  cases p with
  | nil => exact .nil
  | cons h q =>
    have hbad := hp.1 ⟨(_, _), h⟩ List.mem_cons_self
    exact (not_lt_of_ge hbad.2.1 hbad.2.2).elim

private theorem cylinder_path_join {L : ℕ} (hL : 1 ≤ L) {i j k : ℤ}
    (hij : i ≤ j) (hjk : j ≤ k) {u x v : Vertex 1}
    (hu : u.1 = i * L) (hx : x.1 = j * L)
    {p : (latticeGraph 1).Walk u x} {q : (latticeGraph 1).Walk x v}
    (hp : IsLayeredWalk L i j p) (hq : IsLayeredWalk L j k q)
    (hpp : p.IsPath) (hqp : q.IsPath) : (p.append q).IsPath := by
  have hL₀ : (0 : ℤ) ≤ L := Int.natCast_nonneg L
  have hLpos : (0 : ℤ) < L := by omega
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  refine ⟨hpp.support_nodup, hqp.support_nodup.tail, ?_⟩
  rintro z hzp _ hzq rfl
  have hzq' := List.mem_of_mem_tail hzq
  have hpcol := cylinder_layered_support_columns hL hp
    ⟨hu.ge, hu.le.trans (mul_le_mul_of_nonneg_right hij hL₀)⟩ hzp
  have hqcol := cylinder_layered_support_columns hL hq
    ⟨hx.ge, hx.le.trans (mul_le_mul_of_nonneg_right hjk hL₀)⟩ hzq'
  have hzcol := le_antisymm hpcol.2 hqcol.1
  have he : z = x := by
    rcases cylinder_strip_path_face p hpp (cylinder_layered_isStripWalk hL hp) hzp (Or.inr hzcol)
      with he | he
    · have hcuts : i = j := by
        have he' : i * (L : ℤ) = j * L := hu.symm.trans ((congrArg Prod.fst he).symm.trans hzcol)
        exact (mul_left_inj' hLpos.ne').mp he'
      subst i
      exact he.trans (cylinder_same_cut_nil p hp).eq
    · exact he
  subst z
  have hnodup := hqp.support_nodup
  rw [← Walk.cons_tail_support, List.nodup_cons] at hnodup
  exact hnodup.1 hzq

/-- Layerwise loop erasure preserves transition heights and decreases cost. -/
theorem cylinder_walk_erase {L : ℕ} (hL : 1 ≤ L) {i j : ℤ} (hij : i ≤ j) {a b : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L i a) (cutSite L j b)) (hp : IsLayeredWalk L i j p) :
    ∃ q : (latticeGraph 1).Walk (cutSite L i a) (cutSite L j b),
      IsLayeredWalk L i j q ∧ q.IsPath ∧ q.support ⊆ p.support ∧ walkEdgeSet q ⊆ walkEdgeSet p ∧
      (∀ ω : Config 1, walkCost ω q ≤ walkCost ω p) ∧
      ∀ c : ℤ, i ≤ c → c ≤ j → walkCutHeight L c q = walkCutHeight L c p := by
  classical
  let bound := (j - i).toNat
  have hb : (j - i).toNat ≤ bound := le_rfl
  clear_value bound
  induction bound generalizing i j a b with
  | zero =>
    have hij' : i = j := by omega
    subst j
    exact ⟨p, hp, by rw [(cylinder_same_cut_nil p hp).eq_copy_nil]; simp,
      fun _ h => h, fun _ h => h, fun _ => le_rfl, fun _ _ _ => rfl⟩
  | succ n ih =>
    by_cases he : i = j
    · subst j
      exact ⟨p, hp, by rw [(cylinder_same_cut_nil p hp).eq_copy_nil]; simp,
        fun _ h => h, fun _ h => h, fun _ => le_rfl, fun _ _ _ => rfl⟩
    have hs : i + 1 ≤ j := by omega
    obtain ⟨l, r, happ, hl, hr⟩ := exists_append_walkCutHeight hL (by omega : i ≤ i + 1) hs p hp
    have hl' : IsLayeredWalk L i (i + 1) l.bypass := by
      have hh := l.darts_bypass_sublist_darts
      exact ⟨fun d hd => hl.1 d (hh.subset hd), hl.2.sublist (hh.map _)⟩
    obtain ⟨r', hr', hpath, hsupp, hedges, hcost, hh⟩ := ih hs r hr (by omega)
    refine ⟨l.bypass.append r', hl'.append (by omega) hs hr',
      cylinder_path_join hL (by omega) hs rfl rfl hl' hr' l.bypass_isPath hpath,
      ?_, ?_, ?_, ?_⟩
    · intro z hz
      rw [happ]
      exact (Walk.mem_support_append_iff _ _).mpr (((Walk.mem_support_append_iff _ _).mp hz).elim
        (fun h => Or.inl (l.support_bypass_subset_support h)) (fun h => Or.inr (hsupp h)))
    · intro e he
      rw [happ]
      simp only [walkEdgeSet, Set.mem_ofPred_eq, Walk.edges_append, List.mem_append] at he ⊢
      exact he.elim (fun h => Or.inl (l.edges_bypass_subset_edges h)) (fun h => Or.inr (hedges h))
    · intro ω
      conv_rhs => rw [happ]
      rw [walkCost_append, walkCost_append]
      exact add_le_add (walkCost_bypass_le ω l) (hcost ω)
    · intro c hic hcj
      conv_rhs => rw [happ]
      by_cases hci : c = i
      · subst c
        have hleft := hl'.append (show i ≤ i + 1 by omega) hs hr'
        have hright := hl.append (show i ≤ i + 1 by omega) hs hr
        simpa only [Walk.nil_append] using
          (walkCutHeight_eq_of_append hL .nil _ (by simp [IsLayeredWalk]) hleft).trans
            (walkCutHeight_eq_of_append hL .nil _ (by simp [IsLayeredWalk]) hright).symm
      · have hic' : i + 1 ≤ c := by omega
        obtain ⟨s, t, hr_eq, hsc, htc⟩ := exists_append_walkCutHeight hL hic' hcj r hr
        obtain ⟨s', t', hr'_eq, hsc', htc'⟩ := exists_append_walkCutHeight hL hic' hcj r' hr'
        calc
          walkCutHeight L c (l.bypass.append r') = walkCutHeight L c r' := by
            conv_lhs => rw [hr'_eq, Walk.append_assoc]
            exact walkCutHeight_eq_of_append hL _ _ (hl'.append (by omega) hic' hsc') htc'
          _ = walkCutHeight L c r := hh c hic' hcj
          _ = walkCutHeight L c (l.append r) := by
            conv_rhs => rw [hr_eq, Walk.append_assoc]
            exact (walkCutHeight_eq_of_append hL _ _ (hl.append (by omega) hic' hsc) htc).symm

private theorem cylinder_path_face_eq {L : ℕ} (hL : 1 ≤ L) {i j : ℤ} {u v z : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L i j p) (hpath : p.IsPath)
    (hu : u.1 = i * L) (hv : v.1 = j * L) (hz : z ∈ p.support) :
    (z.1 = i * L → z = u) ∧ (z.1 = j * L → z = v) := by
  have he : i * (L : ℤ) = j * L → u = v := by
    intro he
    have hLZ : (L : ℤ) ≠ 0 := by omega
    obtain rfl := (mul_left_inj' hLZ).mp he
    exact (cylinder_same_cut_nil p hp).eq
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases cylinder_strip_path_face p hpath (cylinder_layered_isStripWalk hL hp) hz (Or.inl h) with
    hzu | rfl
    · exact hzu
    · exact (he (h.symm.trans hv)).symm
  · rcases cylinder_strip_path_face p hpath (cylinder_layered_isStripWalk hL hp) hz (Or.inr h) with
    rfl | hzv
    · exact he (hu.symm.trans h)
    · exact hzv

/-- On a simple layered crossing, a decomposition at a cut uses exactly the two abutting layer
ranges.
-/
theorem cylinder_path_split_layers {L : ℕ} (hL : 1 ≤ L) {i c j : ℤ} (hic : i ≤ c) (hcj : c ≤ j)
    {a b : ℤ} {z : Vertex 1} (hz : z.1 = c * L)
    (p : (latticeGraph 1).Walk (cutSite L i a) z) (q : (latticeGraph 1).Walk z (cutSite L j b))
    (hpath : (p.append q).IsPath) (hlayer : IsLayeredWalk L i j (p.append q)) :
    IsLayeredWalk L i c p ∧ IsLayeredWalk L c j q := by
  obtain ⟨l, r, happ, hl, hr⟩ := exists_append_walkCutHeight hL hic hcj (p.append q) hlayer
  have hpath' : (l.append r).IsPath := happ ▸ hpath
  have hmem : z ∈ (l.append r).support := happ ▸
    (Walk.support_subset_support_append_left p q p.end_mem_support)
  have heq : z = cutSite L c (walkCutHeight L c (p.append q)) := by
    rcases (Walk.mem_support_append_iff l r).mp hmem with hm | hm
    · exact (cylinder_path_face_eq hL l hl hpath'.of_append_left rfl rfl hm).2 hz
    · exact (cylinder_path_face_eq hL r hr hpath'.of_append_right rfl rfl hm).1 hz
  have hlen : p.length = l.length := by
    have h₁ : (p.append q).getVert p.length = z := by
      rw [Walk.getVert_append', ite_eq_left le_rfl, Walk.getVert_length]
    have h₂ : (p.append q).getVert l.length = z := by
      calc
        _ = (l.append r).getVert l.length := congrArg (fun w => w.getVert l.length) happ
        _ = _ := by
          rw [Walk.getVert_append', ite_eq_left le_rfl, Walk.getVert_length]
          exact heq.symm
    have hle : l.length ≤ (l.append r).length := by simp
    exact hpath.getVert_injOn (by simp) ((congrArg Walk.length happ).symm ▸ hle) (h₁.trans h₂.symm)
  have hds := congrArg Walk.darts happ
  simp only [Walk.darts_append] at hds
  have hdl : p.darts.length = l.darts.length := by simpa only [Walk.length_darts] using hlen
  have hprefix : p.darts = l.darts := by
    have htake := congrArg (List.take p.darts.length) hds
    rwa [List.take_left, hdl, List.take_left] at htake
  have hsuffix : q.darts = r.darts := by
    rw [hprefix, List.append_cancel_left_eq] at hds
    exact hds
  exact ⟨by simpa only [IsLayeredWalk, hprefix] using hl,
    by simpa only [IsLayeredWalk, hsuffix] using hr⟩

end FPPCurvature
