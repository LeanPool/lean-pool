/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.Base.Basic
public import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.ConcentrationRestricted
import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.ModB.Walks
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-! The highway cost comparison for the bounded-support branch of the mean pattern bound,
adapting Jacquet (arXiv:2204.02021v3, §3.4). See PF-4 in the pinned upstream findings. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP
open SimpleGraph.Walk

/-- The highway edges: all edges of `π` except the first. -/
noncomputable def highwayLow {u v : Vertex 1} (π : (latticeGraph 1).Walk u v) :
    Finset (Edge 1) :=
  CurvatureVariance.Infra.FPP.walkEdgeFinset (π.drop 1)

/-- The heavy edges: every edge of `B` that is not a highway edge (the walls and the first edge
of `π`). -/
noncomputable def highwayHeavy (B : Set (Vertex 1)) (hB : (edgesIn B).Finite)
    {u v : Vertex 1} (π : (latticeGraph 1).Walk u v) : Finset (Edge 1) :=
  hB.toFinset \ highwayLow π

private theorem modB_mem_highwayLow_iff {u v : Vertex 1}
    (π : (latticeGraph 1).Walk u v) {e : Edge 1} :
    e ∈ highwayLow π ↔
      ∃ d ∈ π.darts.drop 1, (⟨d.edge, d.edge_mem⟩ : Edge 1) = e := by
  simp only [highwayLow, CurvatureVariance.Infra.FPP.walkEdgeFinset, darts_drop,
    List.mem_toFinset, List.mem_map]

private theorem modB_highwayLow_index {u v : Vertex 1} (π : (latticeGraph 1).Walk u v)
    {e : Edge 1} (he : e ∈ highwayLow π) :
    ∃ i : ℕ, 0 < i ∧ i < π.length ∧ e.val = s(π.getVert i, π.getVert (i + 1)) := by
  obtain ⟨d, hd, rfl⟩ := (modB_mem_highwayLow_iff π).mp he
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
  have hjlen : j + 1 < π.length := by
    rw [List.length_drop, length_darts] at hj
    omega
  refine ⟨1 + j, by omega, by omega, ?_⟩
  rw [List.getElem_drop, darts_getElem_eq_getVert]
  rfl

private theorem modB_highwayLow_vertices {u v : Vertex 1} (π : (latticeGraph 1).Walk u v)
    (hπ : π.IsPath) {e : Edge 1} (he : e ∈ highwayLow π) :
    (∀ w ∈ e.val, w ∈ π.support ∧ w ≠ u) ∧
      ∃ w ∈ e.val, w ∈ π.support ∧ w ≠ u ∧ w ≠ v := by
  obtain ⟨i, hi₀, hilen, hiedge⟩ := modB_highwayLow_index π he
  have hnotStart (j : ℕ) (hj : 0 < j) (hjlen : j ≤ π.length) : π.getVert j ≠ u :=
    fun h => hj.ne' ((hπ.getVert_eq_start_iff hjlen).mp h)
  rw [hiedge]
  refine ⟨?_, π.getVert i, Sym2.mem_mk_left _ _, π.getVert_mem_support _,
    hnotStart i hi₀ hilen.le, fun h => hilen.ne ((hπ.getVert_eq_end_iff hilen.le).mp h)⟩
  intro w hw
  rcases Sym2.mem_iff.mp hw with rfl | rfl
  · exact ⟨π.getVert_mem_support _, hnotStart i hi₀ hilen.le⟩
  · exact ⟨π.getVert_mem_support _, hnotStart (i + 1) (Nat.zero_lt_succ _) hilen⟩

theorem disjoint_highwayLow_highwayHeavy (B : Set (Vertex 1)) (hB : (edgesIn B).Finite)
    {u v : Vertex 1} (π : (latticeGraph 1).Walk u v) :
    Disjoint (highwayLow π) (highwayHeavy B hB π) := by
  classical
  exact Finset.disjoint_left.mpr fun _ hlo hhe => (Finset.mem_sdiff.mp hhe).2 hlo

theorem coe_highwayLow_union_highwayHeavy_subset (B : Set (Vertex 1)) (hB : (edgesIn B).Finite)
    {u v : Vertex 1} (π : (latticeGraph 1).Walk u v) (hπB : ∀ w ∈ π.support, w ∈ B) :
    (↑(highwayLow π ∪ highwayHeavy B hB π) : Set (Edge 1)) ⊆ edgesIn B := by
  intro e he
  rcases Finset.mem_union.mp (Finset.mem_coe.mp he) with hlow | hheavy
  · obtain ⟨i, _, _, hi⟩ := modB_highwayLow_index π hlow
    intro w hw
    rw [hi, Sym2.mem_iff] at hw
    rcases hw with rfl | rfl
    · exact hπB _ (π.getVert_mem_support _)
    · exact hπB _ (π.getVert_mem_support _)
  · exact hB.mem_toFinset.mp (Finset.mem_sdiff.mp hheavy).1

/-- A walk meeting `B` only at its last vertex has no edge in `B`, so its cost is unchanged. -/
theorem walkCost_replaceOn_eq_of_entry (B : Set (Vertex 1)) (K : Finset (Edge 1))
    (hK : (↑K : Set (Edge 1)) ⊆ edgesIn B) (ξ ω : Config 1) {x u : Vertex 1}
    (p : (latticeGraph 1).Walk x u) (hp : ∀ w ∈ p.support, w ∈ B → w = u) :
    walkCost (replaceOn K ξ ω) p = walkCost ω p := by
  apply walkCost_congr
  intro e he
  apply replaceOn_apply_of_not_mem
  intro hmem
  obtain ⟨d, hd, heq⟩ := List.mem_map.mp he
  have heB := hK (Finset.mem_coe.mpr hmem)
  have hf : d.fst ∈ B := heB _ (heq ▸ Sym2.mem_mk_left _ _)
  have hs : d.snd ∈ B := heB _ (heq ▸ Sym2.mem_mk_right _ _)
  have hfst := hp _ (p.dart_fst_mem_support_of_mem_darts hd) hf
  have hsnd := hp _ (p.dart_snd_mem_support_of_mem_darts hd) hs
  exact d.adj.ne (hfst.trans hsnd.symm)

/-- The cost of the highway after the modification: the first edge costs at most `M'`, the
others at most `τ + δ'`. -/
theorem walkCost_replaceOn_highway_le (ω ξ : Config 1) (τ δ' M' : ℝ≥0)
    (B : Set (Vertex 1)) (hB : (edgesIn B).Finite) {u v : Vertex 1}
    (π : (latticeGraph 1).Walk u v) (hπ : π.IsPath) (hπB : ∀ w ∈ π.support, w ∈ B)
    (hlow : ∀ e ∈ highwayLow π, ξ e ≤ τ + δ') (hheavy : ∀ e ∈ highwayHeavy B hB π, ξ e ≤ M') :
    walkCost (replaceOn (highwayLow π ∪ highwayHeavy B hB π) ξ ω) π ≤
      M' + ((π.length - 1 : ℕ) : ℝ≥0) * (τ + δ') := by
  classical
  cases π with
  | nil => exact zero_le
  | @cons u w v h p =>
    let e : Edge 1 := ⟨s(u, w), h⟩
    let π := p.cons h
    let K := highwayLow π ∪ highwayHeavy B hB π
    have eB : e ∈ edgesIn B := by
      intro x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact hπB _ π.start_mem_support
      · exact hπB _ (by simp)
    have hdarts : π.darts.drop 1 = p.darts := by simp [π]
    have hlow_iff {f : Edge 1} : f ∈ highwayLow π ↔
        ∃ d ∈ p.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) = f := by
      rw [modB_mem_highwayLow_iff, hdarts]
    have eLow : e ∉ highwayLow π := by
      intro he
      obtain ⟨d, hd, hde⟩ := hlow_iff.mp he
      have hedge : e.val ∈ p.edges := List.mem_map.mpr ⟨d, hd, congrArg Subtype.val hde⟩
      have hnd := hπ.isTrail.edges_nodup
      exact (List.nodup_cons.mp hnd).1 hedge
    have eHeavy : e ∈ highwayHeavy B hB π :=
      Finset.mem_sdiff.mpr ⟨hB.mem_toFinset.mpr eB, eLow⟩
    have hfirst : replaceOn K ξ ω e ≤ M' :=
      (replaceOn_apply_of_mem K ξ ω (Finset.mem_union_right _ eHeavy)).trans_le (hheavy e eHeavy)
    have htail : walkCost (replaceOn K ξ ω) p ≤ (p.length : ℝ≥0) * (τ + δ') := by
      unfold walkCost
      rw [← length_darts p, ← List.length_map
        (f := fun d => replaceOn K ξ ω ⟨d.edge, d.edge_mem⟩), ← nsmul_eq_mul]
      apply List.sum_le_length_nsmul
      intro t ht
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
      have hlo := hlow_iff.mpr ⟨d, hd, rfl⟩
      rw [replaceOn_apply_of_mem K ξ ω (Finset.mem_union_left _ hlo)]
      exact hlow _ hlo
    rw [walkCost_cons, length_cons, Nat.add_sub_cancel]
    exact add_le_add hfirst htail

/-- The modification saves time: `T'(0, z) < T(0, z)`. -/
theorem passageTime_replaceOn_highway_lt (ω ξ : Config 1) (τ δ' M' : ℝ≥0)
    (B : Set (Vertex 1)) (hB : (edgesIn B).Finite) {z u v : Vertex 1}
    (p : (latticeGraph 1).Walk 0 u) (q : (latticeGraph 1).Walk u v)
    (r : (latticeGraph 1).Walk v z)
    (hγ : walkCost ω (p.append (q.append r)) = passageTime ω 0 z)
    (hp : ∀ w ∈ p.support, w ∈ B → w = u) (hr : ∀ w ∈ r.support, w ∈ B → w = v)
    (π : (latticeGraph 1).Walk u v) (hπ : π.IsPath) (hπB : ∀ w ∈ π.support, w ∈ B)
    (hgap : ((π.length - 1 : ℕ) : ℝ≥0) * (τ + δ') + M' < walkCost ω q)
    (hlow : ∀ e ∈ highwayLow π, ξ e ≤ τ + δ') (hheavy : ∀ e ∈ highwayHeavy B hB π, ξ e ≤ M') :
    passageTime (replaceOn (highwayLow π ∪ highwayHeavy B hB π) ξ ω) 0 z <
      passageTime ω 0 z := by
  let K := highwayLow π ∪ highwayHeavy B hB π
  have hK := coe_highwayLow_union_highwayHeavy_subset B hB π hπB
  have hpre := walkCost_replaceOn_eq_of_entry B K hK ξ ω p hp
  have hrev : ∀ w ∈ r.reverse.support, w ∈ B → w = v := by
    simpa only [support_reverse, List.mem_reverse] using hr
  have hpost := walkCost_replaceOn_eq_of_entry B K hK ξ ω r.reverse hrev
  simp only [walkCost_reverse] at hpost
  have hπcost := walkCost_replaceOn_highway_le ω ξ τ δ' M' B hB π hπ hπB hlow hheavy
  have hshort : walkCost (replaceOn K ξ ω) π < walkCost ω q :=
    hπcost.trans_lt (by simpa only [add_comm M'] using hgap)
  calc
    passageTime (replaceOn K ξ ω) 0 z ≤ walkCost (replaceOn K ξ ω) (p.append (π.append r)) :=
      passageTime_le_walkCost _ _
    _ < walkCost ω (p.append (q.append r)) := by
      simp only [walkCost_append, hpre, hpost]
      gcongr
    _ = passageTime ω 0 z := hγ

/-- A self-avoiding walk from `0` to `z` that uses no heavy edge does not visit an interior
vertex of the highway. -/
theorem eq_or_eq_of_mem_support_highway (B : Set (Vertex 1)) (hB : (edgesIn B).Finite)
    {z u v : Vertex 1} (p : (latticeGraph 1).Walk 0 u) (r : (latticeGraph 1).Walk v z)
    (hp : ∀ w ∈ p.support, w ∈ B → w = u) (hr : ∀ w ∈ r.support, w ∈ B → w = v)
    (π : (latticeGraph 1).Walk u v) (hπ : π.IsPath)
    (hπB : ∀ w ∈ π.support, w ∈ B ∧
      (w ≠ u → w ≠ v → ∀ w' : Vertex 1, (latticeGraph 1).Adj w w' → w' ∈ B))
    (σ : (latticeGraph 1).Walk 0 z) (hσ : σ.IsPath)
    (havoid : ∀ d ∈ σ.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∉ highwayHeavy B hB π) :
    ∀ w ∈ σ.support, w ∈ π.support → w = u ∨ w = v := by
  classical
  let S : Set (Vertex 1) := {w | w ∈ π.support ∧ w ≠ u ∧ w ≠ v}
  have hstart : (0 : Vertex 1) ∉ S := fun h =>
    h.2.1 (hp _ p.start_mem_support (hπB _ h.1).1)
  have hend : z ∉ S := fun h =>
    h.2.2 (hr _ r.end_mem_support (hπB _ h.1).1)
  -- A dart crossing the boundary of the highway interior must meet it at the exit.
  have boundary (d : (latticeGraph 1).Dart) (hd : d ∈ σ.darts)
      {a b : Vertex 1} (hedge : d.edge = s(a, b)) (ha : a ∈ S) (hb : b ∉ S)
      (hab : (latticeGraph 1).Adj a b) : b = v := by
    let e : Edge 1 := ⟨d.edge, d.edge_mem⟩
    have hπa := hπB a ha.1
    have heB : e ∈ edgesIn B := by
      intro x hx
      change x ∈ d.edge at hx
      rw [hedge, Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact hπa.1
      · exact hπa.2 ha.2.1 ha.2.2 _ hab
    have heLow : e ∈ highwayLow π := by
      by_contra hlo
      exact havoid d hd (Finset.mem_sdiff.mpr ⟨hB.mem_toFinset.mpr heB, hlo⟩)
    have hbEdge : b ∈ e.val := by
      change b ∈ d.edge
      rw [hedge]
      exact Sym2.mem_mk_right _ _
    obtain ⟨hbs, hbu⟩ := (modB_highwayLow_vertices π hπ heLow).1 b hbEdge
    by_contra hbv
    exact hb ⟨hbs, hbu, hbv⟩
  have atDart (i : ℕ) (hi : i < σ.length) :
      ∃ d ∈ σ.darts, d.edge = s(σ.getVert i, σ.getVert (i + 1)) := by
    have hd : i < σ.darts.length := by simpa only [length_darts] using hi
    refine ⟨σ.darts[i], List.getElem_mem hd, ?_⟩
    rw [darts_getElem_eq_getVert]
    rfl
  intro w hw hwπ
  by_contra! hne
  obtain ⟨j, hj, hjlen⟩ := mem_support_iff_exists_getVert.mp hw
  have hjS : σ.getVert j ∈ S := hj ▸ ⟨hwπ, hne.1, hne.2⟩
  have hex : ∃ i, i ≤ σ.length ∧ σ.getVert i ∈ S := ⟨j, hjlen, hjS⟩
  let i₀ := Nat.find hex
  let i₁ := Nat.findGreatest (fun i => σ.getVert i ∈ S) σ.length
  have hi₀ : i₀ ≤ σ.length ∧ σ.getVert i₀ ∈ S := Nat.find_spec hex
  have hi₀pos : 0 < i₀ := by
    by_contra! h
    exact hstart (by simpa only [Nat.eq_zero_of_le_zero h, getVert_zero] using hi₀.2)
  have hi₁len : i₁ ≤ σ.length := Nat.findGreatest_le _
  have hi₁S : σ.getVert i₁ ∈ S :=
    Nat.findGreatest_spec (P := fun i => σ.getVert i ∈ S) hjlen hjS
  have hi₁lt : i₁ < σ.length := by
    by_contra! h
    exact hend (by simpa only [le_antisymm hi₁len h, getVert_length] using hi₁S)
  have h01 : i₀ ≤ i₁ := (Nat.find_min' hex ⟨hjlen, hjS⟩).trans
    (Nat.le_findGreatest (P := fun i => σ.getVert i ∈ S) hjlen hjS)
  let k := i₀ - 1
  have hk : k + 1 = i₀ := by dsimp [k]; omega
  have hki : k < i₀ := by omega
  have hkS : σ.getVert k ∉ S := fun h =>
    Nat.find_min hex hki ⟨hki.le.trans hi₀.1, h⟩
  have hout : σ.getVert (i₁ + 1) ∉ S := fun h => by
    have := Nat.le_findGreatest (P := fun i => σ.getVert i ∈ S) hi₁lt h
    omega
  have hkle : k < σ.length := hki.trans_le hi₀.1
  obtain ⟨d₀, hd₀, hde₀⟩ := atDart k hkle
  obtain ⟨d₁, hd₁, hde₁⟩ := atDart i₁ hi₁lt
  have hv₀ := boundary d₀ hd₀ (hde₀.trans Sym2.eq_swap)
    (by simpa only [hk] using hi₀.2) hkS (σ.adj_getVert_succ hkle).symm
  have hv₁ := boundary d₁ hd₁ hde₁ hi₁S hout (σ.adj_getVert_succ hi₁lt)
  have hij := hσ.getVert_injOn hkle.le hi₁lt (hv₀.trans hv₁.symm)
  omega

/-- The deterministic core: after lowering the highway and raising every other edge of `B`,
every geodesic from `0` to `z` crosses an edge of `B` of weight at least `M`. -/
theorem allGeodesicsHeavyIn_replaceOn_highway (ω ξ : Config 1) (τ δ' M M' : ℝ≥0)
    (hτ : 0 < τ) (hω : ∀ e, τ ≤ ω e) (hξ : ∀ e, τ ≤ ξ e)
    (B : Set (Vertex 1)) (hB : (edgesIn B).Finite) {z u v : Vertex 1}
    (p : (latticeGraph 1).Walk 0 u) (q : (latticeGraph 1).Walk u v)
    (r : (latticeGraph 1).Walk v z)
    (hγ : walkCost ω (p.append (q.append r)) = passageTime ω 0 z)
    (hp : ∀ w ∈ p.support, w ∈ B → w = u) (hr : ∀ w ∈ r.support, w ∈ B → w = v)
    (π : (latticeGraph 1).Walk u v) (hπ : π.IsPath)
    (hπB : ∀ w ∈ π.support, w ∈ B ∧
      (w ≠ u → w ≠ v → ∀ w' : Vertex 1, (latticeGraph 1).Adj w w' → w' ∈ B))
    (hgap : ((π.length - 1 : ℕ) : ℝ≥0) * (τ + δ') + M' < walkCost ω q)
    (hlow : ∀ e ∈ highwayLow π, ξ e ≤ τ + δ')
    (hheavy : ∀ e ∈ highwayHeavy B hB π, ξ e ∈ Icc M M') :
    AllGeodesicsHeavyIn M B z (replaceOn (highwayLow π ∪ highwayHeavy B hB π) ξ ω) := by
  classical
  let K := highwayLow π ∪ highwayHeavy B hB π
  let ω' := replaceOn K ξ ω
  intro σ hσ
  by_contra hno
  have havoid (d : (latticeGraph 1).Dart) (hd : d ∈ σ.darts) :
      (⟨d.edge, d.edge_mem⟩ : Edge 1) ∉ highwayHeavy B hB π := by
    intro hheavyMem
    have heB := hB.mem_toFinset.mp (Finset.mem_sdiff.mp hheavyMem).1
    apply hno
    refine ⟨d, hd, heB, ?_⟩
    change M ≤ replaceOn K ξ ω _
    rw [replaceOn_apply_of_mem K ξ ω (Finset.mem_union_right _ hheavyMem)]
    exact (hheavy _ hheavyMem).1
  have hpos (e : Edge 1) : 0 < ω' e := by
    change 0 < replaceOn K ξ ω e
    by_cases he : e ∈ K
    · rw [replaceOn_apply_of_mem K ξ ω he]
      exact hτ.trans_le (hξ e)
    · rw [replaceOn_apply_of_not_mem K ξ ω he]
      exact hτ.trans_le (hω e)
  have hpath := isPath_of_walkCost_eq_passageTime ω' hpos σ hσ
  have hσπ := eq_or_eq_of_mem_support_highway B hB p r hp hr π hπ hπB σ hpath havoid
  have hsame : walkCost ω' σ = walkCost ω σ := by
    apply walkCost_congr
    intro e he
    change replaceOn K ξ ω e = ω e
    apply replaceOn_apply_of_not_mem
    intro heK
    obtain ⟨d, hd, hde⟩ := List.mem_map.mp he
    have hsub : (⟨d.edge, d.edge_mem⟩ : Edge 1) = e := Subtype.ext hde
    rcases Finset.mem_union.mp heK with hlowMem | hheavyMem
    · obtain ⟨w, hw, hws, hwu, hwv⟩ := (modB_highwayLow_vertices π hπ hlowMem).2
      exact (hσπ w (σ.mem_support_of_mem_edges he hw) hws).elim hwu hwv
    · exact havoid d hd (hsub.symm ▸ hheavyMem)
  have hlt := passageTime_replaceOn_highway_lt ω ξ τ δ' M' B hB p q r hγ hp hr π hπ
    (fun w hw => (hπB w hw).1) hgap hlow (fun e he => (hheavy e he).2)
  have hle : passageTime ω 0 z ≤ passageTime ω' 0 z := by
    rw [← hσ, hsame]
    exact passageTime_le_walkCost _ _
  exact hlt.not_ge hle

/-- The core in existential form (consumed by CV-MODU). -/
theorem exists_heavyModification_of_highway (ω : Config 1) (τ δ' M M' : ℝ≥0)
    (hτ : 0 < τ) (hω : ∀ e, τ ≤ ω e) (B : Set (Vertex 1)) (hB : (edgesIn B).Finite)
    {z u v : Vertex 1} (p : (latticeGraph 1).Walk 0 u) (q : (latticeGraph 1).Walk u v)
    (r : (latticeGraph 1).Walk v z)
    (hγ : walkCost ω (p.append (q.append r)) = passageTime ω 0 z)
    (hp : ∀ w ∈ p.support, w ∈ B → w = u) (hr : ∀ w ∈ r.support, w ∈ B → w = v)
    (π : (latticeGraph 1).Walk u v) (hπ : π.IsPath)
    (hπB : ∀ w ∈ π.support, w ∈ B ∧
      (w ≠ u → w ≠ v → ∀ w' : Vertex 1, (latticeGraph 1).Adj w w' → w' ∈ B))
    (hgap : ((π.length - 1 : ℕ) : ℝ≥0) * (τ + δ') + M' < walkCost ω q) :
    ∃ low heavy : Finset (Edge 1), Disjoint low heavy ∧
      (↑(low ∪ heavy) : Set (Edge 1)) ⊆ edgesIn B ∧
      ∀ ξ : Config 1, (∀ e, τ ≤ ξ e) → (∀ e ∈ low, ξ e ≤ τ + δ') →
        (∀ e ∈ heavy, ξ e ∈ Icc M M') →
        AllGeodesicsHeavyIn M B z (replaceOn (low ∪ heavy) ξ ω) := by
  refine ⟨highwayLow π, highwayHeavy B hB π, disjoint_highwayLow_highwayHeavy B hB π,
    coe_highwayLow_union_highwayHeavy_subset B hB π (fun w hw => (hπB w hw).1), ?_⟩
  intro ξ hξ hlow hheavy
  exact allGeodesicsHeavyIn_replaceOn_highway ω ξ τ δ' M M' hτ hω hξ B hB
    p q r hγ hp hr π hπ hπB hgap hlow hheavy

end FPPCurvature
