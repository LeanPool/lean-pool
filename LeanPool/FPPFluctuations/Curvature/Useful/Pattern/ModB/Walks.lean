/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.Base.Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-! Walk decomposition and box geometry for the highway construction in J1:1040–1065. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP
open SimpleGraph.Walk

theorem replaceOn_apply_of_mem (r : Finset (Edge 1)) (ξ ω : Config 1) {e : Edge 1}
    (he : e ∈ r) : replaceOn r ξ ω e = ξ e := by
  simp only [replaceOn, ite_eq_left he]

theorem replaceOn_apply_of_not_mem (r : Finset (Edge 1)) (ξ ω : Config 1) {e : Edge 1}
    (he : e ∉ r) : replaceOn r ξ ω e = ω e := by
  simp only [replaceOn, ite_eq_right he]

private theorem modB_sum_map_eq_of_sublist {α : Type*} (f : α → ℝ≥0)
    (hf : ∀ a, 0 < f a) {l₁ l₂ : List α} (hs : l₁.Sublist l₂) :
    (l₁.map f).sum ≤ (l₂.map f).sum ∧
      ((l₁.map f).sum = (l₂.map f).sum → l₁ = l₂) := by
  induction hs with
  | slnil => exact ⟨le_rfl, fun _ => rfl⟩
  | cons a _ ih =>
    have hlt := ih.1.trans_lt (lt_add_of_pos_left _ (hf a))
    exact ⟨hlt.le, fun h => (hlt.ne h).elim⟩
  | cons_cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ⟨add_le_add_right ih.1 _, fun h => congrArg (List.cons a) (ih.2 (add_left_cancel h))⟩

/-- With positive weights a geodesic is self-avoiding. -/
theorem isPath_of_walkCost_eq_passageTime (ω : Config 1) (hω : ∀ e, 0 < ω e)
    {u v : Vertex 1} (γ : (latticeGraph 1).Walk u v) (h : walkCost ω γ = passageTime ω u v) :
    γ.IsPath := by
  classical
  have hs := modB_sum_map_eq_of_sublist (fun d : (latticeGraph 1).Dart => ω ⟨d.edge, d.edge_mem⟩)
    (fun d => hω ⟨d.edge, d.edge_mem⟩) γ.darts_bypass_sublist_darts
  have hle : walkCost ω γ.bypass ≤ walkCost ω γ := hs.1
  have heq : walkCost ω γ.bypass = walkCost ω γ :=
    le_antisymm hle (h.symm ▸ passageTime_le_walkCost ω γ.bypass)
  have hd := hs.2 heq
  have hsupport : γ.bypass.support = γ.support := by
    rw [← cons_map_snd_darts γ.bypass, ← cons_map_snd_darts γ, hd]
  rw [isPath_def, ← hsupport]
  exact γ.bypass_isPath.support_nodup

/-- Entry and exit decomposition: `u` is the first vertex of `γ` in `B`, `v` the last. -/
theorem exists_append_entry_exit (B : Set (Vertex 1)) {x z c : Vertex 1}
    (γ : (latticeGraph 1).Walk x z) (hc : c ∈ γ.support) (hcB : c ∈ B) :
    ∃ (u v : Vertex 1) (p : (latticeGraph 1).Walk x u) (q : (latticeGraph 1).Walk u v)
      (r : (latticeGraph 1).Walk v z),
      γ = p.append (q.append r) ∧ u ∈ B ∧ v ∈ B ∧ c ∈ q.support ∧
      (∀ w ∈ p.support, w ∈ B → w = u) ∧ (∀ w ∈ r.support, w ∈ B → w = v) := by
  classical
  obtain ⟨j, hj, hjlen⟩ := mem_support_iff_exists_getVert.mp hc
  have hjB : γ.getVert j ∈ B := hj ▸ hcB
  have hex : ∃ i, i ≤ γ.length ∧ γ.getVert i ∈ B := ⟨j, hjlen, hjB⟩
  let i₀ := Nat.find hex
  let i₁ := Nat.findGreatest (fun i => γ.getVert i ∈ B) γ.length
  have hi₀ : i₀ ≤ γ.length ∧ γ.getVert i₀ ∈ B := Nat.find_spec hex
  have hi₁ : i₁ ≤ γ.length := Nat.findGreatest_le _
  have hi₁B : γ.getVert i₁ ∈ B := Nat.findGreatest_spec (P := fun i => γ.getVert i ∈ B) hjlen hjB
  have hj₀ : i₀ ≤ j := Nat.find_min' hex ⟨hjlen, hjB⟩
  have hj₁ : j ≤ i₁ := Nat.le_findGreatest (P := fun i => γ.getVert i ∈ B) hjlen hjB
  have hi : i₀ + (i₁ - i₀) = i₁ := Nat.add_sub_of_le (hj₀.trans hj₁)
  have hend : (γ.drop i₀).getVert (i₁ - i₀) = γ.getVert i₁ := by
    rw [drop_getVert, hi]
  let q := ((γ.drop i₀).take (i₁ - i₀)).copy rfl hend
  refine ⟨γ.getVert i₀, γ.getVert i₁, γ.take i₀, q, γ.drop i₁, ?_, hi₀.2, hi₁B, ?_, ?_, ?_⟩
  · have hdrop : ((γ.drop i₀).drop (i₁ - i₀)).support = (γ.drop i₁).support := calc
      _ = (γ.drop (i₀ + (i₁ - i₀))).support := by
        rw [γ.drop_drop, support_copy]
      _ = _ := congrArg (fun n => (γ.drop n).support) hi
    have hsplit : (γ.drop i₀) = q.append (γ.drop i₁) := calc
      γ.drop i₀ = ((γ.drop i₀).take (i₁ - i₀)).append
          ((γ.drop i₀).drop (i₁ - i₀)) := (append_take_drop_eq ..).symm
      _ = q.append (γ.drop i₁) := by
        apply ext_support
        simp only [q, support_append, support_copy, hdrop]
    calc
      γ = (γ.take i₀).append (γ.drop i₀) := (append_take_drop_eq ..).symm
      _ = (γ.take i₀).append (q.append (γ.drop i₁)) := congrArg _ hsplit
  · apply mem_support_iff_exists_getVert.mpr
    refine ⟨j - i₀, ?_, ?_⟩
    · simp only [q, getVert_copy, take_getVert, drop_getVert]
      rw [min_eq_right (by omega), Nat.add_sub_of_le hj₀, hj]
    · simp only [q, length_copy, take_length, drop_length]
      exact le_min (Nat.sub_le_sub_right hj₁ _) (Nat.sub_le_sub_right hjlen _)
  · intro w hw hwB
    obtain ⟨k, hk, hklen⟩ := mem_support_iff_exists_getVert.mp hw
    rw [take_length] at hklen
    have hk₀ := hklen.trans (min_le_left _ _)
    rw [take_getVert, min_eq_right hk₀] at hk
    have : i₀ ≤ k := Nat.find_min' hex ⟨hk₀.trans hi₀.1, hk ▸ hwB⟩
    rw [← le_antisymm hk₀ this]
    exact hk.symm
  · intro w hw hwB
    obtain ⟨k, hk, hklen⟩ := mem_support_iff_exists_getVert.mp hw
    rw [drop_getVert] at hk
    rw [drop_length] at hklen
    have : i₁ + k ≤ i₁ :=
      Nat.le_findGreatest (P := fun i => γ.getVert i ∈ B) (by omega : i₁ + k ≤ γ.length) (hk ▸ hwB)
    have hkzero : k = 0 := by omega
    simpa only [hkzero, Nat.add_zero] using hk.symm

/-- The entry point of a walk from outside a box lies on the box's sphere. -/
theorem l1Dist_eq_of_entry {N r : ℕ} {s x u : Vertex 1} (p : (latticeGraph 1).Walk x u)
    (hx : x ∉ patBox N r s) (hu : u ∈ patBox N r s)
    (hp : ∀ w ∈ p.support, w ∈ patBox N r s → w = u) :
    l1Dist u (N • s) = r * N := by
  have hne : x ≠ u := fun h => hx (h.symm ▸ hu)
  have hadj := p.adj_penultimate (not_nil_of_ne hne)
  have hw : p.penultimate ∈ p.support := p.getVert_mem_support _
  have hwout : p.penultimate ∉ patBox N r s := fun hin => hadj.ne (hp _ hw hin)
  change ¬l1Dist p.penultimate (N • s) ≤ r * N at hwout
  change l1Dist u (N • s) ≤ r * N at hu
  have htri := l1Dist_triangle p.penultimate u (N • s)
  rw [l1Dist_of_adj hadj] at htri
  omega

private theorem modB_shortestWalk_dist {x c : Vertex 1}
    (a : (latticeGraph 1).Walk x c) (ha : a.length = l1Dist x c)
    {w : Vertex 1} (hw : w ∈ a.support) :
    l1Dist w c ≤ l1Dist x c ∧ (w ≠ x → l1Dist w c < l1Dist x c) := by
  obtain ⟨i, hi, hilen⟩ := mem_support_iff_exists_getVert.mp hw
  have hbound := l1Dist_le_length (a.drop i)
  rw [drop_length, ha, hi] at hbound
  refine ⟨hbound.trans (Nat.sub_le ..), fun hne => ?_⟩
  have hi0 : i ≠ 0 := by
    intro hz
    exact hne (by simpa only [hz, getVert_zero] using hi.symm)
  omega

/-- Loop erasure of a walk through the centre joins two sphere vertices by a path whose
vertices other than its endpoints have all their neighbours in the box. -/
theorem exists_isPath_through_centre (N r : ℕ) (s : Vertex 1) {u v : Vertex 1}
    (hu : l1Dist u (N • s) = r * N) (hv : l1Dist v (N • s) = r * N) :
    ∃ π : (latticeGraph 1).Walk u v, π.IsPath ∧ π.length ≤ 2 * (r * N) ∧
      ∀ w ∈ π.support, w ∈ patBox N r s ∧
        (w ≠ u → w ≠ v → ∀ w' : Vertex 1, (latticeGraph 1).Adj w w' → w' ∈ patBox N r s) := by
  classical
  obtain ⟨a, _, ha⟩ := exists_isPath_length_eq_l1Dist u (N • s)
  obtain ⟨b, _, hb⟩ := exists_isPath_length_eq_l1Dist v (N • s)
  let p := a.append b.reverse
  refine ⟨p.bypass, p.bypass_isPath, p.length_bypass_le_length.trans ?_, ?_⟩
  · rw [show p.length = a.length + b.length by simp [p], ha, hb, hu, hv, two_mul]
  · intro w hw
    have hw' := (mem_support_append_iff a b.reverse).mp (p.support_bypass_subset_support hw)
    have hdist : l1Dist w (N • s) ≤ r * N ∧
        (w ≠ u → w ≠ v → l1Dist w (N • s) < r * N) := by
      rcases hw' with hwa | hwb
      · obtain ⟨hle, hlt⟩ := modB_shortestWalk_dist a ha hwa
        exact ⟨hu ▸ hle, fun hne _ => hu ▸ hlt hne⟩
      · rw [support_reverse, List.mem_reverse] at hwb
        obtain ⟨hle, hlt⟩ := modB_shortestWalk_dist b hb hwb
        exact ⟨hv ▸ hle, fun _ hne => hv ▸ hlt hne⟩
    refine ⟨hdist.1, fun hwu hwv w' hadj => ?_⟩
    change l1Dist w' (N • s) ≤ r * N
    have htri := l1Dist_triangle w' w (N • s)
    rw [l1Dist_of_adj hadj.symm] at htri
    have := hdist.2 hwu hwv
    omega

end FPPCurvature
