/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.ChooseRows
public import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.GapVisits
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.Bands
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.FillRows
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.Segments
import Mathlib.Tactic.FinCases

/-! Select the ordered row intervals between the extremal marks of the option. -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

namespace HitOptionPosition

variable {L d m i : ℕ} {κ : OptionKind}

/-- Row indices use the prefix in rows 0 and 1 and the suffix in rows 2 and 3. -/
def ofRow (j : Fin 4) (n : ℕ) : HitOptionPosition :=
  if j < 2 then .pre n else .post n

/-- Markedness in the respective support. -/
def IsMarked (W : OptionWalk L d m i κ) (box : Fin 4 → Set (Vertex 1))
    (central : Vertex 1 → Prop) : HitOptionPosition → Prop
  | .pre n => hitMarkedIndex L box central W.pre n
  | .mid n => hitMarkedIndex L box central W.mid n
  | .post n => hitMarkedIndex L box central W.post n

/-- A marked position lies on its support. -/
theorem inSupport_of_marked (W : OptionWalk L d m i κ) (box : Fin 4 → Set (Vertex 1))
    (central : Vertex 1 → Prop) (p : HitOptionPosition) (h : p.IsMarked W box central) :
    p.InSupport W := by
  cases p <;> exact h.1

/-- Equivalence with chronological markedness on positions that belong to their supports. -/
theorem marked_iff_optionMark (W : OptionWalk L d m i κ) (box : Fin 4 → Set (Vertex 1))
    (central : Vertex 1 → Prop) (p : HitOptionPosition) (hs : p.InSupport W) :
    p.IsMarked W box central ↔ hitOptionMark W box central (p.index W) := by
  cases p with
  | pre n =>
    refine ⟨Or.inl, ?_⟩
    rintro (h | ⟨j, h, _⟩ | ⟨j, h, _⟩)
    · exact h
    · simp only [index, InSupport] at h hs; omega
    · simp only [index, InSupport] at h hs; omega
  | mid n =>
    refine ⟨fun h => Or.inr (Or.inl ⟨n, rfl, h⟩), ?_⟩
    rintro (h | ⟨j, h, hm⟩ | ⟨j, h, _⟩)
    · have h' := h.1
      simp only [index] at h'
      omega
    · have he : n = j := by simp only [index] at h; omega
      exact he ▸ hm
    · simp only [index, InSupport] at h hs; omega
  | post n =>
    refine ⟨fun h => Or.inr (Or.inr ⟨n, rfl, h⟩), ?_⟩
    rintro (h | ⟨j, h, hm⟩ | ⟨j, h, hm⟩)
    · have h' := h.1
      simp only [index] at h'
      omega
    · have h' := hm.1
      simp only [index] at h
      omega
    · have he : n = j := by simp only [index] at h; omega
      exact he ▸ hm

private theorem hit_visits_one_inside {u v : Vertex 1} {box : Set (Vertex 1)}
    (p : (latticeGraph 1).Walk u v) (a b n : ℕ)
    (h : VisitsBox L box ((p.drop n).take 1)) (hpre : ¬ VisitsBox L box (p.take a))
    (hpost : ¬ VisitsBox L box (p.drop b)) : a ≤ n ∧ n < b := by
  obtain ⟨dart, hd, he⟩ := h
  rw [Walk.darts_take, Walk.darts_drop] at hd
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
  have hj' := hj
  simp only [List.length_take, List.length_drop] at hj'
  have hj₀ : j = 0 := by omega
  subst j
  have hn : n < p.darts.length := by omega
  have hv := he
  simp only [List.getElem_take, List.getElem_drop, Nat.add_zero] at hv
  constructor
  · by_contra! hna
    have hm : n < (p.darts.take a).length := by simp only [List.length_take]; omega
    apply hpre
    refine ⟨getElem p.darts n hn, ?_, hv⟩
    rw [Walk.darts_take]
    simpa only [List.getElem_take] using List.getElem_mem hm
  · by_contra! hbn
    have hm : n - b < (p.darts.drop b).length := by simp only [List.length_drop]; omega
    apply hpost
    refine ⟨getElem p.darts n hn, ?_, hv⟩
    rw [Walk.darts_drop]
    simpa only [List.getElem_drop, Nat.add_sub_of_le hbn] using List.getElem_mem hm

/-- At each visited row, select its first-to-last dart interval on the appropriate support.
Fill an absent interval at the preceding marked endpoint, and account for every visiting dart
in its corresponding interval. -/
theorem select_row_intervals {L d m : ℕ} {κ : OptionKind} (o : Site) (r : ℝ) (s : ℕ)
    (hL : (L : ℝ) ≠ 0) (hs : 0 < s) (hr : r = 2 * s * L)
    (W : OptionWalk L d m o.1 κ) (box : Fin 4 → Set (Vertex 1)) (central : Vertex 1 → Prop)
    (hbox : ∀ j, edgesWithin L (box j) ⊆
      layerBand L (rowCut L r o j) (rowCut L r o j + rowLayers L r j))
    (p q : HitOptionPosition) (hp : p.IsMarked W box central) (hq : q.IsMarked W box central)
    (hminmax : ∀ n, hitOptionMark W box central n → p.index W ≤ n ∧ n ≤ q.index W) :
    ∃ (visited : Finset (Fin 4)) (a b : Fin 4 → HitOptionPosition) (l u : Fin 4 → ℕ),
      (∀ j ∈ visited, a j = ofRow j (l j) ∧ b j = ofRow j (u j) ∧ l j < u j ∧
        (if j < 2 then HitVisitInterval L (box j) (rowCut L r o j) (rowCut L r o j + rowLayers L r
        j)
          W.pre (l j) (u j) else HitVisitInterval L (box j) (rowCut L r o j)
          (rowCut L r o j + rowLayers L r j) W.post (l j) (u j))) ∧
      (∀ j ∉ visited, a j = b j) ∧
      (∀ j, (a j).IsMarked W box central ∧ (b j).IsMarked W box central) ∧
      (∀ j, p.index W ≤ (a j).index W ∧ (a j).index W ≤ (b j).index W ∧ (b j).index W ≤ q.index W) ∧
      (∀ j k : Fin 4, j.val + 1 = k.val → (b j).index W ≤ (a k).index W) ∧
      (∀ j n, VisitsAt W (box j) n → (a j).index W ≤ n ∧ n < (b j).index W) := by
  classical
  obtain ⟨_, hpost, hpre⟩ := hit_option_visits_by_band hL hs hr W box hbox
  obtain ⟨hstart, hend⟩ := hit_row_bands o s hL hr
  have cases4 (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> decide
  have hbands (j k : Fin 4) (hjk : j < k) : rowCut L r o j + rowLayers L r j ≤ rowCut L r o k := by
    rw [hend, hstart]
    rcases cases4 j with rfl | rfl | rfl | rfl <;>
      rcases cases4 k with rfl | rfl | rfl | rfl
    all_goals norm_num at hjk
    all_goals norm_num
    all_goals omega
  let V := Finset.univ.filter fun j => if j < 2 then VisitsBox L (box j) W.pre else VisitsBox L (box
  j) W.post
  have hV j : j ∈ V ↔ (if j < 2 then VisitsBox L (box j) W.pre else VisitsBox L (box j) W.post) :=
  by
    simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
  have hex (j : Fin 4) :
      ∃ l u : ℕ, j ∈ V → l < u ∧
        (if j < 2 then HitVisitInterval L (box j) (rowCut L r o j) (rowCut L r o j + rowLayers L r
        j)
          W.pre l u else HitVisitInterval L (box j) (rowCut L r o j)
          (rowCut L r o j + rowLayers L r j) W.post l u) := by
    by_cases hj : j ∈ V
    · have hv := (hV j).mp hj
      by_cases hj' : j < 2
      · rw [ite_eq_left hj'] at hv
        obtain ⟨l, u, hlu, h⟩ := hit_exists_visit_segment (hbox j) W.pre W.pre_layered hv
        exact ⟨l, u, fun _ => ⟨hlu, by rw [ite_eq_left hj']; exact Or.inr ⟨hlu, h⟩⟩⟩
      · rw [ite_eq_right hj'] at hv
        obtain ⟨l, u, hlu, h⟩ := hit_exists_visit_segment (hbox j) W.post W.post_layered hv
        exact ⟨l, u, fun _ => ⟨hlu, by rw [ite_eq_right hj']; exact Or.inr ⟨hlu, h⟩⟩⟩
    · exact ⟨0, 0, fun h => (hj h).elim⟩
  choose l u hrow using hex
  have hpreRow j (hj : j ∈ V) (hj' : j < 2) :
      u j ≤ W.pre.length ∧ VisitsBox L (box j) ((W.pre.drop (l j)).take 1) ∧
        VisitsBox L (box j) ((W.pre.drop (u j - 1)).take 1) ∧
        ¬ VisitsBox L (box j) (W.pre.take (l j)) ∧ ¬ VisitsBox L (box j) (W.pre.drop (u j)) := by
    have h := (hrow j hj).2
    rw [ite_eq_left hj'] at h
    rcases h with ⟨he, _⟩ | ⟨_, hu, _, _, hf, hl, hpre, hpost⟩
    · exact ((hrow j hj).1.ne he).elim
    · exact ⟨hu, hf, hl, hpre, hpost⟩
  have hpostRow j (hj : j ∈ V) (hj' : ¬ j < 2) :
      u j ≤ W.post.length ∧ VisitsBox L (box j) ((W.post.drop (l j)).take 1) ∧
        VisitsBox L (box j) ((W.post.drop (u j - 1)).take 1) ∧
        ¬ VisitsBox L (box j) (W.post.take (l j)) ∧ ¬ VisitsBox L (box j) (W.post.drop (u j)) := by
    have h := (hrow j hj).2
    rw [ite_eq_right hj'] at h
    rcases h with ⟨he, _⟩ | ⟨_, hu, _, _, hf, hl, hpre, hpost⟩
    · exact ((hrow j hj).1.ne he).elim
    · exact ⟨hu, hf, hl, hpre, hpost⟩
  have hends j (hj : j ∈ V) :
      (ofRow j (l j)).IsMarked W box central ∧ (ofRow j (u j)).IsMarked W box central ∧
        (ofRow j (l j)).index W ≤ (ofRow j (u j)).index W := by
    have hlu := (hrow j hj).1
    have he : u j - 1 + 1 = u j := by omega
    by_cases hj' : j < 2
    · obtain ⟨hu, hf, hl, _, _⟩ := hpreRow j hj hj'
      have h₀ := (marks_of_one_dart_visit W box central j (l j) (Or.inl hf)).1
      have h₁ := (marks_of_one_dart_visit W box central j (u j - 1) (Or.inl hl)).2
      rw [he] at h₁
      simpa only [ofRow, ite_eq_left hj', index] using And.intro
        ((marked_iff_optionMark W box central (.pre (l j)) (hlu.le.trans hu)).mpr h₀)
        (And.intro ((marked_iff_optionMark W box central (.pre (u j)) hu).mpr h₁) hlu.le)
    · obtain ⟨hu, hf, hl, _, _⟩ := hpostRow j hj hj'
      have h₀ := (marks_of_one_dart_visit W box central j _ (Or.inr ⟨l j, rfl, hf⟩)).1
      have h₁ := (marks_of_one_dart_visit W box central j _ (Or.inr ⟨u j - 1, rfl, hl⟩)).2
      have he' : (index W (.post (u j - 1))) + 1 = index W (.post (u j)) := by
        simp only [index]
        omega
      rw [he'] at h₁
      simpa only [ofRow, ite_eq_right hj', index] using And.intro
        ((marked_iff_optionMark W box central (.post (l j)) (hlu.le.trans hu)).mpr h₀)
        (And.intro ((marked_iff_optionMark W box central (.post (u j)) hu).mpr h₁)
          (Nat.add_le_add_left hlu.le (W.pre.length + 1 + (W.mid.length + 1))))
  have horder j (hj : j ∈ V) k (hk : k ∈ V) (hjk : j < k) :
      (ofRow j (u j)).index W ≤ (ofRow k (l k)).index W := by
    by_cases hk' : k < 2
    · have hj' := hjk.trans hk'
      obtain ⟨_, _, hl, _, _⟩ := hpreRow j hj hj'
      obtain ⟨_, hf, _, _, _⟩ := hpreRow k hk hk'
      have hh := hit_visit_segments_ordered (hbox j) (hbox k) (hbands j k hjk)
        W.pre W.pre_layered (Nat.zero_lt_of_lt (hrow j hj).1) hl hf
      simpa only [ofRow, ite_eq_left hj', ite_eq_left hk', index] using hh
    · by_cases hj' : j < 2
      · have hu := (hpreRow j hj hj').1
        simp only [ofRow, ite_eq_left hj', ite_eq_right hk', index]
        omega
      · obtain ⟨_, _, hl, _, _⟩ := hpostRow j hj hj'
        obtain ⟨_, hf, _, _, _⟩ := hpostRow k hk hk'
        have hh := hit_visit_segments_ordered (hbox j) (hbox k) (hbands j k hjk)
          W.post W.post_layered (Nat.zero_lt_of_lt (hrow j hj).1) hl hf
        simpa only [ofRow, ite_eq_right hj', ite_eq_right hk', index] using
          Nat.add_le_add_left hh (W.pre.length + 1 + (W.mid.length + 1))
  have inSpan (v : HitOptionPosition) (hv : v.IsMarked W box central) :
      p.index W ≤ v.index W ∧ v.index W ≤ q.index W :=
    hminmax _ ((marked_iff_optionMark W box central v (inSupport_of_marked W box central v hv)).mp
    hv)
  obtain ⟨a, b, heq, hempty, hmarked, hspan, hnext⟩ :=
    hit_fill_missing_rows (index W) (IsMarked W box central) V p q (fun j => ofRow j (l j))
      (fun j => ofRow j (u j)) hp (inSpan q hq).1 (fun j hj => (hends j hj).1)
      (fun j hj => (hends j hj).2.1) (fun j hj => (inSpan _ (hends j hj).1).1)
      (fun j hj => (inSpan _ (hends j hj).2.1).2) (fun j hj => (hends j hj).2.2) horder
  refine ⟨V, a, b, l, u, fun j hj => ⟨(heq j hj).1, (heq j hj).2, hrow j hj⟩,
    hempty, hmarked, hspan, hnext, ?_⟩
  intro j n hv
  rcases hv with hf | ⟨n, rfl, hf⟩
  · have hfull : VisitsBox L (box j) W.pre := by
      obtain ⟨dart, hdart, hmark⟩ := hf
      rw [Walk.darts_take, Walk.darts_drop] at hdart
      exact ⟨dart, (List.drop_sublist n W.pre.darts).subset ((List.take_sublist 1 _).subset hdart),
      hmark⟩
    have hj' : j < 2 := by
      by_contra! he
      exact hpre j he hfull
    have hj := (hV j).mpr (by rw [ite_eq_left hj']; exact hfull)
    have hh := hit_visits_one_inside W.pre (l j) (u j) n hf (hpreRow j hj hj').2.2.2.1
      (hpreRow j hj hj').2.2.2.2
    simpa only [(heq j hj).1, (heq j hj).2, ofRow, ite_eq_left hj', index] using hh
  · have hfull : VisitsBox L (box j) W.post := by
      obtain ⟨dart, hdart, hmark⟩ := hf
      rw [Walk.darts_take, Walk.darts_drop] at hdart
      exact ⟨dart, (List.drop_sublist n W.post.darts).subset ((List.take_sublist 1 _).subset hdart),
      hmark⟩
    have hj' : ¬ j < 2 := fun h => hpost j h hfull
    have hj := (hV j).mpr (by rw [ite_eq_right hj']; exact hfull)
    obtain ⟨hl, hu⟩ := hit_visits_one_inside W.post (l j) (u j) n hf (hpostRow j hj hj').2.2.2.1
      (hpostRow j hj hj').2.2.2.2
    simp only [(heq j hj).1, (heq j hj).2, ofRow, ite_eq_right hj', index]
    omega

end HitOptionPosition

end FPPCurvature
