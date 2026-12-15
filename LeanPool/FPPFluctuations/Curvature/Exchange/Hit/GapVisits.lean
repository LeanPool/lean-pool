/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.GapFloors

/-! A gap is box-free when it contains none of the chronological visiting dart indices. -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

namespace HitOptionPosition

variable {L d m i : ℕ} {κ : OptionKind}

/-- Which row box a dart visits, using the index of its tail in the option. -/
def VisitsAt (W : OptionWalk L d m i κ) (box : Set (Vertex 1)) (n : ℕ) : Prop :=
  VisitsBox L box ((W.pre.drop n).take 1) ∨
    ∃ a : ℕ, n = (.post a : HitOptionPosition).index W ∧ VisitsBox L box ((W.post.drop a).take 1)

private theorem hit_visits_one_of_getElem {u v : Vertex 1} (box : Set (Vertex 1))
    (p : (latticeGraph 1).Walk u v) (a : ℕ) (h : a < p.darts.length)
    (H : ∃ e ∈ edgesWithin L box,
      ¬ IsJoiningVertical L ⟨(getElem p.darts a h).edge, (getElem p.darts a h).edge_mem⟩ ∧
      layerOf L ⟨(getElem p.darts a h).edge, (getElem p.darts a h).edge_mem⟩ = layerOf L e ∧
      ∃ z ∈ (getElem p.darts a h).edge, z ∈ (e : Sym2 (Vertex 1)) ∧ z ∈ box) :
    VisitsBox L box ((p.drop a).take 1) := by
  have hn : 0 < ((p.darts.drop a).take 1).length := by
    simp only [List.length_take, List.length_drop]
    omega
  refine ⟨getElem p.darts a h, ?_, H⟩
  rw [Walk.darts_take, Walk.darts_drop]
  simpa only [List.getElem_take, List.getElem_drop, Nat.add_zero] using List.getElem_mem hn

private theorem hit_visit_index_of_slice {u v : Vertex 1} {box : Set (Vertex 1)}
    (p : (latticeGraph 1).Walk u v) (a b : ℕ) (h : VisitsBox L box ((p.drop a).take (b - a))) :
    ∃ n, a ≤ n ∧ n < b ∧ n < p.length ∧ VisitsBox L box ((p.drop n).take 1) := by
  obtain ⟨dart, hd, he⟩ := h
  rw [Walk.darts_take, Walk.darts_drop] at hd
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
  have hj' := hj
  simp only [List.length_take, List.length_drop] at hj'
  have hn : a + j < p.darts.length := by omega
  refine ⟨a + j, by omega, by omega, by rwa [Walk.length_darts] at hn, ?_⟩
  apply hit_visits_one_of_getElem box p (a + j) hn
  simpa only [List.getElem_take, List.getElem_drop] using he

private theorem hit_visit_index_of_drop {u v : Vertex 1} {box : Set (Vertex 1)}
    (p : (latticeGraph 1).Walk u v) (a : ℕ) (h : VisitsBox L box (p.drop a)) :
    ∃ n, a ≤ n ∧ n < p.length ∧ VisitsBox L box ((p.drop n).take 1) := by
  obtain ⟨dart, hd, he⟩ := h
  rw [Walk.darts_drop] at hd
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
  have hj' := hj
  simp only [List.length_drop] at hj'
  have hn : a + j < p.darts.length := by omega
  refine ⟨a + j, by omega, by rwa [Walk.length_darts] at hn, ?_⟩
  apply hit_visits_one_of_getElem box p (a + j) hn
  simpa only [List.getElem_drop] using he

private theorem hit_visit_index_of_take {u v : Vertex 1} {box : Set (Vertex 1)}
    (p : (latticeGraph 1).Walk u v) (b : ℕ) (h : VisitsBox L box (p.take b)) :
    ∃ n, n < b ∧ n < p.length ∧ VisitsBox L box ((p.drop n).take 1) := by
  obtain ⟨dart, hd, he⟩ := h
  rw [Walk.darts_take] at hd
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
  have hj' := hj
  simp only [List.length_take] at hj'
  have hn : j < p.darts.length := by omega
  refine ⟨j, by omega, by rwa [Walk.length_darts] at hn, ?_⟩
  apply hit_visits_one_of_getElem box p j hn
  simpa only [List.getElem_take] using he

/-- If no visiting dart is indexed between these positions, both ordinary restrictions of the
gap are box-free, even when the gap spans the central modified layer. -/
theorem noVisitBetween_of_noVisitingDart (W : OptionWalk L d m i κ) (box : Fin 4 → Set (Vertex 1))
    (p q : HitOptionPosition) (hp : p.InSupport W) (hq : q.InSupport W) (horder : p.index W ≤
    q.index W)
    (hno : ∀ j n, p.index W ≤ n → n < q.index W → ¬ VisitsAt W (box j) n) :
    p.NoVisitBetween W box q := by
  have hpreDrop (a b : ℕ) (hb : W.pre.length < b)
      (hn : ∀ j n, a ≤ n → n < b → ¬ VisitsAt W (box j) n) (j : Fin 4) :
      ¬ VisitsBox L (box j) (W.pre.drop a) := by
    intro hv
    obtain ⟨n, ha, hn', h⟩ := hit_visit_index_of_drop W.pre a hv
    exact hn j n ha (hn'.trans hb) (Or.inl h)
  have hpostTake (a b : ℕ) (ha : a ≤ W.pre.length + 1 + (W.mid.length + 1))
      (hn : ∀ j n, a ≤ n → n < W.pre.length + 1 + (W.mid.length + 1) + b →
        ¬ VisitsAt W (box j) n) (j : Fin 4) :
      ¬ VisitsBox L (box j) (W.post.take b) := by
    intro hv
    obtain ⟨n, hb, _, h⟩ := hit_visit_index_of_take W.post b hv
    exact hn j ((.post n : HitOptionPosition).index W) (by simp only [index]; omega)
      (by simp only [index]; omega) (Or.inr ⟨n, rfl, h⟩)
  cases p <;> cases q
  all_goals simp only [index, InSupport, NoVisitBetween] at hp hq horder hno ⊢
  all_goals try omega
  · intro j hv
    obtain ⟨n, h₀, h₁, _, h⟩ := hit_visit_index_of_slice _ _ _ hv
    exact hno j n h₀ h₁ (Or.inl h)
  · exact hpreDrop _ _ (by omega) hno
  · rename_i a b
    intro j
    exact ⟨hpreDrop a _ (by omega) hno j, hpostTake a b (by omega) hno j⟩
  · rename_i a b
    exact hpostTake (W.pre.length + 1 + a) b (by omega) hno
  · intro j hv
    obtain ⟨n, h₀, h₁, _, h⟩ := hit_visit_index_of_slice _ _ _ hv
    exact hno j ((.post n : HitOptionPosition).index W) (by simp only [index]; omega)
      (by simp only [index]; omega) (Or.inr ⟨n, rfl, h⟩)

/-- Each visit has both incident positions marked, including the head of the final dart. -/
theorem marks_of_one_dart_visit (W : OptionWalk L d m i κ) (box : Fin 4 → Set (Vertex 1))
    (central : Vertex 1 → Prop) (j : Fin 4) (n : ℕ) (h : VisitsAt W (box j) n) :
    hitOptionMark W box central n ∧ hitOptionMark W box central (n + 1) := by
  have localMarks {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) (a : ℕ)
      (hv : VisitsBox L (box j) ((p.drop a).take 1)) :
      hitMarkedIndex L box central p a ∧ hitMarkedIndex L box central p (a + 1) := by
    obtain ⟨dart, hm, he⟩ := hv
    rw [Walk.darts_take, Walk.darts_drop] at hm
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hm
    have hb' := hb
    simp only [List.length_take, List.length_drop] at hb'
    have hb₀ : b = 0 := by omega
    subst b
    have ha : a < p.darts.length := by omega
    have ha' : a < p.length := by rwa [Walk.length_darts] at ha
    have hmark : hitMarkedDart L box (getElem p.darts a ha) :=
      ⟨j, by simpa only [List.getElem_take, List.getElem_drop, Nat.add_zero] using he⟩
    exact ⟨⟨ha'.le, Or.inr ⟨a, ha, Or.inl rfl, hmark⟩⟩,
      ⟨ha', Or.inr ⟨a, ha, Or.inr rfl, hmark⟩⟩⟩
  rcases h with h | ⟨a, rfl, h⟩
  · obtain ⟨h₀, h₁⟩ := localMarks W.pre n h
    exact ⟨Or.inl h₀, Or.inl h₁⟩
  · obtain ⟨h₀, h₁⟩ := localMarks W.post a h
    exact ⟨Or.inr (Or.inr ⟨a, rfl, h₀⟩), Or.inr (Or.inr ⟨a + 1, by simp only [index]; omega, h₁⟩)⟩

end HitOptionPosition

end FPPCurvature
