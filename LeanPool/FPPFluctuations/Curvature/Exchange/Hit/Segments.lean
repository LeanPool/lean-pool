/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkGeometry
import Mathlib.Data.Nat.Find

/-! First and last visiting darts of a row in the comparison option (pl:4810–4820). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

private def hitBoxDart (L : ℕ) (box : Set (Vertex 1)) (d : (latticeGraph 1).Dart) : Prop :=
  ∃ e ∈ edgesWithin L box,
    ¬ IsJoiningVertical L ⟨d.edge, d.edge_mem⟩ ∧ layerOf L ⟨d.edge, d.edge_mem⟩ = layerOf L e ∧
    ∃ z ∈ d.edge, z ∈ (e : Sym2 (Vertex 1)) ∧ z ∈ box

private theorem hit_visits_range_iff {L : ℕ} {box : Set (Vertex 1)} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (a n : ℕ) :
    VisitsBox L box ((p.drop a).take n) ↔
      ∃ (j : ℕ) (hj : j < p.darts.length), a ≤ j ∧ j < a + n ∧
        hitBoxDart L box (getElem p.darts j hj) := by
  change (∃ d ∈ ((p.drop a).take n).darts, hitBoxDart L box d) ↔ _
  rw [Walk.darts_take, Walk.darts_drop]
  constructor
  · rintro ⟨d, hd, hv⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    have hi' := hi
    simp only [List.length_take, List.length_drop] at hi'
    refine ⟨a + i, by omega, by omega, by omega, ?_⟩
    simpa only [List.getElem_take, List.getElem_drop, Nat.add_comm] using hv
  · rintro ⟨j, hj, haj, hjn, hv⟩
    have hi : j - a < ((p.darts.drop a).take n).length := by
      simp only [List.length_take, List.length_drop]
      omega
    refine ⟨getElem ((p.darts.drop a).take n) (j - a) hi, List.getElem_mem hi, ?_⟩
    simpa only [List.getElem_take, List.getElem_drop, Nat.add_sub_of_le haj, Nat.add_comm] using hv

private theorem hit_layer_le_of_dart_indices {L : ℕ} {i j : ℤ} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : IsLayeredWalk L i j p)
    {a b : ℕ} (ha : a < p.darts.length) (hb : b < p.darts.length) (hab : a ≤ b) :
    layerOf L ⟨(getElem p.darts a ha).edge, (getElem p.darts a ha).edge_mem⟩ ≤
      layerOf L ⟨(getElem p.darts b hb).edge, (getElem p.darts b hb).edge_mem⟩ := by
  rcases hab.eq_or_lt with rfl | h
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp (List.pairwise_map.mp hp.2) _ _ ha hb h

private theorem hit_boxDart_layers {L : ℕ} {box : Set (Vertex 1)} {i j : ℤ}
    (hs : edgesWithin L box ⊆ layerBand L i j) {d : (latticeGraph 1).Dart}
    (h : hitBoxDart L box d) :
    i ≤ layerOf L ⟨d.edge, d.edge_mem⟩ ∧ layerOf L ⟨d.edge, d.edge_mem⟩ < j := by
  obtain ⟨e, he, _, hLayer, _⟩ := h
  rw [hLayer]
  exact (hs he).2

/-- A visiting walk has a first-to-last segment in the row's layers, including the two incident
darts. Neither the preceding prefix nor the following suffix visits the row. -/
theorem hit_exists_visit_segment {L : ℕ} {box : Set (Vertex 1)} {i j i' : ℤ} {ℓ : ℕ}
    (hs : edgesWithin L box ⊆ layerBand L i' (i' + ℓ)) {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L i j p) (hv : VisitsBox L box p) :
    ∃ a b : ℕ, a < b ∧ b ≤ p.length ∧
      IsLayeredWalk L i' (i' + ℓ) ((p.drop a).take (b - a)) ∧
      VisitsBox L box ((p.drop a).take (b - a)) ∧
      VisitsBox L box ((p.drop a).take 1) ∧ VisitsBox L box ((p.drop (b - 1)).take 1) ∧
      ¬ VisitsBox L box (p.take a) ∧ ¬ VisitsBox L box (p.drop b) := by
  classical
  let P (n : ℕ) := ∃ hn : n < p.darts.length, hitBoxDart L box (getElem p.darts n hn)
  have he : ∃ n, P n := by
    obtain ⟨d, hd, hbox⟩ := hv
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hd
    exact ⟨n, hn, hbox⟩
  let a := Nat.find he
  let c := Nat.findGreatest P p.darts.length
  have ha : P a := Nat.find_spec he
  have hmin {n : ℕ} (hn : P n) : a ≤ n := Nat.find_min' he hn
  have hmax {n : ℕ} (hn : P n) : n ≤ c := by
    obtain ⟨hb, hv⟩ := hn
    exact Nat.le_findGreatest hb.le ⟨hb, hv⟩
  have hc : P c := by
    obtain ⟨a', ha', hp'⟩ := he
    exact Nat.findGreatest_spec (P := P) ha'.le ⟨ha', hp'⟩
  have hac := hmin hc
  obtain ⟨ha', hfirst⟩ := ha
  obtain ⟨hc', hlast⟩ := hc
  have hLen : c + 1 ≤ p.length := by
    rw [Walk.length_darts] at hc'
    omega
  have hseg := compact_layered_take_drop p hp a (c + 1 - a)
  refine ⟨a, c + 1, by omega, hLen, ⟨?_, hseg.2⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    rw [Walk.darts_take, Walk.darts_drop] at hd
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hd
    have hm' := hm
    simp only [List.length_take, List.length_drop] at hm'
    have hidx : a + m < p.darts.length := by omega
    have hle : a + m ≤ c := by omega
    simp only [List.getElem_take, List.getElem_drop]
    exact ⟨(hseg.1 _ (by rw [Walk.darts_take, Walk.darts_drop]; simpa only [List.getElem_take,
    List.getElem_drop] using List.getElem_mem hm)).1,
      (hit_boxDart_layers hs hfirst).1.trans (hit_layer_le_of_dart_indices hp ha' hidx (by omega)),
      (hit_layer_le_of_dart_indices hp hidx hc' hle).trans_lt (hit_boxDart_layers hs hlast).2⟩
  · exact (hit_visits_range_iff p a _).mpr ⟨a, ha', le_rfl, by omega, hfirst⟩
  · exact (hit_visits_range_iff p a 1).mpr ⟨a, ha', le_rfl, by omega, hfirst⟩
  · rw [Nat.add_sub_cancel]
    exact (hit_visits_range_iff p c 1).mpr ⟨c, hc', le_rfl, by omega, hlast⟩
  · intro hv₀
    obtain ⟨d, hd, hbox⟩ := hv₀
    rw [Walk.darts_take] at hd
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hd
    have hn' := hn
    simp only [List.length_take] at hn'
    have hidx : n < p.darts.length := by omega
    change hitBoxDart L box (getElem (p.darts.take a) n hn) at hbox
    have hle := hmin ⟨hidx, by simpa only [List.getElem_take] using hbox⟩
    omega
  · intro hv₁
    obtain ⟨d, hd, hbox⟩ := hv₁
    rw [Walk.darts_drop] at hd
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hd
    have hm' := hm
    rw [List.length_drop] at hm'
    have hidx : c + 1 + m < p.darts.length := by omega
    change hitBoxDart L box (getElem (p.darts.drop (c + 1)) m hm) at hbox
    have hle := hmax ⟨hidx, by simpa only [List.getElem_drop] using hbox⟩
    omega

/-- The prescribed-channel lower bound holds for every visiting segment, since a segment above
the cap already costs at least the claimed floor. -/
theorem hit_visit_cost_floor (μ : PtNorm 1) (t r α S H ε : ℝ) (L : ℕ) (i : ℤ)
    (ℓ : ℕ) (y : ℤ) {c : ℕ} (f : Fin c → ℝ → ℝ) (b : Fin c → ℝ)
    (box : Set (Vertex 1)) (ω : Config 1)
    (hpresc : ChannelPrescribes μ t r α S H ε L i ℓ y f b box ω)
    (hQ : 0 < scaleR μ r t) {A : ℝ} (hA : -A ≤ H)
    (hb : ∀ l, -A ≤ b l - ε) {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (hp : IsLayeredWalk L i (i + ℓ) p) (hv : VisitsBox L box p) :
    (-S - A) * scaleR μ r t ≤ reducedCost μ t (deriv (slopeCost μ) t) ω p := by
  apply (le_div_iff₀ hQ).mp
  by_cases h : reducedCost μ t (deriv (slopeCost μ) t) ω p / scaleR μ r t ≤ -S + H
  · obtain ⟨_, _, l, _, hcost⟩ := hpresc.2 u v p hp hv h
    linarith only [hb l, hcost]
  · linarith only [hA, le_of_lt (lt_of_not_ge h)]

/-- Applying the channel prescription to the full dart segment controls its cost and every
vertex, including the tail of the first visiting dart and the head of the last. -/
theorem hit_rowSegment_of_visit_segment (μ : PtNorm 1) (t r α S H ε : ℝ) (L : ℕ) (i : ℤ)
    (ℓ : ℕ) (y : ℤ) {c : ℕ} (f : Fin c → ℝ → ℝ) (b : Fin c → ℝ)
    (box : Set (Vertex 1)) (ω : Config 1)
    (hpresc : ChannelPrescribes μ t r α S H ε L i ℓ y f b box ω)
    (hQ : 0 < scaleR μ r t) {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    {a z : ℕ} (haz : a < z) (hz : z ≤ p.length)
    (hp : IsLayeredWalk L i (i + ℓ) ((p.drop a).take (z - a)))
    (hv : VisitsBox L box ((p.drop a).take (z - a)))
    (hf : VisitsBox L box ((p.drop a).take 1)) (hl : VisitsBox L box ((p.drop (z - 1)).take 1))
    (hpre : ¬ VisitsBox L box (p.take a)) (hpost : ¬ VisitsBox L box (p.drop z))
    (hc : segmentReduced μ t ω p a z ≤ (-S + H) * scaleR μ r t) :
    ∃ l, RowSegment μ t r α L i ℓ y S H ε (f l) (b l) box ω p a z := by
  have heq := compact_segmentReduced_eq μ t ω p haz.le
  let q := (p.drop a).take (z - a)
  have hc' : reducedCost μ t (deriv (slopeCost μ) t) ω q / scaleR μ r t ≤ -S + H :=
    (div_le_iff₀ hQ).mpr (heq ▸ hc)
  obtain ⟨hstart, hend, l, hclose, hfloor⟩ := hpresc.2 _ _ q hp hv hc'
  rw [Walk.drop_getVert, Nat.add_sub_of_le haz.le] at hend
  refine ⟨l, haz, hz, hp, hv, hf, hl, hpre, hpost, hc, hstart, hend, ?_, ?_⟩
  · intro m ham hmz
    have hm := hclose _ (q.getVert_mem_support (m - a))
    simpa only [q, Walk.take_getVert, Walk.drop_getVert,
      min_eq_right (Nat.sub_le_sub_right hmz a), Nat.add_sub_of_le ham] using hm
  · rw [heq]
    exact (le_div_iff₀ hQ).mp hfloor

/-- The box visits cannot be recorded in the opposite order from two disjoint row bands. -/
theorem hit_visit_segments_ordered {L : ℕ} {i j i₀ j₀ i₁ j₁ : ℤ}
    {B₀ B₁ : Set (Vertex 1)} (hs₀ : edgesWithin L B₀ ⊆ layerBand L i₀ j₀)
    (hs₁ : edgesWithin L B₁ ⊆ layerBand L i₁ j₁) (hs : j₀ ≤ i₁)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L i j p)
    {b a : ℕ} (hb : 0 < b) (h₀ : VisitsBox L B₀ ((p.drop (b - 1)).take 1))
    (h₁ : VisitsBox L B₁ ((p.drop a).take 1)) :
    b ≤ a := by
  obtain ⟨m, hm, hm₁, hm₂, hdm⟩ := (hit_visits_range_iff p (b - 1) 1).mp h₀
  obtain ⟨n, hn, hn₁, hn₂, hdn⟩ := (hit_visits_range_iff p a 1).mp h₁
  by_contra! h
  have hnle : n ≤ m := by omega
  have hle := hit_layer_le_of_dart_indices hp hn hm hnle
  have ha := (hit_boxDart_layers hs₁ hdn).1.trans hle
  exact ((hs.trans ha).not_gt) (hit_boxDart_layers hs₀ hdm).2

private theorem hit_visits_take_of_index {L : ℕ} {box : Set (Vertex 1)} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) {j n : ℕ} (hj : j < p.darts.length) (hjn : j < n)
    (h : hitBoxDart L box (getElem p.darts j hj)) : VisitsBox L box (p.take n) := by
  change ∃ d ∈ (p.take n).darts, hitBoxDart L box d
  rw [Walk.darts_take]
  have hj' : j < (p.darts.take n).length := by simp only [List.length_take]; omega
  exact ⟨getElem (p.darts.take n) j hj', List.getElem_mem hj', by simpa only [List.getElem_take]⟩

private theorem hit_visits_drop_of_index {L : ℕ} {box : Set (Vertex 1)} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) {j n : ℕ} (hj : j < p.darts.length) (hnj : n ≤ j)
    (h : hitBoxDart L box (getElem p.darts j hj)) : VisitsBox L box (p.drop n) := by
  change ∃ d ∈ (p.drop n).darts, hitBoxDart L box d
  rw [Walk.darts_drop]
  have hj' : j - n < (p.darts.drop n).length := by simp only [List.length_drop]; omega
  refine ⟨getElem (p.darts.drop n) (j - n) hj', List.getElem_mem hj', ?_⟩
  simpa only [List.getElem_drop, Nat.add_sub_of_le hnj, Nat.add_comm] using h

/-- The first visiting dart is determined by the walk and the box. -/
theorem hit_visit_start_unique {L : ℕ} {box : Set (Vertex 1)} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) {a a' : ℕ}
    (ha : VisitsBox L box ((p.drop a).take 1)) (hpre : ¬ VisitsBox L box (p.take a))
    (ha' : VisitsBox L box ((p.drop a').take 1)) (hpre' : ¬ VisitsBox L box (p.take a')) :
    a = a' := by
  obtain ⟨m, hm, hm₁, hm₂, hd⟩ := (hit_visits_range_iff p a 1).mp ha
  obtain ⟨n, hn, hn₁, hn₂, hd'⟩ := (hit_visits_range_iff p a' 1).mp ha'
  apply le_antisymm
  · by_contra! h
    exact hpre (hit_visits_take_of_index p hn (by omega) hd')
  · by_contra! h
    exact hpre' (hit_visits_take_of_index p hm (by omega) hd)

/-- The head index of the last visiting dart is determined by the walk and the box. -/
theorem hit_visit_end_unique {L : ℕ} {box : Set (Vertex 1)} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) {b b' : ℕ} (hb : 0 < b) (hb' : 0 < b')
    (hlast : VisitsBox L box ((p.drop (b - 1)).take 1)) (hpost : ¬ VisitsBox L box (p.drop b))
    (hlast' : VisitsBox L box ((p.drop (b' - 1)).take 1)) (hpost' : ¬ VisitsBox L box (p.drop b')) :
    b = b' := by
  obtain ⟨m, hm, hm₁, hm₂, hd⟩ := (hit_visits_range_iff p (b - 1) 1).mp hlast
  obtain ⟨n, hn, hn₁, hn₂, hd'⟩ := (hit_visits_range_iff p (b' - 1) 1).mp hlast'
  apply le_antisymm
  · by_contra! h
    exact hpost' (hit_visits_drop_of_index p hm (by omega) hd)
  · by_contra! h
    exact hpost (hit_visits_drop_of_index p hn (by omega) hd')

end FPPCurvature
