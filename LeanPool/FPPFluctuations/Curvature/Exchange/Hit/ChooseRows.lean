/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.Segments
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.Partition

/-! Removing visiting intervals from a marked range, including the case of absent rows. -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

/-- An empty interval for an unvisited row, or the interval containing all of its visiting darts. -/
def HitVisitInterval (L : ℕ) (box : Set (Vertex 1)) (i j : ℤ)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) (a b : ℕ) : Prop :=
  (a = b ∧ ¬ VisitsBox L box p) ∨
    (a < b ∧ b ≤ p.length ∧
      IsLayeredWalk L i j ((p.drop a).take (b - a)) ∧
      VisitsBox L box ((p.drop a).take (b - a)) ∧
      VisitsBox L box ((p.drop a).take 1) ∧ VisitsBox L box ((p.drop (b - 1)).take 1) ∧
      ¬ VisitsBox L box (p.take a) ∧ ¬ VisitsBox L box (p.drop b))

private theorem hit_visiting_dart_at {L : ℕ} {box : Set (Vertex 1)} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) {a : ℕ}
    (h : VisitsBox L box ((p.drop a).take 1)) :
    ∃ (ha : a < p.darts.length), ∃ e ∈ edgesWithin L box,
      ¬ IsJoiningVertical L ⟨(getElem p.darts a ha).edge, (getElem p.darts a ha).edge_mem⟩ ∧
      layerOf L ⟨(getElem p.darts a ha).edge, (getElem p.darts a ha).edge_mem⟩ = layerOf L e ∧
      ∃ z ∈ (getElem p.darts a ha).edge, z ∈ (e : Sym2 (Vertex 1)) ∧ z ∈ box := by
  obtain ⟨d, hd, he⟩ := h
  rw [Walk.darts_take, Walk.darts_drop] at hd
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hd
  have hn' := hn
  simp only [List.length_take, List.length_drop] at hn'
  have hn₀ : n = 0 := by omega
  subst n
  exact ⟨by omega, by simpa only [List.getElem_take, List.getElem_drop, Nat.add_zero] using he⟩

private theorem hit_visiting_dart_ge {L : ℕ} {box : Set (Vertex 1)} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) {a lo : ℕ}
    (ha : VisitsBox L box ((p.drop a).take 1)) (hno : ¬ VisitsBox L box (p.take lo)) : lo ≤ a := by
  by_contra! h
  obtain ⟨ha', hv⟩ := hit_visiting_dart_at p ha
  have hm : a < (p.darts.take lo).length := by simp only [List.length_take]; omega
  apply hno
  refine ⟨getElem p.darts a ha', ?_, hv⟩
  rw [Walk.darts_take]
  simpa only [List.getElem_take] using List.getElem_mem hm

private theorem hit_visiting_dart_lt {L : ℕ} {box : Set (Vertex 1)} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) {a hi : ℕ}
    (ha : VisitsBox L box ((p.drop a).take 1)) (hno : ¬ VisitsBox L box (p.drop hi)) : a < hi := by
  by_contra! h
  obtain ⟨ha', hv⟩ := hit_visiting_dart_at p ha
  have hm : a - hi < (p.darts.drop hi).length := by simp only [List.length_drop]; omega
  apply hno
  refine ⟨getElem p.darts a ha', ?_, hv⟩
  rw [Walk.darts_drop]
  simpa only [List.getElem_drop, Nat.add_sub_of_le h, Nat.add_comm] using List.getElem_mem hm

private theorem hit_interval_bounds {L : ℕ} {box : Set (Vertex 1)}
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) {lo hi a b : ℕ}
    (hpre : ¬ VisitsBox L box (p.take lo)) (hpost : ¬ VisitsBox L box (p.drop hi))
    (hpos : a < b) (hfirst : VisitsBox L box ((p.drop a).take 1))
    (hlast : VisitsBox L box ((p.drop (b - 1)).take 1)) :
    lo ≤ a ∧ b ≤ hi := by
  have hl := hit_visiting_dart_ge p hfirst hpre
  have hr := hit_visiting_dart_lt p hlast hpost
  exact ⟨hl, Nat.sub_add_cancel (Nat.zero_lt_of_lt hpos) ▸ Nat.succ_le_of_lt hr⟩

/-- Two ordered, disjoint row bands admit disjoint visit intervals within the marked
range. Missing rows contribute empty intervals and hence no row cost. -/
theorem hit_choose_two_visit_intervals {L : ℕ} {box₀ box₁ : Set (Vertex 1)}
    {i j i₀ i₁ : ℤ} {ℓ₀ ℓ₁ : ℕ}
    (hs₀ : edgesWithin L box₀ ⊆ layerBand L i₀ (i₀ + ℓ₀))
    (hs₁ : edgesWithin L box₁ ⊆ layerBand L i₁ (i₁ + ℓ₁))
    (horder : i₀ + ℓ₀ ≤ i₁) {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L i j p)
    {lo hi : ℕ} (hlo : lo ≤ hi)
    (hpre₀ : ¬ VisitsBox L box₀ (p.take lo)) (hpost₀ : ¬ VisitsBox L box₀ (p.drop hi))
    (hpre₁ : ¬ VisitsBox L box₁ (p.take lo)) (hpost₁ : ¬ VisitsBox L box₁ (p.drop hi)) :
    ∃ a b c d, lo ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d ≤ hi ∧
      HitVisitInterval L box₀ i₀ (i₀ + ℓ₀) p a b ∧ HitVisitInterval L box₁ i₁ (i₁ + ℓ₁) p c d := by
  classical
  by_cases hv₀ : VisitsBox L box₀ p
  · obtain ⟨a, b, hab, hb, hband, hv, hf, hl, hpre, hpost⟩ := hit_exists_visit_segment hs₀ p hp hv₀
    obtain ⟨ha₀, hb₀⟩ := hit_interval_bounds p
      hpre₀ hpost₀ hab hf hl
    have H₀ : HitVisitInterval L box₀ i₀ (i₀ + ℓ₀) p a b :=
      Or.inr ⟨hab, hb, hband, hv, hf, hl, hpre, hpost⟩
    by_cases hv₁ : VisitsBox L box₁ p
    · obtain ⟨c, d, hcd, hd, hb', hv', hf', hl', hpre', hpost'⟩ :=
        hit_exists_visit_segment hs₁ p hp hv₁
      obtain ⟨_, hd₁⟩ := hit_interval_bounds p hpre₁ hpost₁ hcd hf' hl'
      have hbc := hit_visit_segments_ordered hs₀ hs₁ horder p hp (Nat.zero_lt_of_lt hab) hl hf'
      exact ⟨a, b, c, d, ha₀, hab.le, hbc, hcd.le, hd₁, H₀,
        Or.inr ⟨hcd, hd, hb', hv', hf', hl', hpre', hpost'⟩⟩
    · exact ⟨a, b, b, b, ha₀, hab.le, le_rfl, le_rfl, hb₀, H₀, Or.inl ⟨rfl, hv₁⟩⟩
  · by_cases hv₁ : VisitsBox L box₁ p
    · obtain ⟨c, d, hcd, hd, hb', hv', hf', hl', hpre', hpost'⟩ :=
        hit_exists_visit_segment hs₁ p hp hv₁
      obtain ⟨hc₁, hd₁⟩ := hit_interval_bounds p hpre₁ hpost₁ hcd hf' hl'
      exact ⟨lo, lo, c, d, le_rfl, le_rfl, hc₁, hcd.le, hd₁, Or.inl ⟨rfl, hv₀⟩,
        Or.inr ⟨hcd, hd, hb', hv', hf', hl', hpre', hpost'⟩⟩
    · exact ⟨lo, lo, lo, lo, le_rfl, le_rfl, le_rfl, le_rfl, hlo, Or.inl ⟨rfl, hv₀⟩,
        Or.inl ⟨rfl, hv₁⟩⟩

/-- Every gap that avoids the chosen interval is box-free, including when that row is absent. -/
theorem HitVisitInterval.no_visit_on_gap {L : ℕ} {box : Set (Vertex 1)} {i j : ℤ}
    {u v : Vertex 1} {p : (latticeGraph 1).Walk u v} {a b c d : ℕ}
    (h : HitVisitInterval L box i j p a b) (hgap : d ≤ a ∨ b ≤ c) :
    ¬ VisitsBox L box ((p.drop c).take (d - c)) := by
  rcases h with ⟨_, hnone⟩ | ⟨_, _, _, _, _, _, hp, hq⟩
  · exact hit_no_visit_on_slice p c d hnone
  · exact hit_no_visit_on_complement p hp hq hgap

end FPPCurvature
