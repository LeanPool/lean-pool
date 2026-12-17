/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Clusters.Geometry
public import Mathlib.Data.Finset.Powerset

/-! # Greedy clusters and their enlargements -/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Clusters.Frame

variable {α : Type*} (F : Frame α) {C : ℝ} {t : ℕ}

/-- Two applications of the geometric gluing estimate. -/
def outer (C : ℝ) := F.grow (F.grow C)

lemma le_outer (hC : 0 ≤ C) : C ≤ F.outer C :=
  (F.le_grow hC).trans (F.le_grow (F.grow_nonneg hC))

/-- At the chosen threshold each candidate meets itself strongly. -/
lemma strong_self {S : Finset (Pt α)} (hc : F.Cluster C S)
    (ht : 2 * width C ≤ t) (hS : t ≤ S.card) : Strong S S := by
  classical
  have hL := ht.trans hS
  have _ := width_pos C
  exact (F.thin_cluster hc).strong_self hL (by omega)

variable [Fintype α]

open scoped Classical in
/-- Clusters at radius `C` containing at least `t` points. -/
def candidates (C : ℝ) (t : ℕ) : Finset (Finset (Pt α)) :=
  F.pool.powerset.filter fun S => F.Cluster C S ∧ t ≤ S.card

lemma mem_candidates {S : Finset (Pt α)} :
    S ∈ F.candidates C t ↔ F.Cluster C S ∧ t ≤ S.card := by
  classical
  refine ⟨fun h => (mem_filter.mp h).2, fun h => ?_⟩
  exact mem_filter.mpr ⟨mem_powerset.mpr (fun z hz => F.mem_pool.mpr (h.1.1 z hz)), h⟩

variable [DecidableEq α]

open scoped Classical in
/-- Union of candidate clusters sharing a cross with the given set. -/
def enlarge (C : ℝ) (t : ℕ) (R : Finset (Pt α)) : Finset (Pt α) :=
  ((F.candidates C t).filter fun S => Strong S R).biUnion id

lemma mem_enlarge {R : Finset (Pt α)} {z : Pt α} :
    z ∈ F.enlarge C t R ↔ ∃ S ∈ F.candidates C t, Strong S R ∧ z ∈ S := by
  classical
  simp only [enlarge, mem_biUnion, mem_filter, id, and_assoc]

lemma subset_enlarge {R : Finset (Pt α)} (ht : 2 * width C ≤ t)
    (hR : R ∈ F.candidates C t) : R ⊆ F.enlarge C t R := by
  obtain ⟨hc, hm⟩ := F.mem_candidates.mp hR
  exact fun _ h => F.mem_enlarge.mpr ⟨R, hR, F.strong_self hc ht hm, h⟩

/-- Every large candidate meeting a seed strongly can be adjoined at once. -/
theorem enlarge_cluster {R : Finset (Pt α)} (hC : 0 ≤ C) (hs : F.Small (F.outer C))
    (ht : 2 * width C ≤ t) (hR : R ∈ F.candidates C t) :
    F.Cluster (F.outer C) (F.enlarge C t R) := by
  obtain ⟨hr, hm⟩ := F.mem_candidates.mp hR
  have h₁ := F.small_mono (F.le_grow (F.grow_nonneg hC)) hs
  have h₀ := F.small_mono (F.le_grow hC) h₁
  constructor
  · intro z hz
    obtain ⟨S, hS, -, hz⟩ := F.mem_enlarge.mp hz
    exact (F.mem_candidates.mp hS).1.1 z hz
  · intro x hx y hy
    obtain ⟨S, hS, hSR, hx⟩ := F.mem_enlarge.mp hx
    obtain ⟨T, hT, hTR, hy⟩ := F.mem_enlarge.mp hy
    have hcS := (F.mem_candidates.mp hS).1
    have hcT := (F.mem_candidates.mp hT).1
    obtain ⟨a, ha, -, b, hb, -, hne⟩ := strong_iff.mp (F.strong_self hr ht hm)
    exact F.common h₁ (F.grow_nonneg hC) (hcS.1 _ hx) (hcT.1 _ hy)
      (hr.1 _ ha) (hr.1 _ hb) hne
      (F.between h₀ hC hcS hr hSR hx ha) (F.between h₀ hC hcT hr hTR hy ha)
      (F.between h₀ hC hcS hr hSR hx hb) (F.between h₀ hC hcT hr hTR hy hb)

/-- A packing together with its domination property. -/
structure Seeds (C : ℝ) (t : ℕ) (G : Finset (Finset (Pt α))) : Prop where
  sub : G ⊆ F.candidates C t
  pair : (G : Set (Finset (Pt α))).PairwiseDisjoint cross
  dominates : ∀ S ∈ F.candidates C t, ∃ T ∈ G, Strong S T ∧ S.card ≤ T.card

omit [DecidableEq α] in
lemma exists_seeds (ht : 2 * width C ≤ t) : ∃ G, F.Seeds C t G := by
  classical
  have he : ∀ S ∈ F.candidates C t, Strong S S := by
    intro S hS
    obtain ⟨hc, hm⟩ := F.mem_candidates.mp hS
    exact F.strong_self hc ht hm
  obtain ⟨G, hG, hp, hd⟩ := greedy _ he
  exact ⟨G, hG, hp, hd⟩

end Chowla.Clusters.Frame
