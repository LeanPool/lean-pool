/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
/-!
# Uniformly small paths in compact locally path connected spaces

Compactness turns a basis of path connected neighbourhoods into uniform
small-path control. Choosing the paths at the first failed scale gives a
single family whose images shrink uniformly as their endpoints approach.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology Metric

namespace TopologyByExample.Peano

variable {X : Type*} [MetricSpace X] [CompactSpace X] [LocallyPathConnectedSpace X]

/-- Nearby points in a compact locally path connected space admit uniformly small paths. -/
theorem exists_uniform_small_paths {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : X, dist x y < δ →
      ∃ p : Path x y, ∀ t, dist (p t) x < ε := by
  have hlocal (x : X) : ∃ U : Set X,
      IsOpen U ∧ x ∈ U ∧ IsPathConnected U ∧ U ⊆ ball x (ε / 2) := by
    obtain ⟨U, ⟨hUo, hxU, hUp⟩, hUsub⟩ :=
      (isOpen_isPathConnected_basis x).mem_iff.mp (ball_mem_nhds x (by positivity : 0 < ε / 2))
    exact ⟨U, hUo, hxU, hUp, hUsub⟩
  choose U hUo hxU hUp hUsub using hlocal
  obtain ⟨δ, hδ, hδcover⟩ := lebesgue_number_lemma_of_metric isCompact_univ hUo
    (show (univ : Set X) ⊆ ⋃ x, U x from fun x _ ↦ mem_iUnion.mpr ⟨x, hxU x⟩)
  refine ⟨δ, hδ, ?_⟩
  intro x y hxy
  obtain ⟨z, hz⟩ := hδcover x (mem_univ x)
  have hx : x ∈ U z := hz (mem_ball_self hδ)
  have hy : y ∈ U z := hz (by simpa only [mem_ball, dist_comm] using hxy)
  obtain ⟨p, hp⟩ := (hUp z).joinedIn x hx y hy
  refine ⟨p, fun t ↦ ?_⟩
  have ht := hUsub z (hp t)
  have hxx := hUsub z hx
  exact (dist_triangle (p t) z x).trans_lt (by
    have ht' : dist (p t) z < ε / 2 := ht
    have hx' : dist x z < ε / 2 := hxx
    rw [dist_comm z x]
    linarith)

/-- A decreasing positive scale subordinated to prescribed positive radii. -/
def smallScale (d : ℕ → ℝ) : ℕ → ℝ
  | 0 => min (d 0) 1
  | n + 1 => min (smallScale d n) (min (d (n + 1)) (1 / ((n : ℝ) + 2)))

/-- The subordinate scale is positive. -/
theorem smallScale_pos {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (n : ℕ) :
    0 < smallScale d n := by
  induction n with
  | zero => exact lt_min (hd 0) zero_lt_one
  | succ n ih => exact lt_min ih (lt_min (hd _) (by positivity))

/-- The subordinate scale decreases. -/
theorem antitone_smallScale (d : ℕ → ℝ) : Antitone (smallScale d) :=
  antitone_nat_of_succ_le fun _ ↦ min_le_left _ _

/-- Each scale is bounded by its prescribed radius. -/
theorem smallScale_le (d : ℕ → ℝ) (n : ℕ) : smallScale d n ≤ d n := by
  cases n with
  | zero => exact min_le_left _ _
  | succ n => exact (min_le_right _ _).trans (min_le_left _ _)

/-- The subordinate scale tends to zero quantitatively. -/
theorem smallScale_le_inv (d : ℕ → ℝ) (n : ℕ) :
    smallScale d n ≤ 1 / ((n : ℝ) + 1) := by
  cases n with
  | zero => simpa only [smallScale, Nat.cast_zero, zero_add, div_one] using (min_le_right (d 0) 1)
  | succ n =>
    simpa only [smallScale, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
      using (min_le_right (smallScale d n) (min (d (n + 1)) (1 / ((n : ℝ) + 2)))).trans
        (min_le_right _ _)

/-- A single choice of paths has uniformly small images when its endpoints are close. -/
theorem exists_uniform_small_path_family [PathConnectedSpace X] :
    ∃ p : ∀ x y : X, Path x y, ∀ ε > 0, ∃ δ > 0,
      ∀ x y : X, dist x y < δ → ∀ t, dist (p x y t) x < ε := by
  classical
  have hsmall (n : ℕ) := exists_uniform_small_paths (X := X)
    (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  choose d hd hpath using hsmall
  have hex (x y : X) : ∃ p : Path x y, ∀ n,
      dist x y < smallScale d (n + 1) → ∀ t, dist (p t) x < 1 / ((n : ℝ) + 1) := by
    by_cases he : x = y
    · subst y
      exact ⟨Path.refl x, fun n _ t ↦ by
        simp only [Path.refl_apply, dist_self]
        positivity⟩
    have hdist : 0 < dist x y := dist_pos.mpr he
    have hfail : ∃ k, smallScale d k ≤ dist x y := by
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hdist
      exact ⟨k, (smallScale_le_inv d k).trans hk.le⟩
    let k := Nat.find hfail
    have hk : smallScale d k ≤ dist x y := Nat.find_spec hfail
    have hlower {n : ℕ} (hn : dist x y < smallScale d (n + 1)) : n + 1 < k := by
      by_contra h
      exact (not_lt_of_ge ((antitone_smallScale d (not_lt.mp h)).trans hk)) hn
    by_cases hkzero : k = 0
    · obtain ⟨p⟩ := PathConnectedSpace.joined x y
      exact ⟨p, fun n hn ↦ (by have := hlower hn; omega)⟩
    have hprev : dist x y < d (k - 1) := by
      apply lt_of_lt_of_le _ (smallScale_le d (k - 1))
      exact lt_of_not_ge (Nat.find_min hfail (by omega : k - 1 < k))
    obtain ⟨p, hp⟩ := hpath (k - 1) x y hprev
    refine ⟨p, fun n hn t ↦ (hp t).trans_le ?_⟩
    apply one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n : ℝ) + 1)
    have hnk : n ≤ k - 1 := by have := hlower hn; omega
    exact_mod_cast Nat.add_le_add_right hnk 1
  choose p hp using hex
  refine ⟨p, ?_⟩
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact ⟨smallScale d (n + 1), smallScale_pos hd _, fun x y hxy t ↦ (hp x y n hxy t).trans hn⟩

end TopologyByExample.Peano
