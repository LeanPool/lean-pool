/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.ArcLikeStages

/-!
# Embeddings from arbitrarily close maps with small fibers

Suppose a nonempty family of continuous maps from a compact metric space to a
complete metric space can be approximated, within that family, by maps with
arbitrarily small fibers. Choosing successive approximations with retained
positive separation radii gives a uniformly convergent sequence whose limit
is injective. The construction keeps every earlier separation estimate, so
injectivity is proved independently of mere uniform convergence.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology Filter

namespace TopologyByExample.SmallFiberEmbeddings

variable {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y]

/-- A map approximation with positive radii retained for every earlier stage. -/
structure Stage (F : Set C(X, Y)) (n : ℕ) where
  /-- The current continuous map. -/
  map : C(X, Y)
  /-- The map stays in the specified approximation family. -/
  mem : map ∈ F
  /-- Positive separation radii, with unused entries after the current stage. -/
  radius : ℕ → ℝ
  /-- Every radius is positive. -/
  radius_pos : ∀ i, 0 < radius i
  /-- Points separated at the current domain scale have a strict image separation. -/
  separates : ∀ x y, 1 / ((n : ℝ) + 1) ≤ dist x y →
    2 * radius n < dist (map x) (map y)

variable (F : Set C(X, Y))
variable (hF : ∀ f ∈ F, ∀ ε > 0, ∀ η > 0,
  ∃ g ∈ F, dist f g < ε ∧ ArcLike.HasSmallFibers g η)

include hF in
/-- The approximation hypothesis supplies an initial separating stage. -/
theorem exists_initial_stage (hne : F.Nonempty) : Nonempty (Stage F 0) := by
  obtain ⟨f, hf⟩ := hne
  obtain ⟨g, hg, _, hsmall⟩ := hF f hf 1 zero_lt_one 1 zero_lt_one
  obtain ⟨r, hr, _, hsep⟩ := ArcLike.HasSmallFibers.exists_separation_radius hsmall
  exact ⟨{ map := g
           mem := hg
           radius := fun _ ↦ r
           radius_pos := fun _ ↦ hr
           separates := by simpa using hsep }⟩

include hF in
/-- Each new map preserves all earlier error allowances and stores its own separation radius. -/
theorem exists_next_stage (n : ℕ) (P : Stage F n) :
    ∃ Q : Stage F (n + 1), (∀ i, i ≤ n → Q.radius i = P.radius i) ∧
      ∀ i, i ≤ n → dist P.map Q.map ≤ P.radius i / 2 / 2 ^ n := by
  classical
  let δ : Fin (n + 1) → ℝ := fun i ↦ P.radius i / 2 / 2 ^ n
  have hδ (i : Fin (n + 1)) : 0 < δ i := by
    have := P.radius_pos i
    dsimp [δ]
    positivity
  let ε := Finset.univ.inf' Finset.univ_nonempty δ
  have hε : 0 < ε := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδ i
  obtain ⟨g, hg, hdist, hsmall⟩ := hF P.map P.mem ε hε
    (1 / (((n + 1 : ℕ) : ℝ) + 1)) (by positivity)
  obtain ⟨r, hr, _, hsep⟩ := ArcLike.HasSmallFibers.exists_separation_radius hsmall
  let Q : Stage F (n + 1) :=
    { map := g
      mem := hg
      radius := Function.update P.radius (n + 1) r
      radius_pos := by
        intro i
        by_cases hi : i = n + 1
        · simp only [hi, Function.update_self]; exact hr
        · simpa only [Function.update_of_ne hi] using P.radius_pos i
      separates := by simpa only [Function.update_self] using hsep }
  refine ⟨Q, (fun i hi ↦ Function.update_of_ne (by omega) _ _), ?_⟩
  intro i hi
  exact hdist.le.trans (Finset.inf'_le _ (Finset.mem_univ (⟨i, by omega⟩ : Fin (n + 1))))

include hF in
/-- Arbitrarily close small-fiber approximations construct an actual closed embedding. -/
theorem exists_embedding [CompleteSpace Y] (hne : F.Nonempty) :
    ∃ e : C(X, Y), IsClosedEmbedding e := by
  classical
  choose next hradius hstep using exists_next_stage F hF
  let P : (n : ℕ) → Stage F n := Nat.rec (exists_initial_stage F hF hne).some next
  let r : ℕ → ℝ := fun i ↦ (P i).radius i
  let u : ℕ → C(X, Y) := fun n ↦ (P n).map
  have rpos (i : ℕ) : 0 < r i := (P i).radius_pos i
  have radius_eq (i n : ℕ) (hin : i ≤ n) : (P n).radius i = r i := by
    induction n with
    | zero =>
      have hi : i = 0 := by omega
      subst i
      rfl
    | succ n ih =>
      by_cases he : i = n + 1
      · subst i
        rfl
      · have hn : i ≤ n := by omega
        exact (hradius n (P n) i hn).trans (ih hn)
  have hbound (i n : ℕ) (hin : i ≤ n) : dist (u n) (u (n + 1)) ≤ r i / 2 / 2 ^ n := by
    have h := hstep n (P n) i hin
    rw [radius_eq i n hin] at h
    exact h
  have hcauchy : CauchySeq u :=
    cauchySeq_of_le_geometric_two (C := r 0) (fun n ↦ hbound 0 n (Nat.zero_le n))
  obtain ⟨e, he⟩ := cauchySeq_tendsto_of_complete hcauchy
  have herror (i : ℕ) : dist (u i) e ≤ r i := by
    let v : ℕ → C(X, Y) := fun n ↦ u (max i n)
    have hvs (n : ℕ) : dist (v n) (v (n + 1)) ≤ r i / 2 / 2 ^ n := by
      have hr := rpos i
      by_cases hin : i ≤ n
      · simpa only [v, max_eq_right hin, max_eq_right (show i ≤ n + 1 by omega)]
          using hbound i n hin
      · simp only [v, max_eq_left (show n ≤ i by omega),
          max_eq_left (show n + 1 ≤ i by omega), dist_self]
        positivity
    have heq : v =ᶠ[atTop] u := by
      filter_upwards [eventually_ge_atTop i] with n hn
      exact congrArg u (max_eq_right hn)
    have hv : Tendsto v atTop (𝓝 e) := he.congr' heq.symm
    have hb := dist_le_of_le_geometric_two_of_tendsto₀ (C := r i) hvs hv
    simpa only [v, max_eq_left (Nat.zero_le i)] using hb
  have hinj : Function.Injective e := by
    intro x y hxy
    by_contra hne
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
    have hsep := (P i).separates x y hi.le
    have hx := (ContinuousMap.dist_apply_le_dist x).trans (herror i)
    have hy := (ContinuousMap.dist_apply_le_dist y).trans (herror i)
    have htri := dist_triangle (u i x) (e x) (u i y)
    rw [hxy] at htri hx
    rw [dist_comm (e y)] at htri
    change 2 * r i < dist (u i x) (u i y) at hsep
    linarith
  exact ⟨e, e.continuous.isClosedEmbedding hinj⟩

end TopologyByExample.SmallFiberEmbeddings
