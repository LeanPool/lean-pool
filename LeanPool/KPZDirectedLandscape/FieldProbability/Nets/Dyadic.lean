/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Bounded
import LeanPool.KPZDirectedLandscape.FieldProbability.Nets.Internal
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Composition of the parent maps of finite dyadic nets, as in the
deterministic chaining argument of Krätschmer–Urusov, Lemma 6.2. -/

public section

namespace KPZDirectedLandscape.FieldProbability

open Set
open scoped BigOperators NNReal

/-- Compose the first `n` parent maps to reach level zero from level `n`. -/
private def fieldProjection {S : Type*} (parent : ℕ → S → S) : ℕ → S → S
  | 0, x => x
  | n + 1, x => fieldProjection parent n (parent n x)

private theorem field_projection_mem {S : Type*} (v : ℕ → Finset S)
    (parent : ℕ → S → S) (hparent : ∀ n x, parent n x ∈ v n)
    (n : ℕ) (x : S) (hx : x ∈ v n) : fieldProjection parent n x ∈ v 0 := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih => exact ih (parent n x) (hparent n x)

private theorem field_projection_dist_le {S : Type*} [MetricSpace S]
    (parent : ℕ → S → S) (δ : ℝ)
    (hparent : ∀ n x, dist x (parent n x) ≤ δ * (1 / 2 : ℝ) ^ n)
    (n : ℕ) (x : S) :
    dist x (fieldProjection parent n x) ≤ 2 * δ - 2 * (δ * (1 / 2 : ℝ) ^ n) := by
  induction n generalizing x with
  | zero => simp [fieldProjection]
  | succ n ih =>
      rw [fieldProjection]
      calc
        _ ≤ dist x (parent n x) + dist (parent n x) (fieldProjection parent n (parent n x)) :=
          dist_triangle _ _ _
        _ ≤ δ * (1 / 2 : ℝ) ^ n + (2 * δ - 2 * (δ * (1 / 2 : ℝ) ^ n)) :=
          add_le_add (hparent n x) (ih (parent n x))
        _ = _ := by rw [pow_succ]; ring

private theorem field_projection_nndist_le {S : Type*}
    (v : ℕ → Finset S) (parent : ℕ → S → S) (hparent : ∀ n x, parent n x ∈ v n)
    (E : ℕ → Finset (S × S))
    (hE : ∀ n x, x ∈ v (n + 1) → (x, parent n x) ∈ E n)
    (g : S → ℝ) (n : ℕ) (x : S) (hx : x ∈ v n) :
    nndist (g x) (g (fieldProjection parent n x)) ≤
      ∑ i ∈ Finset.range n, (E i).sup (fun e => nndist (g e.1) (g e.2)) := by
  induction n generalizing x with
  | zero => simp [fieldProjection]
  | succ n ih =>
      rw [fieldProjection, Finset.sum_range_succ]
      have hstep : nndist (g x) (g (parent n x)) ≤
          (E n).sup (fun e => nndist (g e.1) (g e.2)) :=
        Finset.le_sup (f := fun e => nndist (g e.1) (g e.2)) (hE n x hx)
      exact (nnDist_triangle _ (g (parent n x)) _).trans
        (by rw [add_comm]; exact add_le_add (ih _ (hparent n x)) hstep)

/-- Internal dyadic nets with one parent edge per finer net point. -/
theorem exists_fieldDyadicProjections {K : Type*} [MetricSpace K] (s : Finset K)
    (C₀ Q δ : ℝ) (hδ : 0 < δ) (hδD : δ ≤ Metric.diam (univ : Set K))
    (hcover : ∀ r : ℝ≥0, 0 < r → (r : ℝ) ≤ Metric.diam (univ : Set K) →
      ∃ v : Finset K, (v.card : ℝ) ≤ C₀ * (r : ℝ) ^ (-Q) ∧
        ∀ x : K, ∃ y ∈ v, dist x y ≤ r) :
    ∃ (N : ℕ) (v : Finset s) (π : s → s) (E : ℕ → Finset (s × s)),
      (v.card : ℝ) ≤ C₀ * (δ / 2) ^ (-Q) ∧
      (∀ x, π x ∈ v ∧ dist x (π x) ≤ 2 * δ) ∧
      (∀ n < N,
        ((E n).card : ℝ) ≤ C₀ * (δ * (1 / 2 : ℝ) ^ (n + 2)) ^ (-Q) ∧
        ∀ e ∈ E n, dist e.1 e.2 ≤ δ * (1 / 2 : ℝ) ^ n) ∧
      ∀ (g : s → ℝ) (x : s),
        nndist (g x) (g (π x)) ≤
          ∑ n ∈ Finset.range N, (E n).sup (fun e => nndist (g e.1) (g e.2)) := by
  classical
  let radius (n : ℕ) := δ * (1 / 2 : ℝ) ^ n
  have hpos (n : ℕ) : 0 < radius n := mul_pos hδ (pow_pos (by norm_num) _)
  have hle (n : ℕ) : radius n ≤ Metric.diam (univ : Set K) :=
    (mul_le_of_le_one_right hδ.le (pow_le_one₀ (by norm_num) (by norm_num))).trans hδD
  choose v hv using fun n => exists_fieldInternalNet s C₀ Q (radius n) (hpos n) (hle n) hcover
  have hcover' (n : ℕ) (x : s) : ∃ y ∈ v n, dist x y ≤ radius n := (hv n).2 x
  choose parent hparent using hcover'
  let E (n : ℕ) := (v (n + 1)).image (fun x => (x, parent n x))
  have hE (n : ℕ) (x : s) (hx : x ∈ v (n + 1)) : (x, parent n x) ∈ E n :=
    Finset.mem_image_of_mem _ hx
  obtain ⟨N, hN⟩ := exists_fieldDyadicTerminal s δ hδ
  have hterminal (x : s) : x ∈ v N := by
    obtain ⟨y, hy, hxy⟩ := (hv N).2 x
    rwa [hN x y hxy]
  refine ⟨N, v 0, fieldProjection parent N, E, ?_, ?_, ?_, ?_⟩
  · simpa only [radius, pow_zero, mul_one] using (hv 0).1
  · intro x
    exact ⟨field_projection_mem v parent (fun n y => (hparent n y).1) N x (hterminal x),
      (field_projection_dist_le parent δ (fun n y => (hparent n y).2) N x).trans
        (sub_le_self _ (mul_nonneg (by norm_num) (hpos N).le))⟩
  · intro n _hn
    constructor
    · have hhalf : radius (n + 1) / 2 = δ * (1 / 2 : ℝ) ^ (n + 2) := by
        change δ * (1 / 2 : ℝ) ^ (n + 1) / 2 = _
        rw [show n + 2 = (n + 1) + 1 from rfl, pow_succ]
        ring
      rw [← hhalf]
      have hcard : (E n).card ≤ (v (n + 1)).card := Finset.card_image_le
      exact (Nat.cast_le.mpr hcard).trans (hv (n + 1)).1
    · intro e he
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
      exact (hparent n x).2
  · intro g x
    exact field_projection_nndist_le v parent (fun n y => (hparent n y).1) E hE g N x (hterminal x)

end KPZDirectedLandscape.FieldProbability
