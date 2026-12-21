/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AvoidingWalkConditioningLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAvoidingBridgeLawContinuity

/-! # Conditioned interpolated walk laws -/

@[expose] public section

noncomputable section

namespace PathLaws.DL

open RandomWalk MeasureTheory ProbabilityTheory

/-- The physical-time strict avoidance event is measurable, by compact-time
projection and `measurableSet_ordered_paths` (Corwin–Hammond §6). The unit-time
preimage identity is established downstream in `AvoidingWalkConditionedWeakLimit`;
using it here would create a circular import. -/
theorem measurableSet_physical_avoiding {n : ℕ} (T : ℝ)
    (wall : C(Set.Icc (0 : ℝ) T, ℝ)) :
    MeasurableSet {X : Fin n → C(Set.Icc (0 : ℝ) T, ℝ) |
      (∀ i u, wall u < X i u) ∧ ∀ u, StrictMono (fun i => X i u)} := by
  -- Project the closed set of failed wall inequalities along compact time.
  have hc : IsClosed {p : (Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) × Set.Icc (0 : ℝ) T |
      ∃ i, p.1 i p.2 ≤ wall p.2} := by
    simp only [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite fun i => isClosed_le (by fun_prop) (by fun_prop)
  have hp := isClosedMap_fst_of_compactSpace _ hc
  have he : {X : Fin n → C(Set.Icc (0 : ℝ) T, ℝ) | ∀ i u, wall u < X i u} =
      (Prod.fst '' {p : (Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) × Set.Icc (0 : ℝ) T |
        ∃ i, p.1 i p.2 ≤ wall p.2})ᶜ := by
    ext X
    constructor
    · intro h ⟨⟨Y, u⟩, ⟨i, hi⟩, heq⟩
      change Y = X at heq
      subst Y
      exact (h i u).not_ge hi
    · intro h i u
      by_contra hn
      exact h ⟨(X, u), ⟨i, le_of_not_gt hn⟩, rfl⟩
  -- Combine the wall event with measurable strict row order.
  exact (he ▸ hp.measurableSet.compl).inter measurableSet_ordered_paths

/-- Reversing the actual conditioned walk law gives the normalized restriction
of the reversed interpolated endpoint product, by
`avoidingWalkCarrier_eq_endpoint_inter_path_preimage` and `map_cond_preimage`
(Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem avoidingWalkInterpolantLaw_reversed_cond
    (T : ℝ) (hT : 0 < T) (n m : ℕ) (wall : ℝ → ℝ)
    (l r : Fin (n + 1) → ℤ) (p : Fin (m + 2) → ℤ)
    (hp : ∀ i t, (l i + (t.val : ℤ)) % 2 = p t % 2) :
    let μ := Measure.pi fun i : Fin (n + 1) => uniformOn
      (walkBridgeCarrier (m + 1) (r i - l i) : Set (Fin (m + 1) → Bool))
    let F := fun (e : Fin (n + 1) → Fin (m + 1) → Bool) (i : Fin (n + 1)) =>
      walkInterpolant T hT (m + 1) (by omega)
        (Real.sqrt (T / (m + 1)) * (l i.rev : ℝ)) (e i.rev)
    let A := {X : Fin (n + 1) → C(Set.Icc (0 : ℝ) T, ℝ) |
      (∀ i u, PathLaws.AvoidingWalk.barrierInterpolant T hT m wall u < X i u) ∧
        ∀ u, StrictMono (fun i => X i u)}
    Measure.map (fun X i => X i.rev)
      (PathLaws.AvoidingWalk.avoidingWalkInterpolantLaw T hT Set.univ
        (fun t => PathLaws.AvoidingWalk.barrierSite T m t.val wall) l r p) =
      cond (Measure.map F μ) A := by
  dsimp only
  let B : Set (Fin (n + 1) → Fin (m + 1) → Bool) :=
    {e | ∀ i, e i ∈ walkBridgeCarrier (m + 1) (r i - l i)}
  let E := PathLaws.AvoidingWalk.avoidingWalkCarrier Set.univ
    (fun t => PathLaws.AvoidingWalk.barrierSite T m t.val wall) l r p
  let F := fun (e : Fin (n + 1) → Fin (m + 1) → Bool) (i : Fin (n + 1)) =>
    walkInterpolant T hT (m + 1) (by omega)
      (Real.sqrt (T / (m + 1)) * (l i.rev : ℝ)) (e i.rev)
  let A := {X : Fin (n + 1) → C(Set.Icc (0 : ℝ) T, ℝ) |
    (∀ i u, PathLaws.AvoidingWalk.barrierInterpolant T hT m wall u < X i u) ∧
      ∀ u, StrictMono (fun i => X i u)}
  have hA : MeasurableSet A := measurableSet_physical_avoiding T _
  have hF : Measurable F := measurable_of_countable _
  have hE : E = B ∩ F ⁻¹' A :=
    avoidingWalkCarrier_eq_endpoint_inter_path_preimage T hT n m wall l r p hp
  -- Both conditional laws are restrictions of counting measure to the same set;
  -- this also identifies the two normalizing masses, even if either is zero.
  have hcond : cond (Measure.pi fun i : Fin (n + 1) => uniformOn
      (walkBridgeCarrier (m + 1) (r i - l i) : Set (Fin (m + 1) → Bool))) E =
      cond (Measure.pi fun i : Fin (n + 1) => uniformOn
      (walkBridgeCarrier (m + 1) (r i - l i) : Set (Fin (m + 1) → Bool))) (F ⁻¹' A) := by
    rw [← uniformOn_pi]
    have hB : (Set.univ.pi fun i : Fin (n + 1) => (walkBridgeCarrier (m + 1) (r i - l i) : Set (Fin
      (m + 1) → Bool))) = B := by
      ext e; simp [B, Set.mem_pi]
    rw [hB, uniformOn]
    change cond (cond Measure.count B) E = cond (cond Measure.count B) (F ⁻¹' A)
    rw [cond_cond_eq_cond_inter' (Set.toFinite B).measurableSet (Set.toFinite E).measurableSet
      (by exact ((Measure.count_apply_lt_top' (Set.toFinite B).measurableSet).mpr (Set.toFinite
        B)).ne),
      cond_cond_eq_cond_inter' (Set.toFinite B).measurableSet (hA.preimage hF)
      (by exact ((Measure.count_apply_lt_top' (Set.toFinite B).measurableSet).mpr (Set.toFinite
        B)).ne)]
    rw [hE, ← Set.inter_assoc, Set.inter_self]
  -- Push the conditioned word law through interpolation and row reversal.
  rw [PathLaws.AvoidingWalk.avoidingWalkInterpolantLaw,
    Measure.map_map (Measurable.of_eval fun i => measurable_pi_apply i.rev) (measurable_of_countable
      _)]
  change Measure.map F (cond _ E) = _
  rw [hcond, map_cond_preimage _ F hF A hA]

/-- Positive acceptance for the interpolated endpoint product yields an actual
avoiding word, by `avoidingWalkCarrier_eq_endpoint_inter_path_preimage`
(Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem avoidingWalkCarrier_nonempty_of_path_acceptance
    (T : ℝ) (hT : 0 < T) (n m : ℕ) (wall : ℝ → ℝ)
    (l r : Fin (n + 1) → ℤ) (p : Fin (m + 2) → ℤ)
    (hp : ∀ i t, (l i + (t.val : ℤ)) % 2 = p t % 2)
    (hpos : 0 < (Measure.map
      (fun (e : Fin (n + 1) → Fin (m + 1) → Bool) (i : Fin (n + 1)) =>
        walkInterpolant T hT (m + 1) (by omega)
          (Real.sqrt (T / (m + 1)) * (l i.rev : ℝ)) (e i.rev))
      (Measure.pi fun i : Fin (n + 1) => uniformOn
        (walkBridgeCarrier (m + 1) (r i - l i) : Set (Fin (m + 1) → Bool))))
      {X | (∀ i u, PathLaws.AvoidingWalk.barrierInterpolant T hT m wall u < X i u) ∧
        ∀ u, StrictMono (fun i => X i u)}) :
    (PathLaws.AvoidingWalk.avoidingWalkCarrier Set.univ
      (fun t => PathLaws.AvoidingWalk.barrierSite T m t.val wall) l r p).Nonempty := by
  -- A positive pushforward event has a word in the endpoint-filtered preimage.
  let B : Set (Fin (n + 1) → Fin (m + 1) → Bool) :=
    {e | ∀ i, e i ∈ walkBridgeCarrier (m + 1) (r i - l i)}
  let F := fun (e : Fin (n + 1) → Fin (m + 1) → Bool) (i : Fin (n + 1)) =>
    walkInterpolant T hT (m + 1) (by omega)
      (Real.sqrt (T / (m + 1)) * (l i.rev : ℝ)) (e i.rev)
  let A := {X : Fin (n + 1) → C(Set.Icc (0 : ℝ) T, ℝ) |
    (∀ i u, PathLaws.AvoidingWalk.barrierInterpolant T hT m wall u < X i u) ∧
      ∀ u, StrictMono (fun i => X i u)}
  change 0 < (Measure.map F (Measure.pi fun i : Fin (n + 1) => uniformOn
    (walkBridgeCarrier (m + 1) (r i - l i) : Set (Fin (m + 1) → Bool)))) A at hpos
  rw [Measure.map_apply (measurable_of_countable F) (measurableSet_physical_avoiding T _),
    ← uniformOn_pi] at hpos
  have hB : (Set.univ.pi fun i : Fin (n + 1) =>
      (walkBridgeCarrier (m + 1) (r i - l i) : Set (Fin (m + 1) → Bool))) = B := by
    ext e; simp [B, Set.mem_pi]
  rw [hB, uniformOn, cond_apply' (Set.toFinite (F ⁻¹' A)).measurableSet] at hpos
  have hne : B ∩ F ⁻¹' A ≠ ∅ := by
    intro hempty
    simp [hempty] at hpos
  -- The checked mesh-to-path equivalence turns this word into a carrier member.
  rw [avoidingWalkCarrier_eq_endpoint_inter_path_preimage T hT n m wall l r p hp]
  exact Set.nonempty_iff_ne_empty.mpr hne

end PathLaws.DL

end
