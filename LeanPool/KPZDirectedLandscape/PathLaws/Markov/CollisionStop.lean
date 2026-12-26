/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Probability.Process.Stopping
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Capped collision stops

The stopping argument for `prop:KMG` uses the first collision on the observed
closed interval, capped at its right endpoint. Survival is the absence of any
collision, including at that endpoint.
-/

@[expose] public section

namespace PathLaws

open MeasureTheory Set

private theorem isClosed_collision {T : Type*} [TopologicalSpace T] {n : ℕ}
    (f : Fin n → T → ℝ) (hf : ∀ i, Continuous (f i)) :
    IsClosed {u | ∃ i j : Fin n, i ≠ j ∧ f i u = f j u} := by
  simp only [ofPred_exists]
  refine isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j => ?_
  by_cases hij : i = j
  · simp only [hij, ne_eq, not_true_eq_false, false_and, ofPred_false]
    exact isClosed_empty
  · simp only [hij, ne_eq, not_false_eq_true, true_and]
    exact isClosed_eq (hf i) (hf j)

private theorem measurableSet_collision_hit {n : ℕ} {a b : ℝ}
    (ℱ : Filtration (Icc a b)
      (inferInstance : MeasurableSpace (Fin n → C(Icc a b, ℝ))))
    (hev : ∀ (u v : Icc a b), v ≤ u →
      @Measurable _ _ (ℱ u) inferInstance
        (fun X : Fin n → C(Icc a b, ℝ) => fun i => X i v))
    (u : Icc a b) :
    MeasurableSet[ℱ u]
      {X : Fin n → C(Icc a b, ℝ) |
        ∃ v ≤ u, ∃ i j : Fin n, i ≠ j ∧ X i v = X j v} := by
  have : CompactSpace (Iic u) := isCompact_iff_compactSpace.mp isClosed_Iic.isCompact
  -- Restrict each particle to the compact interval already observed at u.
  have hrestrict : @Measurable _ _ (ℱ u) inferInstance
      (fun X : Fin n → C(Icc a b, ℝ) => fun i => (X i).restrict (Iic u)) := by
    let : MeasurableSpace (Fin n → C(Icc a b, ℝ)) := ℱ u
    refine measurable_pi_iff.mpr fun i => ContinuousMap.measurable_iff_eval.mpr fun v => ?_
    exact (measurable_pi_apply i).comp (hev u v.val v.property)
  -- Projection along compact time preserves the closed collision event.
  have hclosed : IsClosed
      {f : Fin n → C(Iic u, ℝ) | ∃ v, ∃ i j : Fin n, i ≠ j ∧ f i v = f j v} := by
    have hp : IsClosed
        {p : (Fin n → C(Iic u, ℝ)) × Iic u |
          ∃ i j : Fin n, i ≠ j ∧ p.1 i p.2 = p.1 j p.2} :=
      isClosed_collision
        (fun i (p : (Fin n → C(Iic u, ℝ)) × Iic u) => p.1 i p.2)
        (fun _ => by fun_prop)
    have hproj := isClosedMap_fst_of_compactSpace _ hp
    convert hproj using 1
    ext f
    exact ⟨fun ⟨v, hv⟩ => ⟨(f, v), hv, rfl⟩,
      fun ⟨⟨g, v⟩, hv, hgf⟩ => hgf ▸ ⟨v, hv⟩⟩
  have hm := hclosed.measurableSet.preimage hrestrict
  convert hm using 1
  ext X
  exact ⟨fun ⟨v, hv, hc⟩ => ⟨⟨v, hv⟩, hc⟩,
    fun ⟨v, hc⟩ => ⟨v.val, v.property, hc⟩⟩

/-- The first collision, capped at the endpoint, is a stopping time and attains
any collision on the observed interval, as used in `prop:KMG`. -/
theorem exists_capped_collision_stop {n : ℕ} {a b : ℝ} (h : a ≤ b)
    (ℱ : Filtration (Icc a b)
      (inferInstance : MeasurableSpace (Fin n → C(Icc a b, ℝ))))
    (hev : ∀ (u v : Icc a b), v ≤ u →
      @Measurable _ _ (ℱ u) inferInstance
        (fun X : Fin n → C(Icc a b, ℝ) => fun i => X i v)) :
    ∃ τ : (Fin n → C(Icc a b, ℝ)) → Icc a b,
      IsStoppingTime ℱ (fun X => (τ X : WithTop (Icc a b))) ∧
      (∀ (X : Fin n → C(Icc a b, ℝ)), (∃ u : Icc a b, ∃ i j : Fin n, i ≠ j ∧ X i u = X j u) →
        ∃ i j : Fin n, i ≠ j ∧ X i (τ X) = X j (τ X)) ∧
      (∀ (X : Fin n → C(Icc a b, ℝ)), (¬ ∃ u : Icc a b, ∃ i j : Fin n, i ≠ j ∧ X i u = X j u) →
        τ X = (⟨b, h, le_rfl⟩ : Icc a b)) := by
  classical
  let : Fact (a ≤ b) := ⟨h⟩
  let H (X : Fin n → C(Icc a b, ℝ)) :=
    {u : Icc a b | ∃ i j : Fin n, i ≠ j ∧ X i u = X j u}
  let τ (X : Fin n → C(Icc a b, ℝ)) : Icc a b := sInf (H X)
  -- The nonempty closed collision set is compact, so its infimum is a collision.
  have hmem (X : Fin n → C(Icc a b, ℝ)) (hX : (H X).Nonempty) : τ X ∈ H X :=
    (isClosed_collision (fun i u => X i u) (fun i => (X i).continuous)).isCompact.sInf_mem hX
  have hnone (X : Fin n → C(Icc a b, ℝ)) (hX : ¬ (H X).Nonempty) :
      τ X = (⟨b, h, le_rfl⟩ : Icc a b) := by
    change sInf (H X) = _
    rw [not_nonempty_iff_eq_empty.mp hX, sInf_empty]
    rfl
  -- Below the cap, a stopping sublevel is precisely the observed hit event.
  have hsub (u : Icc a b) (hu : u < (⟨b, h, le_rfl⟩ : Icc a b)) :
      {X | (τ X : WithTop (Icc a b)) ≤ u} =
        {X : Fin n → C(Icc a b, ℝ) |
          ∃ v ≤ u, ∃ i j : Fin n, i ≠ j ∧ X i v = X j v} := by
    ext X
    change (τ X : WithTop (Icc a b)) ≤ u ↔ _
    rw [WithTop.coe_le_coe]
    constructor
    · intro hle
      have hX : (H X).Nonempty := by
        by_contra hno
        rw [hnone X hno] at hle
        exact hu.not_ge hle
      exact ⟨τ X, hle, hmem X hX⟩
    · rintro ⟨v, hv, hc⟩
      exact (sInf_le (show v ∈ H X from hc)).trans hv
  refine ⟨τ, ?_, fun X hX => hmem X hX, fun X hX => hnone X hX⟩
  intro u
  by_cases hu : u = (⟨b, h, le_rfl⟩ : Icc a b)
  · subst u
    have hall : {X | (τ X : WithTop (Icc a b)) ≤ (⟨b, h, le_rfl⟩ : Icc a b)} = univ := by
      ext X
      exact iff_true_intro (WithTop.coe_le_coe.mpr (show τ X ≤ ⊤ from le_top))
    rw [hall]
    exact MeasurableSet.univ
  · have hlt : u < (⟨b, h, le_rfl⟩ : Icc a b) :=
      lt_of_le_of_ne (show u ≤ (⟨b, h, le_rfl⟩ : Icc a b) from u.property.2) hu
    rw [hsub u hlt]
    exact measurableSet_collision_hit ℱ hev u

/-- Starting in strict order, survival on the closed interval is equivalent to
preserving strict order throughout it; this is the continuity step in `prop:KMG`. -/
theorem no_collision_iff_strictMono {n : ℕ} {a b : ℝ} (h : a ≤ b)
    (X : Fin n → C(Icc a b, ℝ))
    (hstart : StrictMono (fun i => X i (⟨a, le_rfl, h⟩ : Icc a b))) :
    (¬ ∃ u : Icc a b, ∃ i j : Fin n, i ≠ j ∧ X i u = X j u) ↔
      ∀ u : Icc a b, StrictMono (fun i => X i u) := by
  have : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  constructor
  · intro hsurv u i j hij
    -- If two ordered particles reverse order, the intermediate value theorem gives a collision.
    by_contra hnot
    obtain ⟨v, hv⟩ := intermediate_value_univ₂ (X i).continuous (X j).continuous
      (hstart hij).le (le_of_not_gt hnot)
    exact hsurv ⟨v, i, j, ne_of_lt hij, hv⟩
  · rintro horder ⟨u, i, j, hij, heq⟩
    exact hij ((horder u).injective heq)

end PathLaws

end
