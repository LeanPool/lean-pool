/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs
public import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Order.Group.Lattice
import LeanPool.FPPFluctuations.Lattice.Curv
import LeanPool.FPPFluctuations.Lattice.Symm
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Symmetry
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation

/-!
# Passage-time laws for the pair estimate

Translation moves the starting vertex to the origin. A signed coordinate swap
gives a positive first coordinate for steep displacements and preserves the center of the tail.
-/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

/-- The probability of a centered tail depends only on the law of the passage time. -/
theorem scPair_measure_tail_eq {P : Measure (Config 1)} {a b c d : Vertex 1}
    (h : IdentDistrib (fun ω => passageTime ω a b) (fun ω => passageTime ω c d) P P)
    (K M : ℝ) :
    P {ω | K < |(passageTime ω a b : ℝ) - M|} =
      P {ω | K < |(passageTime ω c d : ℝ) - M|} := by
  have hm : MeasurableSet ((fun x : ℝ≥0 => |(x : ℝ) - M|) ⁻¹' Ioi K) :=
    (measurable_coe_nnreal_real.sub_const M).abs measurableSet_Ioi
  exact h.measure_mem_eq hm

/-- The law of passage times between endpoints with the same displacement. -/
theorem scPair_identDistrib_translate {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) (o a : Vertex 1) :
    IdentDistrib (fun ω => passageTime ω o (o + a)) (fun ω => passageTime ω 0 a) P P := by
  simpa only [zero_add, add_comm a o] using
    identDistrib_passageTime_add (IsIIDWeights.measurePreserving_translate hP o) 0 a

private def scPair_swapSign (k : ℤ) (i : Option (Fin 1)) : ℤ :=
  i.elim (if 0 ≤ k then 1 else -1) (fun _ => 1)

private theorem scPair_swapSign_cases (k : ℤ) (i : Option (Fin 1)) :
    scPair_swapSign k i = 1 ∨ scPair_swapSign k i = -1 := by
  cases i with
  | none =>
    by_cases hk : 0 ≤ k
    · exact Or.inl (ite_eq_left hk)
    · exact Or.inr (ite_eq_right hk)
  | some _ => exact Or.inl rfl

/-- Swap the coordinates and choose the first coordinate's sign to make it nonnegative. -/
theorem scPair_identDistrib_swap {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) (s : ℕ) (k : ℤ) :
    IdentDistrib (fun ω => passageTime ω 0 (vtx k.natAbs s))
      (fun ω => passageTime ω 0 (vtx s k)) P P := by
  let σ : Equiv.Perm (Option (Fin 1)) := Equiv.swap none (some 0)
  let Φ := signedPermIso (σ := σ) (scPair_swapSign_cases k)
  have hzero : Φ 0 = 0 := signedPerm_zero σ (scPair_swapSign k)
  have hv : Φ (vtx s k) = vtx k.natAbs s := by
    apply vertexCoord_injective
    funext i
    change vertexCoord (signedPerm σ (scPair_swapSign k) (vtx s k)) i = _
    rw [vertexCoord_signedPerm]
    dsimp only
    cases i with
    | none =>
      rw [show σ none = some 0 from Equiv.swap_apply_left _ _]
      change (if 0 ≤ k then 1 else -1) * k = (k.natAbs : ℤ)
      rw [Int.natCast_natAbs]
      by_cases hk : 0 ≤ k
      · rw [ite_eq_left hk, one_mul, abs_of_nonneg hk]
      · rw [ite_eq_right hk, neg_one_mul, abs_of_nonpos (le_of_not_ge hk)]
    | some i =>
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rw [show σ (some 0) = none from Equiv.swap_apply_right _ _]
      change 1 * (s : ℤ) = (s : ℤ)
      rw [one_mul]
  have hmp := IsIIDWeights.measurePreserving_transport hP Φ
  have hlaw : IdentDistrib (transport Φ) id P P :=
    ⟨hmp.measurable.aemeasurable, measurable_id.aemeasurable, hmp.map_eq.trans Measure.map_id.symm⟩
  have h := hlaw.comp (measurable_passageTime 0 (vtx s k))
  have hcomp : (fun ω => passageTime ω 0 (vtx s k)) ∘ transport Φ =
      fun ω => passageTime ω 0 (vtx k.natAbs s) := by
    funext ω
    rw [Function.comp_apply, passageTime_transport, hzero, hv]
  simpa only [hcomp, Function.comp_id] using h

/-- Real absolute value agrees with the nonnegative integer coordinate after the swap. -/
theorem scPair_cast_natAbs (k : ℤ) : (k.natAbs : ℝ) = |(k : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

private theorem scPair_point_vtx (a b : ℤ) : point (vtx a b) = pt2 a b := by
  apply ptCoord_injective
  funext i
  cases i <;> rfl

/-- The deterministic center agrees before and after the signed coordinate swap. -/
theorem scPair_center_swap (μ : PtNorm 1)
    (hswap : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 b a))
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b)))
    (s : ℕ) (k : ℤ) (hs : 1 ≤ s) (hk : 1 ≤ k.natAbs) :
    (s : ℝ) * slopeCost μ ((k : ℝ) / s) =
      (k.natAbs : ℝ) * slopeCost μ ((s : ℝ) / k.natAbs) := by
  have hcenter := norm_point_vtx_eq_mul_slopeCost μ k.natAbs hk (s : ℤ)
  rw [Int.cast_natCast] at hcenter
  rw [← norm_point_vtx_eq_mul_slopeCost μ s hs k, ← hcenter, scPair_point_vtx, scPair_point_vtx,
    Int.cast_natCast, Int.cast_natCast, hswap (s : ℝ), scPair_cast_natAbs]
  rcases le_total 0 (k : ℝ) with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]
    calc
      μ.val (pt2 (k : ℝ) s) = μ.val (pt2 s (k : ℝ)) := hswap _ _
      _ = μ.val (pt2 s (-(k : ℝ))) := hrefl _ _
      _ = μ.val (pt2 (-(k : ℝ)) s) := hswap _ _

end FPPLattice
