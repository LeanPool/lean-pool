/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowPinCore
public import LeanPool.FPPFluctuations.Lattice.PowCopy.Defs
import LeanPool.FPPFluctuations.Lattice.IntNomeetFrame

/-! Physical offers for the displaced pin and their invariance under recentering. -/

public section

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory Set
open scoped NNReal ENNReal

namespace FPPLattice

/-- Two singleton sources with the same displaced terminal pin. -/
@[expose] noncomputable def intPinCompetition (μ : PtNorm 1) (N : ℕ)
    (t p lam : ℝ) (i a : ℤ) : StripCompetition :=
  powCompetition N {i} {0} (fun k => p * k) (fun k => p * k)
    (fun y => -(N * slopeCost μ t) - p * ((y : ℝ) - t * N) + lam * |(y : ℝ) - a|)

/-- The pinned minimum lies in the prescribed physical cost window. -/
@[expose] def intPinSmallEvent (μ : PtNorm 1) (N : ℕ) (t p lam H : ℝ)
    (i a : ℤ) : Set (Config 1) :=
  {ω | powPinCost μ N t p lam i a ω ∈ Icc ((-H / 4 : ℝ) : EReal) ((H / 4 : ℝ) : EReal)}

theorem int_pin_famMin_eq (μ : PtNorm 1) (N : ℕ) (t p lam : ℝ) (i a : ℤ)
    (ω : Config 1) :
    famMin N ω {i} (fun k => p * k) (intPinCompetition μ N t p lam i a).F =
      powPinCost μ N t p lam i a ω := by
  simp only [famMin, Finset.mem_singleton, iInf_iInf_eq_left, powPinCost, termCost,
    intPinCompetition, powCompetition]
  refine iInf_congr fun y => ?_
  rw [add_comm _ (stripTime 0 _ _ _ _ : EReal), add_assoc, ← EReal.coe_add]
  congr 1
  ring_nf

theorem int_pin_smallEvent_measurable (μ : PtNorm 1) (N : ℕ) (t p lam H : ℝ) (i a : ℤ) :
    MeasurableSet (intPinSmallEvent μ N t p lam H i a) := by
  unfold intPinSmallEvent
  simp_rw [← int_pin_famMin_eq μ N t p lam i a]
  exact (measurable_int_nomeet_famMin _ _ _ _) measurableSet_Icc

/-- The first source attains its minimum at a terminal available to the second
source with a cost allowance of one. -/
@[expose] def IntPinCommonEndpoint (μ : PtNorm 1) (N : ℕ) (t p lam : ℝ) (i j a : ℤ)
    (ω : Config 1) : Prop :=
  ∃ y : ℤ,
    let f := fun y : ℤ => -(N * slopeCost μ t) - p * ((y : ℝ) - N * t) + lam * |(y : ℝ) - a|
    ((stripTime 0 N ω (vtx 0 i) (vtx N y) : EReal) + ↑(p * i + f y) =
      powPinCost μ N t p lam i a ω) ∧
    ((stripTime 0 N ω (vtx 0 j) (vtx N y) : EReal) + ↑(p * j + f y) ≤
      powPinCost μ N t p lam j a ω + 1)

private theorem int_pin_iInf_add_coe {ι : Sort*} (f : ι → EReal) (a : ℝ) :
    (⨅ i, f i + (a : EReal)) = (⨅ i, f i) + (a : EReal) := by
  refine le_antisymm ?_ (le_iInf fun i => add_le_add_left (iInf_le f i) _)
  apply (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot a))
    (Or.inl (EReal.coe_ne_top a))).mp
  refine le_iInf fun i => ?_
  exact (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot a))
    (Or.inl (EReal.coe_ne_top a))).mpr (iInf_le _ i)

theorem int_pin_commonEndpoint_iff (μ : PtNorm 1) (N : ℕ) (s t p lam : ℝ) (i j a : ℤ)
    (ω : Config 1) :
    IntPinCommonEndpoint μ N s p lam i j a ω ↔ IntPinCommonEndpoint μ N t p lam i j a ω := by
  let c : ℝ := -(N * slopeCost μ s) + N * slopeCost μ t + p * (N * s - N * t)
  have hc (b : EReal) (d e : ℝ) (h : d = e + c) :
      b + (d : EReal) = b + (e : EReal) + (c : EReal) := by
    rw [h, EReal.coe_add, add_assoc]
  have hmin (k : ℤ) : powPinCost μ N s p lam k a ω =
      powPinCost μ N t p lam k a ω + (c : EReal) := by
    unfold powPinCost termCost
    rw [← int_pin_iInf_add_coe]
    refine iInf_congr fun y => hc _ _ _ ?_
    dsimp [c]
    ring
  unfold IntPinCommonEndpoint
  refine exists_congr fun y => ?_
  dsimp only
  have hprice (k : ℤ) :
      (stripTime 0 N ω (vtx 0 k) (vtx N y) : EReal) +
        ↑(p * k + (-(N * slopeCost μ s) - p * ((y : ℝ) - N * s) + lam * |(y : ℝ) - a|)) =
      (stripTime 0 N ω (vtx 0 k) (vtx N y) : EReal) +
        ↑(p * k + (-(N * slopeCost μ t) - p * ((y : ℝ) - N * t) + lam * |(y : ℝ) - a|)) + (c :
        EReal) :=
    hc _ _ _ (by dsimp [c]; ring)
  rw [hmin i, hmin j, hprice i, hprice j]
  rw [add_right_comm _ (c : EReal) 1]
  have cancel {x y : EReal} :
      x + (c : EReal) ≤ y + (c : EReal) ↔ x ≤ y := by
    refine ⟨fun h => ?_, fun h => add_le_add_left h _⟩
    have hh := add_le_add_left h (-(c : EReal))
    simpa only [add_assoc, ← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero,
      add_zero] using hh
  simp only [le_antisymm_iff, cancel]

end FPPLattice
