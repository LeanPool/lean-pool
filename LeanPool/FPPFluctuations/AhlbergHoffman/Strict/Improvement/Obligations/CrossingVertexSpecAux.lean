/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Network
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CommonPointExistsAux
public import Mathlib.Order.Int.ConditionallyCompleteOrder

/-! # Nominal parameters and the canonical choice of crossing occurrences -/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.Improvement.CrossingVertexSpecAux

variable {μ : PlaneNorm} {f : FlatFace μ} {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

theorem parameter_nominal (c : RoadCopy Λ) (t : ℝ) :
    copyParameterAt g n c (copyNominal g n c t) = t := by
  unfold copyParameterAt copyNominal
  rw [add_sub_cancel_left]
  cases hb : c.isB <;>
    simp [copyDirection, hb, CommonPointExistsAux.coord_smul,
      CommonPointExistsAux.coord_A, CommonPointExistsAux.coord_B]

/-- Only finitely many integer occurrences have clocks in a bounded window. -/
theorem finite_window (p : ParametrizedWalk) (t R : ℝ) :
    {k : ℤ | |p.val.2 k - t| ≤ R}.Finite := by
  apply (p.property.2.2.2.2.1 (t - R) (t + R)).subset
  intro k hk
  have h := abs_le.mp (show |p.val.2 k - t| ≤ R from hk)
  have hm := p.property.2.1 (show (k : ℝ) ≤ ((k + 1 : ℤ) : ℝ) by norm_num)
  push_cast at hm
  exact ⟨by linarith only [h.2], by linarith only [h.1, hm]⟩

/-- The two infima in the definition select occurrences satisfying the defining conditions. -/
theorem canonical_spec {P : MeasureTheory.Measure Config} [MeasureTheory.IsProbabilityMeasure P]
    (π : RoadPair P g n) (cA cB : RoadCopy Λ) (o : Plane) (x : World π.U Λ)
    (hex : ∃ kA kB : ℤ,
      (copyWalk π cB x).val.1 kB = (copyWalk π cA x).val.1 kA ∧
      |(copyWalk π cA x).val.2 kA - copyParameterAt g n cA o| ≤ 6 * ((g.s : ℝ) / 1000) ∧
      |(copyWalk π cB x).val.2 kB - copyParameterAt g n cB o| ≤ 6 * ((g.s : ℝ) / 1000)) :
    ∃ kA kB : ℤ,
      crossingVertex π cA cB o x = some (kA, kB) ∧
      (copyWalk π cB x).val.1 kB = (copyWalk π cA x).val.1 kA ∧
      |(copyWalk π cA x).val.2 kA - copyParameterAt g n cA o| ≤ 6 * ((g.s : ℝ) / 1000) ∧
      |(copyWalk π cB x).val.2 kB - copyParameterAt g n cB o| ≤ 6 * ((g.s : ℝ) / 1000) := by
  classical
  let pA := copyWalk π cA x
  let pB := copyWalk π cB x
  let tA := copyParameterAt g n cA o
  let tB := copyParameterAt g n cB o
  let R := 6 * ((g.s : ℝ) / 1000)
  let okB : ℤ → ℤ → Prop := fun a b => pB.val.1 b = pA.val.1 a ∧ |pB.val.2 b - tB| ≤ R
  let okA : ℤ → Prop := fun a => |pA.val.2 a - tA| ≤ R ∧ ∃ b, okB a b
  have hA : ∃ a, okA a := by
    obtain ⟨a, b, he, ha, hb⟩ := hex
    exact ⟨a, ha, b, he, hb⟩
  have hbA : BddBelow {a | okA a} :=
    ((finite_window pA tA R).subset (t := {a | okA a}) (fun _ h => h.1)).bddBelow
  have ha : okA (sInf {a | okA a}) := Int.csInf_mem (show {a | okA a}.Nonempty from hA) hbA
  have hbB : BddBelow {b | okB (sInf {a | okA a}) b} :=
    ((finite_window pB tB R).subset (t := {b | okB (sInf {a | okA a}) b})
      (fun _ h => h.2)).bddBelow
  have hb : okB (sInf {a | okA a}) (sInf {b | okB (sInf {a | okA a}) b}) :=
    Int.csInf_mem (show {b | okB (sInf {a | okA a}) b}.Nonempty from ha.2) hbB
  refine ⟨sInf {a | okA a}, sInf {b | okB (sInf {a | okA a}) b}, ?_, hb.1, ha.1, hb.2⟩
  change (if ∃ a, okA a then some _ else none) = _
  rw [ite_eq_left hA]

end AhlbergHoffman.Strict.Improvement.CrossingVertexSpecAux
