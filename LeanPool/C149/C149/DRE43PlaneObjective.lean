/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.DRE43AmbientBonus
public import LeanPool.C149.C149.HelperPlaneRank

/-! # Ambient objective and its decomposition by helper planes -/

@[expose] public section

noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder BigOperators

namespace C149.DRE43PlaneObjective
open C003B.BlockGap
open C149.DRE43AmbientBonus
open C149.HelperPlaneRank
open C149.ProjectionPlaneInterface

variable {k I J : Type*} [Fintype k] [DecidableEq k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The exact ambient operator whose physical tau trace is the completed
source objective. It retains the actual F/W projections and full Gram bonus. -/
def objectiveDensity (c alpha beta lambda : ℝ)
    (F : Matrix k I ℂ) (W : Matrix k J ℂ) : Matrix k k ℂ :=
  (beta*(1-c^2-lambda)) • frameProjection F +
  (alpha*(1-c^2-lambda)) • frameProjection W +
  alpha • ambientBonusDensity c F W

/-- The contribution to the physical trace objective from the plane `E`. -/
def planeObjective (tau E : Matrix k k ℂ) (c alpha beta lambda : ℝ)
    (F : Matrix k I ℂ) (W : Matrix k J ℂ) : ℝ :=
  rTr (tau * E * objectiveDensity c alpha beta lambda F W)

theorem objective_eq_ambient_trace (tau : Matrix k k ℂ)
    (F : Matrix k I ℂ) (W : Matrix k J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (c alpha beta lambda : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) :
    C149.DRE43Completion.objective tau c alpha beta lambda F W =
      rTr (tau * objectiveDensity c alpha beta lambda F W) := by
  rw [C149.DRE43Completion.objective,
    C149.DRE43AmbientBonus.bonus_eq_ambient tau F W hF hW c hc hc1]
  simp only [C149.DRE43Completion.mass, objectiveDensity, frameProjection,
    Matrix.mul_add, Matrix.mul_smul, rTr_add, rTr_smul]

theorem trace_sum_of_complete_planes {L : Type*} [Fintype L]
    (tau B : Matrix k k ℂ) (E : L → Matrix k k ℂ)
    (hE : (∑ i, E i) = 1) :
    rTr (tau * B) = ∑ i, rTr (tau * E i * B) := by
  classical
  have hr (s : Finset L) :
      rTr (s.sum (fun i => tau * E i * B)) =
        s.sum (fun i => rTr (tau * E i * B)) := by
    induction s using Finset.induction_on with
    | empty => simp [rTr]
    | @insert a s ha ih => simp [ha, ih, rTr_add]
  calc
    _ = rTr (tau * ((∑ i, E i) * B)) := by rw [hE, Matrix.one_mul]
    _ = _ := by simpa only [Matrix.sum_mul, Matrix.mul_sum,
      Matrix.mul_assoc] using hr Finset.univ

theorem objective_eq_plane_sum {L : Type*} [Fintype L]
    (tau : Matrix k k ℂ) (E : L → Matrix k k ℂ)
    (hE : (∑ i, E i) = 1)
    (F : Matrix k I ℂ) (W : Matrix k J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (c alpha beta lambda : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) :
    C149.DRE43Completion.objective tau c alpha beta lambda F W =
      ∑ i, planeObjective tau (E i) c alpha beta lambda F W := by
  rw [objective_eq_ambient_trace tau F W hF hW c alpha beta lambda hc hc1]
  exact trace_sum_of_complete_planes tau _ E hE

theorem repeatedHelper_objective_eq_actual_plane_sum {N : ℕ}
    {P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ}
    (tau : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)
    (d : PairedNormalForm P)
    (F : Matrix (Fin N ⊕ Fin N) I ℂ)
    (W : Matrix (Fin N ⊕ Fin N) J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (c alpha beta lambda : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) :
    C149.DRE43Completion.objective tau c alpha beta lambda F W =
      ∑ i : Fin N, planeObjective tau (planeProjection d i)
        c alpha beta lambda F W := by
  exact objective_eq_plane_sum tau (planeProjection d)
    (planeProjection_sum d) F W hF hW c alpha beta lambda hc hc1

end C149.DRE43PlaneObjective
