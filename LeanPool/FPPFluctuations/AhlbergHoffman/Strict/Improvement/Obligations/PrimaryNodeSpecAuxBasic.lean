/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GridJourneyDecompositionAuxBasic

/-!
# Exact wall origins at a rational phase and the nominal crossing parameters

Source: Part V, Section 9.1, Part V, Lemma 4.1 (Part V, Section 4.1). The longitudinal road `G` is
the `A`-road through the
origin, so its nominal parameter at the point `j A` is `j`. At the phase `φ = a σ`, `σ = rowSpacing
g = 1 / q_s`, and for
`n` divisible by `q_s` times the denominator scale of the rational directions `A`, `B`, the rounded
wall origin
`latticeFloor (n (j A + φ B))` is exact, so the nominal line of the wall `W_j` passes through `j A`
(at the parameter
`-φ`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.PrimaryNodeSpecAux

variable {μ : PlaneNorm} {f : FlatFace μ} {g : RoadGeometry f} {n : ℕ+}

/-- The row spacing at the denominator `q_s`: `σ = 1 / q_s`. -/
theorem rowSpacing_eq {q_s : ℕ} (hq0 : q_s ≠ 0) (hg : (g.s : ℝ) = 8000 / (q_s : ℝ)) :
    rowSpacing g = 1 / (q_s : ℝ) := by
  have hq : (q_s : ℝ) ≠ 0 := by exact_mod_cast hq0
  unfold rowSpacing
  rw [hg]
  field_simp

/-- A scale `q` such that, for every `n` divisible by `q`, the wall origins at the phases `a / q_s`
are exact.
-/
theorem exists_scale (g : RoadGeometry f) {q_s : ℕ} (hq0 : q_s ≠ 0) (hg : (g.s : ℝ) = 8000 / (q_s :
  ℝ)) :
    ∃ q : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → ∀ (j : ℤ) (a : ℕ) (i : Fin 2), ∃ z : ℤ,
      ((n : ℝ) • ((j : ℝ) • directionA g + ((a : ℝ) * rowSpacing g) • directionB g)) i = z := by
  obtain ⟨q0, hq0'⟩ := GridJourneyDecompositionAux.exists_denominator g
  refine ⟨⟨q_s * (q0 : ℕ), Nat.mul_pos (Nat.pos_of_ne_zero hq0) q0.pos⟩, ?_⟩
  intro n hn j a i
  obtain ⟨c, hc⟩ := hn
  have hc' : (n : ℕ) = q_s * ((q0 : ℕ) * c) := by
    rw [show (n : ℕ) = _ from hc]
    exact Nat.mul_assoc _ _ _
  have hmI : GridJourneyDecompositionAux.IntegralScale g ((q0 : ℕ) * c) :=
    hq0' _ (Nat.dvd_mul_right _ _)
  have hnI : GridJourneyDecompositionAux.IntegralScale g (n : ℕ) :=
    hq0' _ ⟨q_s * c, by rw [hc']; ring⟩
  obtain ⟨z1, h1⟩ := (hnI j i).1
  obtain ⟨z2, h2⟩ := (hmI (a : ℤ) i).2
  refine ⟨z1 + z2, ?_⟩
  have hσ : rowSpacing g = 1 / (q_s : ℝ) := rowSpacing_eq hq0 hg
  have hq : (q_s : ℝ) ≠ 0 := by exact_mod_cast hq0
  have hnr : ((n : ℕ) : ℝ) = (q_s : ℝ) * (((q0 : ℕ) * c : ℕ) : ℝ) := by
    exact_mod_cast hc'
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  push_cast at h1 h2 ⊢
  rw [← h1, ← h2]
  rw [hσ]
  have hnr' : ((n : ℕ) : ℝ) = (q_s : ℝ) * ((q0 : ℕ) * (c : ℝ)) := by
    rw [hnr]; push_cast; ring
  rw [hnr']
  field_simp

/-- The rounded origin of a point with integer coordinates is the point itself. -/
theorem toPlane_latticeFloor (X : Plane) (h : ∀ i : Fin 2, ∃ z : ℤ, X i = z) :
    toPlane (latticeFloor X) = X :=
  GridJourneyDecompositionAux.toPlane_latticeFloor X h

/-- The nominal line of the wall `W_j` at the phase `φ` passes through `j A` at the parameter `-φ`,
when the origin
`n (j A + φ B)` is a lattice point. -/
theorem wall_nominal (φ : ℝ) (j : ℤ)
    (h : ∀ i : Fin 2, ∃ z : ℤ, ((n : ℝ) • ((j : ℝ) • directionA g + φ • directionB g)) i = z) :
    copyNominal g n (wall g n φ j) (-φ) = (j : ℝ) • directionA g := by
  have hn : (n : ℝ) ≠ 0 := by positivity
  have hshift : (wall g n φ j).shift =
      latticeFloor ((n : ℝ) • ((j : ℝ) • directionA g + φ • directionB g)) := by
    simp [wall, gridRoad]
  have hdir : copyDirection g (wall g n φ j) = directionB g := by
    simp [copyDirection, wall, gridRoad]
  unfold copyNominal
  rw [hshift, toPlane_latticeFloor _ h, smul_smul, one_div, inv_mul_cancel₀ hn, one_smul, hdir,
  neg_smul]
  abel

/-- The long road `G` has its nominal parameter `j` at the point `j A`. -/
theorem longRoad_nominal (j : ℝ) : copyNominal g n (longRoad g n) j = j • directionA g := by
  have hshift : (longRoad g n).shift = (0, 0) := by
    simp [longRoad, gridRoad, latticeFloor]
  have hdir : copyDirection g (longRoad g n) = directionA g := by
    simp [copyDirection, longRoad, gridRoad]
  unfold copyNominal
  rw [hshift, hdir]
  have : toPlane ((0 : ℤ), (0 : ℤ)) = 0 := by ext i; fin_cases i <;> simp [toPlane]
  rw [this, smul_zero, zero_add]

/-- The crossing parameter of `G` at `j A` is `j`. -/
theorem longRoad_param (j : ℤ) :
    copyParameterAt g n (longRoad g n) ((j : ℝ) • directionA g) = j := by
  rw [← longRoad_nominal (g := g) (n := n) (j : ℝ)]
  exact CrossingVertexSpecAux.parameter_nominal (g := g) (n := n) _ _

theorem longRoad_isB : (longRoad g n).isB = false := by simp [longRoad, gridRoad]

theorem wall_isB (φ : ℝ) (j : ℤ) : (wall g n φ j).isB = true := by simp [wall, gridRoad]

end AhlbergHoffman.Strict.Improvement.PrimaryNodeSpecAux
