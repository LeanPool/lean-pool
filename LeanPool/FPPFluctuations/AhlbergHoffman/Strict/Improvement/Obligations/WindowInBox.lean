/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Network
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWalkTracking
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WindowInBoxAux

/-!
# The window of a copy lies in a box of fixed size

Source: Part V, Section 4.3 ("Choose a fixed macroscopic box containing the road portions in
question, the bounded comparison trips used below
and every lattice edge meeting them. Enlarge it by one lattice step at its boundary"). For a copy
whose nominal points over the levels `[lo, hi]`
(length at most `L`) are within `ρ` of `o` in `(A,B)` coordinates, almost surely every occurrence
with level in `[lo, hi]` has its microscopic walk point
within `C₁ n` of `n o` in both plane coordinates, for every `C₁` at least a threshold `C₁₀(L, ρ)`
that is uniform over the initial neighborhoods and `s`.
Proof: `copyWalk_tracking` puts the walk point within the oblique norm distance `r` of the nominal
point at its level,
the nominal point is within `ρ` of `o` in `(A,B)` coordinates, and the plane norms of `A`, `B` and
of `[v w]⁻¹` columns are bounded on the
neighborhoods of the face endpoints (`v`, `w` within `δ₀` of `a`, `b`). Used by `gaugeTail`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The occurrences of a window lie in a box of fixed size almost surely (Part V, Section 4.3).
Uniform over the initial direction neighborhoods
(Part V, Sections 3.2 and 4.3). -/
theorem windowInBox
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ ρ : ℝ, ∃ C₁₀ : ℝ, 0 < C₁₀ ∧ ∀ C₁ : ℝ, C₁₀ ≤ C₁ →
    ∀ g : RoadGeometry f, NearFaceEndpoints δ₀ g →
    ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → ∀ π : RoadPair P g n, ∀ {Λ : Type} (c : RoadCopy Λ) (o : Plane) (lo
    hi : ℝ),
      (∀ t ∈ Icc lo hi, ‖abCoord g (copyNominal g n c t - o)‖ ≤ ρ) →
      letI := worldMeasurableSpace π.U Λ
      ∀ᵐ x ∂(worldLaw P π.U Λ), ∀ u : ℝ,
        lo ≤ (copyWalk π c x).val.2 u → (copyWalk π c x).val.2 u ≤ hi →
        ∀ i : Fin 2, |walkPoint (copyWalk π c x) u i - ((n : ℝ) • o) i| ≤ C₁ * (n : ℝ) := by
  have hK : 0 < ‖f.a‖ + ‖f.b‖ + 2 * (1 : ℝ) := by
    have := norm_nonneg f.a
    have := norm_nonneg f.b
    linarith
  refine ⟨1, one_pos, fun ρ => ⟨(‖f.a‖ + ‖f.b‖ + 2 * (1 : ℝ)) * (2 * |ρ| + 1), ?_, ?_⟩⟩
  · have := abs_nonneg ρ
    positivity
  intro C₁ hC₁ g hg
  refine ⟨1, fun n _ π Λ c o lo hi hbox => ?_⟩
  dsimp only
  have hs1 : (g.s : ℝ) < 1 / 4 := by
    have h := (Rat.cast_lt (K := ℝ)).2 g.s_lt
    push_cast at h
    exact h
  filter_upwards [copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π c] with x hx u hlo hhi i
  have hy := hbox _ ⟨hlo, hhi⟩
  have he : ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π c x) u - (1 / (n : ℝ)) • toPlane c.shift
  -
      (copyWalk π c x).val.2 u • copyDirection g c)‖ ≤ 1 := (hx u).trans (by linarith)
  have hcoord := coord_add_le hg hy he i
  have hsum : (copyNominal g n c ((copyWalk π c x).val.2 u) - o) +
      ((1 / (n : ℝ)) • walkPoint (copyWalk π c x) u - (1 / (n : ℝ)) • toPlane c.shift -
        (copyWalk π c x).val.2 u • copyDirection g c) =
      (1 / (n : ℝ)) • walkPoint (copyWalk π c x) u - o := by
    simp only [copyNominal]
    abel
  rw [hsum] at hcoord
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hid : walkPoint (copyWalk π c x) u i - ((n : ℝ) • o) i =
      (n : ℝ) * (((1 / (n : ℝ)) • walkPoint (copyWalk π c x) u - o) i) := by
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
  rw [hid, abs_mul, abs_of_pos hn]
  have hmain : (‖f.a‖ + ‖f.b‖ + 2 * (1 : ℝ)) * (2 * ρ + 1) ≤ C₁ := by
    refine le_trans ?_ hC₁
    gcongr
    exact le_abs_self ρ
  calc (n : ℝ) * |((1 / (n : ℝ)) • walkPoint (copyWalk π c x) u - o) i|
      ≤ (n : ℝ) * ((‖f.a‖ + ‖f.b‖ + 2 * (1 : ℝ)) * (2 * ρ + 1)) := by gcongr
    _ ≤ C₁ * (n : ℝ) := by nlinarith

end AhlbergHoffman.Strict.Improvement
