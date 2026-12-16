/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.StripLongWordAuxWord

/-!
# The strip `S` and the long simple words inside it

Source: Part V, Section 9.1. Deterministic geometry of the strip. In column `j` (by translation, the
paper fixes
`j = 0`) let `R` be the set of lattice vertices whose scaled position has `1/8 ≤ ξ₁ - j ≤ 1/4` and
`|y - (j + 7/16) s| ≤ s/40`
(`y = uyCoord .. 1`); the bonds of the strip `S` are the bonds with both endpoints in `R`.
(A) `R` has at most `C (s n² + n)` vertices ("at most `C(sn² + n)` bonds by the unit-square area
bound in microscopic
coordinates, uniformly in the initial neighborhoods of the two directions").
(B) Every admissible crossing `γ` at the lower row `y = (j + 7/16) s` (`primaryRow j false`) that
starts at `ξ₁ ≤ j + 1/16`
and ends at `ξ₁ ≥ j + 15/16` (the endpoints are vertices of the two walls, within `2 r + O(1/n)` of
their nominal lines)
contains a simple path `γ'` with all vertices in `R`, at least `c n` edges, and all edges among the
edges of `γ`
("take its first hit of `ξ₁ = 7/32` and its last preceding hit of `ξ₁ = 5/32`; trim the two partial
traversals and erase
loops. For large `n` this gives a simple word in `S` of at least `cn` full edges by its abscissa
displacement"; the band
`s/50 < s/40` and the drawdown bound `s/20` keep the portion inside `R`).
The geometric constants `c, C` are uniform on the direction neighborhood `δ₀` and in `s` (before
`q_s`); the size threshold
`N` depends on the geometry. The probability bound (Lemma Part V, Lemma 2.1 summed over the vertices
of `R`) is
`measure_longPaths_fewHigh_le` and is not restated. The hypotheses on the end points
are discharged by the tracking of the walls, `prepare_tracking`, in `priceDifference_small`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The strip has `O(s n² + n)` vertices and every admissible lower crossing contains a long simple
word in it
(Part V, Section 9.1). Uniform over the initial direction neighborhoods (Part V, Section 9.1). -/
theorem stripLongWord
    (P : Measure Config)
    (F : Measure ℝ≥0)
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ g : RoadGeometry f,
      NearFaceEndpoints δ₀ g →
      ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → ∀ (φ : ℝ) (j : ℤ) (R : ℤ × ℤ → Prop),
        (∀ v, R v ↔
          (1 / 8 ≤ abCoord g ((1 / (n : ℝ)) • toPlane v) 0 - (j : ℝ) ∧
            abCoord g ((1 / (n : ℝ)) • toPlane v) 0 - (j : ℝ) ≤ 1 / 4 ∧
            |uyCoord g ((1 / (n : ℝ)) • toPlane v) 1 - ((j : ℝ) + 7 / 16) * (g.s : ℝ)| ≤ (g.s : ℝ) /
            40)) →
        (∃ V : Finset (ℤ × ℤ), (∀ v, v ∈ V ↔ R v) ∧
          (V.card : ℝ) ≤ C * ((g.s : ℝ) * (n : ℝ) ^ 2 + (n : ℝ))) ∧
        ∀ (x y : ℤ × ℤ) (γ : grid.Walk x y), IsAdmissibleCrossing g n φ j (primaryRow j false) γ →
          abCoord g ((1 / (n : ℝ)) • toPlane x) 0 ≤ (j : ℝ) + 1 / 16 →
          (j : ℝ) + 15 / 16 ≤ abCoord g ((1 / (n : ℝ)) • toPlane y) 0 →
          ∃ (a b : ℤ × ℤ) (γ' : grid.Walk a b), γ'.IsPath ∧ (∀ v ∈ γ'.support, R v) ∧
            c * (n : ℝ) ≤ (γ'.length : ℝ) ∧ ∀ e ∈ γ'.edges, e ∈ γ.edges := by
  -- This geometric argument does not need the probabilistic premises.
  have _ := hPF
  have _ := hp
  have _ := hMoment
  have _ := hAtom
  have _ := hμ
  classical
  let δ : ℝ := 1 / (4 * (‖f.h‖ + 1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδh : ‖f.h‖ * δ ≤ 1 / 4 := by
    dsimp only [δ]
    rw [mul_one_div, div_le_iff₀ (by positivity : 0 < 4 * (‖f.h‖ + 1))]
    linarith only [norm_nonneg f.h]
  let K : ℝ := 2 * (‖f.a‖ + ‖f.b‖ + 2 * δ + 1)
  have hK : 1 ≤ K := by dsimp only [K]; linarith only [norm_nonneg f.a, norm_nonneg f.b, hδ]
  have hcols : ‖f.a‖ + ‖f.b‖ + 2 * δ ≤ K / 2 := by dsimp only [K]; linarith
  refine ⟨δ, hδ, 1 / (50 * (‖f.h‖ + 1)), 3 * (4 * K + 2) ^ 2,
    by positivity, by positivity, ?_⟩
  intro g hg
  have hs := StripLongWordAux.s_bounds g
  obtain ⟨N, hN⟩ := exists_nat_ge (max (1 / (g.s : ℝ)) (128 * ‖StripLongWordAux.xi g‖))
  refine ⟨⟨N + 1, Nat.succ_pos _⟩, ?_⟩
  intro n hn φ j R hR
  have hNn : (N : ℝ) ≤ (n : ℝ) := by
    have hh : N + 1 ≤ (n : ℕ) := hn
    exact_mod_cast (Nat.le_trans (Nat.le_succ N) hh)
  have hsn : 1 ≤ (g.s : ℝ) * (n : ℝ) := by
    have hh := (le_max_left (1 / (g.s : ℝ)) (128 * ‖StripLongWordAux.xi g‖)).trans (hN.trans hNn)
    have hh' := (div_le_iff₀ hs.1).mp hh
    nlinarith only [hh']
  have hstep : 128 * ‖StripLongWordAux.xi g‖ ≤ (n : ℝ) :=
    (le_max_right (1 / (g.s : ℝ)) (128 * ‖StripLongWordAux.xi g‖)).trans (hN.trans hNn)
  refine ⟨StripLongWordAux.geometry_count g hg hK hcols n hsn j R hR, ?_⟩
  intro x y γ hγ hx hy
  exact StripLongWordAux.geometry_word g hg hδh n hstep φ j R hR x y γ hγ hx hy

end AhlbergHoffman.Strict.Improvement
