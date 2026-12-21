/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CommonPointExistsAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Excess
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.FlatFace
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.RoadGeometry

/-!
# Planar separation of two tracked roads (Part V, Lemma 4.1)

Source: Part V, Section 4.1 (proof of Lemma 4.1, from "Write `δ = 2r`" to "It is within `δ` of `o`
in both
coordinates"). Deterministic. Two parametrized walks `p`, `p'` scaled by `1/n` track, within the
oblique norm radius
`r = s/1000`, the lines through `zA/n` with direction `A` and through `zB/n` with direction `B`, and
these two lines cross at
`o` (at nominal parameters `tA`, `tB`). Then the polygonal curves of `p` and `p'` have a common
point `z/n` within `2r = δ` of
`o` in both `(A,B)` coordinates. Proof: with `δ = 2r`, take the portions with nominal parameters in
`[tA - 4δ, tA + 4δ]` and
`[tB - 4δ, tB + 4δ]` (continuous proper clocks), which cross the rectangle `o + [-2δ, 2δ]²` in the
two transverse senses
and stay in its vertical, respectively horizontal, band (coordinate comparison `|[A B]⁻¹ x|_∞ ≤
(4/3) ‖x‖_*`); apply
`planarCrossing`; the common point has transverse coordinates within `(4/3) r ≤ δ` of `o`. No
condition on `n`.
Used by `crossingVertex_spec`.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.Improvement

/-- Two tracked polygonal roads with transverse nominal lines meet within `2r` of the crossing of
the lines (Part V, Section 4.1).
-/
theorem commonPoint_exists {μ : PlaneNorm} (f : FlatFace μ) (g : RoadGeometry f) (n : ℕ+)
    (p p' : ParametrizedWalk) (zA zB : ℤ × ℤ) (tA tB : ℝ) (o : Plane)
    (hoA : o = (1 / (n : ℝ)) • toPlane zA + tA • directionA g)
    (hoB : o = (1 / (n : ℝ)) • toPlane zB + tB • directionB g)
    (hp : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint p u - (1 / (n : ℝ)) • toPlane zA -
      p.val.2 u • directionA g)‖ ≤ (g.s : ℝ) / 1000)
    (hp' : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint p' u - (1 / (n : ℝ)) • toPlane zB -
      p'.val.2 u • directionB g)‖ ≤ (g.s : ℝ) / 1000) :
    ∃ u u' : ℝ, walkPoint p u = walkPoint p' u' ∧
      ∀ i : Fin 2, |abCoord g ((1 / (n : ℝ)) • walkPoint p u - o) i| ≤ 2 * ((g.s : ℝ) / 1000) := by
  let r : ℝ := (g.s : ℝ) / 1000
  have hr : 0 < r := div_pos (CommonPointExistsAux.s_pos' g) (by norm_num)
  let a : ℝ → ℝ × ℝ := fun u =>
    (abCoord g ((1 / (n : ℝ)) • walkPoint p u - o) 0,
     abCoord g ((1 / (n : ℝ)) • walkPoint p u - o) 1)
  let b : ℝ → ℝ × ℝ := fun u =>
    (abCoord g ((1 / (n : ℝ)) • walkPoint p' u - o) 0,
     abCoord g ((1 / (n : ℝ)) • walkPoint p' u - o) 1)
  have hcA : Continuous a := by
    apply Continuous.prodMk <;>
      exact (CommonPointExistsAux.coord_continuous g _).comp
        (((CommonPointExistsAux.continuous_walk p).const_smul (1 / (n : ℝ))).sub
          (continuous_const : Continuous (fun _ : ℝ => o)))
  have hcB : Continuous b := by
    apply Continuous.prodMk <;>
      exact (CommonPointExistsAux.coord_continuous g _).comp
        (((CommonPointExistsAux.continuous_walk p').const_smul (1 / (n : ℝ))).sub
          (continuous_const : Continuous (fun _ : ℝ => o)))
  have heA (u : ℝ) : |(a u).1 - (p.val.2 u - tA)| ≤ 4 / 3 * r ∧
      |(a u).2| ≤ 4 / 3 * r := by
    have he (i : Fin 2) := (CommonPointExistsAux.abCoord_le g
      ((1 / (n : ℝ)) • walkPoint p u - (1 / (n : ℝ)) • toPlane zA -
        p.val.2 u • directionA g) i).trans
      (mul_le_mul_of_nonneg_left (hp u) (by norm_num : (0 : ℝ) ≤ 4 / 3))
    have hs : (1 / (n : ℝ)) • walkPoint p u - (1 / (n : ℝ)) • toPlane zA -
        p.val.2 u • directionA g =
        ((1 / (n : ℝ)) • walkPoint p u - o) - (p.val.2 u - tA) • directionA g := by
      rw [hoA]
      module
    simp only [hs] at he
    constructor
    · simpa [a, r, CommonPointExistsAux.coord_sub, CommonPointExistsAux.coord_smul,
        CommonPointExistsAux.coord_A] using he 0
    · simpa [a, r, CommonPointExistsAux.coord_sub, CommonPointExistsAux.coord_smul,
        CommonPointExistsAux.coord_A] using he 1
  have heB (u : ℝ) : |(b u).1| ≤ 4 / 3 * r ∧
      |(b u).2 - (p'.val.2 u - tB)| ≤ 4 / 3 * r := by
    have he (i : Fin 2) := (CommonPointExistsAux.abCoord_le g
      ((1 / (n : ℝ)) • walkPoint p' u - (1 / (n : ℝ)) • toPlane zB -
        p'.val.2 u • directionB g) i).trans
      (mul_le_mul_of_nonneg_left (hp' u) (by norm_num : (0 : ℝ) ≤ 4 / 3))
    have hs : (1 / (n : ℝ)) • walkPoint p' u - (1 / (n : ℝ)) • toPlane zB -
        p'.val.2 u • directionB g =
        ((1 / (n : ℝ)) • walkPoint p' u - o) - (p'.val.2 u - tB) • directionB g := by
      rw [hoB]
      module
    simp only [hs] at he
    constructor
    · simpa [b, r, CommonPointExistsAux.coord_sub, CommonPointExistsAux.coord_smul,
        CommonPointExistsAux.coord_B] using he 0
    · simpa [b, r, CommonPointExistsAux.coord_sub, CommonPointExistsAux.coord_smul,
        CommonPointExistsAux.coord_B] using he 1
  obtain ⟨a₀, ha₀⟩ := Roads.clock_surjective p (tA - 4 * r)
  obtain ⟨a₁, ha₁⟩ := Roads.clock_surjective p (tA + 4 * r)
  obtain ⟨b₀, hb₀⟩ := Roads.clock_surjective p' (tB - 4 * r)
  obtain ⟨b₁, hb₁⟩ := Roads.clock_surjective p' (tB + 4 * r)
  have ha : a₀ ≤ a₁ := by
    by_contra h
    have hh := p.property.2.1 (le_of_not_ge h)
    rw [ha₀, ha₁] at hh
    linarith only [hh, hr]
  have hb : b₀ ≤ b₁ := by
    by_contra h
    have hh := p'.property.2.1 (le_of_not_ge h)
    rw [hb₀, hb₁] at hh
    linarith only [hh, hr]
  have hα₀ : (a a₀).1 ≤ -(2 * r) := by
    have hh := (abs_le.mp (heA a₀).1).2
    rw [ha₀] at hh
    linarith only [hh, hr]
  have hα₁ : 2 * r ≤ (a a₁).1 := by
    have hh := (abs_le.mp (heA a₁).1).1
    rw [ha₁] at hh
    linarith only [hh, hr]
  have hβ₀ : (b b₀).2 ≤ -(2 * r) := by
    have hh := (abs_le.mp (heB b₀).2).2
    rw [hb₀] at hh
    linarith only [hh, hr]
  have hβ₁ : 2 * r ≤ (b b₁).2 := by
    have hh := (abs_le.mp (heB b₁).2).1
    rw [hb₁] at hh
    linarith only [hh, hr]
  have hαy (u : ℝ) : (a u).2 ∈ Icc (-(2 * r)) (2 * r) := by
    have hh := abs_le.mp (heA u).2
    constructor <;> linarith only [hh.1, hh.2, hr]
  have hβx (u : ℝ) : (b u).1 ∈ Icc (-(2 * r)) (2 * r) := by
    have hh := abs_le.mp (heB u).1
    constructor <;> linarith only [hh.1, hh.2, hr]
  obtain ⟨u, _, v, _, huv⟩ := planarCrossing a b a₀ a₁ b₀ b₁
    (-(2 * r)) (2 * r) (-(2 * r)) (2 * r) ha hb hcA.continuousOn hcB.continuousOn
    hα₀ hα₁ (fun u _ => hαy u) hβ₀ hβ₁ (fun u _ => hβx u)
  have heq : abCoord g ((1 / (n : ℝ)) • walkPoint p u - o) =
      abCoord g ((1 / (n : ℝ)) • walkPoint p' v - o) := by
    ext i
    fin_cases i
    · exact congrArg Prod.fst huv
    · exact congrArg Prod.snd huv
  have hw := sub_left_injective ((CommonPointExistsAux.coord_injective g) heq)
  have hn : (1 / (n : ℝ)) ≠ 0 := one_div_ne_zero (by positivity)
  refine ⟨u, v, (smul_right_injective _ hn) hw, ?_⟩
  intro i
  fin_cases i
  · have hh := hβx v
    rw [← huv] at hh
    exact abs_le.mpr hh
  · exact abs_le.mpr (hαy u)

end AhlbergHoffman.Strict.Improvement
