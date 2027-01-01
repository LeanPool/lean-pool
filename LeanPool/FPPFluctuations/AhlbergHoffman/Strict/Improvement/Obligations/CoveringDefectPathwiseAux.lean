/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.AhlbergHoffman.Infra.RayGlue
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Radial
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Defect
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Cuts
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.IntegerPrimitive
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Interpolation

/-!
# Deterministic lemmas for `coveringDefect_pathwise`

Source: Part V, Section 3.2 with Part V, Lemma 3.1 and (3.3). On a configuration where the potential
is
finite at every vertex, the defect of a walk portion `[a, b]` is the increment `Ψ(b) - Ψ(a)` of a
nondecreasing
function `Ψ` of the occurrence coordinate. The increment of `Ψ` over one occurrence edge is the edge
defect
`w - λ_n (h(y) - h(x)) - P(y) + P(x)`, which is nonnegative because the passage time of an edge is
at most its weight
and the potential is dominated by the passage time. Monotonicity of `Ψ` gives nonnegativity of every
forward
subinterval defect and its domination by the defect of any containing interval, and the telescoping
sum over the
covering cuts gives the bound by the covering period defects.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.CoveringDefectPathwiseAux

/-- The passage time between neighbours is at most the weight of the joining edge. -/
theorem passageTime_le_edgeWeight (ω : Config) {x y : ℤ × ℤ} (hxy : grid.Adj x y) :
    (passageTime ω x y : ℝ) ≤ (ω ⟨s(x, y), hxy⟩ : ℝ) := by
  have h1 := Glue.passageTime_le ω (SimpleGraph.Walk.cons hxy SimpleGraph.Walk.nil)
  rw [Glue.walkCost_cons] at h1
  have h2 : walkCost ω (SimpleGraph.Walk.nil : grid.Walk y y) = 0 := by simp [walkCost]
  rw [h2, add_zero] at h1
  exact_mod_cast h1

/-- Along an edge `x ~ y`, the increment of the (finite) potential is at most the tilted excess of
the edge.
-/
theorem potential_sub_le (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) {x y : ℤ × ℤ} (hxy : grid.Adj x
  y)
    (hx : potential h n ω x ≠ ⊤) :
    (potential h n ω y).toReal - (potential h n ω x).toReal ≤
      (ω ⟨s(x, y), hxy⟩ : ℝ) - tilt n * (h (toPlane y) - h (toPlane x)) := by
  have hT := passageTime_le_edgeWeight ω hxy
  have hterm : ∀ z : ℤ × ℤ, tilt n * (h (toPlane z) - h (toPlane x)) - (passageTime ω x z : ℝ) ≤
      (potential h n ω x).toReal := by
    intro z
    have hz : ENNReal.ofReal (tilt n * h (toPlane z - toPlane x) - (passageTime ω x z : ℝ)) ≤
        potential h n ω x :=
      le_iSup (fun z : ℤ × ℤ =>
        ENNReal.ofReal (tilt n * h (toPlane z - toPlane x) - (passageTime ω x z : ℝ))) z
    rw [ENNReal.ofReal_le_iff_le_toReal hx, map_sub] at hz
    exact hz
  have h0 : 0 ≤ (potential h n ω x).toReal +
      ((ω ⟨s(x, y), hxy⟩ : ℝ) - tilt n * (h (toPlane y) - h (toPlane x))) := by
    have := hterm y
    linarith only [this, hT]
  have hy : potential h n ω y ≤ ENNReal.ofReal ((potential h n ω x).toReal +
      ((ω ⟨s(x, y), hxy⟩ : ℝ) - tilt n * (h (toPlane y) - h (toPlane x)))) := by
    refine iSup_le fun z => ENNReal.ofReal_le_ofReal ?_
    have hz := hterm z
    have ht : (passageTime ω x z : ℝ) ≤ (passageTime ω x y : ℝ) + (passageTime ω y z : ℝ) := by
      exact_mod_cast Shape.passageTime_triangle ω x y z
    rw [map_sub]
    linarith only [hz, ht, hT]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hy
  rw [ENNReal.toReal_ofReal h0] at this
  linarith only [this]

/-- The defect of the `k`-th occurrence edge of `p`. -/
noncomputable def edgeDefect (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk) (k :
  ℤ) : ℝ :=
  (ω ⟨s(p.val.1 k, p.val.1 (k + 1)), p.property.1 k⟩ : ℝ) -
    tilt n * (h (toPlane (p.val.1 (k + 1))) - h (toPlane (p.val.1 k))) -
    ((potential h n ω (p.val.1 (k + 1))).toReal - (potential h n ω (p.val.1 k)).toReal)

theorem edgeDefect_nonneg {h : Plane →L[ℝ] ℝ} {n : ℕ+} {ω : Config}
    (hfin : ∀ x : ℤ × ℤ, potential h n ω x < ⊤) (p : ParametrizedWalk) (k : ℤ) :
    0 ≤ edgeDefect h n ω p k := by
  have := potential_sub_le h n ω (p.property.1 k) (hfin _).ne
  unfold edgeDefect
  linarith only [this]

/-- The walk point is the interpolation of the vertex sequence, read through a linear form. -/
theorem apply_walkPoint (h : Plane →L[ℝ] ℝ) (p : ParametrizedWalk) (u : ℝ) :
    h (walkPoint p u) = Roads.interpolateSequence (fun k => h (toPlane (p.val.1 k))) u := by
  simp only [walkPoint, Roads.interpolateSequence, map_add, map_smul, smul_eq_mul]

/-- The real part of the interpolated potential is the interpolation of the real parts. -/
theorem toReal_occurrencePotential (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk)
    (hfin : ∀ x : ℤ × ℤ, potential h n ω x < ⊤) (u : ℝ) :
    (occurrencePotential h n ω p u).toReal =
      Roads.interpolateSequence (fun k => (potential h n ω (p.val.1 k)).toReal) u := by
  have h0 : 0 ≤ u - (⌊u⌋ : ℝ) := sub_nonneg.2 (Int.floor_le u)
  have h1 : u - (⌊u⌋ : ℝ) ≤ 1 := (Int.fract_lt_one u).le
  have h2 : 0 ≤ 1 - (u - (⌊u⌋ : ℝ)) := sub_nonneg.2 h1
  unfold occurrencePotential Roads.interpolateSequence
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _).ne)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _).ne),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal h2]

/-- The cumulative edge defect along `p`, as a function of the integer occurrence index. -/
noncomputable def defectSequence (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk) :
    ℤ → ℝ :=
  Roads.integerPrimitive (edgeDefect h n ω p)

/-- The cumulative defect at the occurrence coordinate `u`. -/
noncomputable def defectPotential (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk) :
    ℝ → ℝ :=
  Roads.interpolateSequence (defectSequence h n ω p)

theorem defectSequence_succ_sub (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk)
    (k : ℤ) : defectSequence h n ω p (k + 1) - defectSequence h n ω p k = edgeDefect h n ω p k := by
  unfold defectSequence
  rw [Roads.integerPrimitive_add_one]
  ring

theorem monotone_defectPotential {h : Plane →L[ℝ] ℝ} {n : ℕ+} {ω : Config}
    (hfin : ∀ x : ℤ × ℤ, potential h n ω x < ⊤) (p : ParametrizedWalk) :
    Monotone (defectPotential h n ω p) := by
  apply Roads.monotone_interpolateSequence
  apply monotone_int_of_le_succ
  intro k
  have h1 := defectSequence_succ_sub h n ω p k
  have h2 := edgeDefect_nonneg hfin p k
  linarith only [h1, h2]

/-- The defect of a forward portion `[a, b]` is the increment of the cumulative defect. -/
theorem occurrenceDefect_eq_sub {h : Plane →L[ℝ] ℝ} {n : ℕ+} {ω : Config}
    (hfin : ∀ x : ℤ × ℤ, potential h n ω x < ⊤) (p : ParametrizedWalk) {a b : ℝ} (hab : a ≤ b) :
    occurrenceDefect h n ω p a b = defectPotential h n ω p b - defectPotential h n ω p a := by
  have hφ := Roads.sum_occurrenceOverlap_sub (fun k => h (toPlane (p.val.1 k))) hab
  have hP := Roads.sum_occurrenceOverlap_sub (fun k => (potential h n ω (p.val.1 k)).toReal) hab
  have hψ := Roads.sum_occurrenceOverlap_sub (defectSequence h n ω p) hab
  have key : ∑ k ∈ Finset.Icc ⌊a⌋ ⌈b⌉, Roads.occurrenceOverlap a b k *
        (defectSequence h n ω p (k + 1) - defectSequence h n ω p k) =
      ∑ k ∈ Finset.Icc ⌊a⌋ ⌈b⌉, Roads.occurrenceOverlap a b k *
          (ω ⟨s(p.val.1 k, p.val.1 (k + 1)), p.property.1 k⟩ : ℝ) -
        tilt n * ∑ k ∈ Finset.Icc ⌊a⌋ ⌈b⌉, Roads.occurrenceOverlap a b k *
          (h (toPlane (p.val.1 (k + 1))) - h (toPlane (p.val.1 k))) -
        ∑ k ∈ Finset.Icc ⌊a⌋ ⌈b⌉, Roads.occurrenceOverlap a b k *
          ((potential h n ω (p.val.1 (k + 1))).toReal - (potential h n ω (p.val.1 k)).toReal) := by
    simp only [defectSequence_succ_sub, edgeDefect, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  unfold occurrenceDefect forwardExcess defectPotential
  rw [map_sub, apply_walkPoint, apply_walkPoint, toReal_occurrencePotential h n ω p hfin b,
    toReal_occurrencePotential h n ω p hfin a]
  simp only [fractionalOccurrenceCost]
  rw [hφ, hP, hψ] at key
  linarith only [key]

/-- Nonnegativity of the defect of every forward portion. -/
theorem occurrenceDefect_nonneg {h : Plane →L[ℝ] ℝ} {n : ℕ+} {ω : Config}
    (hfin : ∀ x : ℤ × ℤ, potential h n ω x < ⊤) (p : ParametrizedWalk) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ occurrenceDefect h n ω p a b := by
  rw [occurrenceDefect_eq_sub hfin p hab]
  exact sub_nonneg.2 (monotone_defectPotential hfin p hab)

/-- The sum of the increments of `g` over `[m, n)` telescopes. -/
theorem sum_Ico_telescope (g : ℤ → ℝ) {m k : ℤ} (hmk : m ≤ k) :
    ∑ i ∈ Finset.Ico m k, (g (i + 1) - g i) = g k - g m := by
  induction k, hmk using Int.leInduction with
  | base => simp
  | succ k hk ih =>
    have he : Finset.Ico m (k + 1) = insert k (Finset.Ico m k) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [he, Finset.sum_insert (by simp), ih]
    ring

/-- On a configuration with finite potential at every vertex, the defect of every forward
subinterval of a covering
window is nonnegative and at most the sum of the defects of the covering periods. -/
theorem covering_pathwise {h : Plane →L[ℝ] ℝ} {n : ℕ+} {ω : Config}
    (hfin : ∀ x : ℤ × ℤ, potential h n ω x < ⊤) (q : ParametrizedWalk) (i₀ i₁ : ℤ) (a b : ℝ)
    (ha : cutParameter q i₀ ≤ a) (hab : a ≤ b) (hb : b ≤ cutParameter q i₁) :
    0 ≤ occurrenceDefect h n ω q a b ∧
      occurrenceDefect h n ω q a b ≤
        ∑ i ∈ Finset.Ico i₀ i₁,
          occurrenceDefect h n ω q (cutParameter q i) (cutParameter q (i + 1)) := by
  refine ⟨occurrenceDefect_nonneg hfin q hab, ?_⟩
  have hmono : Monotone (defectPotential h n ω q) := monotone_defectPotential hfin q
  by_cases hi : i₀ ≤ i₁
  · have hterm : ∀ i : ℤ, occurrenceDefect h n ω q (cutParameter q i) (cutParameter q (i + 1)) =
        defectPotential h n ω q (cutParameter q ((i + 1 : ℤ) : ℝ)) -
          defectPotential h n ω q (cutParameter q (i : ℝ)) := by
      intro i
      have hle : cutParameter q (i : ℝ) ≤ cutParameter q ((i : ℝ) + 1) :=
        Roads.monotone_cutParameter q (by linarith only)
      rw [occurrenceDefect_eq_sub hfin q hle]
      push_cast
      rfl
    rw [Finset.sum_congr rfl fun i _ => hterm i,
      sum_Ico_telescope (fun i : ℤ => defectPotential h n ω q (cutParameter q (i : ℝ))) hi,
      occurrenceDefect_eq_sub hfin q hab]
    exact sub_le_sub (hmono hb) (hmono ha)
  · have hle : cutParameter q (i₁ : ℝ) ≤ cutParameter q (i₀ : ℝ) :=
      Roads.monotone_cutParameter q (by exact_mod_cast (not_le.1 hi).le)
    have hba : b ≤ a := (hb.trans hle).trans ha
    have heq : a = b := le_antisymm hab hba
    subst heq
    rw [Finset.Ico_eq_empty_of_le (not_le.1 hi).le, Finset.sum_empty, occurrenceDefect_eq_sub hfin q
    le_rfl,
      sub_self]

end AhlbergHoffman.Strict.Improvement.CoveringDefectPathwiseAux
