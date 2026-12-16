/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Radial

/-!
# Deterministic helpers for `boxExcess_ge_potential`

Source: Part V, Section 7.1 with the calibration (3.1) of Part V, Section 3.1.

* `potential_sub_le`: for every configuration and every pair of vertices with finite potential at
the first,
  `P(q) - P(p) ≤ T(p, q) - λ_n h(q - p)` (the triangle inequality for passage times, applied inside
  the supremum).
* `exists_walk_of_reflTransGen`, `restrictedPassage_ne_top_of_reflTransGen`: if two vertices are
joined by a chain of
  adjacent vertices of the box, the restricted passage time between them is finite.
* `exists_den`, `toPlane_latticeFloor_eq`: for `n` divisible by a denominator of the road geometry
the rounding of the
  origins of the grid roads is exact.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.BoxExcessGePotentialAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-! ### The potential increment -/

theorem term_le_toReal (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (x z : ℤ × ℤ)
    (hx : potential h n ω x ≠ ⊤) :
    tilt n * h (toPlane z - toPlane x) - (passageTime ω x z : ℝ) ≤ (potential h n ω x).toReal := by
  by_cases h0 : tilt n * h (toPlane z - toPlane x) - (passageTime ω x z : ℝ) ≤ 0
  · exact h0.trans ENNReal.toReal_nonneg
  · rw [← ENNReal.ofReal_le_iff_le_toReal hx]
    exact le_iSup (fun z : ℤ × ℤ =>
      ENNReal.ofReal (tilt n * h (toPlane z - toPlane x) - (passageTime ω x z : ℝ))) z

/-- The increment of the potential is at most the tilted excess of the passage time. -/
theorem potential_sub_le (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p q : ℤ × ℤ)
    (hp : potential h n ω p ≠ ⊤) :
    (potential h n ω q).toReal - (potential h n ω p).toReal ≤
      (passageTime ω p q : ℝ) - tilt n * h (toPlane q - toPlane p) := by
  set a := (potential h n ω p).toReal with ha
  set w := (passageTime ω p q : ℝ) - tilt n * h (toPlane q - toPlane p) with hw
  have h1 : -w ≤ a := by
    have := term_le_toReal h n ω p q hp
    rw [hw]
    linarith
  have h2 : potential h n ω q ≤ ENNReal.ofReal (a + w) := by
    refine iSup_le fun z => ENNReal.ofReal_le_ofReal ?_
    have t1 := term_le_toReal h n ω p z hp
    have t2 : (passageTime ω p z : ℝ) ≤ passageTime ω p q + passageTime ω q z := by
      exact_mod_cast Shape.passageTime_triangle ω p q z
    have t3 : h (toPlane z - toPlane p) = h (toPlane z - toPlane q) + h (toPlane q - toPlane p) :=
      by
      rw [← map_add]
      congr 1
      abel
    rw [t3, mul_add] at t1
    rw [hw]
    linarith
  have h3 := ENNReal.toReal_le_of_le_ofReal (by linarith) h2
  linarith

/-! ### Finiteness of the restricted passage time -/

theorem exists_walk_of_reflTransGen {V : Set (ℤ × ℤ)} {a b : ℤ × ℤ}
    (hab : Relation.ReflTransGen (fun x y : ℤ × ℤ => grid.Adj x y ∧ x ∈ V ∧ y ∈ V) a b) :
    ∃ γ : grid.Walk a b, ∀ d ∈ γ.darts, d.fst ∈ V ∧ d.snd ∈ V := by
  induction hab with
  | refl => exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | tail _ hbc ih =>
    obtain ⟨γ, hγ⟩ := ih
    refine ⟨γ.concat hbc.1, fun d hd => ?_⟩
    rw [SimpleGraph.Walk.darts_concat, List.concat_eq_append, List.mem_append] at hd
    rcases hd with hd | hd
    · exact hγ d hd
    · rw [List.mem_singleton] at hd
      subst hd
      exact ⟨hbc.2.1, hbc.2.2⟩

/-- The lattice points whose scaled `(A, B)` coordinates lie in the closed square `z + [-S/2-2,
S/2+2]²`.
-/
def boxVertices (g : RoadGeometry f) (n : ℕ+) (S : ℕ) (z : ℤ × ℤ) : Set (ℤ × ℤ) :=
  {v | ∀ i : Fin 2, |abCoord g ((1 / (n : ℝ)) • toPlane v) i - cellCoord z i| ≤ ((S / 2 : ℕ) : ℝ) +
    2}

theorem restrictedPassage_ne_top_of_reflTransGen {g : RoadGeometry f} {n : ℕ+} {S : ℕ} {z : ℤ × ℤ}
    (ω : Config) {a b : ℤ × ℤ}
    (hab : Relation.ReflTransGen
      (fun x y : ℤ × ℤ => grid.Adj x y ∧ x ∈ boxVertices g n S z ∧ y ∈ boxVertices g n S z) a b) :
    restrictedPassage ω (boxEdges g n S z) a b ≠ ⊤ := by
  obtain ⟨γ, hγ⟩ := exists_walk_of_reflTransGen hab
  refine ne_top_of_le_ne_top ENNReal.coe_ne_top (restrictedPassage_le_walkCost γ ?_)
  intro d hd v hv i
  have hv' : v = d.fst ∨ v = d.snd := by
    exact Sym2.mem_iff.mp (show v ∈ s(d.fst, d.snd) from hv)
  rcases hv' with rfl | rfl
  · exact (hγ d hd).1 i
  · exact (hγ d hd).2 i

theorem passageTime_le_restrictedPassage (ω : Config) (E : Set Edge) (a b : ℤ × ℤ) :
    (passageTime ω a b : ℝ≥0∞) ≤ restrictedPassage ω E a b :=
  le_iInf₂ fun γ _ => by
    exact_mod_cast ciInf_le (OrderBot.bddBelow _) γ

theorem passageTime_le_restrictedPassage_toReal (ω : Config) (E : Set Edge) (a b : ℤ × ℤ)
    (h : restrictedPassage ω E a b ≠ ⊤) :
    (passageTime ω a b : ℝ) ≤ (restrictedPassage ω E a b).toReal := by
  have := ENNReal.toReal_mono h (passageTime_le_restrictedPassage ω E a b)
  simpa using this

/-! ### Exactness of the rounding of the grid origins -/

theorem direction_rat (g : RoadGeometry f) (k : Fin 2) :
    (∃ r : ℚ, directionA g k = (r : ℝ)) ∧ ∃ r : ℚ, directionB g k = (r : ℝ) := by
  obtain ⟨a, ha⟩ := g.rational_basis 0 k
  obtain ⟨b, hb⟩ := g.rational_basis 1 k
  refine ⟨⟨a + g.s * b, ?_⟩, ⟨b + g.s * a, ?_⟩⟩
  · simp only [directionA, frameV, frameW, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha, hb]
    push_cast
    ring
  · simp only [directionB, frameV, frameW, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha, hb]
    push_cast
    ring

theorem mul_rat_int (r : ℚ) (n : ℕ) (hn : r.den ∣ n) (ℓ : ℤ) :
    ∃ a : ℤ, (n : ℝ) * ((ℓ : ℝ) * (r : ℝ)) = a := by
  obtain ⟨m, rfl⟩ := hn
  refine ⟨ℓ * r.num * m, ?_⟩
  have hd : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
  rw [Rat.cast_def]
  push_cast
  field_simp

/-- A scale `q` such that, for `n` divisible by `q`, `n ℓ A` and `n ℓ B` are lattice vectors for
every integer `ℓ`.
-/
theorem exists_den (g : RoadGeometry f) :
    ∃ q : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → ∀ (ℓ : ℤ) (k : Fin 2),
      (∃ a : ℤ, (n : ℝ) * ((ℓ : ℝ) * directionA g k) = a) ∧
        ∃ b : ℤ, (n : ℝ) * ((ℓ : ℝ) * directionB g k) = b := by
  choose rA hA using fun k => (direction_rat g k).1
  choose rB hB using fun k => (direction_rat g k).2
  refine ⟨⟨(rA 0).den * (rA 1).den * (rB 0).den * (rB 1).den, by positivity⟩, fun n hn ℓ k => ?_⟩
  have hn' : (rA 0).den * (rA 1).den * (rB 0).den * (rB 1).den ∣ (n : ℕ) := hn
  have d1 : (rA 0).den ∣ (n : ℕ) := (((dvd_mul_right _ _).mul_right _).mul_right _).trans hn'
  have d2 : (rA 1).den ∣ (n : ℕ) := (((dvd_mul_left _ _).mul_right _).mul_right _).trans hn'
  have d3 : (rB 0).den ∣ (n : ℕ) := ((dvd_mul_left _ _).mul_right _).trans hn'
  have d4 : (rB 1).den ∣ (n : ℕ) := (dvd_mul_left _ _).trans hn'
  have hAk : (rA k).den ∣ (n : ℕ) := by fin_cases k <;> assumption
  have hBk : (rB k).den ∣ (n : ℕ) := by fin_cases k <;> assumption
  rw [hA k, hB k]
  exact ⟨mul_rat_int _ _ hAk ℓ, mul_rat_int _ _ hBk ℓ⟩

theorem toPlane_latticeFloor_eq (v : Plane) (h0 : ∃ a : ℤ, v 0 = a) (h1 : ∃ b : ℤ, v 1 = b) :
    toPlane (latticeFloor v) = v := by
  obtain ⟨a, ha⟩ := h0
  obtain ⟨b, hb⟩ := h1
  ext i
  fin_cases i
  · simp [toPlane, latticeFloor, ha]
  · simp [toPlane, latticeFloor, hb]

end AhlbergHoffman.Strict.Improvement.BoxExcessGePotentialAux
