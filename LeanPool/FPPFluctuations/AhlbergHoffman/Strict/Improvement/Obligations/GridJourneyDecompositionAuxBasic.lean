/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Defect
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingVertexSpecAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CommonPointExistsAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Cuts

/-!
# Deterministic bookkeeping for the grid journey (helper for `gridJourney_decomposition`)

Source: Part V, Section 7.1, `found:lem-network` (Part V, Section 4.1). On scales divisible enough
for the rational
directions `A`, `B` the microscopic origin of a grid road is exact (`shift_A`, `shift_B`), so the
crossing parameters of
the grid roads are the integers `i`, `j` (`param_A`, `param_B`). The potential at an integer
occurrence is the vertex
potential, and the cut of a road at a level is bracketed by occurrences whose clock is on either
side of the level.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.GridJourneyDecompositionAux

variable {μ : PlaneNorm} {f : FlatFace μ} {g : RoadGeometry f}

/-! ### Scales divisible enough -/

/-- At the scale `m`, every integer multiple of `A` and `B` has integer microscopic coordinates. -/
def IntegralScale (g : RoadGeometry f) (m : ℕ) : Prop :=
  ∀ (k : ℤ) (i : Fin 2),
    (∃ z : ℤ, (m : ℝ) * ((k : ℝ) * directionA g i) = z) ∧
      ∃ z : ℤ, (m : ℝ) * ((k : ℝ) * directionB g i) = z

theorem rat_mul_int (a : ℚ) (m : ℕ) (h : a.den ∣ m) (k : ℤ) :
    ∃ z : ℤ, (m : ℝ) * ((k : ℝ) * (a : ℝ)) = z := by
  obtain ⟨c, rfl⟩ := h
  refine ⟨k * c * a.num, ?_⟩
  have hd : (a.den : ℝ) ≠ 0 := by exact_mod_cast a.den_nz
  have h1 : (a : ℝ) * a.den = a.num := by
    rw [Rat.cast_def]
    field_simp
  push_cast
  calc ((a.den : ℝ) * c) * (k * a) = k * c * ((a : ℝ) * a.den) := by ring
    _ = k * c * a.num := by rw [h1]

theorem coord_rational (g : RoadGeometry f) (i : Fin 2) :
    (∃ a : ℚ, directionA g i = a) ∧ ∃ b : ℚ, directionB g i = b := by
  obtain ⟨v, hv⟩ := g.rational_basis 0 i
  obtain ⟨w, hw⟩ := g.rational_basis 1 i
  have hv' : frameV g i = v := hv
  have hw' : frameW g i = w := hw
  refine ⟨⟨v + g.s * w, ?_⟩, ⟨w + g.s * v, ?_⟩⟩
  · simp only [directionA, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv', hw']
    push_cast
    ring
  · simp only [directionB, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv', hw']
    push_cast
    ring

/-- The geometry has a scale `q` such that every multiple of `q` is an integral scale. -/
theorem exists_denominator (g : RoadGeometry f) :
    ∃ q : ℕ+, ∀ m : ℕ, (q : ℕ) ∣ m → IntegralScale g m := by
  choose a ha using fun i => (coord_rational g i).1
  choose b hb using fun i => (coord_rational g i).2
  refine ⟨⟨∏ i, ((a i).den * (b i).den), Finset.prod_pos fun i _ =>
    Nat.mul_pos (a i).den_pos (b i).den_pos⟩, ?_⟩
  intro m hm k i
  have hmem : (a i).den * (b i).den ∣ ∏ i, ((a i).den * (b i).den) :=
    Finset.dvd_prod_of_mem (fun i => (a i).den * (b i).den) (Finset.mem_univ i)
  have h2 : (a i).den * (b i).den ∣ m := hmem.trans hm
  refine ⟨?_, ?_⟩
  · rw [ha i]
    exact rat_mul_int _ m ((Nat.dvd_mul_right _ _).trans h2) k
  · rw [hb i]
    exact rat_mul_int _ m ((Nat.dvd_mul_left _ _).trans h2) k

/-! ### Exact origins of the grid roads -/

theorem toPlane_latticeFloor (X : Plane) (h : ∀ i : Fin 2, ∃ z : ℤ, X i = z) :
    toPlane (latticeFloor X) = X := by
  obtain ⟨z0, h0⟩ := h 0
  obtain ⟨z1, h1⟩ := h 1
  ext i
  fin_cases i
  · simp [toPlane, latticeFloor, h0]
  · simp [toPlane, latticeFloor, h1]

variable {n : ℕ+}

theorem shift_A (hd : IntegralScale g n) (j : ℤ) :
    (1 / (n : ℝ)) • toPlane (gridRoad g n 0 (false, j)).shift = (j : ℝ) • directionB g := by
  have hn : (n : ℝ) ≠ 0 := by positivity
  have hshift : (gridRoad g n 0 (false, j)).shift =
      latticeFloor ((n : ℝ) • ((j : ℝ) • directionB g)) := by
    simp [gridRoad]
  rw [hshift, toPlane_latticeFloor, smul_smul, one_div, inv_mul_cancel₀ hn, one_smul]
  intro i
  obtain ⟨z, hz⟩ := (hd j i).2
  exact ⟨z, by simpa [PiLp.smul_apply] using hz⟩

theorem shift_B (hd : IntegralScale g n) (i : ℤ) :
    (1 / (n : ℝ)) • toPlane (gridRoad g n 0 (true, i)).shift = (i : ℝ) • directionA g := by
  have hn : (n : ℝ) ≠ 0 := by positivity
  have hshift : (gridRoad g n 0 (true, i)).shift =
      latticeFloor ((n : ℝ) • ((i : ℝ) • directionA g)) := by
    simp [gridRoad]
  rw [hshift, toPlane_latticeFloor, smul_smul, one_div, inv_mul_cancel₀ hn, one_smul]
  intro l
  obtain ⟨z, hz⟩ := (hd i l).1
  exact ⟨z, by simpa [PiLp.smul_apply] using hz⟩

theorem isB_A (j : ℤ) : (gridRoad g n 0 (false, j)).isB = false := by simp [gridRoad]

theorem isB_B (i : ℤ) : (gridRoad g n 0 (true, i)).isB = true := by simp [gridRoad]

theorem nominal_A (hd : IntegralScale g n) (i j : ℤ) :
    copyNominal g n (gridRoad g n 0 (false, j)) (i : ℝ) =
      (i : ℝ) • directionA g + (j : ℝ) • directionB g := by
  have hdir : copyDirection g (gridRoad g n 0 (false, j)) = directionA g := by
    simp [copyDirection, gridRoad]
  unfold copyNominal
  rw [shift_A hd j, hdir, add_comm]

theorem nominal_B (hd : IntegralScale g n) (i j : ℤ) :
    copyNominal g n (gridRoad g n 0 (true, i)) (j : ℝ) =
      (i : ℝ) • directionA g + (j : ℝ) • directionB g := by
  have hdir : copyDirection g (gridRoad g n 0 (true, i)) = directionB g := by
    simp [copyDirection, gridRoad]
  unfold copyNominal
  rw [shift_B hd i, hdir]

/-- The crossing parameter of the `A`-road on `ξ₂ = j` at the grid point `(i, j)` is `i`. -/
theorem param_A (hd : IntegralScale g n) (i j : ℤ) :
    copyParameterAt g n (gridRoad g n 0 (false, j))
      ((i : ℝ) • directionA g + (j : ℝ) • directionB g) = i := by
  rw [← nominal_A hd i j]
  exact CrossingVertexSpecAux.parameter_nominal (g := g) (n := n) _ _

/-- The crossing parameter of the `B`-road on `ξ₁ = i` at the grid point `(i, j)` is `j`. -/
theorem param_B (hd : IntegralScale g n) (i j : ℤ) :
    copyParameterAt g n (gridRoad g n 0 (true, i))
      ((i : ℝ) • directionA g + (j : ℝ) • directionB g) = j := by
  rw [← nominal_B hd i j]
  exact CrossingVertexSpecAux.parameter_nominal (g := g) (n := n) _ _

/-! ### Potential at an integer occurrence and cuts -/

theorem occurrencePotential_intCast (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk)
    (k : ℤ) : occurrencePotential h n ω p (k : ℝ) = potential h n ω (p.val.1 k) := by
  simp [occurrencePotential]

theorem le_cutParameter_of_clock_lt (p : ParametrizedWalk) (k t : ℝ) (h : p.val.2 k < t) :
    k ≤ cutParameter p t := by
  by_contra hcon
  have hm := p.property.2.1 (not_le.1 hcon).le
  rw [Roads.clock_cutParameter] at hm
  linarith

theorem le_of_clock_gap (p : ParametrizedWalk) {a b : ℤ} {s t ρ : ℝ} (ha : |p.val.2 a - s| ≤ ρ)
    (hb : |p.val.2 b - t| ≤ ρ) (hgap : s + 2 * ρ < t) : a ≤ b := by
  by_contra hcon
  have hm : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast (not_le.1 hcon).le
  have := p.property.2.1 hm
  linarith [(abs_le.1 ha).2, (abs_le.1 hb).1]

end AhlbergHoffman.Strict.Improvement.GridJourneyDecompositionAux
