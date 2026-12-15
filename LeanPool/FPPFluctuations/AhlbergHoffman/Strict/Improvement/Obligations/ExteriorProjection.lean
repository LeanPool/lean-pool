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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Network
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Defect
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.TransverseIncrementCentered
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.SameRoadIncrementFar
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AnchorMeans
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExteriorProjectionAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExteriorProjectionAux

/-!
# The exterior trip of Part V, Lemma 4.2 is independent of the near region

Source: Part V, (4.5) ("Let `X', Y'` be the two marked ends 100 periods forward. Put a transverse
road through the
nominal point of each such end with fresh private inputs. The two new roads intersect at the far
corner. Join `X'` to `Y'` by the
short attachments from their marked cuts and the two new road intervals through that corner, using
signed travel. All its inputs
miss `I` … The comparison costs a bounded number of expected period defects, so this exterior trip
gives
`‖𝓒_I(P(Y') - P(X'))‖₁ ≤ Cβ`"). For an `A`-copy `cA` and a `B`-copy `cB` whose marked cuts `i`, `i'`
have nominal points
within four, and any region `R` inside the `(A,B)`-sup-norm ball of radius `45` about the nominal
point of `cA` at level `i`
(this contains every region `U_x ∪ U_y` of the near comparison, radius `40` plus separation `4`),
the centered projection onto
`R` of `W' = P(cB at i' + 100) - P(cA at i + 100)` has `‖𝓒_R W'‖₁ ≤ C β`. Proof plan (about 350
lines): take the `B`-copy `cX`
(label of `cA`, lattice shift `cA.shift + (i + 100) z_A` with `toPlane z_A = n A`,
`AdmissibleRoad.period_lattice`) through the
nominal point of `cA` at level `i + 100` and the `A`-copy `cY` through that of `cB` at level `i' +
100`; their lines meet at the far
corner `o'`. Split `W'` into three transverse increments (`cA`/`cX` at the first end, `cX`/`cY` at
the corner at levels within `1`
of the crossing parameters, `cY`/`cB` at the second end) and two same-road increments (along `cX`
and along `cY`, `≤ 5`
periods each). The tubes of all five pieces lie at `(A,B)`-distance more than `45` from the nominal
point of `cA` at level `i`
(far windows: along `cA` at levels `≥ i + 98`, along `cX` at `ξ₁ ≥ ξ₁(x) + 85`, along `cY` and `cB`
at `ξ₂ ≥ ξ₂(x) + 80`; tube width `(4/3) · 11 < 15`), so they are disjoint from `R`:
apply `transverseIncrement_centered` (part 2, with `ρ = 1`) three times and `sameRoad_increment_far`
twice
and add the `L¹` norms (the potentials telescope). No fresh labels are needed because the
conditioning is by location.
Uniform over the initial direction neighborhoods. Used by `markedGauge_increment_transverse`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

private noncomputable abbrev centeredPotDistance {P : Measure Config} [IsProbabilityMeasure P]
    {μ : PlaneNorm} {f : FlatFace μ} {g : RoadGeometry f} {n : ℕ+} {Λ : Type}
    (π : RoadPair P g n) (R : Set Plane) (a b : RoadCopy Λ) (s t : ℤ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal |centeredCond P R
    (fun w => ExteriorProjectionAux.pot π b (t : ℝ) w -
      ExteriorProjectionAux.pot π a (s : ℝ) w) x| ∂(worldLaw P π.U Λ)

private theorem exteriorProjection_assemble {P : Measure Config} [IsProbabilityMeasure P]
    {μ : PlaneNorm} {f : FlatFace μ} {g : RoadGeometry f} {n : ℕ+} {Λ : Type}
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (π : RoadPair P g n) (R : Set Plane) (cA cX cY cB : RoadCopy Λ)
    (I k₂ l₁ I' : ℤ) (C₁ : ℝ) (hC₁ : 0 < C₁) (j₁ j₂ : ℕ)
    (hj₁le : (j₁ : ℝ) ≤ 104) (hj₂le : (j₂ : ℝ) ≤ 104)
    (hint : ∀ (c : RoadCopy Λ) (t : ℤ),
      Integrable (ExteriorProjectionAux.pot π c (t : ℝ)) (worldLaw P π.U Λ))
    (hT1 : centeredPotDistance π R cA cX I 0 ≤ ENNReal.ofReal (C₁ * π.value))
    (hT2 : centeredPotDistance π R cY cX l₁ k₂ ≤ ENNReal.ofReal (C₁ * π.value))
    (hT3 : centeredPotDistance π R cY cB 0 I' ≤ ENNReal.ofReal (C₁ * π.value))
    (hS1 : centeredPotDistance π R cX cX 0 k₂ ≤ ENNReal.ofReal (2 * (j₁ : ℝ) * π.value))
    (hS2 : centeredPotDistance π R cY cY 0 l₁ ≤ ENNReal.ofReal (2 * (j₂ : ℝ) * π.value)) :
    centeredPotDistance π R cA cB I I' ≤ ENNReal.ofReal ((3 * C₁ + 416) * π.value) := by
  have c2 := ExteriorProjectionAux.lintegral_centered_sub_le F hPF π R
    (Φ₁ := ExteriorProjectionAux.pot π cA (I : ℝ)) (Φ₂ := ExteriorProjectionAux.pot π cX ((0 : ℤ) :
    ℝ))
    (Φ₃ := ExteriorProjectionAux.pot π cX (k₂ : ℝ)) (ExteriorProjectionAux.measurable_pot π cA _)
    (ExteriorProjectionAux.measurable_pot π cX _) (hint cA I) (hint cX 0) (hint cX k₂)
  have c3 := ExteriorProjectionAux.lintegral_centered_sub_le F hPF π R
    (Φ₁ := ExteriorProjectionAux.pot π cA (I : ℝ)) (Φ₂ := ExteriorProjectionAux.pot π cX (k₂ : ℝ))
    (Φ₃ := ExteriorProjectionAux.pot π cY (l₁ : ℝ)) (ExteriorProjectionAux.measurable_pot π cA _)
    (ExteriorProjectionAux.measurable_pot π cX _) (hint cA I) (hint cX k₂) (hint cY l₁)
  have c4 := ExteriorProjectionAux.lintegral_centered_sub_le F hPF π R
    (Φ₁ := ExteriorProjectionAux.pot π cA (I : ℝ)) (Φ₂ := ExteriorProjectionAux.pot π cY (l₁ : ℝ))
    (Φ₃ := ExteriorProjectionAux.pot π cY ((0 : ℤ) : ℝ)) (ExteriorProjectionAux.measurable_pot π cA
    _)
    (ExteriorProjectionAux.measurable_pot π cY _) (hint cA I) (hint cY l₁) (hint cY 0)
  have c5 := ExteriorProjectionAux.lintegral_centered_sub_le F hPF π R
    (Φ₁ := ExteriorProjectionAux.pot π cA (I : ℝ)) (Φ₂ := ExteriorProjectionAux.pot π cY ((0 : ℤ) :
    ℝ))
    (Φ₃ := ExteriorProjectionAux.pot π cB (I' : ℝ)) (ExteriorProjectionAux.measurable_pot π cA _)
    (ExteriorProjectionAux.measurable_pot π cY _) (hint cA I) (hint cY 0) (hint cB I')
  have s3 := ExteriorProjectionAux.lintegral_centered_swap π R (ExteriorProjectionAux.pot π cY (l₁ :
  ℝ))
    (ExteriorProjectionAux.pot π cX (k₂ : ℝ))
  have s4 := ExteriorProjectionAux.lintegral_centered_swap π R (ExteriorProjectionAux.pot π cY ((0 :
  ℤ) : ℝ))
    (ExteriorProjectionAux.pot π cY (l₁ : ℝ))
  refine le_trans (c5.trans (add_le_add (c4.trans (add_le_add (c3.trans (add_le_add
    (c2.trans (add_le_add hT1 hS1)) (s3.le.trans hT2))) (s4.le.trans hS2))) hT3)) ?_
  -- the constants
  rcases le_or_gt 0 π.value with hβ | hβ
  · have hE : 0 ≤ C₁ * π.value := by positivity
    have h1 : 0 ≤ 2 * (j₁ : ℝ) * π.value := by positivity
    have h2 : 0 ≤ 2 * (j₂ : ℝ) * π.value := by positivity
    rw [← ENNReal.ofReal_add hE h1, ← ENNReal.ofReal_add (add_nonneg hE h1) hE,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg hE h1) hE) h2,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg hE h1) hE) h2) hE]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_nonneg (sub_nonneg.2 hj₁le) hβ, mul_nonneg (sub_nonneg.2 hj₂le) hβ]
  · have hE : C₁ * π.value ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC₁.le hβ.le
    have h1 : 2 * (j₁ : ℝ) * π.value ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hβ.le
    have h2 : 2 * (j₂ : ℝ) * π.value ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hβ.le
    rw [ENNReal.ofReal_of_nonpos hE, ENNReal.ofReal_of_nonpos h1, ENNReal.ofReal_of_nonpos h2]
    simp

/-- The exterior far-corner increment is nearly independent of the near region (Part V, (4.5)).
Uniform over the initial direction
neighborhoods (Part V, Section 3.2 and Lemma 4.2). -/
theorem exteriorProjection
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ g : RoadGeometry f, NearFaceEndpoints δ₀ g →
    ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → ∀ π : RoadPair P g n, ∀ {Λ : Type} (cA cB : RoadCopy Λ) (i i' : ℤ)
    (R : Set Plane),
      cA.isB = false → cB.isB = true →
      ‖abCoord g (copyNominal g n cB i' - copyNominal g n cA i)‖ ≤ 4 →
      (∀ y ∈ R, ‖abCoord g ((1 / (n : ℝ)) • y - copyNominal g n cA i)‖ ≤ 45) →
      letI := worldMeasurableSpace π.U Λ
      ∫⁻ x, ENNReal.ofReal |centeredCond P R
          (fun w => (occurrencePotential f.h n w.1 (copyWalk π cB w) (copyCut π cB w ((i' : ℝ) +
          100))).toReal - (occurrencePotential f.h n w.1 (copyWalk π cA w) (copyCut π cA w ((i : ℝ)
          + 100))).toReal) x|
          ∂(worldLaw P π.U Λ) ≤ ENNReal.ofReal (C * π.value) := by
  obtain ⟨δ₀, hδ₀, hnet⟩ := transverseIncrement_centered P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨C₁, hC₁, hC₁'⟩ := hnet 1
  refine ⟨δ₀, hδ₀, 3 * C₁ + 416, by positivity, fun g hg => ?_⟩
  obtain ⟨N₁, hN₁⟩ := hC₁' g hg
  obtain ⟨N₂, hN₂⟩ := sameRoad_increment_far P F hPF p hp hMoment hAtom μ hμ f g
  refine ⟨max N₁ N₂, fun n hn π Λ cA cB i i' R hcA hcB hnear hR => ?_⟩
  let _ := worldMeasurableSpace π.U Λ
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
  -- the periods of the two roads are lattice vectors
  obtain ⟨zA, hzA⟩ := π.roadA.period_lattice
  obtain ⟨zB, hzB⟩ := π.roadB.period_lattice
  have hdA : copyDirection g cA = directionA g := by simp [copyDirection, hcA]
  have hdB : copyDirection g cB = directionB g := by simp [copyDirection, hcB]
  -- the two transverse roads through the far ends
  obtain ⟨I, hI⟩ : ∃ I : ℤ, I = i + 100 := ⟨_, rfl⟩
  obtain ⟨I', hI'⟩ : ∃ I' : ℤ, I' = i' + 100 := ⟨_, rfl⟩
  obtain ⟨cX, hcXdef⟩ : ∃ cX : RoadCopy Λ, cX = ExteriorProjectionAux.shiftedCopy cA true zA I :=
  ⟨_, rfl⟩
  obtain ⟨cY, hcYdef⟩ : ∃ cY : RoadCopy Λ, cY = ExteriorProjectionAux.shiftedCopy cB false zB I' :=
  ⟨_, rfl⟩
  have hcX : cX.isB = true := by rw [hcXdef]; rfl
  have hcY : cY.isB = false := by rw [hcYdef]; rfl
  obtain ⟨a0, ha0⟩ : ∃ a0, a0 = copyNominal g n cA (i : ℝ) := ⟨_, rfl⟩
  obtain ⟨b0, hb0⟩ : ∃ b0, b0 = copyNominal g n cB (i' : ℝ) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = copyNominal g n cA (I : ℝ) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = copyNominal g n cB (I' : ℝ) := ⟨_, rfl⟩
  have hqX : (1 / (n : ℝ)) • toPlane cX.shift = a := by
    rw [hcXdef, ha]
    exact ExteriorProjectionAux.base_shiftedCopy_nominal g n cA true zA I (by rw [hdA]; exact hzA)
  have hqY : (1 / (n : ℝ)) • toPlane cY.shift = b := by
    rw [hcYdef, hb]
    exact ExteriorProjectionAux.base_shiftedCopy_nominal g n cB false zB I' (by rw [hdB]; exact hzB)
  -- the `(A, B)` coordinates of the far ends, relative to the near point of `cA`
  have hc0 : |abCoord g (b0 - a0) 0| ≤ 4 := by
    have h := norm_le_pi_norm (abCoord g (b0 - a0)) 0
    rw [Real.norm_eq_abs] at h
    refine h.trans ?_
    rw [ha0, hb0]
    exact hnear
  have hc1 : |abCoord g (b0 - a0) 1| ≤ 4 := by
    have h := norm_le_pi_norm (abCoord g (b0 - a0)) 1
    rw [Real.norm_eq_abs] at h
    refine h.trans ?_
    rw [ha0, hb0]
    exact hnear
  have hXa : ∀ k : Fin 2, abCoord g (a - a0) k = ![(100 : ℝ), 0] k := by
    intro k
    have h := ExteriorProjectionAux.coord_copyNominal_nominal g n cA (I : ℝ) (i : ℝ) k
    rw [← ha, ← ha0, hcA] at h
    rw [h, hI]
    fin_cases k <;> simp
  have hYb : ∀ k : Fin 2, abCoord g (b - b0) k = ![(0 : ℝ), 100] k := by
    intro k
    have h := ExteriorProjectionAux.coord_copyNominal_nominal g n cB (I' : ℝ) (i' : ℝ) k
    rw [← hb, ← hb0, hcB] at h
    rw [h, hI']
    fin_cases k <;> simp
  have hYa : ∀ k : Fin 2, abCoord g (b - a0) k =
      ![abCoord g (b0 - a0) 0, 100 + abCoord g (b0 - a0) 1] k := by
    intro k
    have e : b - a0 = (b - b0) + (b0 - a0) := by abel
    rw [e, ExteriorProjectionAux.coord_add, hYb]
    fin_cases k <;> simp
  -- the far corner
  obtain ⟨τ₁, hτ₁⟩ : ∃ τ₁ : ℝ, τ₁ = 100 - abCoord g (b0 - a0) 0 := ⟨_, rfl⟩
  obtain ⟨τ₂, hτ₂⟩ : ∃ τ₂ : ℝ, τ₂ = 100 + abCoord g (b0 - a0) 1 := ⟨_, rfl⟩
  obtain ⟨o', ho'⟩ : ∃ o' : Plane, o' = copyNominal g n cX τ₂ := ⟨_, rfl⟩
  have hoY : copyNominal g n cY τ₁ = o' := by
    rw [ho']
    have h : copyNominal g n cY τ₁ - a0 = copyNominal g n cX τ₂ - a0 := by
      refine CommonPointExistsAux.coord_injective g (funext fun k => ?_)
      rw [ExteriorProjectionAux.coord_copyNominal_sub, ExteriorProjectionAux.coord_copyNominal_sub,
      hqY, hqX,
        hYa, hXa, hcX, hcY, hτ₁, hτ₂]
      fin_cases k <;> simp
    exact sub_left_inj.1 h
  have hX0 : copyNominal g n cX ((0 : ℤ) : ℝ) = a := by
    unfold copyNominal
    rw [hqX]
    simp
  have hY0 : copyNominal g n cY ((0 : ℤ) : ℝ) = b := by
    unfold copyNominal
    rw [hqY]
    simp
  -- the nominal parameters at the crossing points
  have hpA : copyParameterAt g n cA a = (I : ℝ) := by
    rw [ha]; exact ExteriorProjectionAux.copyParameterAt_copyNominal g n cA _
  have hpB : copyParameterAt g n cB b = (I' : ℝ) := by
    rw [hb]; exact ExteriorProjectionAux.copyParameterAt_copyNominal g n cB _
  have hpX0 : copyParameterAt g n cX a = ((0 : ℤ) : ℝ) := by
    rw [← hX0]; exact ExteriorProjectionAux.copyParameterAt_copyNominal g n cX _
  have hpY0 : copyParameterAt g n cY b = ((0 : ℤ) : ℝ) := by
    rw [← hY0]; exact ExteriorProjectionAux.copyParameterAt_copyNominal g n cY _
  have hpX : copyParameterAt g n cX o' = τ₂ := by
    rw [ho']; exact ExteriorProjectionAux.copyParameterAt_copyNominal g n cX _
  have hpY : copyParameterAt g n cY o' = τ₁ := by
    rw [← hoY]; exact ExteriorProjectionAux.copyParameterAt_copyNominal g n cY _
  have hR' : ∀ y ∈ R, ‖abCoord g ((1 / (n : ℝ)) • y - a0)‖ ≤ 45 := by
    rw [ha0]
    exact hR
  -- the tubes of all five pieces miss the region
  have hfarX : ∀ lo hi : ℝ, Disjoint {y : Plane | ∃ t ∈ Icc lo hi,
      ‖g.frame ((1 / (n : ℝ)) • y - copyNominal g n cX t)‖ ≤ 11} R := by
    intro lo hi
    refine ExteriorProjectionAux.tube_disjoint g n cX a0 R hR' lo hi 0 fun t _ => ?_
    rw [ExteriorProjectionAux.coord_copyNominal_sub, hqX, hXa, hcX]
    simp
    norm_num
  have hfarY : ∀ lo hi : ℝ, Disjoint {y : Plane | ∃ t ∈ Icc lo hi,
      ‖g.frame ((1 / (n : ℝ)) • y - copyNominal g n cY t)‖ ≤ 11} R := by
    intro lo hi
    refine ExteriorProjectionAux.tube_disjoint g n cY a0 R hR' lo hi 1 fun t _ => ?_
    rw [ExteriorProjectionAux.coord_copyNominal_sub, hqY, hYa, hcY]
    have := (abs_le.1 hc1).1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Bool.cond_false, mul_zero, add_zero]
    rw [abs_of_pos (by linarith)]
    linarith
  have hfarA : ∀ lo hi : ℝ, (i : ℝ) + 98 ≤ lo → Disjoint {y : Plane | ∃ t ∈ Icc lo hi,
      ‖g.frame ((1 / (n : ℝ)) • y - copyNominal g n cA t)‖ ≤ 11} R := by
    intro lo hi hlo
    refine ExteriorProjectionAux.tube_disjoint g n cA a0 R hR' lo hi 0 fun t ht => ?_
    rw [ha0, ExteriorProjectionAux.coord_copyNominal_nominal, hcA]
    simp only [Matrix.cons_val_zero, Bool.cond_false, mul_one]
    rw [abs_of_pos (by linarith [ht.1])]
    linarith [ht.1]
  have hfarB : ∀ lo hi : ℝ, (i' : ℝ) + 98 ≤ lo → Disjoint {y : Plane | ∃ t ∈ Icc lo hi,
      ‖g.frame ((1 / (n : ℝ)) • y - copyNominal g n cB t)‖ ≤ 11} R := by
    intro lo hi hlo
    refine ExteriorProjectionAux.tube_disjoint g n cB a0 R hR' lo hi 1 fun t ht => ?_
    have e : copyNominal g n cB t - a0 = (copyNominal g n cB t - b0) + (b0 - a0) := by abel
    rw [e, ExteriorProjectionAux.coord_add, hb0, ExteriorProjectionAux.coord_copyNominal_nominal,
    hcB]
    have := (abs_le.1 hc1).1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Bool.cond_true, mul_one]
    rw [← hb0, abs_of_pos (by linarith [ht.1])]
    linarith [ht.1]
  -- the three transverse pieces
  have hT1 : centeredPotDistance π R cA cX I 0 ≤ ENNReal.ofReal (C₁ * π.value) := by
    refine (hN₁ n hn₁ π cA cX a I 0 R hcA hcX ⟨(I : ℝ), ha.symm⟩ ⟨((0 : ℤ) : ℝ), hX0⟩ ?_ ?_).2 ?_
    · rw [hpA]; simp
    · rw [hpX0]; simp
    · refine Set.disjoint_union_left.2 ⟨hfarA _ _ ?_, hfarX _ _⟩
      rw [hpA]
      have h1 : (i : ℝ) + 99 ≤ min (I : ℝ) ((I : ℝ) - 1) :=
        le_min (by rw [hI]; push_cast; linarith) (by rw [hI]; push_cast; linarith)
      linarith
  obtain ⟨k₂, hk₂⟩ : ∃ k₂ : ℤ, k₂ = ⌊τ₂⌋ := ⟨_, rfl⟩
  obtain ⟨l₁, hl₁⟩ : ∃ l₁ : ℤ, l₁ = ⌊τ₁⌋ := ⟨_, rfl⟩
  have hT2 : centeredPotDistance π R cY cX l₁ k₂ ≤ ENNReal.ofReal (C₁ * π.value) := by
    refine (hN₁ n hn₁ π cY cX o' l₁ k₂ R hcY hcX ⟨τ₁, hoY⟩ ⟨τ₂, ho'.symm⟩ ?_ ?_).2 ?_
    · rw [hpY, hl₁]
      exact abs_le.2 ⟨by linarith [Int.lt_floor_add_one τ₁], by linarith [Int.floor_le τ₁]⟩
    · rw [hpX, hk₂]
      exact abs_le.2 ⟨by linarith [Int.lt_floor_add_one τ₂], by linarith [Int.floor_le τ₂]⟩
    · exact Set.disjoint_union_left.2 ⟨hfarY _ _, hfarX _ _⟩
  have hT3 : centeredPotDistance π R cY cB 0 I' ≤ ENNReal.ofReal (C₁ * π.value) := by
    refine (hN₁ n hn₁ π cY cB b 0 I' R hcY hcB ⟨((0 : ℤ) : ℝ), hY0⟩ ⟨(I' : ℝ), hb.symm⟩ ?_ ?_).2 ?_
    · rw [hpY0]; simp
    · rw [hpB]; simp
    · refine Set.disjoint_union_left.2 ⟨hfarY _ _, hfarB _ _ ?_⟩
      rw [hpB]
      have h1 : (i' : ℝ) + 99 ≤ min (I' : ℝ) ((I' : ℝ) - 1) :=
        le_min (by rw [hI']; push_cast; linarith) (by rw [hI']; push_cast; linarith)
      linarith
  -- the two same-road pieces
  have hτ₁lo : (96 : ℝ) ≤ τ₁ := by rw [hτ₁]; linarith [(abs_le.1 hc0).2]
  have hτ₁hi : τ₁ ≤ 104 := by rw [hτ₁]; linarith [(abs_le.1 hc0).1]
  have hτ₂lo : (96 : ℝ) ≤ τ₂ := by rw [hτ₂]; linarith [(abs_le.1 hc1).1]
  have hτ₂hi : τ₂ ≤ 104 := by rw [hτ₂]; linarith [(abs_le.1 hc1).2]
  have hk₂nn : (0 : ℤ) ≤ k₂ := by
    rw [hk₂]; exact Int.floor_nonneg.2 (by linarith)
  have hl₁nn : (0 : ℤ) ≤ l₁ := by
    rw [hl₁]; exact Int.floor_nonneg.2 (by linarith)
  obtain ⟨j₁, hj₁⟩ : ∃ j : ℕ, (j : ℤ) = k₂ := ⟨k₂.toNat, Int.toNat_of_nonneg hk₂nn⟩
  obtain ⟨j₂, hj₂⟩ : ∃ j : ℕ, (j : ℤ) = l₁ := ⟨l₁.toNat, Int.toNat_of_nonneg hl₁nn⟩
  have hj₁R : (j₁ : ℝ) = (k₂ : ℝ) := by exact_mod_cast hj₁
  have hj₂R : (j₂ : ℝ) = (l₁ : ℝ) := by exact_mod_cast hj₂
  have hj₁le : (j₁ : ℝ) ≤ 104 := by
    rw [hj₁R, hk₂]; linarith [Int.floor_le τ₂]
  have hj₂le : (j₂ : ℝ) ≤ 104 := by
    rw [hj₂R, hl₁]; linarith [Int.floor_le τ₁]
  have hS1 : centeredPotDistance π R cX cX 0 k₂ ≤ ENNReal.ofReal (2 * (j₁ : ℝ) * π.value) := by
    have h := hN₂ n hn₂ π cX 0 j₁ R (hfarX _ _)
    have e : ((0 : ℤ) : ℝ) + (j₁ : ℝ) = (k₂ : ℝ) := by rw [hj₁R]; simp
    rw [e] at h
    exact h
  have hS2 : centeredPotDistance π R cY cY 0 l₁ ≤ ENNReal.ofReal (2 * (j₂ : ℝ) * π.value) := by
    have h := hN₂ n hn₂ π cY 0 j₂ R (hfarY _ _)
    have e : ((0 : ℤ) : ℝ) + (j₂ : ℝ) = (l₁ : ℝ) := by rw [hj₂R]; simp
    rw [e] at h
    exact h
  have e5 : (I' : ℝ) = (i' : ℝ) + 100 := by rw [hI']; push_cast; ring
  have e0 : (I : ℝ) = (i : ℝ) + 100 := by rw [hI]; push_cast; ring
  rw [← e5, ← e0]
  exact exteriorProjection_assemble F hPF π R cA cX cY cB I k₂ l₁ I' C₁ hC₁ j₁ j₂ hj₁le hj₂le
    (fun c t => (anchorMeans P F hPF p hp hMoment hAtom μ hμ f g n π c t).1) hT1 hT2 hT3 hS1 hS2

end AhlbergHoffman.Strict.Improvement
