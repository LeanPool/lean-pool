/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorTube.Batch
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPFluctuations.Lattice.CorTube.Regional
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import Mathlib.Algebra.Order.Floor.Semiring

/-! Scheduling the cumulative floors in consecutive batches along the chord. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

private theorem corTube_floor_increment_le {d m B : ℕ} (hm : 0 < m)
    (w : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i) (hB : (∑ i, w i) ≤ (B : ℝ) / m)
    {s s' : ℕ} (hss : s ≤ s') (hmss : s' ≤ s + m) :
    ∑ i, (⌊(s' : ℝ) * w i⌋₊ - ⌊(s : ℝ) * w i⌋₊) ≤ B + d := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have h₀ (i : Fin d) : (s : ℝ) * w i ≤ (s' : ℝ) * w i :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hss) (hw i)
  have hc (i : Fin d) :
      ((⌊(s' : ℝ) * w i⌋₊ - ⌊(s : ℝ) * w i⌋₊ : ℕ) : ℝ) ≤ m * w i + 1 := by
    rw [Nat.cast_sub (Nat.floor_mono (h₀ i))]
    have h₁ := Nat.floor_le (mul_nonneg (Nat.cast_nonneg s') (hw i))
    have h₂ := Nat.lt_floor_add_one ((s : ℝ) * w i)
    have h₃ : (s' : ℝ) ≤ s + m := by exact_mod_cast hmss
    have h₄ := mul_le_mul_of_nonneg_right h₃ (hw i)
    linarith only [h₁, h₂, h₄]
  have hsum : (∑ i, ((m : ℝ) * w i + 1)) ≤ (B : ℝ) + d := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [mul_comm (m : ℝ)]
    exact add_le_add_left ((le_div_iff₀ hm').mp hB) _
  exact_mod_cast (Finset.sum_le_sum (fun i _ => hc i)).trans hsum

/-- Multiply the regional probabilities of the scheduled pieces. The endpoint stays within
`d * m` of the end of the chord. -/
theorem corTube_measure_schedule {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    {k : ℤ} {m d B : ℕ} (hm : 0 < m) (z : {z : Vertex 1 // z ≠ 0})
    (u : Fin d → Vertex 1) (hu : ∀ i, u i ∈ corBox k 0 m)
    (w t : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hB : (∑ i, w i) ≤ (B : ℝ) / m)
    (hv : (∑ i, w i • point (u i)) = (corRadius k z.val : ℝ)⁻¹ • point z.val)
    (h : ℝ) (hh : ((B + 2 * d + 1 : ℕ) : ℝ) * m ≤ h) :
    let n (i : Fin d) := ⌊(corRadius k z.val : ℝ) * w i⌋₊
    let x := corTubePosition u n
    corRadius k (x - z.val) ≤ d * m ∧
      (∏ i, P (corTubeSegment k m 0 (u i) (t i)) ^ n i) ≤
        P (corCheapPath (corInternalEdges (corTube k z.val h)) 0 x (∑ i, (n i : ℝ) * t i)) := by
  let ℓ := corRadius k z.val
  let s (j : ℕ) := min (j * m) ℓ
  let n (j : ℕ) (i : Fin d) := ⌊(s j : ℝ) * w i⌋₊
  let x (j : ℕ) := corTubePosition u (n j)
  let A := corInternalEdges (corTube k z.val h)
  let p (i : Fin d) := P (corTubeSegment k m 0 (u i) (t i))
  have hℓ : 0 < (ℓ : ℝ) := by exact_mod_cast corRadius_pos k z.property
  have htrack (j : ℕ) :
      corPointRadius k (point (x j) - ((s j : ℝ) / ℓ) • point z.val) ≤ d * m := by
    simpa only [x, n, hv, smul_smul, div_eq_mul_inv] using
      corTube_floor_position_error u hu w hw hv (Nat.cast_nonneg (s j))
  have hnmono (j : ℕ) (i : Fin d) : n j i ≤ n (j + 1) i := by
    apply Nat.floor_mono
    have hs : s j ≤ s (j + 1) := by dsimp [s]; gcongr; omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (hw i)
  have hbatch (j : ℕ) : ∑ i, (n (j + 1) i - n j i) ≤ B + d := by
    apply corTube_floor_increment_le hm w hw hB
    · dsimp [s]
      gcongr
      omega
    · dsimp [s]
      rw [Nat.add_mul, one_mul]
      omega
  have hprob (j : ℕ) :
      (∏ i, p i ^ n j i) ≤ P (corCheapPath A 0 (x j) (∑ i, (n j i : ℝ) * t i)) := by
    induction j with
    | zero => simp [n, x, s, corTubePosition, corTube_measure_cheapPath_self]
    | succ j ih =>
      let a : Fin d → ℕ := n (j + 1) - n j
      have ha : n (j + 1) = n j + a := funext fun i => by
        exact (Nat.add_sub_of_le (hnmono j i)).symm
      have hx : x (j + 1) = x j + corTubePosition u a := by
        dsimp only [x]
        rw [ha, corTube_position_add]
      have hcost : ∑ i, (n (j + 1) i : ℝ) * t i =
          (∑ i, (n j i : ℝ) * t i) + ∑ i, (a i : ℝ) * t i := by
        simp only [ha, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
      have hprod : ∏ i, p i ^ n (j + 1) i = (∏ i, p i ^ n j i) * ∏ i, p i ^ a i := by
        simp only [ha, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      have hss : (s j : ℝ) / ℓ ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hℓ).mpr (by exact_mod_cast min_le_right (j * m) ℓ)⟩
      have hbox : corInternalEdges (corBox k (x j) (((∑ i, a i) + 1) * m)) ⊆ A := by
        apply corTube_internalEdges_mono
        apply corTube_box_subset hss (htrack j)
        have hbatch' : ((∑ i, a i : ℕ) : ℝ) ≤ (B : ℝ) + d := by exact_mod_cast hbatch j
        push_cast at hh hbatch' ⊢
        nlinarith only [hh, mul_le_mul_of_nonneg_right hbatch' (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      have hprob' := corTube_measure_batch hP u hu t a (x j)
      rw [hx, hcost, hprod]
      refine le_trans ?_ (measure_corTube_cheapPath_append hP Subset.rfl hbox 0 (x j) _ _ _)
      dsimp only [p] at *
      gcongr
  have hfinal : s ℓ = ℓ := by
    apply min_eq_right
    calc ℓ = ℓ * 1 := (mul_one _).symm
      _ ≤ ℓ * m := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hm)
  have hfinalTrack := htrack ℓ
  rw [hfinal, div_self hℓ.ne', one_smul, ← CurvatureVariance.Infra.FPP.point_sub,
    corPointRadius_point] at hfinalTrack
  have hfinalPoint : x ℓ = corTubePosition u (fun i => ⌊(ℓ : ℝ) * w i⌋₊) := by
    simp only [x, n, hfinal]
  refine ⟨by exact_mod_cast (hfinalPoint ▸ hfinalTrack), ?_⟩
  simpa only [hfinalPoint, n, hfinal] using hprob ℓ

end FPPLattice
