/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.FreeFactors.CompactMesh
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.FreeFactors.HitMesh
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitLimit.PackedWindows
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Saddles.ShiftBounds
import Mathlib.Tactic.FieldSimp

/-!
The free reference starts at height zero. The barred reference starts above
the upper hit height, so its height shift always has the sign required by the
pole-free contour bound.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem packedFactors_scaled_floor {δ z : ℝ} (hd : 0 < δ) :
    δ * (⌊z / δ⌋ : ℝ) ≤ z ∧ z < δ * (⌊z / δ⌋ : ℝ) + δ := by
  have hl := (le_div_iff₀ hd).mp (Int.floor_le (z / δ))
  have hu := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (z / δ))
  constructor <;> linarith only [hl, hu]

private theorem packedFactors_shifted_entries {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ b : Fin m → ℝ) (B : ℝ) :
    ∃ A : ℝ, 1 < A ∧ ∀ aF aB : ℝ, A ≤ aF → 0 < aB →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ ε in positiveAtZero,
        ∀ (z β : ℝ) (d : ℕ), β ≤ B →
          let S := ε.val * (d : ℝ)
          let f := Real.exp (aF * min z 0 + 2 * aF * max z 0)
          let g := Real.exp (aB / 2 * β - aB ^ 2 * S)
          (∀ v ∈ Fredholm.thresholdSet b,
            |packedFreeFactor h ε r ξ b z v| ≤ M * f * Real.exp (-aF * (v.2 - b v.1)) /
              packedConjugatingWeight ξ v) ∧
          (∀ u ∈ Fredholm.thresholdSet b,
            |packedHittingFactor h ε r ξ b (z, S, β) u| ≤
              M * g * Real.exp (-(aB / 2) * (u.2 - b u.1)) * packedConjugatingWeight ξ u) := by
  let B' := B + 2
  obtain ⟨K, hK, hbox⟩ := packedFactors_phase_box h r ξ b |B'| 0 (abs_nonneg _) le_rfl
  let A := 2 + 6 * (K + 1) / r.val
  have hA : 1 < A := by
    dsimp [A]
    have h := div_pos (by positivity : 0 < 6 * (K + 1)) r.property
    linarith only [h]
  refine ⟨A, hA, ?_⟩
  intro aF aB haF haB
  have hF : 0 < aF := (zero_lt_one.trans hA).trans_le haF
  have hlarge : 6 * (K + 1) ≤ r.val * aF := by
    have he : r.val * A = 2 * r.val + 6 * (K + 1) := by dsimp [A]; field_simp [r.property.ne']
    refine (show 6 * (K + 1) ≤ r.val * A by rw [he]; exact le_add_of_nonneg_left (mul_nonneg (by
      norm_num) r.property.le)).trans
      (mul_le_mul_of_nonneg_left haF r.property.le)
  obtain ⟨CF, hCF, hfree⟩ := scaledDiscreteAiry_free_shift_bound r K aF hK.le hF hlarge
  obtain ⟨CB, hCB, hbar⟩ := scaledDiscreteAiry_bar_shift_bound r K aB hK.le haB
  let MF := CF * Real.exp aF
  let MB := CB * Real.exp (aB / 2 * (|B'| + 2))
  let M := max MF MB
  have hMF : 0 ≤ MF := by dsimp [MF]; positivity
  have hMB : 0 ≤ MB := by dsimp [MB]; positivity
  have hM : 0 ≤ M := hMF.trans (le_max_left _ _)
  refine ⟨M, hM, ?_⟩
  filter_upwards [hfree, hbar, packedFactors_labels_large h r ξ b 0 le_rfl,
    packedHit_sqrt_mesh_tendsto_zero.eventually_le_const (by norm_num : (0 : ℝ) < 1)]
    with ε hf hg hn hδ z β d hβ
  dsimp only
  let δ := Real.sqrt ε.val
  have hpδ : 0 < δ := Real.sqrt_pos_of_pos ε.property
  have hzero : ⌊(0 : ℝ) / ε.val⌋.toNat = 0 := by simp
  have hN (i : Fin m) : 0 < packedLabel h ε r (ξ i) (b i) := by
    unfold packedLabel
    have hi := (hn i).1
    omega
  let n (i : Fin m) : ℕ+ := ⟨packedLabel h ε r (ξ i) (b i), hN i⟩
  have hNcast (i : Fin m) : ((n i).val : ℤ) = TASEP.observationLabel h ε r (ξ i) (b i) :=
    Int.toNat_of_nonneg (hn i).1.le
  have hcoords (i : Fin m) (t : ℝ) (ht : |t| ≤ |B'|) :
      |airySpatialCoord ε (packedStart h ε t) (packedCell h ε (ξ i) (b i) (b i))| ≤ K ∧
      |airyHeightCoord ε r (n i) (packedStart h ε t) (packedCell h ε (ξ i) (b i) (b i))| ≤ K := by
    have hh := hbox ε hδ i t (b i) 0 (n i) (n i) (hNcast i) ht (by simp)
      le_rfl (abs_nonneg _) (by rw [hzero, add_zero])
    simpa only [hzero, Nat.cast_zero, mul_zero, sub_zero] using hh.2.2
  constructor
  · intro v hv
    let i := v.1
    let j := ⌊(v.2 - b i) / δ⌋.toNat
    let l := ⌊z / δ⌋
    have hc := hcoords i 0 (by rw [abs_zero]; positivity)
    obtain ⟨hj, _, hjhi⟩ := packedFactors_cell_floor h ε (ξ i) (b i) v.2 (le_of_lt hv)
    have hstart : packedStart h ε 0 - l = packedStart h ε z := by
      simp only [packedStart, zero_div, Int.floor_zero, sub_zero, l, δ]
    have hbnd := hf (n i) (packedStart h ε 0) (packedCell h ε (ξ i) (b i) (b i)) hc.1 hc.2 l j
    rw [hstart, ← show packedCell h ε (ξ i) (b i) v.2 =
      packedCell h ε (ξ i) (b i) (b i) - (j : ℤ) from hj] at hbnd
    have hl := (packedFactors_scaled_floor (z := z) hpδ).1
    have hmin := mul_le_mul_of_nonneg_left (min_le_min hl (le_refl (0 : ℝ))) hF.le
    have hmax := mul_le_mul_of_nonneg_left (max_le_max hl (le_refl (0 : ℝ)))
      (show 0 ≤ 2 * aF by positivity)
    have hj' : aF * (v.2 - b i) - aF * δ * (j : ℝ) ≤ aF := by
      have hh : v.2 - b i - δ * (j : ℝ) ≤ 1 := by
        change v.2 - b i < δ * ((j : ℝ) + 1) at hjhi
        nlinarith only [hjhi, hδ]
      nlinarith only [mul_le_mul_of_nonneg_left hh hF.le]
    have he : aF * min (δ * (l : ℝ)) 0 + 2 * aF * max (δ * (l : ℝ)) 0 - aF * δ * (j : ℝ) ≤
        aF + (aF * min z 0 + 2 * aF * max z 0) + -aF * (v.2 - b i) := by
      change δ * (l : ℝ) ≤ z at hl
      change aF * min (δ * (l : ℝ)) 0 ≤ aF * min z 0 at hmin
      change 2 * aF * max (δ * (l : ℝ)) 0 ≤ 2 * aF * max z 0 at hmax
      linarith only [hmin, hmax, hj']
    unfold packedFreeFactor
    dsimp only
    rw [dite_eq_left (hN i), abs_div, abs_of_pos (packedConjugatingWeight_pos ξ v)]
    apply div_le_div_of_nonneg_right _ (packedConjugatingWeight_pos ξ v).le
    refine hbnd.trans ?_
    have he' := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hCF
    rw [Real.exp_add, Real.exp_add, ← mul_assoc, ← mul_assoc] at he'
    exact he'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left MF MB) (Real.exp_nonneg _)) (Real.exp_nonneg _))
  · intro u hu
    let i := u.1
    let j := ⌊(u.2 - b i) / δ⌋.toNat
    let l := ⌊β / δ⌋ - ⌊B' / δ⌋
    unfold packedHittingFactor
    dsimp only
    rw [packedFactors_hit_time_floor]
    by_cases hr : 0 < packedLabel h ε r (ξ i) (b i) - d
    · rw [dite_eq_left hr]
      let n' : ℕ+ := ⟨packedLabel h ε r (ξ i) (b i) - d, hr⟩
      have hrem : n'.val + d = (n i).val := by dsimp [n', n]; omega
      have hl : l ≤ 0 := sub_nonpos.mpr (Int.floor_mono
        (div_le_div_of_nonneg_right (by dsimp [B']; linarith only [hβ]) hpδ.le))
      have hc := hcoords i B' le_rfl
      obtain ⟨hj, _, hjhi⟩ := packedFactors_cell_floor h ε (ξ i) (b i) u.2 (le_of_lt hu)
      have hstart : packedStart h ε B' - l = packedStart h ε β := by
        simp only [packedStart, l, δ]
        ring
      have hbnd := hg (n i) (packedStart h ε B') (packedCell h ε (ξ i) (b i) (b i)) hc.1 hc.2
        d n' hrem l hl j
      rw [hstart, ← show packedCell h ε (ξ i) (b i) u.2 =
        packedCell h ε (ξ i) (b i) (b i) - (j : ℤ) from hj] at hbnd
      have hlβ := (packedFactors_scaled_floor (z := β) hpδ).1
      have hlB := (packedFactors_scaled_floor (z := B') hpδ).2
      have hL : δ * (l : ℝ) ≤ β + |B'| + 1 := by
        dsimp only [l]
        push_cast
        change δ * (⌊β / δ⌋ : ℝ) ≤ β at hlβ
        change B' < δ * (⌊B' / δ⌋ : ℝ) + δ at hlB
        linarith only [hlβ, hlB, hδ, neg_abs_le B']
      have hj' : u.2 - b i - δ * (j : ℝ) ≤ 1 := by
        change u.2 - b i < δ * ((j : ℝ) + 1) at hjhi
        nlinarith only [hjhi, hδ]
      have he : aB * δ * ((l : ℝ) - (j : ℝ)) / 2 - aB ^ 2 * ε.val * (d : ℝ) ≤
          aB / 2 * (|B'| + 2) + (aB / 2 * β - aB ^ 2 * (ε.val * (d : ℝ))) +
            -(aB / 2) * (u.2 - b i) := by
        nlinarith only [mul_le_mul_of_nonneg_left hL (show 0 ≤ aB / 2 by positivity),
          mul_le_mul_of_nonneg_left hj' (show 0 ≤ aB / 2 by positivity)]
      have he' := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hCB
      rw [Real.exp_add, Real.exp_add, ← mul_assoc, ← mul_assoc] at he'
      have he'' := he'.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right MF MB) (Real.exp_nonneg _)) (Real.exp_nonneg _))
      rw [abs_mul, abs_of_pos (packedConjugatingWeight_pos ξ u),
        mul_comm (packedConjugatingWeight ξ u)]
      exact mul_le_mul_of_nonneg_right (hbnd.trans he'') (packedConjugatingWeight_pos ξ u).le
    · rw [dite_eq_right (show ¬ 0 < packedLabel h ε r (ξ u.1) (b u.1) - d from hr), abs_zero]
      exact mul_nonneg (by positivity) (packedConjugatingWeight_pos ξ u).le

theorem packedAiryFactors_shifted_bounds {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ b : Fin m → ℝ) (B : ℝ) :
    ∃ A : ℝ, 1 < A ∧ ∀ aF aB : ℝ, A ≤ aF → 0 < aB →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in positiveAtZero,
        ∀ (z β : ℝ) (d : ℕ), β ≤ B →
          let μ := fredholmMeasure b
          let S := ε.val * (d : ℝ)
          let F := packedFreeFactor h ε r ξ b z
          let G := packedHittingFactor h ε r ξ b (z, S, β)
          let f := Real.exp (aF * min z 0 + 2 * aF * max z 0)
          let g := Real.exp (aB / 2 * β - aB ^ 2 * S)
          MemLp F 2 μ ∧ MemLp G 2 μ ∧
          factorL2 μ F ≤ C * f ∧ factorL2 μ G ≤ C * g ∧
          (∀ v ∈ Fredholm.thresholdSet b,
            |F v| ≤ C * f * Real.exp (-aF * (v.2 - b v.1)) /
              packedConjugatingWeight ξ v) ∧
          (∀ u ∈ Fredholm.thresholdSet b,
            |G u| ≤ C * g * Real.exp (-(aB / 2) * (u.2 - b u.1)) *
              packedConjugatingWeight ξ u) := by
  obtain ⟨A, hA, hentries⟩ := packedFactors_shifted_entries h r ξ b B
  refine ⟨A, hA, fun aF aB haF haB => ?_⟩
  obtain ⟨M, hM, he⟩ := hentries aF aB haF haB
  have hF : 0 < aF := (zero_lt_one.trans hA).trans_le haF
  have hB : 0 < aB / 2 := by positivity
  let NF := factorL2 (fredholmMeasure b) (packedFactorsEnvelope b aF)
  let NB := factorL2 (fredholmMeasure b) (packedFactorsEnvelope b (aB / 2))
  have hNF : 0 ≤ NF := Real.sqrt_nonneg _
  have hNB : 0 ≤ NB := Real.sqrt_nonneg _
  let C := M * (1 + NF + NB)
  have hMC : M ≤ C := le_mul_of_one_le_right hM (by linarith only [hNF, hNB])
  refine ⟨C, hM.trans hMC, ?_⟩
  filter_upwards [he] with ε he z β d hβ
  dsimp only
  let S := ε.val * (d : ℝ)
  let F := packedFreeFactor h ε r ξ b z
  let G := packedHittingFactor h ε r ξ b (z, S, β)
  let f := Real.exp (aF * min z 0 + 2 * aF * max z 0)
  let g := Real.exp (aB / 2 * β - aB ^ 2 * S)
  obtain ⟨hf, hg⟩ := he z β d hβ
  have hf0 : 0 ≤ f := Real.exp_nonneg _
  have hg0 : 0 ≤ g := Real.exp_nonneg _
  have hfE (u) (hu : u ∈ Fredholm.thresholdSet b) : |F u| ≤ (M * f) * packedFactorsEnvelope b aF u
    := by
    have h1 := packedConjugatingWeight_one_le ξ u
    have h2 := h1.trans (packedFactors_weight_le ξ u)
    unfold packedFactorsEnvelope
    rw [← mul_assoc]
    exact ((hf u hu).trans (div_le_self (by positivity) h1)).trans
      (le_mul_of_one_le_right (by positivity) h2)
  have hgE (u) (hu : u ∈ Fredholm.thresholdSet b) : |G u| ≤ (M * g) * packedFactorsEnvelope b (aB /
    2) u := by
    unfold packedFactorsEnvelope
    rw [← mul_assoc]
    exact (hg u hu).trans (mul_le_mul_of_nonneg_left (packedFactors_weight_le ξ u) (by positivity))
  obtain ⟨hfLp, hfL⟩ := packedFactors_norm_of_bound b hF (mul_nonneg hM hf0)
    (packedFreeFactor_measurable h ε r ξ b z) hfE
  obtain ⟨hgLp, hgL⟩ := packedFactors_norm_of_bound b hB (mul_nonneg hM hg0)
    (packedHittingFactor_measurable h ε r ξ b (z, S, β)) hgE
  have hfC : M * NF ≤ C :=
    mul_le_mul_of_nonneg_left (by linarith only [hNB]) hM
  have hgC : M * NB ≤ C :=
    mul_le_mul_of_nonneg_left (by linarith only [hNF]) hM
  refine ⟨hfLp, hgLp, hfL.trans ?_, hgL.trans ?_, fun v hv => (hf v hv).trans ?_,
    fun u hu => (hg u hu).trans ?_⟩
  · change M * f * NF ≤ C * f
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hfC hf0
  · change M * g * NB ≤ C * g
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hgC hg0
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMC hf0) (Real.exp_nonneg _))
      (packedConjugatingWeight_pos ξ v).le
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMC hg0) (Real.exp_nonneg _))
      (packedConjugatingWeight_pos ξ u).le

end KPZDirectedLandscape.KPZFixedPoint
