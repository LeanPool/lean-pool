/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Topology.MetricSpace.Polish
public import LeanPool.TopologyByExample.Theorems.CompleteBiconnectedPart01
public import LeanPool.TopologyByExample.Theorems.CompleteBiconnectedPart05
public import LeanPool.TopologyByExample.Theorems.CompleteBiconnectedPart04
public import LeanPool.TopologyByExample.Theorems.SierpinskiContinuum

/-!
# Complete metric biconnected space theorems (part 6)

Consolidated module combining the following components:
- `CompleteBiconnectedThinSeedFormulaJumps`: Exact endpoints and limits at each completed jump
- `CompleteBiconnectedThinSeedFormulaActual`: The explicit completed rows over Cantor space
- `CompleteBiconnectedThinSeedFormula`: Construction of the completed-row strip data
- `CompleteBiconnectedThinSeedPolishTools`: Polish residual sets and uncountable fibers
- `CompleteBiconnectedThinSeedPolish`: Polishness and fibers of the thin seed
- `CompleteBiconnectedThinSeedDisconnected`: Total disconnectedness of the thin seed
- `CompleteBiconnectedThinSeedGeneric`: Generic fibers and density in the thin seed
- `CompleteBiconnectedThinSeedCrossingInterface`: The generic closed interface of a thin-seed
  coloring

This file was written by Codex (OpenAI's AI model) and Gemini (Google's AI model) working under
the direction of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

/-! ## Exact endpoints and limits at each completed jump -/

noncomputable section
open Set Topology Filter

namespace TopologyByExample.Conj5ThinSeed

variable {ι : Type*}

/-- Erase one weight from a radial series. -/
def eraseWeight (a : ι → ℝ) (j i : ι) : ℝ := by
  classical
  exact if i = j then 0 else a i

/-- Erasing a weight preserves nonnegativity. -/
theorem eraseWeight_nonneg {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (j i : ι) :
    0 ≤ eraseWeight a j i := by
  classical
  by_cases hi : i = j <;> simp [eraseWeight, hi, ha]

/-- Erasing one nonnegative weight preserves summability. -/
theorem summable_eraseWeight {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hs : Summable a) (j : ι) :
    Summable (eraseWeight a j) := by
  classical
  apply hs.of_norm_bounded
  intro i
  by_cases hi : i = j
  · simp [eraseWeight, hi, ha]
  · simp [eraseWeight, hi, Real.norm_eq_abs, abs_of_nonneg (ha i)]

/-- Split a single radial term off the full height transformation. -/
theorem heightTransform_split (z : ι → ℝ × ℝ) {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hs : Summable a) (j : ι) (p : ℝ × ℝ) :
    heightTransform z a p = heightTransform z (eraseWeight a j) p +
      a j * centeredKernel (z j) p := by
  classical
  have hh := (summable_radial_terms z ha hs p).tsum_eq_add_tsum_ite j
  have he : (fun i ↦ eraseWeight a j i * centeredKernel (z i) p) =
      (fun i ↦ if i = j then 0 else a i * centeredKernel (z i) p) := by
    funext i
    simp only [eraseWeight, ite_mul, zero_mul]
  simp only [heightTransform, radialSeries, he]
  rw [hh]
  ring

/-- Erasing a center's own weight leaves its midpoint value unchanged. -/
theorem heightTransform_erase_center (z : ι → ℝ × ℝ) {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hs : Summable a) (j : ι) :
    heightTransform z (eraseWeight a j) (z j) = heightTransform z a (z j) := by
  classical
  rw [heightTransform_split z ha hs j (z j)]
  simp only [centeredKernel, sub_self, radialKernel_zero_right, mul_zero, add_zero]

/-- The remaining series is continuous at a center when the centers are distinct. -/
theorem continuousAt_heightTransform_erase (z : ι → ℝ × ℝ) (hz : Function.Injective z)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hs : Summable a) (j : ι) :
    ContinuousAt (heightTransform z (eraseWeight a j)) (z j) := by
  classical
  apply continuousAt_heightTransform z (eraseWeight_nonneg ha j) (summable_eraseWeight ha hs j)
  intro i
  by_cases hi : i = j
  · exact Or.inl (by simp [eraseWeight, hi])
  · exact Or.inr (fun he ↦ hi (hz he).symm)

/-- The lower endpoint at a center is its midpoint minus the center's weight. -/
theorem lowerHeight_center (z : ι → ℝ × ℝ) (hz : Function.Injective z)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hs : Summable a) (j : ι) :
    lowerHeight z a (z j) = heightTransform z a (z j) - a j := by
  classical
  have hh := (summable_lower_terms z ha hs (z j)).tsum_eq_add_tsum_ite j
  have he : (fun i ↦ if i = j then 0 else a i * completedLower (z i) (z j)) =
      (fun i ↦ eraseWeight a j i * centeredKernel (z i) (z j)) := by
    funext i
    by_cases hi : i = j
    · simp [hi, eraseWeight]
    · have hne : z j ≠ z i := fun he ↦ hi (hz he).symm
      simp [hi, eraseWeight, completedLower, hne]
  unfold lowerHeight
  rw [hh, he]
  have hmid := heightTransform_erase_center z ha hs j
  simp only [heightTransform, radialSeries] at hmid
  simp [completedLower, heightTransform, radialSeries]
  linarith

/-- The upper endpoint at a center is its midpoint plus the center's weight. -/
theorem upperHeight_center (z : ι → ℝ × ℝ) (hz : Function.Injective z)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hs : Summable a) (j : ι) :
    upperHeight z a (z j) = heightTransform z a (z j) + a j := by
  classical
  have hh := (summable_upper_terms z ha hs (z j)).tsum_eq_add_tsum_ite j
  have he : (fun i ↦ if i = j then 0 else a i * completedUpper (z i) (z j)) =
      (fun i ↦ eraseWeight a j i * centeredKernel (z i) (z j)) := by
    funext i
    by_cases hi : i = j
    · simp [hi, eraseWeight]
    · have hne : z j ≠ z i := fun he ↦ hi (hz he).symm
      simp [hi, eraseWeight, completedUpper, hne]
  unfold upperHeight
  rw [hh, he]
  have hmid := heightTransform_erase_center z ha hs j
  simp only [heightTransform, radialSeries] at hmid
  simp [completedUpper, heightTransform, radialSeries]
  linarith

/-- An oriented radial limit gives the corresponding full completed endpoint limit. -/
theorem tendsto_heightTransform_of_radial {X : Type*} (l : Filter X)
    (z : ι → ℝ × ℝ) (hz : Function.Injective z)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hs : Summable a) (j : ι)
    (v : X → ℝ × ℝ) (hv : Tendsto v l (𝓝 (z j))) {s : ℝ}
    (hk : Tendsto (fun x ↦ centeredKernel (z j) (v x)) l (𝓝 s)) :
    Tendsto (fun x ↦ heightTransform z a (v x)) l
      (𝓝 (heightTransform z a (z j) + a j * s)) := by
  classical
  have hr := (continuousAt_heightTransform_erase z hz ha hs j).tendsto.comp hv
  rw [heightTransform_erase_center z ha hs j] at hr
  convert hr.add (hk.const_mul (a j)) using 1
  funext x
  exact heightTransform_split z ha hs j (v x)

/-- Split one completed lower term from its envelope. -/
theorem lowerHeight_split (z : ι → ℝ × ℝ) {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hs : Summable a) (j : ι) (p : ℝ × ℝ) :
    lowerHeight z a p = lowerHeight z (eraseWeight a j) p +
      a j * completedLower (z j) p := by
  classical
  have hh := (summable_lower_terms z ha hs p).tsum_eq_add_tsum_ite j
  have he : (fun i ↦ eraseWeight a j i * completedLower (z i) p) =
      (fun i ↦ if i = j then 0 else a i * completedLower (z i) p) := by
    funext i
    simp only [eraseWeight, ite_mul, zero_mul]
  simp only [lowerHeight, he]
  rw [hh]
  ring

/-- Erasing a jump leaves its lower envelope continuous at the center. -/
theorem continuousAt_lowerHeight_erase (z : ι → ℝ × ℝ) (hz : Function.Injective z)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hs : Summable a) (j : ι) :
    ContinuousAt (lowerHeight z (eraseWeight a j)) (z j) := by
  classical
  apply continuousAt_lowerHeight z (eraseWeight_nonneg ha j) (summable_eraseWeight ha hs j)
  intro i
  by_cases hi : i = j
  · exact Or.inl (by simp [eraseWeight, hi])
  · exact Or.inr (fun he ↦ hi (hz he).symm)

/-- The erased lower envelope equals the midpoint at the erased center. -/
theorem lowerHeight_erase_center (z : ι → ℝ × ℝ) (hz : Function.Injective z)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hs : Summable a) (j : ι) :
    lowerHeight z (eraseWeight a j) (z j) = heightTransform z a (z j) := by
  have h := lowerHeight_split z ha hs j (z j)
  rw [lowerHeight_center z hz ha hs j] at h
  simp [completedLower] at h
  linarith

/-- The lower envelope has the same punctured radial limit as the raw series. -/
theorem tendsto_lowerHeight_of_radial {X : Type*} (l : Filter X)
    (z : ι → ℝ × ℝ) (hz : Function.Injective z)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hs : Summable a) (j : ι)
    (v : X → ℝ × ℝ) (hv : Tendsto v l (𝓝 (z j)))
    (hne : ∀ᶠ x in l, v x ≠ z j) {s : ℝ}
    (hk : Tendsto (fun x ↦ centeredKernel (z j) (v x)) l (𝓝 s)) :
    Tendsto (fun x ↦ lowerHeight z a (v x)) l
      (𝓝 (heightTransform z a (z j) + a j * s)) := by
  have hr := (continuousAt_lowerHeight_erase z hz ha hs j).tendsto.comp hv
  rw [lowerHeight_erase_center z hz ha hs j] at hr
  apply (hr.add (hk.const_mul (a j))).congr'
  filter_upwards [hne] with x hx
  rw [lowerHeight_split z ha hs j (v x), completedLower, ite_eq_right hx]
  rfl

/-- Split one completed upper term from its envelope. -/
theorem upperHeight_split (z : ι → ℝ × ℝ) {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hs : Summable a) (j : ι) (p : ℝ × ℝ) :
    upperHeight z a p = upperHeight z (eraseWeight a j) p +
      a j * completedUpper (z j) p := by
  classical
  have hh := (summable_upper_terms z ha hs p).tsum_eq_add_tsum_ite j
  have he : (fun i ↦ eraseWeight a j i * completedUpper (z i) p) =
      (fun i ↦ if i = j then 0 else a i * completedUpper (z i) p) := by
    funext i
    simp only [eraseWeight, ite_mul, zero_mul]
  simp only [upperHeight, he]
  rw [hh]
  ring

/-- Erasing a jump leaves its upper envelope continuous at the center. -/
theorem continuousAt_upperHeight_erase (z : ι → ℝ × ℝ) (hz : Function.Injective z)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hs : Summable a) (j : ι) :
    ContinuousAt (upperHeight z (eraseWeight a j)) (z j) := by
  classical
  apply continuousAt_upperHeight z (eraseWeight_nonneg ha j) (summable_eraseWeight ha hs j)
  intro i
  by_cases hi : i = j
  · exact Or.inl (by simp [eraseWeight, hi])
  · exact Or.inr (fun he ↦ hi (hz he).symm)

/-- The erased upper envelope equals the midpoint at the erased center. -/
theorem upperHeight_erase_center (z : ι → ℝ × ℝ) (hz : Function.Injective z)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hs : Summable a) (j : ι) :
    upperHeight z (eraseWeight a j) (z j) = heightTransform z a (z j) := by
  have h := upperHeight_split z ha hs j (z j)
  rw [upperHeight_center z hz ha hs j] at h
  simp [completedUpper] at h
  linarith

/-- The upper envelope has the same punctured radial limit as the raw series. -/
theorem tendsto_upperHeight_of_radial {X : Type*} (l : Filter X)
    (z : ι → ℝ × ℝ) (hz : Function.Injective z)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hs : Summable a) (j : ι)
    (v : X → ℝ × ℝ) (hv : Tendsto v l (𝓝 (z j)))
    (hne : ∀ᶠ x in l, v x ≠ z j) {s : ℝ}
    (hk : Tendsto (fun x ↦ centeredKernel (z j) (v x)) l (𝓝 s)) :
    Tendsto (fun x ↦ upperHeight z a (v x)) l
      (𝓝 (heightTransform z a (z j) + a j * s)) := by
  have hr := (continuousAt_upperHeight_erase z hz ha hs j).tendsto.comp hv
  rw [upperHeight_erase_center z hz ha hs j] at hr
  apply (hr.add (hk.const_mul (a j))).congr'
  filter_upwards [hne] with x hx
  rw [upperHeight_split z ha hs j (v x), completedUpper, ite_eq_right hx]
  rfl

end TopologyByExample.Conj5ThinSeed
end

/-! ## The explicit completed rows over Cantor space -/

noncomputable section
open Set Topology Filter

namespace TopologyByExample.Conj5ThinSeed

open Conj5CantorCenters

/-- Cantor space viewed inside the unit interval. -/
def toInterval (x : Horizontal) : BaseInterval :=
  ⟨x.val, cantorSet_subset_unitInterval x.property⟩

/-- The inclusion of Cantor space into the unit interval is continuous. -/
theorem continuous_toInterval : Continuous toInterval :=
  continuous_subtype_val.subtype_mk _

/-- The inclusion into the unit interval is injective. -/
theorem toInterval_injective : Function.Injective toInterval := by
  intro x y h
  exact Subtype.ext (congrArg (fun z : BaseInterval ↦ z.val) h)

/-- A positive summable weight used for both the tilt and the jumps. -/
def actualWeight (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ j / 64

/-- Every prescribed jump has positive weight. -/
theorem actualWeight_pos (j : ℕ) : 0 < actualWeight j :=
  div_pos (pow_pos (by norm_num) _) (by norm_num)

/-- The actual weights are nonnegative. -/
theorem actualWeight_nonneg (j : ℕ) : 0 ≤ actualWeight j := (actualWeight_pos j).le

/-- The total weight is one thirty-second. -/
theorem hasSum_actualWeight : HasSum actualWeight (1 / 32 : ℝ) := by
  change HasSum (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j / 64) (1 / 32 : ℝ)
  convert (hasSum_geometric_of_abs_lt_one (r := (1 / 2 : ℝ)) (by norm_num)).div_const 64 using 1;
    norm_num [actualWeight]

/-- The actual weights are summable. -/
theorem summable_actualWeight : Summable actualWeight := hasSum_actualWeight.summable

/-- The sum of all actual weights. -/
theorem tsum_actualWeight : ∑' j, actualWeight j = (1 / 32 : ℝ) := hasSum_actualWeight.tsum_eq

/-- The flattened family of tilt centers. -/
def actualBase (j : ℕ) : BaseInterval := toInterval (centerFamily (Nat.unpair j))

/-- The chosen continuous increasing tilt on the unit interval. -/
def actualTilt : BaseInterval → ℝ := tilt actualBase actualWeight

/-- The actual tilt is continuous. -/
theorem continuous_actualTilt : Continuous actualTilt :=
  continuous_tilt actualBase actualWeight_nonneg summable_actualWeight

/-- The actual tilt stays in a fixed small interval. -/
theorem abs_actualTilt_le (x : BaseInterval) : |actualTilt x| ≤ (1 / 32 : ℝ) := by
  simpa only [actualTilt, tsum_actualWeight] using
    abs_tilt_le actualBase actualWeight_nonneg summable_actualWeight x

/-- The Cantor-space restriction of the tilt. -/
def cantorTilt (c : Horizontal) : ℝ := actualTilt (toInterval c)

/-- The Cantor-space tilt is continuous. -/
theorem continuous_cantorTilt : Continuous cantorTilt :=
  continuous_actualTilt.comp continuous_toInterval

/-- The singular points of the radial transformation. -/
def actualCenter (j : ℕ) : ℝ × ℝ :=
  (actualBase j, rowHeight (Nat.unpair j).1 + actualTilt (actualBase j))

/-- All actual singular points have distinct horizontal coordinates. -/
theorem actualBase_injective : Function.Injective actualBase := by
  intro i j h
  have hp := centerFamily_injective (toInterval_injective h)
  have h := congrArg (fun p : ℕ × ℕ ↦ Nat.pair p.1 p.2) hp
  simpa using h

/-- The singular points are distinct. -/
theorem actualCenter_injective : Function.Injective actualCenter := by
  intro i j h
  apply actualBase_injective
  exact Subtype.ext (congrArg Prod.fst h)

/-- The input point on a specified row before applying the transformation. -/
def rowInput (n : ℕ) (c : Horizontal) : ℝ × ℝ := (c, rowHeight n + cantorTilt c)

/-- Every input row depends continuously on the horizontal coordinate. -/
theorem continuous_rowInput (n : ℕ) : Continuous (rowInput n) :=
  continuous_subtype_val.prodMk (continuous_const.add continuous_cantorTilt)

/-- A prescribed coordinate lies at its own row's singular point. -/
theorem rowInput_center (j : ℕ × ℕ) :
    rowInput j.1 (centerFamily j) = actualCenter (Nat.pair j.1 j.2) := by
  simp [rowInput, actualCenter, actualBase, cantorTilt, toInterval]

/-- The actual lower row endpoint. -/
def actualLower (n : ℕ) (c : Horizontal) : ℝ :=
  lowerHeight actualCenter actualWeight (rowInput n c)

/-- The actual upper row endpoint. -/
def actualUpper (n : ℕ) (c : Horizontal) : ℝ :=
  upperHeight actualCenter actualWeight (rowInput n c)

/-- The actual midpoint height. -/
def actualMidpoint (j : ℕ × ℕ) : ℝ :=
  heightTransform actualCenter actualWeight (actualCenter (Nat.pair j.1 j.2))

/-- Lower row endpoints are lower semicontinuous. -/
theorem lowerSemicontinuous_actualLower (n : ℕ) : LowerSemicontinuous (actualLower n) :=
  (lowerSemicontinuous_lowerHeight actualCenter actualWeight_nonneg summable_actualWeight).comp
    (continuous_rowInput n)

/-- Upper row endpoints are upper semicontinuous. -/
theorem upperSemicontinuous_actualUpper (n : ℕ) : UpperSemicontinuous (actualUpper n) :=
  (upperSemicontinuous_upperHeight actualCenter actualWeight_nonneg summable_actualWeight).comp
    (continuous_rowInput n)

/-- Actual completed intervals are nonempty. -/
theorem actualLower_le_upper (n : ℕ) (c : Horizontal) : actualLower n c ≤ actualUpper n c :=
  lowerHeight_le_upperHeight actualCenter actualWeight_nonneg summable_actualWeight _

/-- The exact lower endpoint of an actual jump. -/
theorem actualLower_center (j : ℕ × ℕ) :
    actualLower j.1 (centerFamily j) = actualMidpoint j - actualWeight (Nat.pair j.1 j.2) := by
  unfold actualLower
  rw [rowInput_center]
  exact lowerHeight_center actualCenter actualCenter_injective actualWeight_nonneg
    summable_actualWeight _

/-- The exact upper endpoint of an actual jump. -/
theorem actualUpper_center (j : ℕ × ℕ) :
    actualUpper j.1 (centerFamily j) = actualMidpoint j + actualWeight (Nat.pair j.1 j.2) := by
  unfold actualUpper
  rw [rowInput_center]
  exact upperHeight_center actualCenter actualCenter_injective actualWeight_nonneg
    summable_actualWeight _

/-- A row input can equal a center only at one of its own coordinates. -/
theorem rowInput_eq_center_iff (n : ℕ) (c : Horizontal) (j : ℕ) :
    rowInput n c = actualCenter j ↔
      n = (Nat.unpair j).1 ∧ c = centerFamily (Nat.unpair j) := by
  constructor
  · intro h
    have hc : c = centerFamily (Nat.unpair j) := Subtype.ext (congrArg Prod.fst h)
    refine ⟨?_, hc⟩
    have ht := congrArg Prod.snd h
    dsimp [rowInput, actualCenter, actualBase, cantorTilt, toInterval] at ht
    rw [hc] at ht
    exact rowHeight_injective (add_right_cancel ht)
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Away from a row's own prescribed coordinates its interval is a singleton. -/
theorem actual_singleton_fiber (n : ℕ) (c : Horizontal)
    (hc : c ∉ range (fun k ↦ centerFamily (n, k))) : actualLower n c = actualUpper n c := by
  have hne : ∀ j, rowInput n c ≠ actualCenter j := by
    intro j hj
    obtain ⟨hn, he⟩ := (rowInput_eq_center_iff n c j).mp hj
    exact hc ⟨(Nat.unpair j).2, by rw [hn, he]⟩
  exact (lowerHeight_eq_of_ne actualCenter actualWeight hne).trans
    (upperHeight_eq_of_ne actualCenter actualWeight hne).symm

/-- Every actual row is compact. -/
theorem compact_actual_band (n : ℕ) : IsCompact (band (actualLower n) (actualUpper n)) := by
  let : CompactSpace Horizontal := isCompact_iff_compactSpace.mp isCompact_cantorSet
  exact isCompact_completedRow continuous_subtype_val continuous_cantorTilt actualCenter
    actualWeight_nonneg summable_actualWeight (fun c ↦ abs_actualTilt_le (toInterval c)) _

/-- Different actual completed rows are disjoint. -/
theorem disjoint_actual_band : Pairwise (fun n m ↦ Disjoint
    (band (actualLower n) (actualUpper n)) (band (actualLower m) (actualUpper m))) := by
  intro n m hnm
  exact disjoint_completedRows Subtype.val cantorTilt actualCenter actualWeight_nonneg
    summable_actualWeight (fun h ↦ hnm (rowHeight_injective h))

/-- Every actual row has vertical oscillation at most one. -/
theorem actual_vertical_bound (n : ℕ) (p : Ambient)
    (hp : p ∈ band (actualLower n) (actualUpper n)) (q : Ambient)
    (hq : q ∈ band (actualLower n) (actualUpper n)) : dist p.2 q.2 ≤ 1 := by
  have h := completedRow_vertical_bound Subtype.val cantorTilt actualCenter actualWeight_nonneg
    summable_actualWeight (fun c ↦ abs_actualTilt_le (toInterval c)) (rowHeight n) hp hq
  rw [tsum_actualWeight] at h
  linarith

/-- Every vertical interval meets one of the actual completed rows. -/
theorem actual_vertical_dense (c : Horizontal) (a b : ℝ) (hab : a < b) :
    ∃ n t, t ∈ Ioo a b ∧ (c, t) ∈ band (actualLower n) (actualUpper n) := by
  have hq : DenseRange (fun n ↦ rowHeight n + cantorTilt c) :=
    (Homeomorph.addRight (cantorTilt c)).surjective.denseRange.comp rowHeight_dense
      (Homeomorph.addRight (cantorTilt c)).continuous
  apply completed_vertical_dense actualCenter actualWeight_nonneg summable_actualWeight
    (c : ℝ) (fun n ↦ rowHeight n + cantorTilt c) hq ?_ hab
  intro j hj
  have hc : centerFamily (Nat.unpair j) = c := Subtype.ext hj
  exact ⟨(Nat.unpair j).1, by simp [actualCenter, actualBase, cantorTilt, hc]⟩

end TopologyByExample.Conj5ThinSeed
end

/-! ## Construction of the completed-row strip data -/

noncomputable section
open Set Topology Filter

namespace TopologyByExample.Conj5ThinSeed

open Conj5CantorCenters

/-- Every chosen coordinate is a left accumulation point in Cantor space. -/
theorem actual_left_accumulation (j : ℕ × ℕ) :
    centerFamily j ∈ closure (Iio (centerFamily j)) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨c, hc₁, hc₂⟩ := MillerPlane.exists_cantor_between_left (centerFamily_regular j)
    (show (centerFamily j : ℝ) - ε < centerFamily j by linarith)
  refine ⟨c, hc₂, ?_⟩
  change |(centerFamily j : ℝ) - c| < ε
  rw [abs_of_pos (sub_pos.mpr hc₂)]
  linarith

/-- Every chosen coordinate is a right accumulation point in Cantor space. -/
theorem actual_right_accumulation (j : ℕ × ℕ) :
    centerFamily j ∈ closure (Ioi (centerFamily j)) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨c, hc₁, hc₂⟩ := MillerPlane.exists_cantor_between_right (centerFamily_regular j)
    (show (centerFamily j : ℝ) < centerFamily j + ε by linarith)
  refine ⟨c, hc₁, ?_⟩
  change |(centerFamily j : ℝ) - c| < ε
  rw [abs_of_neg (sub_neg.mpr hc₁)]
  linarith

/-- The interval inclusion preserves left-hand approach filters. -/
theorem tendsto_toInterval_left (c : Horizontal) :
    Tendsto toInterval (𝓝[Iio c] c) (𝓝[Iio (toInterval c)] (toInterval c)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨continuous_toInterval.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
  exact self_mem_nhdsWithin

/-- The interval inclusion preserves right-hand approach filters. -/
theorem tendsto_toInterval_right (c : Horizontal) :
    Tendsto toInterval (𝓝[Ioi c] c) (𝓝[Ioi (toInterval c)] (toInterval c)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨continuous_toInterval.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
  exact self_mem_nhdsWithin

/-- The own radial term approaches minus one from the left of its Cantor center. -/
theorem actual_radial_left (j : ℕ × ℕ) :
    Tendsto (fun c ↦ centeredKernel (actualCenter (Nat.pair j.1 j.2)) (rowInput j.1 c))
      (𝓝[Iio (centerFamily j)] (centerFamily j)) (𝓝 (-1)) := by
  have h := tendsto_radial_tilt_left actualBase actualWeight_nonneg summable_actualWeight
    (Nat.pair j.1 j.2) (actualWeight_pos _)
  have hi := tendsto_toInterval_left (centerFamily j)
  have he : actualBase (Nat.pair j.1 j.2) = toInterval (centerFamily j) := by
    simp [actualBase]
  rw [he] at h
  simpa [Function.comp_def, centeredKernel, rowInput, actualCenter, actualBase,
    cantorTilt, actualTilt, toInterval] using h.comp hi

/-- The own radial term approaches one from the right of its Cantor center. -/
theorem actual_radial_right (j : ℕ × ℕ) :
    Tendsto (fun c ↦ centeredKernel (actualCenter (Nat.pair j.1 j.2)) (rowInput j.1 c))
      (𝓝[Ioi (centerFamily j)] (centerFamily j)) (𝓝 1) := by
  have h := tendsto_radial_tilt_right actualBase actualWeight_nonneg summable_actualWeight
    (Nat.pair j.1 j.2) (actualWeight_pos _)
  have hi := tendsto_toInterval_right (centerFamily j)
  have he : actualBase (Nat.pair j.1 j.2) = toInterval (centerFamily j) := by
    simp [actualBase]
  rw [he] at h
  simpa [Function.comp_def, centeredKernel, rowInput, actualCenter, actualBase,
    cantorTilt, actualTilt, toInterval] using h.comp hi

/-- Both actual row endpoints approach the lower jump endpoint from the left. -/
theorem actual_left_limit (j : ℕ × ℕ) :
    Tendsto (fun c ↦ (actualLower j.1 c, actualUpper j.1 c))
      (𝓝[Iio (centerFamily j)] (centerFamily j))
      (𝓝 (actualLower j.1 (centerFamily j), actualLower j.1 (centerFamily j))) := by
  have hv : Tendsto (rowInput j.1) (𝓝[Iio (centerFamily j)] (centerFamily j))
      (𝓝 (actualCenter (Nat.pair j.1 j.2))) := by
    rw [← rowInput_center]
    exact (continuous_rowInput j.1).continuousAt.mono_left nhdsWithin_le_nhds
  have hne : ∀ᶠ c in 𝓝[Iio (centerFamily j)] (centerFamily j),
      rowInput j.1 c ≠ actualCenter (Nat.pair j.1 j.2) := by
    filter_upwards [self_mem_nhdsWithin] with c hc
    intro he
    have hec := ((rowInput_eq_center_iff _ _ _).mp he).2
    simp only [Nat.unpair_pair] at hec
    exact hc.ne (congrArg Subtype.val hec)
  have hL := tendsto_lowerHeight_of_radial _ actualCenter actualCenter_injective
    actualWeight_nonneg summable_actualWeight _ _ hv hne (actual_radial_left j)
  have hU := tendsto_upperHeight_of_radial _ actualCenter actualCenter_injective
    actualWeight_nonneg summable_actualWeight _ _ hv hne (actual_radial_left j)
  rw [actualLower_center]
  simpa only [actualLower, actualUpper, actualMidpoint, mul_neg_one,
    ← sub_eq_add_neg] using hL.prodMk_nhds hU

/-- Both actual row endpoints approach the upper jump endpoint from the right. -/
theorem actual_right_limit (j : ℕ × ℕ) :
    Tendsto (fun c ↦ (actualLower j.1 c, actualUpper j.1 c))
      (𝓝[Ioi (centerFamily j)] (centerFamily j))
      (𝓝 (actualUpper j.1 (centerFamily j), actualUpper j.1 (centerFamily j))) := by
  have hv : Tendsto (rowInput j.1) (𝓝[Ioi (centerFamily j)] (centerFamily j))
      (𝓝 (actualCenter (Nat.pair j.1 j.2))) := by
    rw [← rowInput_center]
    exact (continuous_rowInput j.1).continuousAt.mono_left nhdsWithin_le_nhds
  have hne : ∀ᶠ c in 𝓝[Ioi (centerFamily j)] (centerFamily j),
      rowInput j.1 c ≠ actualCenter (Nat.pair j.1 j.2) := by
    filter_upwards [self_mem_nhdsWithin] with c hc
    intro he
    have hec := ((rowInput_eq_center_iff _ _ _).mp he).2
    simp only [Nat.unpair_pair] at hec
    exact hc.ne' (congrArg Subtype.val hec)
  have hL := tendsto_lowerHeight_of_radial _ actualCenter actualCenter_injective
    actualWeight_nonneg summable_actualWeight _ _ hv hne (actual_radial_right j)
  have hU := tendsto_upperHeight_of_radial _ actualCenter actualCenter_injective
    actualWeight_nonneg summable_actualWeight _ _ hv hne (actual_radial_right j)
  rw [actualUpper_center]
  simpa only [actualLower, actualUpper, actualMidpoint, mul_one]
    using hL.prodMk_nhds hU

/-- The concrete strip data constructed from the explicit summable radial formula. -/
def actualStripData : StripData where
  lower := actualLower
  upper := actualUpper
  lower_semicontinuous := lowerSemicontinuous_actualLower
  upper_semicontinuous := upperSemicontinuous_actualUpper
  lower_le_upper := actualLower_le_upper
  compact_band := compact_actual_band
  disjoint_band := disjoint_actual_band
  coordinate := centerFamily
  coordinate_injective := centerFamily_injective
  dense_coordinate := centerFamily_dense_row
  left_accumulation := actual_left_accumulation
  right_accumulation := actual_right_accumulation
  midpoint := actualMidpoint
  lower_lt_midpoint := by
    intro j
    rw [actualLower_center]
    exact sub_lt_self _ (actualWeight_pos _)
  midpoint_lt_upper := by
    intro j
    rw [actualUpper_center]
    exact lt_add_of_pos_right _ (actualWeight_pos _)
  singleton_fiber := actual_singleton_fiber
  left_limit := actual_left_limit
  right_limit := actual_right_limit
  vertical_bound := actual_vertical_bound
  vertical_dense := actual_vertical_dense

/-- The geometric completed-row assumptions are realized by an explicit construction. -/
theorem nonempty_stripData : Nonempty StripData := ⟨actualStripData⟩

end TopologyByExample.Conj5ThinSeed
end

/-! ## Polish residual sets and uncountable fibers -/

noncomputable section
open Set Topology TopologicalSpace Function

namespace TopologyByExample.Conj5ThinSeed

variable {X : Type*} [MetricSpace X]

/-- Discrete subsets of metric spaces are G-delta. -/
theorem isGδ_of_isDiscrete {S : Set X} (hS : IsDiscrete S) : IsGδ S := by
  obtain ⟨U, Z, hU, hZ, rfl⟩ := hS.isLocallyClosed
  exact hU.isGδ.inter hZ.isGδ

/-- Removing the nonmidpoint part of countably many closed rows leaves a G-delta. -/
theorem isGδ_residual {ι : Type*} [Countable ι] (D M : ι → Set X)
    (hD : ∀ i, IsClosed (D i)) (hM : ∀ i, IsDiscrete (M i)) :
    IsGδ (⋃ i, D i \ M i)ᶜ := by
  rw [compl_iUnion]
  apply IsGδ.iInter
  intro i
  rw [compl_sdiff]
  exact (isGδ_of_isDiscrete (hM i)).union (hD i).isOpen_compl.isGδ

/-- Thinning a G-delta residual to one port on selected fibers preserves G-delta. -/
theorem isGδ_thinned {Y Ω F : Set X} (hY : IsGδ Y) (hΩ : IsOpen Ω)
    (hF : IsDiscrete F) {C : Type*} [TopologicalSpace C] [T1Space C]
    (p : X → C) (hp : Continuous p) {B : Set C} (hB : B.Countable) :
    IsGδ (F ∪ ((Y ∩ Ω) \ p ⁻¹' B)) := by
  apply (isGδ_of_isDiscrete hF).union
  rw [sdiff_eq]
  apply (hY.inter hΩ.isGδ).inter
  have he : (p ⁻¹' B)ᶜ = ⋂ b ∈ B, (p ⁻¹' {b})ᶜ := by
    ext x
    simp only [mem_compl_iff, mem_preimage, mem_iInter, mem_singleton_iff]
    exact ⟨fun h b hb he ↦ h (he ▸ hb), fun h hb ↦ h (p x) hb rfl⟩
  rw [he]
  exact IsGδ.biInter hB fun b _ ↦ (isClosed_singleton.preimage hp).isOpen_compl.isGδ

variable {ι : Type*} [Countable ι]

/-- A nondegenerate continuum has uncountably many points outside disjoint proper closed pieces. -/
theorem not_countable_residual {C : Set X} (hCc : IsCompact C) (hCp : IsPreconnected C)
    (hCn : ¬C.Subsingleton) (F : ι → Set X) (hF : ∀ i, IsClosed (F i))
    (hdis : Pairwise (Disjoint on F)) (hproper : ∀ i, ¬C ⊆ F i) :
    ¬(C \ ⋃ i, F i).Countable := by
  intro hR
  let R := C \ ⋃ i, F i
  let : Countable R := hR.to_subtype
  let G : ι ⊕ R → Set X := Sum.elim F (fun x ↦ {x.val})
  have hGc (i : ι ⊕ R) : IsClosed (G i) := by
    cases i with
    | inl i => exact hF i
    | inr x => exact isClosed_singleton
  have hGd : Pairwise (Disjoint on G) := by
    intro i j hij
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hdis (fun he ↦ hij (congrArg Sum.inl he))
      | inr y =>
        apply disjoint_left.mpr
        rintro z hz rfl
        exact y.property.2 (mem_iUnion.mpr ⟨i, hz⟩)
    | inr x =>
      cases j with
      | inl j =>
        apply disjoint_left.mpr
        rintro z rfl hz
        exact x.property.2 (mem_iUnion.mpr ⟨j, hz⟩)
      | inr y =>
        apply disjoint_left.mpr
        rintro z rfl hz
        apply hij
        exact congrArg Sum.inr (Subtype.ext hz)
  have hCG : C ⊆ ⋃ i, G i := by
    intro x hx
    by_cases hf : x ∈ ⋃ i, F i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hf
      exact mem_iUnion.mpr ⟨Sum.inl i, hi⟩
    · exact mem_iUnion.mpr ⟨Sum.inr ⟨x, hx, hf⟩, rfl⟩
  have hsingle := hCp.subsingleton_setOf_inter_nonempty hGc hGd hCc hCG
  obtain ⟨x, hx, _, _, _⟩ := not_subsingleton_iff.mp hCn
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hCG hx)
  have hCGi : C ⊆ G i := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hCG hy)
    have he : j = i := hsingle ⟨y, hy, hj⟩ ⟨x, hx, hi⟩
    exact he ▸ hj
  cases i with
  | inl i => exact hproper i hCGi
  | inr x => exact hCn fun y hy z hz ↦ (hCGi hy).trans (hCGi hz).symm

end TopologyByExample.Conj5ThinSeed
end

/-! ## Polishness and fibers of the thin seed -/

noncomputable section
open Set Topology TopologicalSpace Filter

namespace TopologyByExample.Conj5ThinSeed.StripData

variable (d : StripData)

/-- The midpoint set of each completed row is discrete in the ambient space. -/
theorem isDiscrete_ports (n : ℕ) : IsDiscrete (d.ports n) := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  rintro p ⟨k, rfl⟩
  let c := d.coordinate (n, k)
  let t := d.midpoint (n, k)
  obtain ⟨a, hla, hat⟩ := exists_between (d.lower_lt_midpoint (n, k))
  obtain ⟨b, htb, hbu⟩ := exists_between (d.midpoint_lt_upper (n, k))
  have hLt : Tendsto (d.upper n) (𝓝[Iio c] c) (𝓝 (d.lower n c)) :=
    (d.left_limit (n, k)).snd_nhds
  have hRt : Tendsto (d.lower n) (𝓝[Ioi c] c) (𝓝 (d.upper n c)) :=
    (d.right_limit (n, k)).fst_nhds
  have hL : {x | d.upper n x < a} ∈ 𝓝[Iio c] c :=
    hLt.eventually (Iio_mem_nhds hla)
  have hR : {x | b < d.lower n x} ∈ 𝓝[Ioi c] c :=
    hRt.eventually (Ioi_mem_nhds hbu)
  obtain ⟨L, hLnh, hLsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hL
  obtain ⟨R, hRnh, hRsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hR
  obtain ⟨V, hVsub, hVo, hcV⟩ := mem_nhds_iff.mp (inter_mem hLnh hRnh)
  refine ⟨V ×ˢ Ioo a b, hVo.prod isOpen_Ioo, ?_⟩
  ext p
  constructor
  · rintro ⟨hpV, l, rfl⟩
    have hc : d.coordinate (n, l) = c := by
      rcases lt_trichotomy (d.coordinate (n, l)) c with hlt | he | hgt
      · have hu := hLsub ⟨(hVsub hpV.1).1, hlt⟩
        have hm := d.midpoint_lt_upper (n, l)
        exact False.elim ((not_lt_of_gt hpV.2.1) (hm.trans hu))
      · exact he
      · have hl := hRsub ⟨(hVsub hpV.1).2, hgt⟩
        have hm := d.lower_lt_midpoint (n, l)
        exact False.elim ((not_lt_of_gt hpV.2.2) (hl.trans hm))
    have hlk : l = k := congrArg Prod.snd (d.coordinate_injective hc)
    simp only [hlk, mem_singleton_iff]
  · rintro rfl
    exact ⟨⟨hcV, hat, htb⟩, k, rfl⟩

/-- The full residual strip is G-delta. -/
theorem isGδ_strip : IsGδ d.strip :=
  isGδ_residual d.row d.ports (fun n ↦ (d.compact_band n).isClosed) d.isDiscrete_ports

/-- The region strictly above the boundary row is open. -/
theorem isOpen_upperDomain : IsOpen d.upperDomain := by
  have h := (d.upper_semicontinuous 0).IsClosed_hypograph.isOpen_compl
  simpa only [compl_ofPred, not_le, upperDomain] using h

/-- The actual thinned upper seed is G-delta in the ambient product. -/
theorem isGδ_thin : IsGδ d.thin :=
  isGδ_thinned d.isGδ_strip d.isOpen_upperDomain (d.isDiscrete_ports 0)
    Prod.fst continuous_fst (countable_range _)

instance : PolishSpace d.Space := by
  have : PolishSpace Horizontal := isClosed_cantorSet.polishSpace
  exact d.isGδ_thin.polishSpace

/-- The boundary row intersects the thin seed exactly in its ports. -/
theorem thin_inter_boundary_row : d.thin ∩ d.row 0 = d.ports 0 := by
  ext x
  constructor
  · rintro ⟨hx, hxrow⟩
    rcases hx with hx | hx
    · exact hx
    · exact False.elim ((not_lt_of_ge hxrow.2) hx.1.2)
  · rintro ⟨k, rfl⟩
    exact ⟨d.boundary_port_mem_thin k, d.port_mem_row (0, k)⟩

/-- The boundary-port inclusion has exactly the ambient boundary-port trace as its range. -/
theorem range_boundaryPort : range d.boundaryPort =
    (Subtype.val : d.Space → Ambient) ⁻¹' d.ports 0 := by
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, rfl⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, Subtype.ext hk⟩

/-- The boundary ports form a closed subset of the thin seed. -/
theorem isClosed_boundaryPorts : IsClosed (range d.boundaryPort) := by
  have he : range d.boundaryPort = (Subtype.val : d.Space → Ambient) ⁻¹' d.row 0 := by
    rw [d.range_boundaryPort]
    ext x
    constructor
    · intro hx
      exact (d.thin_inter_boundary_row.symm ▸ hx).2
    · intro hx
      exact d.thin_inter_boundary_row ▸ ⟨x.property, hx⟩
  rw [he]
  exact (d.compact_band 0).isClosed.preimage continuous_subtype_val

/-- The boundary ports are discrete in the thin seed. -/
theorem isDiscrete_boundaryPorts : IsDiscrete (range d.boundaryPort) := by
  rw [d.range_boundaryPort]
  exact (d.isDiscrete_ports 0).preimage continuous_subtype_val.continuousOn Subtype.val_injective

/-- The boundary-port inclusion is injective. -/
theorem boundaryPort_injective : Function.Injective d.boundaryPort := by
  intro k l he
  exact congrArg Prod.snd (d.coordinate_injective
    (congrArg (fun x : d.Space ↦ x.val.1) he))

/-- Every vertical interval of length greater than one has uncountably many points off the rows. -/
theorem not_countable_vertical_residual (c : Horizontal) {a b : ℝ} (hab : 1 < b - a) :
    ¬(Icc a b \ ⋃ n, {t : ℝ | (c, t) ∈ d.row n}).Countable := by
  apply not_countable_residual isCompact_Icc isPreconnected_Icc
  · intro h
    have ha : a ∈ Icc a b := ⟨le_rfl, by linarith⟩
    have hb : b ∈ Icc a b := ⟨by linarith, le_rfl⟩
    have he := h ha hb
    linarith
  · intro n
    exact (d.compact_band n).isClosed.preimage (continuous_const.prodMk continuous_id)
  · intro n m hnm
    exact (d.disjoint_band hnm).preimage (fun t : ℝ ↦ (c, t))
  · intro n hn
    have ha : (c, a) ∈ d.row n := hn ⟨le_rfl, by linarith⟩
    have hb : (c, b) ∈ d.row n := hn ⟨by linarith, le_rfl⟩
    have hh := d.vertical_bound n (c, a) ha (c, b) hb
    rw [Real.dist_eq] at hh
    have : b - a ≤ 1 := (le_abs_self (b - a)).trans (by simpa [abs_sub_comm] using hh)
    linarith

/-- Every nonport coordinate has uncountably many points in the thinned seed. -/
theorem not_countable_thin_fiber {c : Horizontal} (hc : c ∉ d.boundaryCoordinates) :
    ¬{t : ℝ | (c, t) ∈ d.thin}.Countable := by
  intro h
  apply d.not_countable_vertical_residual c
    (a := d.upper 0 c + 1) (b := d.upper 0 c + 3) (by linarith)
  apply h.mono
  intro t ht
  right
  refine ⟨⟨?_, ?_⟩, hc⟩
  · intro hdel
    obtain ⟨n, hn, _⟩ := mem_iUnion.mp hdel
    exact ht.2 (mem_iUnion.mpr ⟨n, hn⟩)
  · change d.upper 0 c < t
    linarith [ht.1.1]

/-- Finitely many deleted points cannot exhaust a nonport vertical fiber. -/
theorem exists_thin_fiber_avoiding {c : Horizontal} (hc : c ∉ d.boundaryCoordinates)
    {F : Set Ambient} (hF : F.Finite) : ∃ t, (c, t) ∈ d.thin ∧ (c, t) ∉ F := by
  by_contra h
  push Not at h
  apply d.not_countable_thin_fiber hc
  have hcnt : (Prod.snd '' F).Countable := (hF.image Prod.snd).countable
  apply hcnt.mono
  intro t ht
  exact ⟨(c, t), h t ht, rfl⟩

/-- The coordinate map of the actual thin seed is onto. -/
theorem projection_surjective : Function.Surjective d.projection := by
  intro c
  by_cases hc : c ∈ d.boundaryCoordinates
  · obtain ⟨k, rfl⟩ := hc
    exact ⟨d.boundaryPort k, rfl⟩
  · obtain ⟨t, ht, _⟩ := d.exists_thin_fiber_avoiding hc finite_empty
    exact ⟨⟨(c, t), ht⟩, rfl⟩

end TopologyByExample.Conj5ThinSeed.StripData
end

/-! ## Total disconnectedness of the thin seed -/

noncomputable section
open Set Topology TopologicalSpace

namespace TopologyByExample.Conj5ThinSeed.StripData

variable (d : StripData)

/-- A strip point on a row is one of that row's retained ports. -/
theorem mem_ports_of_mem_strip_row {p : Ambient} (hp : p ∈ d.strip) {n : ℕ}
    (hn : p ∈ d.row n) : p ∈ d.ports n := by
  by_contra hm
  exact hp (mem_iUnion.mpr ⟨n, hn, hm⟩)

/-- No nontrivial vertical interval lies in the residual strip. -/
theorem not_vertical_interval_subset (c : Horizontal) {a b : ℝ} (hab : a < b) :
    ¬(fun t : ℝ ↦ (c, t)) '' Icc a b ⊆ d.strip := by
  intro hsub
  obtain ⟨n, t, ht, htn⟩ := d.vertical_dense c a b hab
  have htS : (c, t) ∈ d.strip := hsub ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
  obtain ⟨k, hkt⟩ := d.mem_ports_of_mem_strip_row htS htn
  have hc : d.coordinate (n, k) = c := congrArg Prod.fst hkt
  have hmid : d.midpoint (n, k) = t := congrArg Prod.snd hkt
  have hlow : d.lower n c < t := by
    simpa only [hc, hmid] using d.lower_lt_midpoint (n, k)
  obtain ⟨s, hls, hst⟩ := exists_between (max_lt ht.1 hlow)
  have hsa : a < s := (le_max_left _ _).trans_lt hls
  have hsl : d.lower n c < s := (le_max_right _ _).trans_lt hls
  have hsS : (c, s) ∈ d.strip := hsub ⟨s, ⟨hsa.le, (hst.trans ht.2).le⟩, rfl⟩
  have hsn : (c, s) ∈ d.row n := ⟨hsl.le, hst.le.trans htn.2⟩
  obtain ⟨l, hls⟩ := d.mem_ports_of_mem_strip_row hsS hsn
  have hlk : l = k := congrArg Prod.snd
    (d.coordinate_injective ((congrArg Prod.fst hls).trans hc.symm))
  have hst' : t = s := hmid.symm.trans (by simpa only [hlk, port] using congrArg Prod.snd hls)
  exact (ne_of_lt hst) hst'.symm

/-- The full residual strip is totally disconnected. -/
theorem isTotallyDisconnected_strip : IsTotallyDisconnected d.strip := by
  have : TotallyDisconnectedSpace Horizontal :=
    cantorSetHomeomorphNatToBool.symm.totallyDisconnectedSpace
  intro S hSS hS x hx y hy
  have hfst : (Prod.fst '' S).Subsingleton :=
    (hS.image Prod.fst continuous_fst.continuousOn).subsingleton
  have hxy : x.1 = y.1 := hfst (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  have hcoord (z : Ambient) (hz : z ∈ S) : z.1 = x.1 :=
    hfst (mem_image_of_mem _ hz) (mem_image_of_mem _ hx)
  have hI := (hS.image Prod.snd continuous_snd.continuousOn).ordConnected
  have hvertical {a b : ℝ} (ha : a ∈ Prod.snd '' S) (hb : b ∈ Prod.snd '' S) :
      (fun t : ℝ ↦ (x.1, t)) '' Icc a b ⊆ d.strip := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨z, hz, hzt⟩ := hI.out ha hb ht
    have he : z = (x.1, t) := Prod.ext (hcoord z hz) hzt
    change (x.1, t) ∈ d.strip
    rw [← he]
    exact hSS hz
  apply Prod.ext hxy
  rcases lt_trichotomy x.2 y.2 with hlt | he | hgt
  · exact False.elim (d.not_vertical_interval_subset x.1 hlt
      (hvertical (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)))
  · exact he
  · exact False.elim (d.not_vertical_interval_subset x.1 hgt
      (hvertical (mem_image_of_mem _ hy) (mem_image_of_mem _ hx)))

instance : TotallyDisconnectedSpace d.Space :=
  totallyDisconnectedSpace_subtype_iff.mpr
    (fun S hS ↦ d.isTotallyDisconnected_strip S (hS.trans d.thin_subset_strip))

end TopologyByExample.Conj5ThinSeed.StripData
end

/-! ## Generic fibers and density in the thin seed -/

noncomputable section
open Set Topology TopologicalSpace Filter

namespace TopologyByExample.Conj5ThinSeed.StripData

variable (d : StripData)

/-- Actual residual points with generic horizontal coordinates in the upper domain. -/
def genericPoints (F : Set Ambient) : Set Ambient := d.strip ∩ d.genericDomain F

/-- The nongeneric coordinates are countable for any countable deleted set. -/
theorem countable_compl_genericCoordinates {F : Set Ambient} (hF : F.Countable) :
    (d.genericCoordinates F)ᶜ.Countable := by
  simpa only [genericCoordinates, exceptional, compl_compl] using
    (countable_range d.coordinate).union (hF.image Prod.fst)

/-- Generic coordinates form a G-delta set. -/
theorem isGδ_genericCoordinates {F : Set Ambient} (hF : F.Countable) :
    IsGδ (d.genericCoordinates F) := by
  simpa only [compl_compl] using (d.countable_compl_genericCoordinates hF).isGδ_compl

/-- Generic coordinates are dense in the Cantor base. -/
theorem dense_genericCoordinates {F : Set Ambient} (hF : F.Countable) :
    Dense (d.genericCoordinates F) := by
  apply dense_iff_inter_open.mpr
  intro U hU hUn
  obtain ⟨x, hxU, hx⟩ := Conj5CantorCenters.exists_cantor_point_avoiding_countable
    (d.countable_compl_genericCoordinates hF) hU hUn
  exact ⟨x, hxU, by simpa only [mem_compl_iff, not_not] using hx⟩

/-- The generic upper domain is G-delta in the ambient product. -/
theorem isGδ_genericDomain {F : Set Ambient} (hF : F.Countable) :
    IsGδ (d.genericDomain F) :=
  d.isOpen_upperDomain.isGδ.inter ((d.isGδ_genericCoordinates hF).preimage continuous_fst)

/-- The generic upper domain is a Polish space. -/
theorem polishSpace_genericDomain {F : Set Ambient} (hF : F.Countable) :
    PolishSpace (d.genericDomain F) := by
  have : PolishSpace Horizontal := isClosed_cantorSet.polishSpace
  exact (d.isGδ_genericDomain hF).polishSpace

/-- Surviving heights in a generic fiber are dense in the real line. -/
theorem dense_generic_fiber {F : Set Ambient} {c : Horizontal}
    (hc : c ∈ d.genericCoordinates F) : Dense {t : ℝ | (c, t) ∈ d.strip} := by
  apply ((countable_range (fun n ↦ d.lower n c)).dense_compl (𝕜 := ℝ)).mono
  intro t ht hdel
  obtain ⟨n, htn, _⟩ := mem_iUnion.mp hdel
  have hcnot : c ∉ range (fun k ↦ d.coordinate (n, k)) := by
    rintro ⟨k, hk⟩
    exact hc (Or.inl ⟨(n, k), hk⟩)
  have he := d.singleton_fiber n c hcnot
  apply ht
  refine ⟨n, le_antisymm htn.1 ?_⟩
  change t ≤ d.lower n c
  rw [he]
  exact htn.2

/-- Generic actual points belong to the thin seed and avoid the deleted set. -/
theorem genericPoints_subset {F : Set Ambient} : d.genericPoints F ⊆ d.thin \ F := by
  intro p hp
  refine ⟨Or.inr ⟨⟨hp.1, hp.2.1⟩, ?_⟩, ?_⟩
  · rintro ⟨k, hk⟩
    exact hp.2.2 (Or.inl ⟨(0, k), hk⟩)
  · intro hpF
    exact hp.2.2 (Or.inr ⟨p, hpF, rfl⟩)

/-- Every generic upper point is in the closure of generic actual points. -/
theorem genericDomain_subset_closure_genericPoints (F : Set Ambient) :
    d.genericDomain F ⊆ closure (d.genericPoints F) := by
  rintro ⟨c, t⟩ hp
  apply mem_closure_iff.mpr
  intro O hO hpO
  let V := (fun s : ℝ ↦ (c, s)) ⁻¹' O ∩ Ioi (d.upper 0 c)
  have hVo : IsOpen V :=
    (hO.preimage (continuous_const.prodMk continuous_id)).inter isOpen_Ioi
  obtain ⟨s, hsS, hsV⟩ := (d.dense_generic_fiber hp.2).exists_mem_open hVo ⟨t, hpO, hp.1⟩
  exact ⟨(c, s), hsV.1, hsS, hsV.2, hp.2⟩

/-- Generic actual points are dense in the generic-domain subspace. -/
theorem dense_genericPoints_subtype (F : Set Ambient) :
    Dense {p : d.genericDomain F | p.val ∈ d.strip} := by
  apply IsInducing.subtypeVal.dense_iff.mpr
  have he : (Subtype.val : d.genericDomain F → Ambient) ''
      {p : d.genericDomain F | p.val ∈ d.strip} = d.genericPoints F := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hq, q.property⟩
    · intro hp
      exact ⟨⟨p, hp.2⟩, hp.1, rfl⟩
  rw [he]
  exact fun p ↦ d.genericDomain_subset_closure_genericPoints F p.property

/-- Generic actual points are dense throughout the upper domain. -/
theorem upperDomain_subset_closure_genericPoints {F : Set Ambient} (hF : F.Countable) :
    d.upperDomain ⊆ closure (d.genericPoints F) := by
  rintro ⟨c, t⟩ hp
  apply mem_closure_iff.mpr
  intro O hO hpO
  obtain ⟨U, V, hU, hV, hcU, htV, hUV⟩ :=
    isOpen_prod_iff.mp (hO.inter d.isOpen_upperDomain) c t ⟨hpO, hp⟩
  obtain ⟨a, haG, haU⟩ := (d.dense_genericCoordinates hF).exists_mem_open hU ⟨c, hcU⟩
  obtain ⟨b, hbS, hbV⟩ := (d.dense_generic_fiber haG).exists_mem_open hV ⟨t, htV⟩
  have hab := hUV (show (a, b) ∈ U ×ˢ V from ⟨haU, hbV⟩)
  exact ⟨(a, b), hab.1, hbS, hab.2, haG⟩

/-- A boundary midpoint is approached through the open upper side from its left. -/
theorem boundary_port_mem_closure_upperDomain (k : ℕ) :
    d.port (0, k) ∈ closure d.upperDomain := by
  let c := d.coordinate (0, k)
  let t := d.midpoint (0, k)
  have : NeBot (𝓝[Iio c] c) := mem_closure_iff_nhdsWithin_neBot.mp (d.left_accumulation (0, k))
  have ht : Tendsto (d.upper 0) (𝓝[Iio c] c) (𝓝 (d.lower 0 c)) :=
    (d.left_limit (0, k)).snd_nhds
  have hlt : ∀ᶠ a in 𝓝[Iio c] c, d.upper 0 a < t :=
    ht.eventually (Iio_mem_nhds (d.lower_lt_midpoint (0, k)))
  apply mem_closure_iff.mpr
  intro O hO hpO
  have hOn : (fun a : Horizontal ↦ (a, t)) ⁻¹' O ∈ 𝓝 c :=
    (hO.preimage (continuous_id.prodMk continuous_const)).mem_nhds hpO
  obtain ⟨a, ha, haO⟩ := (hlt.and (mem_nhdsWithin_of_mem_nhds hOn)).exists
  exact ⟨(a, t), haO, ha⟩

/-- Generic actual points are dense in the thin seed even after countable fiber deletion. -/
theorem thin_subset_closure_genericPoints {F : Set Ambient} (hF : F.Countable) :
    d.thin ⊆ closure (d.genericPoints F) := by
  intro p hp
  rcases hp with ⟨k, rfl⟩ | hp
  · exact closure_minimal (d.upperDomain_subset_closure_genericPoints hF) isClosed_closure
      (d.boundary_port_mem_closure_upperDomain k)
  · exact d.upperDomain_subset_closure_genericPoints hF hp.1.2

end TopologyByExample.Conj5ThinSeed.StripData
end

/-! ## The generic closed interface of a thin-seed coloring -/

noncomputable section
open Set Topology TopologicalSpace

namespace TopologyByExample.Conj5ThinSeed.StripData

variable (d : StripData) {F : Set Ambient}

/-- The generic actual points of one color in a surviving-seed coloring. -/
def genericColorClass (f : ↥(d.thin \ F) → Bool) (b : Bool) : Set Ambient :=
  (Subtype.val : ↥(d.thin \ F) → Ambient) ''
    {p | p.val ∈ d.genericPoints F ∧ f p = b}

/-- The ambient closed side belonging to one generic color. -/
def colorClosure (f : ↥(d.thin \ F) → Bool) (b : Bool) : Set Ambient :=
  closure (d.genericColorClass f b)

/-- A generic color class consists of generic actual points. -/
theorem genericColorClass_subset (f : ↥(d.thin \ F) → Bool) (b : Bool) :
    d.genericColorClass f b ⊆ d.genericPoints F := by
  rintro _ ⟨p, hp, rfl⟩
  exact hp.1

/-- Every generic actual point belongs to one of the two color classes. -/
theorem genericColorClass_union (f : ↥(d.thin \ F) → Bool) :
    d.genericColorClass f false ∪ d.genericColorClass f true = d.genericPoints F := by
  apply Subset.antisymm
  · exact union_subset (d.genericColorClass_subset f false) (d.genericColorClass_subset f true)
  · intro p hp
    let q : ↥(d.thin \ F) := ⟨p, d.genericPoints_subset hp⟩
    cases hq : f q
    · exact Or.inl ⟨q, ⟨hp, hq⟩, rfl⟩
    · exact Or.inr ⟨q, ⟨hp, hq⟩, rfl⟩

/-- The two closed color sides cover the upper domain. -/
theorem upperDomain_subset_colorClosure_union (hF : F.Countable)
    (f : ↥(d.thin \ F) → Bool) :
    d.upperDomain ⊆ d.colorClosure f false ∪ d.colorClosure f true := by
  rw [colorClosure, colorClosure, ← closure_union, d.genericColorClass_union f]
  exact d.upperDomain_subset_closure_genericPoints hF

/-- At a surviving point, membership in a closed color side forces that color. -/
theorem color_eq_of_mem_colorClosure (f : ↥(d.thin \ F) → Bool) (hf : Continuous f)
    (b : Bool) (p : ↥(d.thin \ F)) (hp : p.val ∈ d.colorClosure f b) : f p = b := by
  have hcl : IsClosed (f ⁻¹' {b}) := isClosed_singleton.preimage hf
  obtain ⟨C, hC, heq⟩ := isClosed_induced_iff.mp hcl
  have hsub : d.genericColorClass f b ⊆ C := by
    rintro _ ⟨q, hq, rfl⟩
    change q ∈ Subtype.val ⁻¹' C
    rw [heq]
    exact hq.2
  have hpC : p.val ∈ C := closure_minimal hsub hC hp
  have hp' : p ∈ f ⁻¹' {b} := by rw [← heq]; exact hpC
  exact hp'

/-- The interface avoids every surviving seed point. -/
theorem colorClosure_inter_avoids (f : ↥(d.thin \ F) → Bool) (hf : Continuous f) :
    Disjoint (d.colorClosure f false ∩ d.colorClosure f true) (d.thin \ F) := by
  apply disjoint_left.mpr
  intro p hp hps
  have h₀ := d.color_eq_of_mem_colorClosure f hf false ⟨p, hps⟩ hp.1
  have h₁ := d.color_eq_of_mem_colorClosure f hf true ⟨p, hps⟩ hp.2
  exact Bool.false_ne_true (h₀.symm.trans h₁)

/-- Each generic color point lies on its own closed side and outside the opposite side. -/
theorem genericColorClass_subset_difference (f : ↥(d.thin \ F) → Bool)
    (hf : Continuous f) (b : Bool) :
    d.genericColorClass f b ⊆ d.colorClosure f b \ d.colorClosure f (!b) := by
  intro p hp
  refine ⟨subset_closure hp, ?_⟩
  obtain ⟨q, hq, rfl⟩ := hp
  intro hqnot
  have h := d.color_eq_of_mem_colorClosure f hf (!b) q hqnot
  rw [hq.2] at h
  cases b <;> contradiction

/-- The actual closure interface restricted to generic upper fibers. -/
def genericInterface (f : ↥(d.thin \ F) → Bool) : Set Ambient :=
  (d.colorClosure f false ∩ d.colorClosure f true) ∩ d.genericDomain F

/-- The generic interface is a Polish space. -/
theorem polishSpace_genericInterface (hF : F.Countable)
    (f : ↥(d.thin \ F) → Bool) : PolishSpace (d.genericInterface f) := by
  have : PolishSpace Horizontal := isClosed_cantorSet.polishSpace
  exact ((isClosed_closure.inter isClosed_closure).isGδ.inter
    (d.isGδ_genericDomain hF)).polishSpace

/-- Every interface point lies on some completed row. -/
theorem genericInterface_subset_rows (f : ↥(d.thin \ F) → Bool) (hf : Continuous f) :
    d.genericInterface f ⊆ ⋃ n, d.row n := by
  intro p hp
  have hnot : p ∉ d.strip := by
    intro hps
    exact disjoint_left.mp (d.colorClosure_inter_avoids f hf) hp.1
      (d.genericPoints_subset ⟨hps, hp.2⟩)
  obtain ⟨n, hn, _⟩ := mem_iUnion.mp (not_not.mp hnot)
  exact mem_iUnion.mpr ⟨n, hn⟩

/-- No generic upper-domain point lies on the boundary row. -/
theorem genericDomain_not_mem_boundary {p : Ambient} (hp : p ∈ d.genericDomain F) :
    p ∉ d.row 0 := by
  intro hrow
  exact (not_lt_of_ge hrow.2) hp.1

/-- The inclusion of all generic vertical fibers in the ambient product. -/
def genericEmbedding (F : Set Ambient) : d.genericCoordinates F × ℝ → Ambient :=
  fun p ↦ (p.1.val, p.2)

/-- The generic-product inclusion is a topological embedding. -/
theorem isEmbedding_genericEmbedding (F : Set Ambient) : IsEmbedding (d.genericEmbedding F) :=
  IsEmbedding.subtypeVal.prodMap IsEmbedding.id

/-- Each closed color side is approached by its exclusive color in the generic product. -/
theorem generic_colorClosure_regular (f : ↥(d.thin \ F) → Bool) (hf : Continuous f)
    (b : Bool) :
    d.genericEmbedding F ⁻¹' d.colorClosure f b ⊆
      closure (d.genericEmbedding F ⁻¹' (d.colorClosure f b \ d.colorClosure f (!b))) := by
  have him : d.genericEmbedding F ''
      (d.genericEmbedding F ⁻¹' d.genericColorClass f b) = d.genericColorClass f b := by
    apply Subset.antisymm (image_preimage_subset _ _)
    intro p hp
    have hpg := d.genericColorClass_subset f b hp
    exact ⟨(⟨p.1, hpg.2.2⟩, p.2), hp, rfl⟩
  have he := (d.isEmbedding_genericEmbedding F).closure_eq_preimage_closure_image
    (d.genericEmbedding F ⁻¹' d.genericColorClass f b)
  rw [him] at he
  change d.genericEmbedding F ⁻¹' closure (d.genericColorClass f b) ⊆ _
  rw [← he]
  exact closure_mono (preimage_mono (d.genericColorClass_subset_difference f hf b))

/-- Distinct colors on a generic vertical fiber force a nonempty generic interface. -/
theorem genericInterface_nonempty_of_colors (hF : F.Countable)
    (f : ↥(d.thin \ F) → Bool) {p q : ↥(d.thin \ F)}
    (hp : p.val ∈ d.genericPoints F) (hq : q.val ∈ d.genericPoints F)
    (hcoord : p.val.1 = q.val.1) (hpf : f p = false) (hqf : f q = true) :
    (d.genericInterface f).Nonempty := by
  let line : ℝ → Ambient := fun t ↦ (p.val.1, t)
  have hline : Continuous line := continuous_const.prodMk continuous_id
  have hcover : Ioi (d.upper 0 p.val.1) ⊆
      line ⁻¹' d.colorClosure f false ∪ line ⁻¹' d.colorClosure f true := by
    intro t ht
    exact d.upperDomain_subset_colorClosure_union hF f ht
  have hpA : p.val.2 ∈ line ⁻¹' d.colorClosure f false :=
    subset_closure ⟨p, ⟨hp, hpf⟩, rfl⟩
  have hqB : q.val.2 ∈ line ⁻¹' d.colorClosure f true := by
    have hq' : q.val ∈ d.colorClosure f true := subset_closure ⟨q, ⟨hq, hqf⟩, rfl⟩
    simpa only [mem_preimage, line, hcoord] using hq'
  obtain ⟨t, ht, htA, htB⟩ := isPreconnected_closed_iff.mp isPreconnected_Ioi
    (line ⁻¹' d.colorClosure f false) (line ⁻¹' d.colorClosure f true)
    (isClosed_closure.preimage hline) (isClosed_closure.preimage hline) hcover
    ⟨p.val.2, hp.2.1, hpA⟩ ⟨q.val.2, by rw [hcoord]; exact hq.2.1, hqB⟩
  exact ⟨line t, ⟨htA, htB⟩, ht, hp.2.2⟩

/-- Unequal colors on one generic fiber produce a nonempty generic interface. -/
theorem genericInterface_nonempty_of_ne (hF : F.Countable)
    (f : ↥(d.thin \ F) → Bool) {p q : ↥(d.thin \ F)}
    (hp : p.val ∈ d.genericPoints F) (hq : q.val ∈ d.genericPoints F)
    (hcoord : p.val.1 = q.val.1) (hne : f p ≠ f q) :
    (d.genericInterface f).Nonempty := by
  cases hpf : f p <;> cases hqf : f q
  · exact False.elim (hne (hpf.trans hqf.symm))
  · exact d.genericInterface_nonempty_of_colors hF f hp hq hcoord hpf hqf
  · exact d.genericInterface_nonempty_of_colors hF f hq hp hcoord.symm hqf hpf
  · exact False.elim (hne (hpf.trans hqf.symm))

/-- Baire category localizes a nonempty generic interface to one internal row
inside an open ambient rectangle. -/
theorem exists_interface_rectangle (hF : F.Countable)
    (f : ↥(d.thin \ F) → Bool) (hf : Continuous f)
    (hH : (d.genericInterface f).Nonempty) :
    ∃ n ≠ 0, ∃ p ∈ d.genericInterface f, ∃ (U : Set Horizontal) (α β : ℝ),
      IsOpen U ∧ p.1 ∈ U ∧ p.2 ∈ Ioo α β ∧ U ×ˢ Ioo α β ⊆ d.upperDomain ∧
      ∀ q ∈ U ×ˢ Ioo α β, q.1 ∈ d.genericCoordinates F →
        q ∈ d.colorClosure f false ∩ d.colorClosure f true → q ∈ d.row n := by
  have : PolishSpace (d.genericInterface f) := d.polishSpace_genericInterface hF f
  obtain ⟨n, O, hO, ⟨p, hpH, hpO⟩, hlocal⟩ := exists_open_localization hH
    d.row (fun n ↦ (d.compact_band n).isClosed) (d.genericInterface_subset_rows f hf)
  have hpn : p ∈ d.row n := hlocal ⟨hpH, hpO⟩
  have hn : n ≠ 0 := by
    intro he
    exact d.genericDomain_not_mem_boundary hpH.2 (he ▸ hpn)
  obtain ⟨U, V, hU, hV, hpU, hpV, hUV⟩ :=
    isOpen_prod_iff.mp (hO.inter d.isOpen_upperDomain) p.1 p.2 ⟨hpO, hpH.2.1⟩
  obtain ⟨α, β, hpI, hIV⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hV.mem_nhds hpV)
  have hrect : U ×ˢ Ioo α β ⊆ O ∩ d.upperDomain :=
    fun q hq ↦ hUV ⟨hq.1, hIV hq.2⟩
  refine ⟨n, hn, p, hpH, U, α, β, hU, hpU, hpI,
    fun q hq ↦ (hrect hq).2, ?_⟩
  intro q hq hqG hqAB
  exact hlocal ⟨⟨hqAB, (hrect hq).2, hqG⟩, (hrect hq).1⟩

end TopologyByExample.Conj5ThinSeed.StripData
end
